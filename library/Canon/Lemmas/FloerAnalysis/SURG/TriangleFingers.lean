/-
Fingers of the lower circles of the surgery triangle towards the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness

/-!
# Fingers

Circles with connected complement have, after an ambient isotopy that fixes a point `b` off them,
for each of them and each sign a path inside a given neighbourhood of `b` from `b` to one of
finitely many tips that crosses it once with that sign and no other.  The property survives
every isotopy that fixes `b` and the tips.

## Main definitions

* `FloerAnalysis.Surgery.HasFingers`: the paths.

## Main results

* `FloerAnalysis.Surgery.exists_hasFingers`, `exists_hasFingers_of_isClosed`: fingers exist,
  fixing the base point or a closed set around it.
* `FloerAnalysis.Surgery.HasFingers.move`: they follow isotopies.
-/

open Set Filter Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy

/-- The circles `a` have *fingers* from `b` to the tips `T` in `U`: for each circle and each sign
a path inside `U` from `b` to a tip off the circles crosses that circle once with that sign and
the others zero times, the crossings being counted by some cut functions of the circles. -/
def HasFingers {X : Type*} [TopologicalSpace X] {n : ℕ} (a : Fin n → Circle → X) (b : X)
    (U T : Set X) : Prop :=
  ∃ G : CutFamily X (Fin n), (∀ i, G.curve i = range (a i)) ∧
    ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ y ∈ T, y ∈ U ∧ y ∉ G.union ∧ ∃ γ : Path b y,
      (∀ τ, γ τ ∈ U) ∧ crossing (G.isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing (G.isCut j) γ = 0

section Move

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {n : ℕ}
  {a a' : Fin n → Circle → X} {b : X} {U T : Set X}

/-- **Fingers follow isotopies.**  An isotopy of homeomorphisms that fixes the base point and the
tips keeps the fingers. -/
theorem HasFingers.move (h : HasFingers a b U T) {e : unitInterval → X ≃ₜ X}
    (he : Continuous fun p : unitInterval × X => e p.1 p.2) (he0 : ∀ x, e 0 x = x)
    (hfix : ∀ τ, ∀ x ∈ insert b T, e τ x = x) (ha' : ∀ i, range (a' i) = e 1 '' range (a i)) :
    HasFingers a' b U T := by
  obtain ⟨G, hG, hpath⟩ := h
  -- the inverse isotopy
  let Φ : unitInterval × X → unitInterval × X := fun p => (p.1, e p.1 p.2)
  have hΦ : Continuous Φ := continuous_fst.prodMk he
  have hbij : Function.Bijective Φ := ⟨fun p q hpq => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      simp only [Φ] at h1 h2
      rw [h1] at h2
      exact Prod.ext h1 ((e q.1).injective h2),
    fun p => ⟨(p.1, (e p.1).symm p.2), by simp [Φ]⟩⟩
  let Ψ : unitInterval × X ≃ₜ unitInterval × X :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij) hΦ
  have hsymm : ∀ p : unitInterval × X, Ψ.symm p = (p.1, (e p.1).symm p.2) := fun p => by
    apply Ψ.injective
    rw [Homeomorph.apply_symm_apply]
    show p = Φ (p.1, (e p.1).symm p.2)
    simp [Φ]
  have hinv : Continuous fun p : unitInterval × X => (e p.1).symm p.2 :=
    (continuous_snd.comp Ψ.symm.continuous).congr fun p => by
      show (Ψ.symm p).2 = _
      rw [hsymm]
  refine ⟨G.comap (e 1).symm, fun i => ?_, fun i s hs => ?_⟩
  · show (e 1).symm ⁻¹' G.curve i = _
    rw [ha', hG]
    exact ((e 1).image_eq_preimage_symm _).symm
  obtain ⟨y, hy, hyU, hyG, γ, hγ, h1, h2⟩ := hpath i s hs
  have hfix' : ∀ τ, ∀ x ∈ insert b T, (e τ).symm x = x := fun τ x hx => by
    rw [Homeomorph.symm_apply_eq, hfix τ x hx]
  have key : ∀ j, crossing ((G.comap (e 1).symm).isCut j) γ = crossing (G.isCut j) γ := fun j =>
    crossing_comp_eq_self (e := fun τ => (e τ).symm) hinv
      (fun x => by rw [Homeomorph.symm_apply_eq, he0]) (G.isCut j)
      (fun τ => hfix' τ b (mem_insert _ _)) (fun τ => hfix' τ y (mem_insert_of_mem _ hy)) γ
  refine ⟨y, hy, hyU, ?_, γ, hγ, (key i).trans h1, fun j hj => (key j).trans (h2 j hj)⟩
  rw [G.union_comap, mem_preimage, hfix' 1 y (mem_insert_of_mem _ hy)]
  exact hyG

end Move

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {n : ℕ} {a : Fin n → Circle → S} {b : S}

/-- **Fingers exist** after an ambient isotopy that fixes a closed set which has the base point
on its frontier and does not separate the complement of the circles. -/
theorem exists_hasFingers_of_isClosed (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hc : IsPreconnected (circleSet a)ᶜ) {Z : Set S} (hZ : IsClosed Z) (hbZ : b ∈ Z)
    (hbc : b ∈ closure Zᶜ) (hZa : Disjoint Z (circleSet a))
    (hcZ : IsPreconnected ((circleSet a)ᶜ \ Z)) {U : Set S} (hU : IsOpen U) (hbU : b ∈ U) :
    ∃ (A : AmbientIsotopy 𝓘(ℝ, ℂ) Z) (T : Set S), T.Finite ∧ T ⊆ U ∧ Disjoint T Z ∧
      HasFingers (fun i u => A.map 1 (a i u)) b U T := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha hd
  have hFu : F.union = circleSet a := iUnion_congr hF
  have hb : b ∉ circleSet a := disjoint_left.1 hZa hbZ
  have hjoin : ∀ x, x ∉ F.union → ∃ y ∈ ({b} : Set S), JoinedIn F.unionᶜ y x := fun x hx =>
    ⟨b, rfl, ((F.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨b, hFu ▸ hb⟩, hFu ▸ hc⟩).joinedIn b (hFu ▸ hb) x hx)⟩
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  obtain ⟨L, -, A, Q, hQ, hQZ, hQF, hpath⟩ := exists_fingers_of_isClosed (I := 𝓘(ℝ, ℂ)) hE F hZ
    (singleton_subset_iff.2 hbZ) (singleton_subset_iff.2 hbc) (hFu ▸ hZa)
    (fun x hx => by
      rw [mem_singleton_iff.1 hx, hFu, hc.connectedComponentIn hb]
      exact hcZ)
    hjoin (U := fun _ => U) fun x hx => ⟨hU, by rwa [mem_singleton_iff.1 hx]⟩
  refine ⟨A.restrict subset_union_left, Q ∩ U, hQ.inter_of_left _, inter_subset_right,
    hQZ.mono_left inter_subset_left, F.comap (A.back 1), fun i => ?_, fun i e he => ?_⟩
  · show A.back 1 ⁻¹' F.curve i = _
    rw [hF i]
    ext x
    refine ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩
    · show A.map 1 (a i u) = x
      rw [hu, A.map_back_one]
    · show a i u = A.back 1 x
      rw [← hu]
      exact (A.back_one_map _).symm
  · obtain ⟨x, hx, y, hy, hyU, γ, hγ, h1, h2⟩ := hpath i e he
    obtain rfl : x = b := hx
    exact ⟨y, ⟨hy, hyU⟩, hyU, disjoint_left.1 hQF hy, γ, hγ, h1, h2⟩

/-- **Fingers exist** after an ambient isotopy that fixes the base point. -/
theorem exists_hasFingers (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hc : IsPreconnected (circleSet a)ᶜ) (hb : b ∉ circleSet a) {U : Set S} (hU : IsOpen U)
    (hbU : b ∈ U) :
    ∃ (A : AmbientIsotopy 𝓘(ℝ, ℂ) ({b} : Set S)) (T : Set S), T.Finite ∧ T ⊆ U ∧ b ∉ T ∧
      HasFingers (fun i u => A.map 1 (a i u)) b U T := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha hd
  have hFu : F.union = circleSet a := iUnion_congr hF
  obtain ⟨A, T, hT, hTU, hTb, h⟩ := exists_hasFingers_of_isClosed ha hd hc (b := b)
    (Z := {b}) isClosed_singleton rfl
    (dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton b) b)
    (disjoint_singleton_left.2 hb)
    (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hE
      (hFu ▸ F.isClosed_union.isOpen_compl) hc
      (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ))) (finite_singleton b))
    hU hbU
  exact ⟨A, T, hT, hTU, disjoint_singleton_right.1 hTb, h⟩

end FloerAnalysis.Surgery
