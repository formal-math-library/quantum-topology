/-
Discs of a surface pulled to given points away from a closed set, with transverse boundaries.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TransverseIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.UpperComplement
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Discs pulled to given points

Finitely many disjoint discs of a surface, away from a closed set with connected complement, do
not separate that complement.  Some of them are pulled by a diffeomorphism of the surface, which
fixes the closed set and the unit discs, to given points near one of them, so that
their boundaries cross finitely many given curves transversely.

## Main results

* `FloerAnalysis.Link.isConnected_compl_diff_discs`;
* `FloerAnalysis.Link.exists_pulledDiscs`.
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Link

open Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E2 X]
  [IsManifold (𝓡 2) ∞ X] {K : Set X} {ι : Type*} [Finite ι] {e : ι → E2 → X}

/-- The circle of radius four of the plane. -/
def fourCircle : SimpleClosedCurve (𝓡 2) E2 :=
  (SimpleClosedCurve.roundCircle 0 4 four_ne_zero).mapDiffeomorph
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toDiffeomorph

/-- Its points. -/
theorem range_fourCircle : fourCircle.range = sphere (0 : E2) 4 := by
  have h : (SimpleClosedCurve.roundCircle 0 4 four_ne_zero).range = sphere (0 : ℂ) 4 := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      simp [SimpleClosedCurve.roundCircle, SimpleClosedCurve.norm_unitCircle]
    · intro hz
      obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨z / 4, mem_sphere_zero_iff_norm.2 (by simp [hz])⟩
      refine ⟨s / (2 * Real.pi), ?_⟩
      have hs' : Complex.exp (s * Complex.I) = z / 4 := congrArg Subtype.val hs
      show (0 : ℂ) + ((4 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * (s / (2 * Real.pi) : ℝ) * Complex.I)
        = z
      rw [show (2 * Real.pi * (s / (2 * Real.pi) : ℝ) : ℂ) = (s : ℂ) by push_cast; field_simp, hs']
      push_cast
      ring
  rw [fourCircle, SimpleClosedCurve.range_mapDiffeomorph, h]
  exact (LinearIsometryEquiv.image_sphere _ 0 4).trans (by rw [map_zero])

omit [ChartedSpace E2 X] [IsManifold (𝓡 2) ∞ X] in
/-- **Disjoint discs in a connected complement leave it connected.** -/
theorem isConnected_compl_diff_discs (hK : IsConnected Kᶜ)
    (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (heK : ∀ i, Disjoint (range (e i)) K) {r : ℝ} (hr : 0 ≤ r) (s : Set ι) :
    IsConnected (Kᶜ \ ⋃ i ∈ s, e i '' closedBall 0 r) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ S : Finset ι, IsConnected (Kᶜ \ ⋃ i ∈ S, e i '' closedBall 0 r) by
    simpa using h s.toFinset
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hK
  | @insert i S hi ih =>
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    have hset : ((Kᶜ \ ⋃ j ∈ S, e j '' closedBall 0 r) ∩ range (e i)) \ e i '' closedBall 0 r =
        e i '' (closedBall 0 r)ᶜ := by
      rw [image_compl_eq_range_sdiff_image (he i).injective, inter_comm, inter_eq_left.2]
      exact fun x hx => ⟨fun h => disjoint_left.1 (heK i) hx h, fun h => by
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hd fun e : j = i => hi (e ▸ hj)) (image_subset_range _ _ hxj) hx⟩
    have hconn : IsConnected (((Kᶜ \ ⋃ j ∈ S, e j '' closedBall 0 r) ∩ range (e i)) \
        e i '' closedBall 0 r) := by
      rw [hset]
      refine ((isPathConnected_compl_closedBall ?_ hr).isConnected).image _
        (he i).continuous.continuousOn
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    exact ⟨hconn.nonempty.mono (sdiff_subset_sdiff_left inter_subset_left),
      Surgery.isPreconnected_diff_of_isConnected ih.isPreconnected (he i).isOpen_range
        ((isCompact_closedBall 0 r).image (he i).continuous).isClosed (image_subset_range _ _)
        hconn⟩

/-- **Discs pulled to given points.**  A diffeomorphism that fixes the closed set and the unit
discs pulls some of the discs of radius four to given points near the disc of `i₀`, and makes their
boundaries transverse to given curves. -/
theorem exists_pulledDiscs [ConnectedSpace X] (o : ManifoldOrientation (𝓡 2) X) {κ : Type*}
    [Finite κ] (c : κ → SimpleClosedCurve (𝓡 2) X) (hKc : IsClosed K) (hK : IsConnected Kᶜ)
    (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hel : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (heK : ∀ i, Disjoint (range (e i)) K) (S : Set ι) (i₀ : ι) {q : ι → X} (hq : Injective q)
    (hq₀ : ∀ i, q i ∈ e i₀ '' (closedBall 0 1)ᶜ) :
    ∃ (G : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X) (γ : S → SimpleClosedCurve (𝓡 2) X),
      (∀ x ∈ K ∪ ⋃ i, e i '' closedBall 0 1, G x = x) ∧
      (∀ i, (γ i).range = G '' (e i.1 '' sphere 0 4)) ∧
      (∀ i : S, q i.1 ∈ G '' (e i.1 '' ball 0 4)) ∧
      ∀ l i, (c l).IsTransverse (γ i) := by
  classical
  have := Fintype.ofFinite ι
  set D1 := ⋃ i, e i '' closedBall 0 1
  have hD1 : IsClosed D1 :=
    (isCompact_iUnion fun i => (isCompact_closedBall 0 1).image (he i).continuous).isClosed
  set W := Kᶜ \ D1 with hWdef
  have hWo : IsOpen W := hKc.isOpen_compl.sdiff hD1
  have hWc : IsPreconnected W := by
    simpa [hWdef, D1] using (isConnected_compl_diff_discs hK he hd heK zero_le_one univ).isPreconnected
  -- points outside the unit discs
  set v : E2 := EuclideanSpace.single 0 2
  have hv : ‖v‖ = 2 := by simp [v]
  set p : S → X := fun i => e i.1 v
  have hmemW : ∀ {i : ι} {y : E2}, 1 < ‖y‖ → e i y ∈ W := fun {i y} hy => by
    refine ⟨fun h => disjoint_left.1 (heK i) (mem_range_self y) h, fun h => ?_⟩
    obtain ⟨j, z, hz, hze⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨z, hze⟩ ⟨y, rfl⟩
    rw [(he j).injective hze, mem_closedBall_zero_iff] at hz
    linarith
  have hqW : ∀ i, q i ∈ W := fun i => by
    obtain ⟨y, hy, hye⟩ := hq₀ i
    rw [← hye]
    exact hmemW (by simpa [mem_closedBall_zero_iff] using hy)
  have hp : Injective p := fun i j h => Subtype.ext <| by
    by_contra hne
    exact disjoint_left.1 (hd hne) ⟨v, rfl⟩ ⟨v, h.symm⟩
  have hrank : 1 < Module.rank ℝ E2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨g, hg, hgp⟩ : ∃ g, IsIsotopicToIdIn (𝓡 2) W g ∧ ∀ i, g (p i) = q i.1 := by
    suffices h : ∀ F : Finset S,
        ∃ g, IsIsotopicToIdIn (𝓡 2) W g ∧ ∀ i ∈ F, g (p i) = q i.1 by
      obtain ⟨g, hg, hgs⟩ := h Finset.univ
      exact ⟨g, hg, fun i => hgs i (Finset.mem_univ i)⟩
    intro F
    induction F using Finset.induction with
    | empty => exact ⟨id, .id, by simp⟩
    | insert i F hi ih =>
      obtain ⟨g, hg, hgs⟩ := ih
      set Q : Set X := (fun k : S => q k.1) '' (F : Set S)
      have hQ : Q.Finite := F.finite_toSet.image _
      have hx : g (p i) ∈ W \ Q := ⟨hg.mapsTo (hmemW (hv ▸ one_lt_two)), by
        rintro ⟨k, hk, h⟩
        exact hi (hp (hg.bijective.1 ((hgs k hk).trans h)) ▸ hk)⟩
      have hy : q i.1 ∈ W \ Q := ⟨hqW _, by
        rintro ⟨k, hk, h⟩
        exact hi (Subtype.ext (hq h) ▸ hk)⟩
      obtain ⟨g₁, hg₁, hg₁x⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2)
        (hWo.sdiff hQ.isClosed) (isPreconnected_diff_finite hrank hWo hWc hQ) hx hy
      refine ⟨g₁ ∘ g, (hg₁.mono sdiff_subset).comp hg, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hg₁x
      · rw [comp_apply, hgs k hk]
        exact hg₁.apply_of_notMem fun h => h.2 ⟨k, hk, rfl⟩
  obtain ⟨Φ, rfl⟩ := hg.exists_diffeomorph
  -- the boundaries
  set δ : S → SimpleClosedCurve (𝓡 2) X := fun i =>
    (fourCircle.map (hel i.1).contMDiff (he i.1).injective fun x =>
      ((hel i.1 x).mfderivToContinuousLinearEquiv (by simp)).injective).mapDiffeomorph Φ
  have hδ : ∀ i, (δ i).range = Φ '' (e i.1 '' sphere 0 4) := fun i => by
    rw [SimpleClosedCurve.range_mapDiffeomorph]
    refine congrArg (image Φ) ((range_comp (e i.1) fourCircle.toFun).trans ?_)
    exact congrArg (image (e i.1)) range_fourCircle
  set Q := range fun i : S => q i.1
  have hU : IsOpen (W \ Q) := hWo.sdiff (finite_range _).isClosed
  let eq := Fintype.equivFin S
  obtain ⟨ψ, hψ, ht⟩ := exists_isIsotopicToIdIn_isTransverse o c (fun k => δ (eq.symm k))
    (fun k l hkl => by
      show Disjoint (δ (eq.symm k)).range (δ (eq.symm l)).range
      rw [hδ, hδ]
      exact disjoint_image_of_injective Φ.injective ((hd fun h =>
        eq.symm.injective.ne hkl (Subtype.ext h)).mono (image_subset_range _ _)
          (image_subset_range _ _)))
    hU fun k => by
      rw [hδ]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hy
      refine ⟨hg.mapsTo (hmemW (by linarith)), ?_⟩
      rintro ⟨i, hi⟩
      have he' := Φ.injective ((hgp i).trans hi)
      obtain rfl : i = eq.symm k := Subtype.ext <| by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨v, rfl⟩ ⟨y, he'.symm⟩
      rw [← (he _).injective he', hv] at hy
      norm_num at hy
  refine ⟨Φ.trans ψ, fun i => (δ i).mapDiffeomorph ψ, fun x hx => ?_, fun i => ?_, fun i => ?_,
    fun l i => ?_⟩
  · have hxW : x ∉ W := fun h => hx.elim (fun hK' => h.1 hK') h.2
    show ψ (Φ x) = x
    rw [hg.apply_of_notMem hxW, hψ.apply_of_notMem fun h => hxW h.1]
  · rw [SimpleClosedCurve.range_mapDiffeomorph, hδ, ← image_comp ψ Φ]
    rfl
  · refine ⟨p i, mem_image_of_mem _ (by rw [mem_ball_zero_iff, hv]; norm_num), ?_⟩
    show ψ (Φ (p i)) = q i.1
    rw [hgp, hψ.apply_of_notMem fun h => h.2 (mem_range_self _)]
  · simpa using ht l (eq i)

end FloerAnalysis.Link

end
