/-
The straight split of a surface of one boundary slope with fewest boundary circles.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Component
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Incompressible

/-!
# The surface with fewest boundary circles

In a manifold bounded by a torus take, among the connected π₁-injective proper surfaces that meet
the torus in circles of the slope `±(a, b)` and are not boundary parallel, one with fewest circles
among those that separate, if one does.  It gives a flat split with `2 num` circles, and every
such separating surface with fewer circles is boundary parallel.  The surfaces that come up in
the argument have their groups inside that of a piece of the split.

## Main definitions

* `CyclicSurgery.IsGroupWithin`: the group of a set lies in that of another one.
* `CyclicSurgery.IsTwoColoured`: two colours of the complement meet along the trace.
* `CyclicSurgery.IsCompressedWithin`: what compressing leaves inside a piece.

## Main results

* `CyclicSurgery.card_components_split`: the number of circles of a split.
* `CyclicSurgery.exists_minimal_split`: the split with fewest circles.
-/

open Set Metric Topology Real
open scoped unitInterval NNReal Manifold ContDiff

noncomputable section

namespace CyclicSurgery

universe u

variable {M : Type u} [TopologicalSpace M]

/-- All simple closed curves of `G` on the torus have the slope `±(a, b)`. -/
def HasSlope (τ : Circle × Circle → M) (a b : ℤ) (G : Set M) : Prop :=
  ∀ f : C(Circle, Circle × Circle), Function.Injective f → (∀ z, τ (f z) ∈ G) →
    f.Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
      f.Homotopic ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩

/-- Along a path from a point of `G` to one of `Y`, the loops of `G` are classes of loops of
`Y`. -/
def IsGroupWithin (G Y : Set M) : Prop :=
  ∃ (g : G) (y : Y) (q : Path (g : M) y), ∀ γ : FundamentalGroup G g,
    ∃ δ : FundamentalGroup Y y, FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(G, M)) g γ) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, M)) y δ

/-- The complement of `T` is cut into two open sets that meet at each point of `T` in `B`. -/
def IsTwoColoured (T B : Set M) : Prop :=
  ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = Tᶜ ∧
    T ∩ B ⊆ closure U ∩ closure V

/-- What compressing leaves inside `Y`: the group of `G` lies in that of `Y`, and `G` is a
component of a two-coloured π₁-injective surface of the slope with fewer than `n` circles. -/
def IsCompressedWithin [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (τ : Circle × Circle → M) (a b : ℤ) (G Y : Set M) (n : ℕ) : Prop :=
  IsGroupWithin G Y ∧ ∃ T : Set M, Canon.IsSmoothTwoSidedSurface T ∧
    Manifold3.IsPi1Injective T ∧ HasSlope τ a b T ∧ IsTwoColoured T (range τ) ∧
    Nat.card (ConnectedComponents (τ ⁻¹' T)) < n ∧ ∃ p ∈ T, G = connectedComponentIn T p

/-- The zeros of `Im (z ^ m)` on the circle are `2 m` in number. -/
theorem exists_equiv_im_pow_eq_zero {m : ℕ} (hm : 0 < m) :
    Nonempty ({z : Circle | ((z : ℂ) ^ m).im = 0} ≃ Fin (2 * m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have him : ∀ t : ℝ, ((Circle.exp t : ℂ) ^ m).im = sin (m * t) := fun t => by
    rw [TubedPosition.im_exp_pow]
  let f : Fin (2 * m) → {z : Circle | ((z : ℂ) ^ m).im = 0} := fun k =>
    ⟨Circle.exp (π * k / m), by
      show ((Circle.exp (π * k / m) : ℂ) ^ m).im = 0
      rw [him, show (m : ℝ) * (π * k / m) = k * π by field_simp, sin_nat_mul_pi]⟩
  refine ⟨(Equiv.ofBijective f ⟨fun i j hij => ?_, fun ⟨z, hz⟩ => ?_⟩).symm⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Subtype.val hij : Circle.exp _ = Circle.exp _)
    have h : (i : ℝ) = j + k * (2 * m) := by
      field_simp at hk
      nlinarith [pi_pos]
    have h' : (i : ℤ) = j + k * (2 * m) := by exact_mod_cast h
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · nlinarith
    · exact Fin.ext (by omega)
    · nlinarith
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hz' : sin (m * t) = 0 := by rw [← him]; exact hz
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hz'
    have h2m : (0 : ℤ) < 2 * m := by omega
    refine ⟨⟨(k % (2 * m)).toNat, by
      have := Int.emod_lt_of_pos k h2m; omega⟩, Subtype.ext ?_⟩
    refine Circle.exp_eq_exp.2 ⟨-(k / (2 * m)), ?_⟩
    have e : (((k % (2 * m)).toNat : ℕ) : ℝ) = (k : ℝ) - (k / (2 * m) : ℤ) * (2 * m) := by
      have h0 := Int.emod_nonneg k h2m.ne'
      have h1 := Int.mul_ediv_add_emod k (2 * m)
      have h' : (((k % (2 * m)).toNat : ℕ) : ℤ) = k - (k / (2 * m)) * (2 * m) := by
        rw [Int.toNat_of_nonneg h0]; linarith
      exact_mod_cast h'
    simp only
    rw [e]
    push_cast
    field_simp
    nlinarith [hk]

/-- **The number of circles.** A surface whose trace on the torus is that of a split has twice the
number of the split in circles there. -/
theorem card_components_split (P : Split M) {τ : Circle × Circle → M}
    (Ψ : Circle × Circle ≃ₜ Circle × Circle) (hP : ∀ q, P.torus q = τ (Ψ q)) {G : Set M}
    (hG : ∀ q, τ q ∈ G ↔ τ q ∈ P.surface) :
    Nat.card (ConnectedComponents (τ ⁻¹' G)) = 2 * P.num := by
  have hmem : ∀ q, q ∈ τ ⁻¹' G ↔ (((Ψ.symm q).2 : ℂ) ^ P.num).im = 0 := fun q => by
    rw [mem_preimage, hG, ← Ψ.apply_symm_apply q, ← hP, Ψ.apply_symm_apply, Split.surface,
      mem_inter_iff, show P.torus (Ψ.symm q) = P.collar (Ψ.symm q, 0) from rfl,
      P.collar_mem_pieceOne, P.collar_mem_pieceTwo, ← le_antisymm_iff]
  obtain ⟨e⟩ := exists_equiv_im_pow_eq_zero P.num_pos
  have : Finite {z : Circle | ((z : ℂ) ^ P.num).im = 0} := Finite.of_equiv _ e.symm
  let f : τ ⁻¹' G → {z : Circle | ((z : ℂ) ^ P.num).im = 0} := fun q =>
    ⟨(Ψ.symm q).2, (hmem q).1 q.2⟩
  have hf : Continuous f := (continuous_snd.comp
    (Ψ.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  have hbij : Function.Bijective hf.connectedComponentsLift := by
    refine ⟨fun i j hij => ?_, fun z => ?_⟩
    · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe i
      obtain ⟨q', rfl⟩ := ConnectedComponents.surjective_coe j
      simp only [Continuous.connectedComponentsLift_apply_coe] at hij
      have hz : (Ψ.symm q).2 = (Ψ.symm q').2 := congrArg Subtype.val hij
      let c : Circle → τ ⁻¹' G := fun u => ⟨Ψ (u, (Ψ.symm q).2), (hmem _).2 (by
        rw [Ψ.symm_apply_apply]; exact (hmem q).1 q.2)⟩
      have hc : Continuous c := (Ψ.continuous.comp (by fun_prop)).subtype_mk _
      refine ConnectedComponents.coe_eq_coe'.2
        ((isPreconnected_range hc).subset_connectedComponent ⟨(Ψ.symm q').1, ?_⟩
          ⟨(Ψ.symm q).1, ?_⟩)
      · refine Subtype.ext ?_
        show Ψ ((Ψ.symm q').1, (Ψ.symm q).2) = q'
        rw [hz, Prod.mk.eta, Ψ.apply_symm_apply]
      · refine Subtype.ext ?_
        show Ψ ((Ψ.symm q).1, (Ψ.symm q).2) = q
        rw [Prod.mk.eta, Ψ.apply_symm_apply]
    · refine ⟨ConnectedComponents.mk ⟨Ψ (1, z), (hmem _).2 ?_⟩, ?_⟩
      · rw [Ψ.symm_apply_apply]; exact z.2
      · rw [Continuous.connectedComponentsLift_apply_coe]
        refine Subtype.ext ?_
        show (Ψ.symm (Ψ (1, (z : Circle)))).2 = z
        rw [Ψ.symm_apply_apply]
  rw [Nat.card_congr ((Equiv.ofBijective _ hbij).trans e), Nat.card_fin]

/-- **The minimal split.** A π₁-injective separating surface of the slope that is not boundary
parallel gives the split of one with fewest circles, no more than its own; all with fewer are
boundary parallel. -/
theorem exists_minimal_split [CompactSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {τ : Circle × Circle → M} (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {a b : ℤ} (hab : IsCoprime a b)
    {F : Set M} (hF : TopManifold.IsProperSubmanifold 3 2 F) (hFc : IsConnected F)
    (hne : (F ∩ range τ).Nonempty) (hslope : HasSlope τ a b F)
    (hFi : Manifold3.IsPi1Injective F) (hFp : ¬ Manifold3.IsBoundaryParallel F)
    (hsep : ¬ IsPreconnected Fᶜ) :
    ∃ (G : Set M) (P : Split M) (R : C(M, M)) (Ψ : Circle × Circle ≃ₜ Circle × Circle),
      TopManifold.IsProperSubmanifold 3 2 G ∧ IsConnected G ∧ HasSlope τ a b G ∧
      ¬ Manifold3.IsBoundaryParallel G ∧ ¬ IsPreconnected Gᶜ ∧
      (∀ q, P.torus q = τ (Ψ q)) ∧
      (((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
        ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩) ∧
      P.surface = R ⁻¹' G ∧ (∀ q, R (τ q) = τ q) ∧
      R.HomotopicRel (ContinuousMap.id M) (range τ) ∧ (∃ e : C(M, M), ∀ y, R (e y) = y) ∧
      range P.torus = TopManifold.boundary 3 M ∧
      2 * P.num ≤ Nat.card (ConnectedComponents (τ ⁻¹' F)) ∧
      IsPathConnected P.surface ∧ IsPathConnected P.pieceOne ∧ IsPathConnected P.pieceTwo ∧
      Manifold3.IsPi1Injective P.surface ∧
      (∀ n ∈ P.surface, n ∉ range P.collar →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
          ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.pieceTwo ↔ (Φ y).2 ≤ 0)) ∧
      ∀ G' : Set M, TopManifold.IsProperSubmanifold 3 2 G' → IsConnected G' →
        (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
        ¬ IsPreconnected G'ᶜ → Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * P.num →
        Manifold3.IsBoundaryParallel G' := by
  classical
  let Cand : Set M → Prop := fun G => TopManifold.IsProperSubmanifold 3 2 G ∧ IsConnected G ∧
    (G ∩ range τ).Nonempty ∧ HasSlope τ a b G ∧ Manifold3.IsPi1Injective G ∧
    ¬ Manifold3.IsBoundaryParallel G ∧ ¬ IsPreconnected Gᶜ
  have hFC : Cand F := ⟨hF, hFc, hne, hslope, hFi, hFp, hsep⟩
  have hex : ∃ k, ∃ G, Cand G ∧ Nat.card (ConnectedComponents (τ ⁻¹' G)) = k :=
    ⟨_, _, hFC, rfl⟩
  obtain ⟨G, ⟨hG, hGc, ⟨x, hxG, hxT⟩, hGs, hGi, hGp, hGsep⟩, hcard⟩ := Nat.find_spec hex
  have hcomp : connectedComponentIn G x = G :=
    (connectedComponentIn_subset G x).antisymm
      (hGc.isPreconnected.subset_connectedComponentIn hxG subset_rfl)
  obtain ⟨P, R, Ψ, htorus, hΨ, hsurf, hRτ, hR, hsec, hrange, hpc, hpc₁, hpc₂, hinj, hflat⟩ :=
    exists_split_of_component hM hτ hbd hG hxG hxT hab hGs
      (hcomp.symm ▸ hGsep)
  rw [hcomp] at hsurf
  have hnum : Nat.card (ConnectedComponents (τ ⁻¹' G)) = 2 * P.num :=
    card_components_split P Ψ htorus fun q => by rw [hsurf, mem_preimage, hRτ]
  refine ⟨G, P, R, Ψ, hG, hGc, hGs, hGp, hGsep, htorus, hΨ, hsurf, hRτ, hR, hsec,
    hrange, hnum ▸ hcard ▸ Nat.find_min' hex ⟨F, hFC, rfl⟩, hpc, hpc₁, hpc₂,
    hinj (by rw [hcomp]; exact hGi), hflat,
    fun G' hG' hGc' hne' hs' hi' hsep' hlt => by_contra fun hpar => ?_⟩
  exact Nat.find_min hex (m := Nat.card (ConnectedComponents (τ ⁻¹' G'))) (hcard ▸ hnum ▸ hlt)
    ⟨G', ⟨hG', hGc', hne', hs', hi', hpar, hsep'⟩, rfl⟩

end CyclicSurgery
