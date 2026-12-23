/-
The curves of a trisection diagram from their union.
-/
import Canon.Trisection.Moves
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Complex

/-!
# The curves of a trisection diagram from their union

A homeomorphism that carries the union of the curves of one colour of a diagram to that of another
diagram carries each curve to one curve, so it is enough to compare unions in
`Trisection.IsDiffeomorphic`.  The inversion of the punctured plane, along which the surfaces are
glued in `Trisection.IsStabilisation`, preserves orientation.

## Main results

* `Checks.exists_equiv_of_iUnion_eq`: disjoint closed connected sets are given by their union.
* `Checks.exists_equiv_image_range_curve`: the curves of a diagram are.
* `Checks.preservesAt_inv`: the inversion preserves the orientation of the plane.
-/

open Set Function Manifold

namespace Checks

/-- A connected set in the union of finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_subset_iUnion {X κ : Type*} [TopologicalSpace X] [Finite κ] {s : Set X}
    {B : κ → Set X} (hs : IsConnected s) (hB : ∀ k, IsClosed (B k))
    (hd : Pairwise (Disjoint on B)) (h : s ⊆ ⋃ k, B k) : ∃ k, s ⊆ B k := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h hx)
  refine ⟨k, (isPreconnected_iff_subset_of_disjoint_closed.1 hs.isPreconnected (B k)
    (⋃ l : {l // l ≠ k}, B l) (hB k) (isClosed_iUnion_of_finite fun l => hB l) (fun y hy => ?_)
    (eq_empty_of_forall_notMem fun y hy => ?_)).resolve_right fun hn => ?_⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (h hy)
    rcases eq_or_ne l k with rfl | hlk
    · exact .inl hl
    · exact .inr (mem_iUnion.2 ⟨⟨l, hlk⟩, hl⟩)
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hy.2.2
    exact disjoint_left.1 (hd l.2) hl hy.2.1
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (hn hx)
    exact disjoint_left.1 (hd l.2) hl hk

/-- Finitely many disjoint closed connected sets are given by their union, up to their order. -/
theorem exists_equiv_of_iUnion_eq {X ι κ : Type*} [TopologicalSpace X] [Finite ι] [Finite κ]
    {A : ι → Set X} {B : κ → Set X} (hA : ∀ i, IsConnected (A i)) (hAc : ∀ i, IsClosed (A i))
    (hAd : Pairwise (Disjoint on A)) (hB : ∀ k, IsConnected (B k)) (hBc : ∀ k, IsClosed (B k))
    (hBd : Pairwise (Disjoint on B)) (h : ⋃ i, A i = ⋃ k, B k) :
    ∃ σ : ι ≃ κ, ∀ i, A i = B (σ i) := by
  have hf : ∀ i, ∃ k, A i ⊆ B k := fun i =>
    exists_subset_of_subset_iUnion (hA i) hBc hBd (h ▸ subset_iUnion A i)
  have hg : ∀ k, ∃ i, B k ⊆ A i := fun k =>
    exists_subset_of_subset_iUnion (hB k) hAc hAd (h ▸ subset_iUnion B k)
  choose f hf using hf
  choose g hg using hg
  have hgf : ∀ i, g (f i) = i := fun i => by
    obtain ⟨x, hx⟩ := (hA i).nonempty
    by_contra hn
    exact disjoint_left.1 (hAd hn) (hg _ (hf i hx)) hx
  have hfg : ∀ k, f (g k) = k := fun k => by
    obtain ⟨x, hx⟩ := (hB k).nonempty
    by_contra hn
    exact disjoint_left.1 (hBd hn) (hf _ (hg k hx)) hx
  exact ⟨⟨f, g, hgf, hfg⟩, fun i => (hf i).antisymm fun x hx => by
    have := hg _ hx
    rwa [hgf] at this⟩

/-- **Unions determine the curves.** A homeomorphism of the surfaces that carries the union of the
curves of one colour to that of the same colour carries every curve to a curve. -/
theorem exists_equiv_image_range_curve {T T' : Trisection.Diagram}
    (φ : T.surface.carrier ≃ₜ T'.surface.carrier) {c : Fin 3}
    (h : φ '' T.system c = T'.system c) :
    ∃ σ : Fin T.genus ≃ Fin T'.genus, ∀ i, φ '' range (T.curve c i) = range (T'.curve c (σ i)) := by
  have hd : ∀ T : Trisection.Diagram, Pairwise (Disjoint on fun i => range (T.curve c i)) := by
    intro T i i' hi
    obtain ⟨j, H₁, H₂, hj, -, hH⟩ := T.isTrisectionDiagram c
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (hH.lower_disjoint hi) ⟨u, rfl⟩ ⟨v, congrArg j hv⟩
  have hc : ∀ (T : Trisection.Diagram) i, Continuous (T.curve c i) := fun T i =>
    (T.isSmoothEmbedding c i).isEmbedding.continuous
  refine exists_equiv_of_iUnion_eq
    (fun i => (isConnected_range (hc T i)).image φ φ.continuous.continuousOn)
    (fun i => ((isCompact_range (hc T i)).image φ.continuous).isClosed)
    (fun i i' hi => (disjoint_image_iff φ.injective).2 (hd T hi))
    (fun i => isConnected_range (hc T' i)) (fun i => (isCompact_range (hc T' i)).isClosed)
    (hd T') ?_
  rw [← image_iUnion]
  exact h

/-- The inversion `z ↦ z⁻¹` preserves the orientation of the plane. -/
theorem preservesAt_inv (o : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) {z : ℂ} (hz : z ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) (fun w => w⁻¹) z := by
  have hD : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w⁻¹) z = (-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ) := by
    rw [mfderiv_eq_fderiv]
    refine ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).fderiv.trans ?_
    exact ContinuousLinearMap.ext fun x => mul_comm _ _
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl hD ?_
  have e : (((-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ (-(z ^ 2)⁻¹) := rfl
  rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_pos]
  exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hz))

end Checks
