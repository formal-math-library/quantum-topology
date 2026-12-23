/-
A form that serves all stages of a decreasing sequence of affine spaces of forms.
-/
import Canon.Geometry.Manifold.ChernSimons.Form
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.RingTheory.Artinian.Module

/-!
# Stable choices of an invariant form

The Chern–Weil form is linear in the invariant form, and the invariant forms have finite
dimension.  So a decreasing sequence of nonempty affine spaces of invariant forms, such as the
forms with prescribed periods on larger and larger frame spaces, has a common element.

## Main results

* `LieGroup.chernWeilForm_add`, `LieGroup.chernWeilForm_smul`: linearity.
* `LieGroup.finiteDimensional_invariantForms`: finite dimension.
* `AffineSubspace.exists_forall_mem_of_antitone`: the common element.
-/

open scoped Manifold ContDiff

noncomputable section

theorem AffineSubspace.exists_forall_mem_of_antitone {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (P : ℕ → AffineSubspace ℝ V) (hP : Antitone P)
    (hne : ∀ n, (P n : Set V).Nonempty) : ∃ x, ∀ n, x ∈ P n := by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes
    ⟨fun n => OrderDual.toDual (P n).direction, fun m n h => AffineSubspace.direction_le (hP h)⟩
  obtain ⟨x, hx⟩ := hne N
  refine ⟨x, fun n => ?_⟩
  rcases le_total n N with h | h
  · exact hP h hx
  · have hd : (P n).direction = (P N).direction := (congrArg OrderDual.ofDual (hN n h)).symm
    rwa [AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hd (hne n) (hP h)]

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX} {X : Type*}
  [TopologicalSpace X] [ChartedSpace HX X] {p : ℕ}

/-- The invariant forms of a degree have finite dimension. -/
theorem finiteDimensional_invariantForms : FiniteDimensional ℝ (invariantForms I G p) :=
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  inferInstance

/-- The Chern–Weil form as a sum over the permutations of the arguments. -/
theorem chernWeilForm_apply (a : invariantForms I G p)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin (2 * p) → TangentSpace J x) :
    invariantForms.chernWeilForm I J a Θ x v = (2 ^ p : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (2 * p)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * chernWeilProduct I J a Θ x (fun i => v (σ i)) := by
  show ((2 ^ p : ℝ)⁻¹ • MultilinearMap.alternatization (chernWeilProduct I J a Θ x).1) v = _
  rw [AlternatingMap.smul_apply, smul_eq_mul, MultilinearMap.alternatization_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/-- The Chern–Weil form is additive in the invariant form. -/
theorem chernWeilForm_add (a b : invariantForms I G p)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) :
    invariantForms.chernWeilForm I J (a + b) Θ =
      invariantForms.chernWeilForm I J a Θ + invariantForms.chernWeilForm I J b Θ := by
  funext x
  ext v
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, chernWeilForm_apply, chernWeilForm_apply,
    chernWeilForm_apply, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [← mul_add]
  rfl

/-- The Chern–Weil form is homogeneous in the invariant form. -/
theorem chernWeilForm_smul (c : ℝ) (a : invariantForms I G p)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) :
    invariantForms.chernWeilForm I J (c • a) Θ = c • invariantForms.chernWeilForm I J a Θ := by
  funext x
  ext v
  rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, chernWeilForm_apply, chernWeilForm_apply,
    smul_eq_mul, mul_left_comm c, Finset.mul_sum (a := c)]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [mul_left_comm c]
  rfl

end LieGroup
