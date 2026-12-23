/-
Matrix coefficients of the action of an affine group on linear maps.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative

/-!
# The action of an affine group on linear maps

Let an affine group `K` act algebraically on `V` and on `W`.  Then `K` acts on the linear maps from
`V` to `W` by conjugation.  This action need not be algebraic when `V` has infinite dimension, but
the matrix coefficients `T ↦ ℓ (T v)` are differentiable along it, and its derivative is the
commutator with the derivatives of the two actions.

## Main results

* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.hasDerivative_linHom`: the derivative.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k K V} {a : PointDerivation k S.Ring → Module.End k V}
  {σ : Representation k K W} {b : PointDerivation k S.Ring → Module.End k W}

/-- **The derivative of the action on linear maps**: in the direction `ξ` it sends `T` to
`b(ξ) T - T a(ξ)`. -/
theorem IsAlgebraic.hasDerivative_linHom (h : S.IsAlgebraic ρ a) (h' : S.IsAlgebraic σ b) (v : V)
    (ℓ : Module.Dual k W) : S.HasDerivative (ρ.linHom σ)
      (fun ξ ↦ (b ξ).compRight k - (a ξ).lcomp k W) (ℓ ∘ₗ LinearMap.applyₗ v) := fun T ↦ by
  obtain ⟨t, ht, ht'⟩ := h.exists_isExpansion v
  obtain ⟨n, w, f, rfl⟩ := exists_eq_sum_tmul t
  choose g hg hg' using fun i ↦ h'.hasDerivative ℓ (T (w i))
  have hv : ∀ x, ρ x v = ∑ i, S.eval x (f i) • w i := fun x ↦ by simp [← ht]
  have hv' : ∀ ξ, a ξ v = ∑ i, PointDerivation.toForm k S.Ring ξ (f i) • w i := fun ξ ↦ by
    simp [← ht']
  refine ⟨∑ i, antipode k (f i) * g i, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · simp [hg, hv, eval_antipode]
  · have hT : (b ξ) (T v) = ∑ i, S.eval 1 (f i) • b ξ (T (w i)) := by
      have h1 := hv 1
      rw [map_one, Module.End.one_apply] at h1
      conv_lhs => rw [h1]
      simp
    simp [hg, hg', hv', hT, PointDerivation.toForm_mul, toForm_antipode, counit_eq,
      Finset.sum_add_distrib, sub_eq_add_neg]

end ComplementaryLemmas.RegularFunctions
