/-
Algebraically slice forms by metabolisers of their rational forms.
-/
import Canon.Knot.AlgebraicConcordanceGroup
import Canon.Lemmas.AlgebraicConcordance.Integral

/-!
# The zero of the algebraic concordance group

* `Knot.AlgebraicConcordanceGroup.mk_eq_zero_iff_hasMetaboliser`: a class vanishes exactly when the
  rational form has a metaboliser.
-/

open Module AlgConc LinearMap.BilinForm Matrix

namespace Knot.AlgebraicConcordanceGroup

open AbstractSeifertForm

/-- A class vanishes exactly when the rational form has a metaboliser. -/
theorem mk_eq_zero_iff_hasMetaboliser (U : AbstractSeifertForm) :
    mk U = 0 ↔ HasMetaboliser (ratForm U.form) := by
  refine Quotient.eq.trans ((isAlgebraicallyConcordant_iff_witt _ _).trans ?_)
  let e : (Fin U.rank → ℚ) ≃ₗ[ℚ] (Fin U.rank → ℚ) × (Fin AbstractSeifertForm.zero.rank → ℚ) :=
    LinearEquiv.ofLinearMap (LinearMap.inl ℚ _ _) (LinearMap.fst ℚ _ _)
      (LinearMap.ext fun x => Prod.ext rfl (Subsingleton.elim (α := Fin 0 → ℚ) _ _))
      (LinearMap.ext fun x => rfl)
  have he : ∀ x y, prodForm (ratForm U.form) (-ratForm AbstractSeifertForm.zero.form) (e x) (e y) =
      ratForm U.form x y := fun x y => by
    show ratForm U.form x y + -(ratForm AbstractSeifertForm.zero.form 0 0) = _
    simp
  exact ⟨fun h => HasMetaboliser.of_equiv e.symm (fun x y => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]) h, HasMetaboliser.of_equiv e he⟩

end Knot.AlgebraicConcordanceGroup
