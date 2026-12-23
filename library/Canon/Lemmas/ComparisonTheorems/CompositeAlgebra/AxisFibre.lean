import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.BaseChange

/-!
# The fibre over the corolla along an axis

The underlying monoidal infinity-categories of `p : C ⟶ N((Δⁿ)ᵒᵖ)` have the same underlying
infinity-category as `p`.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_corollaIso`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C : SSet.{u}}

/-- The inclusion of an axis sends the corolla to the corolla. -/
theorem incl_app_corolla (k : Fin n) :
    (NDelta.incl.{u} k).app _ (NDelta.corolla 1) = NDelta.corolla n := by
  have h : (DeltaN.incl.{u} k).obj (DeltaN.corolla 1) = DeltaN.corolla n := by
    refine congrArg DeltaN.of (funext fun j => ?_)
    show (if j = k then _ else _ : SimplexCategory ⥤ SimplexCategory).obj ⦋1⦌ = _
    split_ifs <;> rfl
  unfold NDelta.incl NDelta.corolla
  erw [nerveMap_app_mk₀]
  exact congrArg (fun X => nerveEquiv.symm (op X)) h

/-- The fibre over the corolla of a pullback along an axis is that of the given map. -/
theorem exists_corollaIso {p : C ⟶ NDelta.{u} n} {k : Fin n} {W : SSet.{u}} {r : W ⟶ NDelta.{u} 1}
    {t : W ⟶ C} (sq : IsPullback t r p (NDelta.incl.{u} k)) :
    ∃ e : (deltaUnderlying 1 r : SSet.{u}) ≅ (deltaUnderlying n p : SSet.{u}),
      e.hom ≫ (deltaUnderlying n p).ι = (deltaUnderlying 1 r).ι ≫ t :=
  exists_fibre_iso_of_isPullback sq (incl_app_corolla k)

end ComparisonTheorems.CompositeAlgebra
