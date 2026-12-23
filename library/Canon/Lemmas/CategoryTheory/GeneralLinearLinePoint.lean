import Canon.CategoryTheory.Monoidal.TensorCategory.GeneralLinear
import Canon.Lemmas.CategoryTheory.GeneralLinearLine

/-!
# A rational point of the general linear group scheme of the rational line

Every general linear group scheme of the rational line has a rational point at which the matrix
of coordinates has the value `2`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

namespace CategoryTheory.GeneralLinearLine

/-- A general linear group scheme of the rational line has a morphism of commutative algebras
from its algebra of functions to `ℚ` that sends the value at `id ⊗ 1` of the matrix of
coordinates to `2`. -/
theorem exists_hom_apply_eq_two (G : GeneralLinearGroupScheme vecι line isIndCompletion_vecι) :
    ∃ φ : G.functions ⟶ ofAlgebra ℚ, (G.coordinates φ).hom idTmulOne = (2 : ℚ) := by
  obtain ⟨φ₀, ⟨hx, hy⟩, -⟩ := G.existsUnique_desc (ofAlgebra ℚ)
    (entry (M := (ofAlgebra ℚ).X) (2 : ℚ)) (entry (M := (ofAlgebra ℚ).X) (1 / 2 : ℚ))
  have h : (2 : ℚ) * (1 / 2) = 1 := by norm_num
  have hv : (G.inl ≫ φ₀.hom.hom).hom idTmulOne * (G.inr ≫ φ₀.hom.hom).hom idTmulOne =
      (1 : (ofAlgebra ℚ).X) :=
    (congrArg₂ (· * ·) ((congrArg (fun f => f.hom idTmulOne) hx).trans (entry_apply _))
      ((congrArg (fun f => f.hom idTmulOne) hy).trans (entry_apply _))).trans h
  obtain ⟨ψ, hψ, -⟩ := G.existsUnique_lift (ofAlgebra ℚ) φ₀
    ⟨hom_ext_line ((comul_mul_apply _ _ _).trans (hv.trans (evaluation_one_apply _).symm)),
      hom_ext_line
        ((comul_braiding_mul_apply _ _ _).trans (hv.trans (evaluation_one_apply _).symm))⟩
  refine ⟨ψ, ?_⟩
  subst hψ
  exact (congrArg (fun f => f.hom idTmulOne) hx).trans (entry_apply _)

end CategoryTheory.GeneralLinearLine

end
