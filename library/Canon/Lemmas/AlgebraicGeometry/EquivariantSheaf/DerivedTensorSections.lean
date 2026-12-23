/-
Sections of derived tensor products on each open.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorLeftDerived
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DiagonalKFlat

/-!
# Sections of derived tensor products on each open

The derived tensor product is computed by K-flat complexes, open by open.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.nonempty_sections_derivedTensor_iso`
-/

open CategoryTheory CategoryTheory.Linear.RightModule ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- **On every open the derived tensor product is computed by K-flat complexes**: if the sections
of `L` on every open are K-flat over the functions there, the sections on an open of the derived
tensor product of `K` and `L` are the tensor product of the complexes of their sections. -/
theorem nonempty_sections_derivedTensor_iso (K L : CochainComplex X.Modules ℤ)
    (hL : ∀ U, CochainComplex.IsKFlat (((totFunctor U).mapHomologicalComplex (up ℤ)).obj L))
    (U : P) [HasDerivedCategory (ModuleCat.{0} (X.ring U))] :
    Nonempty ((totFunctor U).mapDerivedCategory.obj
        (((derivedTensor X).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L)) ≅
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj
        (((totFunctor U).mapHomologicalComplex (up ℤ)).obj K)
        (((totFunctor U).mapHomologicalComplex (up ℤ)).obj L))) :=
  let ⟨α, _, h⟩ := exists_isIso_derivedTensor X
  have := h K L (totalisesToQuasiIso_diagonal_of_isKFlat K hL)
  ⟨(totFunctor U).mapDerivedCategory.mapIso (asIso (α.app (K, L))) ≪≫
    (totFunctor U).mapDerivedCategoryFactors.app _ ≪≫
      DerivedCategory.Q.mapIso (((tensorTotalSectionsIso X U).app K).app L).symm⟩

end AlgebraicGeometry.GradedRingDiagram

end
