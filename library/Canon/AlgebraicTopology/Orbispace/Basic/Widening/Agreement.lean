import Canon.AlgebraicTopology.Orbispace.Basic
import Canon.AlgebraicTopology.Quasicategory.Colimit

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- Agreement: the map read off the orbispace of a functor `F : Tᵒᵖ ⟶ S` is `F`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.1.4.
Catalogue: ht-def-orbispace-2. -/
theorem Orbispace.homOfVertex_diagramVertex
    (F : (finiteAbelianClassifyingSpaces.{u} : SSet).op ⟶ kanComplexNerve.{u}) :
    homOfVertex (diagramVertex F : Orbispace.{u}) = F := by
  simp only [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- Agreement: the orbispace of the map read off an orbispace `X` is `X`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.1.4.
Catalogue: ht-def-orbispace-2. -/
theorem Orbispace.diagramVertex_homOfVertex (X : Orbispace.{u}) :
    diagramVertex (homOfVertex X) = X := by
  have h : fst (finiteAbelianClassifyingSpaces.{u} : SSet).op Δ[0] ≫
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
    ext1
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [diagramVertex, homOfVertex, ← Category.assoc, h, Category.id_comp, curry_uncurry,
    Equiv.apply_symm_apply]

/-- Agreement: `homOfVertex` is a bijection from the orbispaces, the vertices of
`(ihom Tᵒᵖ).obj S`, to the maps `Tᵒᵖ ⟶ S`, with inverse `diagramVertex`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.1.4.
Catalogue: ht-def-orbispace-2. -/
def Orbispace.equivHom :
    Orbispace.{u} ≃ ((finiteAbelianClassifyingSpaces.{u} : SSet).op ⟶ kanComplexNerve.{u}) where
  toFun := homOfVertex
  invFun := diagramVertex
  left_inv := Orbispace.diagramVertex_homOfVertex
  right_inv := Orbispace.homOfVertex_diagramVertex

/-- Agreement: the bijection `Orbispace.equivHom` is `homOfVertex`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.1.4.
Catalogue: ht-def-orbispace-2. -/
theorem Orbispace.equivHom_apply (X : Orbispace.{u}) : Orbispace.equivHom X = homOfVertex X :=
  rfl

/-- Agreement: the inverse of `Orbispace.equivHom` is `diagramVertex`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.1.4.
Catalogue: ht-def-orbispace-2. -/
theorem Orbispace.equivHom_symm_apply
    (F : (finiteAbelianClassifyingSpaces.{u} : SSet).op ⟶ kanComplexNerve.{u}) :
    Orbispace.equivHom.symm F = diagramVertex F :=
  rfl

end SSet
