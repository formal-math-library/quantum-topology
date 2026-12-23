import Canon.AlgebraicTopology.ModelCategory.Diagram.Sanity

open CategoryTheory Limits HomotopicalAlgebra

namespace HomotopicalAlgebra.WideningProbe

/-- The one map `Empty ⟶ Unit` of `Type`: a family of ⸢cells⸣ that are no simplicial boundaries.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.9; Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871,
Definition 5.4 and §6.
Catalogue: ht-def-cellular-decomposition. -/
def emptyToUnit : (_ : Unit) → ((Empty : Type) ⟶ (Unit : Type)) :=
  fun _ => TypeCat.ofHom Empty.elim

/-- A cellular decomposition of diagrams `Fin 2 ⥤ Type` with respect to `Empty ⟶ Unit`: the
projective cell at `d = 0`, decomposed by attaching that one cell.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.9; Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871,
Definition 5.4 and §6.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def typeCellDecomposition :
    ProjectiveCellularDecomposition (Fin 2) emptyToUnit
      (projectiveCell (D := Fin 2) emptyToUnit ((0 : Fin 2), ())) :=
  ProjectiveCellularDecomposition.ofProjectiveCell _ _

end HomotopicalAlgebra.WideningProbe
