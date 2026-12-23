import Canon.AlgebraicTopology.Quasicategory.Shape.LocallyConstant
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

universe u

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
  SSet.modelCategoryQuillen

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Shape.LocallyConstant

/-- The ordinary (unenriched) functorial Kan replacement `U ⟶ R U ⟶ ⊤`, the small object
argument factorization of `U ⟶ ⊤` into an anodyne extension and a Kan fibration. -/
noncomputable def kanReplacement : SSet.{u} ⥤ SSet.{u} :=
  { obj U := Arrow.mk (terminal.from U)
    map f := Arrow.homMk f (𝟙 _) (terminalIsTerminal.hom_ext _ _)
    map_id _ := rfl
    map_comp _ _ := rfl } ⋙
    (functorialFactorizationData modelCategoryQuillen.J.{u}.rlp.llp
      modelCategoryQuillen.J.{u}.rlp).Z

/-- `R U` is a Kan complex. -/
theorem kanComplex_kanReplacement (U : SSet.{u}) : KanComplex (kanReplacement.obj U) := by
  change Fibration _
  rw [fibration_iff]
  have e : terminal.from (kanReplacement.obj U) = (functorialFactorizationData
      modelCategoryQuillen.J.{u}.rlp.llp modelCategoryQuillen.J.{u}.rlp).p.app
        (Arrow.mk (terminal.from U)) := terminal.hom_ext _ _
  rw [e]
  exact (functorialFactorizationData modelCategoryQuillen.J.{u}.rlp.llp
    modelCategoryQuillen.J.{u}.rlp).hp _

end HT.Witnesses.AlgebraicTopology.Quasicategory.Shape.LocallyConstant
