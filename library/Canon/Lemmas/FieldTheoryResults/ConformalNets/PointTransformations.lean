/-
Dicategory data with one cell in every dimension.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CellExamples
import Canon.FieldTheoryResults.Dicategory.Forget

/-!
# The point as dicategory data

Over the cells of a point there is one functor of each kind and one morphism between any two
objects, so the point carries all data of a dicategory object.

## Main definitions

* `FieldTheoryResults.ConformalNets.CellExamples.pointTransformations`: these data.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.CellExamples

open CategoryTheory Dicategory
open FieldTheoryResults.ConcreteTwoCategory (cat cat_hom_ext IsTwoIso Hom)

/-- The morphism to a point. -/
abbrev toPoint (X : cat.{1, 0}.Obj) : X ⟶ point :=
  ⟨{ obj := fun _ => (PUnit.unit : PUnit.{2}), map := fun _ => 𝟙 _ }, PUnit.unit⟩

/-- It is the only one. -/
theorem toPoint_unique {X : cat.{1, 0}.Obj} (f g : X ⟶ point) : f = g :=
  cat_hom_ext (CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := Point) _ _)
    fun _ _ _ => Subsingleton.elim _ _)

/-- The isomorphism of two objects of a point. -/
abbrev pointIso (a b : Point) : a ≅ b := eqToIso (Subsingleton.elim a b)

/-- A morphism of a point is an identity. -/
theorem isEqToHom_point {a b : Point} (f : a ⟶ b) : IsEqToHom f :=
  ⟨Subsingleton.elim a b, Subsingleton.elim _ _⟩

/-- Two morphisms of a point agree up to the identities of their ends. -/
theorem isEqUpTo_point {a b a' b' : Point} (f : a ⟶ b) (g : a' ⟶ b') : IsEqUpTo f g :=
  ⟨Subsingleton.elim a a', Subsingleton.elim b' b, Subsingleton.elim _ _⟩

/-- Isomorphisms between the values of two morphisms to a point are natural. -/
theorem isTwoIso_point {X : cat.{1, 0}.Obj} {f g : X ⟶ point}
    {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} : IsTwoIso f g φ :=
  ⟨NatIso.ofComponents φ fun _ => Subsingleton.elim _ _, trivial, fun _ => rfl⟩

/-- The structure functors of a point. -/
abbrev pointOperations : Operations cat.{1, 0} where
  toCells := pointCells
  id₁ := toPoint _
  id₁_source := toPoint_unique _ _
  id₁_target := toPoint_unique _ _
  hcomp := toPoint _
  hcomp_source := toPoint_unique _ _
  hcomp_target := toPoint_unique _ _
  id₂ := toPoint _
  id₂_source := toPoint_unique _ _
  id₂_target := toPoint_unique _ _
  vcomp := toPoint _
  vcomp_source := toPoint_unique _ _
  vcomp_target := toPoint_unique _ _
  whiskerR := toPoint _
  whiskerR_source := toPoint_unique _ _
  whiskerR_target := toPoint_unique _ _
  whiskerL := toPoint _
  whiskerL_source := toPoint_unique _ _
  whiskerL_target := toPoint_unique _ _
  leftId := toPoint _
  leftId_source := toPoint_unique _ _
  leftId_target := toPoint_unique _ _
  rightId := toPoint _
  rightId_source := toPoint_unique _ _
  rightId_target := toPoint_unique _ _

/-- **The dicategory data of a point.** -/
abbrev pointTransformations : Transformations cat.{1, 0} where
  toOperations := pointOperations
  topId _ := pointIso _ _
  bottomId _ := pointIso _ _
  vassoc _ _ _ _ _ := pointIso _ _
  expandR _ _ _ := pointIso _ _
  expandL _ _ _ := pointIso _ _
  dewhiskerR _ _ _ _ _ := pointIso _ _
  dewhiskerL _ _ _ _ _ := pointIso _ _
  switch _ _ _ := pointIso _ _
  whiskerAssocR _ _ _ _ _ := pointIso _ _
  whiskerAssocL _ _ _ _ _ := pointIso _ _
  whiskerAssocM _ _ _ _ _ := pointIso _ _
  hassoc _ _ _ _ _ := pointIso _ _
  passL _ := pointIso _ _
  passR _ := pointIso _ _
  swap _ := pointIso _ _
  idExpandL _ _ _ := pointIso _ _
  idExpandR _ _ _ := pointIso _ _
  flip _ _ _ := pointIso _ _
  topId_source _ := isEqToHom_point _
  topId_target _ := isEqToHom_point _
  bottomId_source _ := isEqToHom_point _
  bottomId_target _ := isEqToHom_point _
  vassoc_source _ _ _ _ _ := isEqToHom_point _
  vassoc_target _ _ _ _ _ := isEqToHom_point _
  expandR_source _ _ _ := isEqToHom_point _
  expandR_target _ _ _ := isEqToHom_point _
  expandL_source _ _ _ := isEqToHom_point _
  expandL_target _ _ _ := isEqToHom_point _
  dewhiskerR_source _ _ _ _ _ := isEqToHom_point _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_point _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_point _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_point _
  switch_source _ _ _ := isEqToHom_point _
  switch_target _ _ _ := isEqToHom_point _
  passL_source _ := isEqToHom_point _
  passL_target _ := isEqToHom_point _
  passR_source _ := isEqToHom_point _
  passR_target _ := isEqToHom_point _
  swap_source _ := isEqToHom_point _
  swap_target _ := isEqToHom_point _
  hassoc_source _ _ _ _ _ := isEqToHom_point _
  hassoc_target _ _ _ _ _ := isEqToHom_point _
  whiskerAssocR_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocL_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocM_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocR_target _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocL_target _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocM_target _ _ _ _ _ := isEqUpTo_point _ _
  idExpandL_source _ _ _ := isEqUpTo_point _ _
  idExpandL_target _ _ _ := isEqToHom_point _
  idExpandR_source _ _ _ := isEqUpTo_point _ _
  idExpandR_target _ _ _ := isEqToHom_point _
  flip_source _ _ _ := isEqUpTo_point _ _
  flip_target _ _ _ := isEqToHom_point _
  topId_isTwoIso := isTwoIso_point
  bottomId_isTwoIso := isTwoIso_point
  vassoc_isTwoIso := isTwoIso_point
  expandR_isTwoIso := isTwoIso_point
  expandL_isTwoIso := isTwoIso_point
  dewhiskerR_isTwoIso := isTwoIso_point
  dewhiskerL_isTwoIso := isTwoIso_point
  switch_isTwoIso := isTwoIso_point
  whiskerAssocR_isTwoIso := isTwoIso_point
  whiskerAssocL_isTwoIso := isTwoIso_point
  whiskerAssocM_isTwoIso := isTwoIso_point
  hassoc_isTwoIso := isTwoIso_point
  passL_isTwoIso := isTwoIso_point
  passR_isTwoIso := isTwoIso_point
  swap_isTwoIso := isTwoIso_point
  idExpandL_isTwoIso := isTwoIso_point
  idExpandR_isTwoIso := isTwoIso_point
  flip_isTwoIso := isTwoIso_point

end FieldTheoryResults.ConformalNets.CellExamples

end
