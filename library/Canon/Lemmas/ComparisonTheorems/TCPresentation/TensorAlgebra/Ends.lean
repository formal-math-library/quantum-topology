import Canon.InfinityCat.DeltaEndpoint
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Canon.Lemmas.ComparisonTheorems.TCPresentation.TensorAlgebra.Values
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.TensorCat.TC.Presentation.TensorAlgebra

/-!
# The two ends of a bimodule category

A finite bimodule category, as a bimodule in the bicategory of finitely cocomplete linear
categories, is restricted at the two ends of the interval to the two finite tensor categories that
act on it, as algebras.
-/

universe w u

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComparisonTheorems.TCPresentation

open InfinityCat Published2.DuskinNerve TensorCat

attribute [local instance] preadditiveCollageHom linearCollageHom

variable {k : Type w} [Field k]

section Cells

variable {X Y Z : Over (DeltaN.of.{w + 2} fun _ : Fin 1 => ⦋0⦌)}

/-- The ordinals over `[0]` as ordinals over an end of `[1]`. -/
abbrev atEnd (i : Fin 2) : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) ⥤
    Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :=
  Over.forget _ ⋙ DeltaN.endpointFunctor i

/-- The 1-cells of the algebra of a tensor category. -/
noncomputable abbrev singleCell (C : FinTensorCat.{w, w, w + 1} k) (f : Y ⟶ X) :=
  HasRightExactComposition.cell (I := fun _ => ⦋0⦌) (hasRightExactComposition_single C) f

/-- The 2-cells of the algebra of a tensor category. -/
noncomputable abbrev singleCellComp (C : FinTensorCat.{w, w, w + 1} k) {f : Y ⟶ X} {g : Z ⟶ Y}
    {h : Z ⟶ X} (e : g ≫ f = h) :=
  HasRightExactComposition.cellComp (I := fun _ => ⦋0⦌) (hasRightExactComposition_single C) e

variable {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D)

/-- The 1-cells at an end of the bimodule of a bimodule category. -/
noncomputable abbrev endCell (i : Fin 2) (f : Y ⟶ X) :=
  HasRightExactComposition.cell (I := fun _ => ⦋1⦌) (hasRightExactComposition_collage M)
    ((atEnd i).map f)

/-- The 2-cells at an end of the bimodule of a bimodule category. -/
noncomputable abbrev endCellComp (i : Fin 2) {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X} (e : g ≫ f = h) :=
  HasRightExactComposition.cellComp (I := fun _ => ⦋1⦌) (hasRightExactComposition_collage M)
    (f := (atEnd i).map f) (g := (atEnd i).map g) (h := (atEnd i).map h)
      (((atEnd i).map_comp g f).symm.trans (congrArg (atEnd i).map e))

set_option smartUnfolding false in
/-- The 1-cells at the first end are those of the category that acts on the left. -/
theorem endCell_zero (f : Y ⟶ X) : endCell M 0 f = singleCell C f := by
  with_unfolding_all rfl

set_option smartUnfolding false in
/-- The 1-cells at the second end are those of the category that acts on the right. -/
theorem endCell_one (f : Y ⟶ X) : endCell M 1 f = singleCell D f := by
  with_unfolding_all rfl

/-- Invertible 2-cells with equal sources, targets and components are equal. -/
theorem RexOp.iso_heq_of_app {X Y Z : RexOp.{w} k} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : X ⟶ Z}
    (hf : f = f') (hg : g = g') (hh : h = h') {α : f ≫ g ≅ h} {β : f' ≫ g' ≅ h'}
    (H : ∀ c s, α.hom.natTrans.app c s ≍ β.hom.natTrans.app c s) : α ≍ β := by
  subst hf hg hh
  exact heq_of_eq (Iso.ext (RexOp.hom₂_ext (NatTrans.ext (funext fun c => funext fun s =>
    eq_of_heq (H c s)))))

set_option smartUnfolding false in
/-- The components of the 2-cells at the first end are those of the category that acts on the left.
-/
theorem endCellComp_app_zero {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X} (e : g ≫ f = h)
    (c : Fin (X.left.shape 0).len → C.carrier) (s : Fin (Z.left.shape 0).len) :
    (endCellComp M 0 e).hom.natTrans.app c s = (singleCellComp C e).hom.natTrans.app c s := by
  subst e
  with_unfolding_all rfl

set_option smartUnfolding false in
/-- The components of the 2-cells at the second end are those of the category that acts on the
right. -/
theorem endCellComp_app_one {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X} (e : g ≫ f = h)
    (c : Fin (X.left.shape 0).len → D.carrier) (s : Fin (Z.left.shape 0).len) :
    (endCellComp M 1 e).hom.natTrans.app c s = (singleCellComp D e).hom.natTrans.app c s := by
  subst e
  with_unfolding_all rfl

set_option smartUnfolding false in
/-- The 2-cells at the first end are those of the category that acts on the left. -/
theorem endCellComp_zero {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X} (e : g ≫ f = h) :
    endCellComp M 0 e ≍ singleCellComp C e :=
  RexOp.iso_heq_of_app (endCell_zero M f) (endCell_zero M g) (endCell_zero M h) fun c s =>
    heq_of_eq (endCellComp_app_zero M e c s)

set_option smartUnfolding false in
/-- The 2-cells at the second end are those of the category that acts on the right. -/
theorem endCellComp_one {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X} (e : g ≫ f = h) :
    endCellComp M 1 e ≍ singleCellComp D e :=
  RexOp.iso_heq_of_app (endCell_one M f) (endCell_one M g) (endCell_one M h) fun c s =>
    heq_of_eq (endCellComp_app_one M e c s)

end Cells

variable {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D)

/-- The bimodule of a bimodule category, restricted to the first end of the interval, is the
algebra of the tensor category that acts on the left. -/
theorem endpoint_zero_comp_bimoduleAlgebra :
    NDelta.overProj.{w + 2} (fun _ : Fin 1 => ⦋0⦌) ≫ NDelta.endpoint 0 ≫ (bimoduleAlgebra M).1 =
      (tensorAlgebra C).1 := by
  let φ := nerveMap (atEnd.{w + 2} 0).op
  have h {x y : (NDelta.over.{w + 2} fun _ : Fin 1 => ⦋0⦌) _⦋0⦌} (e : Edge x y) :=
    congrArg Quiver.Hom.unop (homEquiv_map_nerveMap (atEnd 0).op e)
  refine (toHom_comap φ _).symm.trans (congrArg Diagram.toHom (Diagram.ext_heq (fun _ => rfl)
    (fun e => heq_of_eq ?_) fun {x y z e f g} t => ?_))
  · exact (congrArg (HasRightExactComposition.cell (I := fun _ => ⦋1⦌)
      (hasRightExactComposition_collage M)) (h e)).trans (endCell_zero M _)
  · exact (HasRightExactComposition.cellComp_heq (I := fun _ => ⦋1⦌)
      (hasRightExactComposition_collage M) (h e) (h f) (h g)
        (congrArg Quiver.Hom.unop (nerve.homEquiv_comp (t.map φ))) _).trans
          (endCellComp_zero M (congrArg Quiver.Hom.unop (nerve.homEquiv_comp t)))

/-- The bimodule of a bimodule category, restricted to the second end of the interval, is the
algebra of the tensor category that acts on the right. -/
theorem endpoint_one_comp_bimoduleAlgebra :
    NDelta.overProj.{w + 2} (fun _ : Fin 1 => ⦋0⦌) ≫ NDelta.endpoint 1 ≫ (bimoduleAlgebra M).1 =
      (tensorAlgebra D).1 := by
  let φ := nerveMap (atEnd.{w + 2} 1).op
  have h {x y : (NDelta.over.{w + 2} fun _ : Fin 1 => ⦋0⦌) _⦋0⦌} (e : Edge x y) :=
    congrArg Quiver.Hom.unop (homEquiv_map_nerveMap (atEnd 1).op e)
  refine (toHom_comap φ _).symm.trans (congrArg Diagram.toHom (Diagram.ext_heq (fun _ => rfl)
    (fun e => heq_of_eq ?_) fun {x y z e f g} t => ?_))
  · exact (congrArg (HasRightExactComposition.cell (I := fun _ => ⦋1⦌)
      (hasRightExactComposition_collage M)) (h e)).trans (endCell_one M _)
  · exact (HasRightExactComposition.cellComp_heq (I := fun _ => ⦋1⦌)
      (hasRightExactComposition_collage M) (h e) (h f) (h g)
        (congrArg Quiver.Hom.unop (nerve.homEquiv_comp (t.map φ))) _).trans
          (endCellComp_one M (congrArg Quiver.Hom.unop (nerve.homEquiv_comp t)))

end ComparisonTheorems.TCPresentation
