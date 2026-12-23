import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.QCohPullback

/-!
# Universally left adjointable maps of prestacks

For `f : X ⟶ Y` and an affine point `t` of `Y` the fibre product maps to the path replacement of
`t`, and these maps commute strictly with a change of the affine point. The map `f` is universally
left adjointable when each sheaf on each of these fibre products has a universal arrow to the
pullbacks from the path replacement and every change of the affine point keeps it universal. This
is read in homotopy categories, where it can be tested on generators.

## Main definitions and results

* `DerivedGeometry.Prestack.toPathReplacement_mapRight`: the squares commute.
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable f`: the condition.
-/

universe u

open CategoryTheory Limits SSet Simplicial

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U U' V : Prestack k} (f : X ⟶ V)

/-- The maps to path replacements are natural in the second factor. -/
theorem toPathReplacement_mapRight {g : U ⟶ V} {g' : U' ⟶ V} (v : U' ⟶ U) (h : v ≫ g = g') :
    fibreProduct.toPathReplacement f g' ≫ fibreProduct.mapRight (𝟙 V) v h =
      fibreProduct.mapRight f v h ≫ fibreProduct.toPathReplacement f g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      erw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst]
      erw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, Category.assoc]
      erw [Category.comp_id, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
    · erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      erw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd]
      erw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, Category.assoc]
      erw [pullback.lift_snd_assoc, pullback.lift_snd]
  · erw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    refine Eq.trans ?_ (congrArg ((fibreProduct.mapRight f v h).hom.left ≫ ·)
      (pullback.lift_snd _ _ _).symm)
    exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm

variable [Algebra ℚ k]

/-- The square of pullbacks of a change of the affine point, in homotopy categories. -/
theorem qcohHo_toPathReplacement {g : U ⟶ V} {g' : U' ⟶ V} (v : U' ⟶ U) (h : v ≫ g = g') :
    (qcohHo.map (fibreProduct.toPathReplacement f g).op).toFunctor ⋙
        (qcohHo.map (fibreProduct.mapRight f v h).op).toFunctor =
      (qcohHo.map (fibreProduct.mapRight (𝟙 V) v h).op).toFunctor ⋙
        (qcohHo.map (fibreProduct.toPathReplacement f g').op).toFunctor := by
  have e := congrArg (fun w => (qcohHo.map w.op).toFunctor) (toPathReplacement_mapRight f v h)
  simpa only [op_comp, Functor.map_comp, Cat.Hom.comp_toFunctor] using e.symm

/-- A map of prestacks is universally left adjointable when, over each affine point of its
target, pullback to the fibre product has universal arrows out of all sheaves and these stay
universal after every change of the affine point. -/
def IsUniversallyLeftAdjointable : Prop :=
  ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V)
    (M : qcohHo.obj (Opposite.op (fibreProduct f t))),
    ∃ (N : qcohHo.obj (Opposite.op (pathReplacement t)))
      (η : M ⟶ (qcohHo.map (fibreProduct.toPathReplacement f t).op).toFunctor.obj N),
      (∀ W, Function.Bijective fun φ : N ⟶ W =>
        η ≫ (qcohHo.map (fibreProduct.toPathReplacement f t).op).toFunctor.map φ) ∧
      ∀ (A' : (animatedAlgebras k) _⦋0⦌) (r : Spec A' ⟶ Spec A) (t' : Spec A' ⟶ V)
        (h : r ≫ t = t') (W : qcohHo.obj (Opposite.op (pathReplacement t'))),
        Function.Bijective fun
          φ : (qcohHo.map (fibreProduct.mapRight (𝟙 V) r h).op).toFunctor.obj N ⟶ W =>
          (qcohHo.map (fibreProduct.mapRight f r h).op).toFunctor.map η ≫
            eqToHom (CategoryTheory.Functor.congr_obj (qcohHo_toPathReplacement f r h) N) ≫
              (qcohHo.map (fibreProduct.toPathReplacement f t').op).toFunctor.map φ

end DerivedGeometry.Prestack
