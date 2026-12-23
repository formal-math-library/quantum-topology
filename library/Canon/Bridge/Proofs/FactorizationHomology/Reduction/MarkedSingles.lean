/-
The functor on marked surfaces of coherent data on their families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pick
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Unary
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveredSurface
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveringClass

/-!
# One-member families of marked surfaces

Coherent data on the covering morphisms of families give, on one-member families, a functor on
marked surfaces and the embeddings that hit the marks, with presentable linear values.

* `FactorizationHomology.Bridge.coveredSingle`: marked surfaces as one-member families.
* `FamPseudoOn.markedFunctor`, `markedStructure`, `isStrictId_markedFunctor`: the functor.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

theorem injective_markedForget_map {X Y : MarkedPointSurface.{u}} (f : X ⟶ Y) :
    Function.Injective (MarkedPointSurface.forget.map f) :=
  Surface.injective_forget_false_map f.1

/-- Marked surfaces, with the embeddings that hit the marks, as one-member families. -/
def coveredSingle : CoveredSurface.{w + 1} ⥤ coveringClass.{w + 1}.Wide where
  obj X := ⟨Fam.singleObj MarkedPointSurface.forget MarkedPointSurface.continuous_comp X.marked⟩
  map {X Y} f := ⟨(singleFunctor injective_markedForget_map).map f.1, fun j q hq => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(0 : Fin 1), f.1, rfl, f.2 q hq⟩⟩
  map_id X := FamClass.wide_ext ((singleFunctor injective_markedForget_map).map_id X.marked)
  map_comp f g := FamClass.wide_ext ((singleFunctor injective_markedForget_map).map_comp f.1 g.1)

theorem continuous_coveredSingle_map (X Y : CoveredSurface.{w + 1}) :
    Continuous fun f : X ⟶ Y => coveredSingle.map f :=
  continuous_induced_rng.2 ((continuous_singleFunctor_map injective_markedForget_map
    X.marked Y.marked).comp continuous_induced_dom)

namespace FamPseudoOn

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {P : MarkedPointSurface.{w + 1} → Prop}
  {R : CoveredSurface.{w + 1} → Prop}
  (V : FamPseudoOn k coveringClass.{w + 1} P) (hR : ∀ X, R X → P X.marked)

/-- The category of a marked surface. -/
abbrev markedValue (X : {X : CoveredSurface.{w + 1} // R X}) : Pr.{w, w, w + 1} k :=
  V.value X.1.marked (hR X.1 X.2)

theorem obj_coveredSingle (X : {X : CoveredSurface.{w + 1} // R X}) :
    V.obj ⟨coveredSingle.obj X.1, fun _ => hR X.1 X.2⟩ = single (V.markedValue hR X) :=
  rfl

/-- The functor on marked surfaces read through one-member families. -/
def markedFunctor : DiskFunctor.{w, w + 1} (C := CoveredSurface.{w + 1})
    CoveredSurface.continuous_comp R :=
  (V.diskFunctor.comap coveredSingle continuous_coveredSingle_map fun X h _ => hR X h).conj
    (fun X => Cat.of (V.markedValue hR X).carrier)
    (fun X => oneIncl (V.obj_coveredSingle hR X))
    (fun X => oneEval (V.obj_coveredSingle hR X))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)

theorem good_markedFunctor {X Y : {X : CoveredSurface.{w + 1} // R X}} (f : X.1 ⟶ Y.1) :
    IsCocontinuousLinear (D := V.markedValue hR X) (E := V.markedValue hR Y)
      (((V.markedFunctor hR).map X Y).obj ⟨f⟩) :=
  additive_linear_preservesColimits_oneMap (V.obj_coveredSingle hR X) (V.obj_coveredSingle hR Y) _
    fun i h => Option.some_ne_none (0 : Fin 1) ((congrFun (V.index_val
      (X := ⟨coveredSingle.obj X.1, fun _ => hR X.1 X.2⟩)
      (Y := ⟨coveredSingle.obj Y.1, fun _ => hR Y.1 Y.2⟩) (coveredSingle.map f)) i).symm.trans h)

/-- The presentable linear structures of the values. -/
def markedStructure : (V.markedFunctor hR).LinearStructure k where
  preadditive X := (asPresentable (V.markedValue hR X)).preadditive
  linear X := (asPresentable (V.markedValue hR X)).linear
  isLocallyPresentable X := (asPresentable (V.markedValue hR X)).isLocallyPresentable
  map_additive f := (V.good_markedFunctor hR f).1
  map_linear f := (V.good_markedFunctor hR f).2.1
  map_preservesColimits f := (V.good_markedFunctor hR f).2.2

theorem isStrictId_markedFunctor : (V.markedFunctor hR).IsStrictId :=
  DiskFunctor.IsStrictId.conj _ _ _ _ _ _
    (DiskFunctor.IsStrictId.comap _ _ _ _ V.isStrictId_diskFunctor)

end FamPseudoOn

end FactorizationHomology.Bridge

end
