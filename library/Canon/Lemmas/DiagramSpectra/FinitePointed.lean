import Canon.Topology.Category.CompactlyGenerated.PointedSmash
import Mathlib.Topology.Separation.Hausdorff

/-!
# Units and binary operations on finite based spaces

A binary operation on a finite set with a point adjoined which absorbs that point on both sides is
a based map out of the smash square of the discrete based space on it, and each of its other
points gives a based map from `S⁰`.
-/

open CategoryTheory KTop KTopStar Topology OnePoint

noncomputable section

namespace DiagramSpectraModels

variable {T : Type} [TopologicalSpace T] [DiscreteTopology T] [Finite T]

/-- The based map `B ∧ B → B`, `[x, y] ↦ f x y`, for `B` a finite discrete set with a base point
adjoined. -/
def pointedMul (f : OnePoint T → OnePoint T → OnePoint T) (hl : ∀ y, f ∞ y = ∞)
    (hr : ∀ x, f x ∞ = ∞) :
    smash (ofPt (kify (OnePoint T)) (toK ∞)) (ofPt (kify (OnePoint T)) (toK ∞)) ⟶
      ofPt (kify (OnePoint T)) (toK ∞) :=
  bmk (smashLift (fun x y => toK (f (fromK x) (fromK y))) (toK ∞)
      (fun _ => congrArg toK (hl _)) (fun _ => congrArg toK (hr _)))
    (continuous_quot_lift _ (continuous_toK_comp
      (A := Pr (kify (OnePoint T)) (kify (OnePoint T))) (T := OnePoint T)
      ((fun p : OnePoint T × OnePoint T => f p.1 p.2) ∘
        fun z => (fromK (fromP z).1, fromK (fromP z).2)) (by
        have : Finite (OnePoint T) := inferInstanceAs (Finite (Option T))
        have : DiscreteTopology (OnePoint T) := inferInstance
        exact continuous_of_discreteTopology.comp
          (((WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := OnePoint T)).comp
            (pfst (kify (OnePoint T)) (kify (OnePoint T))).hom.hom.continuous).prodMk
          ((WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := OnePoint T)).comp
            (psnd (kify (OnePoint T)) (kify (OnePoint T))).hom.hom.continuous)))))
    (congrArg toK (hl _))

/-- The based map `S⁰ → B` with value `t` at the non-base point, for `B` a discrete set with a
base point adjoined. -/
def pointedUnit (t : T) : S0.{0} ⟶ ofPt (kify (OnePoint T)) (toK ∞) :=
  bmk (fun s => toK ((fromK s).elim ∞ fun _ => (t : OnePoint T)))
    (continuous_toK_comp (A := (S0.{0}).right) (T := OnePoint T)
      ((fun p : OnePoint PUnit.{1} => p.elim ∞ fun _ => (t : OnePoint T)) ∘ fromK) (by
        have : Finite (OnePoint PUnit.{1}) := inferInstanceAs (Finite (Option PUnit.{1}))
        have : DiscreteTopology (OnePoint PUnit.{1}) := inferInstance
        exact continuous_of_discreteTopology.comp
          (WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := OnePoint PUnit.{1}))))
    rfl

end DiagramSpectraModels

end
