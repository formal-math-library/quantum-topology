/-
The multiplications of planes with a plane kept, read as tensor products.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.Frames
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanePaths
import Canon.PrTensor.AlgebraCells
import Canon.Lemmas.PrOperad.Inert

/-!
# The algebra of planes in coherent data

* `FamPseudo.PlaneMul`: identifications of the values at the multiplication and at the unit of
  planes with the tensor product and the unit object.
* `PlaneMul.mulLeft`, `mulRight`, `unitLeft`, `unitRight`: the resulting readings.
* `PlaneMul.IsAlgebra`: the paths of associativity and units give the associator and unitors.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]

variable (V A) in
/-- The value at the plane is `A`, and the values at the multiplication and at the unit of planes
are identified with the tensor product and the unit object of `A`. -/
structure PlaneMul where
  hasValue : V.HasValue (Surface.plane.{w + 1} false) A
  cocont : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))
  /-- The identification at the multiplication. -/
  mulIso : (Frame.val (Frame.planesTwo hasValue) (Frame.one hasValue)).obj
    ⟨Disk2Op.mulMap.toHom⟩ ⟶ tensorHom A cocont
  /-- The identification at the unit. -/
  unitIso : (Frame.val (Frame.planesZero hasValue) (Frame.one hasValue)).obj
    ⟨Disk2Op.unitMap.toHom⟩ ⟶ PrOp.Fam.unitHom A

namespace PlaneMul

variable (Γ : V.PlaneMul A) (ι : V.InertIso)

/-- The multiplication of two planes. -/
def mul : Frame.planesTwo Γ.hasValue ⟶ Frame.one Γ.hasValue :=
  ⟨Disk2Op.mulMap.toHom, tensorHom A Γ.cocont, Γ.mulIso⟩

/-- The unit of planes. -/
def unit : Frame.planesZero Γ.hasValue ⟶ Frame.one Γ.hasValue :=
  ⟨Disk2Op.unitMap.toHom, PrOp.Fam.unitHom A, Γ.unitIso⟩

/-- The multiplication of the first two of three planes. -/
def mulLeft : Frame.planesThree Γ.hasValue ⟶ Frame.planesTwo Γ.hasValue :=
  Reading.lift (ι := ι) Disk2Op.mulLeftMap.toHom (tensorLeftHom A Γ.cocont)
    (fun l => match l with
      | 0 => firstTwoPlanes ι Γ.hasValue ≫ Γ.mul
      | 1 => Reading.proj ι (Frame.planesThree Γ.hasValue) 2)
    (fun l => by
      fin_cases l
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          (Subtype.ext (funext fun i => by fin_cases i <;> rfl))
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          ((Subtype.ext (funext fun i => by
            fin_cases i <;> first
              | rfl
              | exact sigmaComponent_congr Surface.planeProd_id)).trans
            (inertHom_eq_pickHom (Frame.planesThree Γ.hasValue).fam.1 2).symm))
    (fun l => by
      fin_cases l
      · exact Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (by fin_cases i <;> rfl)) (Functor.pi_ext _ _ fun _ => rfl)
      · refine Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (Eq.trans ?_ (Hom.index_proj (Frame.planesThree Γ.hasValue).cats 2 i).symm))
          (Functor.pi_ext _ _ fun _ => rfl)
        fin_cases i <;> rfl)

theorem mulLeft_proj_zero :
    Γ.mulLeft ι ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) 0 =
      firstTwoPlanes ι Γ.hasValue ≫ Γ.mul :=
  Reading.lift_proj _ _ _ _ _ 0

theorem mulLeft_proj_one :
    Γ.mulLeft ι ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) 1 =
      Reading.proj ι (Frame.planesThree Γ.hasValue) 2 :=
  Reading.lift_proj _ _ _ _ _ 1

/-- The multiplication of the last two of three planes. -/
def mulRight : Frame.planesThree Γ.hasValue ⟶ Frame.planesTwo Γ.hasValue :=
  Reading.lift (ι := ι) Disk2Op.mulRightMap.toHom (tensorRightHom A Γ.cocont)
    (fun l => match l with
      | 0 => Reading.proj ι (Frame.planesThree Γ.hasValue) 0
      | 1 => lastTwoPlanes ι Γ.hasValue ≫ Γ.mul)
    (fun l => by
      fin_cases l
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          ((Subtype.ext (funext fun i => by
            fin_cases i <;> first
              | rfl
              | exact sigmaComponent_congr Surface.planeProd_id)).trans
            (inertHom_eq_pickHom (Frame.planesThree Γ.hasValue).fam.1 0).symm)
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          (Subtype.ext (funext fun i => by fin_cases i <;> rfl)))
    (fun l => by
      fin_cases l
      · refine Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (Eq.trans ?_ (Hom.index_proj (Frame.planesThree Γ.hasValue).cats 0 i).symm))
          (Functor.pi_ext _ _ fun _ => rfl)
        fin_cases i <;> rfl
      · exact Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (by fin_cases i <;> rfl)) (Functor.pi_ext _ _ fun _ => rfl))

theorem mulRight_proj_zero :
    Γ.mulRight ι ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) 0 =
      Reading.proj ι (Frame.planesThree Γ.hasValue) 0 :=
  Reading.lift_proj _ _ _ _ _ 0

theorem mulRight_proj_one :
    Γ.mulRight ι ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) 1 =
      lastTwoPlanes ι Γ.hasValue ≫ Γ.mul :=
  Reading.lift_proj _ _ _ _ _ 1

/-- The unit added on the left of a plane. -/
def unitLeft : Frame.one Γ.hasValue ⟶ Frame.planesTwo Γ.hasValue :=
  Reading.lift (ι := ι) Disk2Op.unitLeftMap.toHom (unitLeftHom A)
    (fun l => match l with
      | 0 => dropAll ι Γ.hasValue _ ≫ Γ.unit
      | 1 => 𝟙 (Frame.one Γ.hasValue))
    (fun l => by
      fin_cases l <;>
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          (Subtype.ext (funext fun i => by
            fin_cases i; first
              | rfl
              | exact sigmaComponent_congr Surface.planeProd_id)))
    (fun l => by
      fin_cases l <;>
      · exact Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (by fin_cases i; rfl)) (Functor.pi_ext _ _ fun j => by fin_cases j; rfl))

theorem unitLeft_proj_zero :
    Γ.unitLeft ι ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) 0 =
      dropAll ι Γ.hasValue _ ≫ Γ.unit :=
  Reading.lift_proj _ _ _ _ _ 0

theorem unitLeft_proj_one :
    Γ.unitLeft ι ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) 1 = 𝟙 _ :=
  Reading.lift_proj _ _ _ _ _ 1

/-- The unit added on the right of a plane. -/
def unitRight : Frame.one Γ.hasValue ⟶ Frame.planesTwo Γ.hasValue :=
  Reading.lift (ι := ι) Disk2Op.unitRightMap.toHom (unitRightHom A)
    (fun l => match l with
      | 0 => 𝟙 (Frame.one Γ.hasValue)
      | 1 => dropAll ι Γ.hasValue _ ≫ Γ.unit)
    (fun l => by
      fin_cases l <;>
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          (Subtype.ext (funext fun i => by
            fin_cases i; first
              | rfl
              | exact sigmaComponent_congr Surface.planeProd_id)))
    (fun l => by
      fin_cases l <;>
      · exact Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (by fin_cases i; rfl)) (Functor.pi_ext _ _ fun j => by fin_cases j; rfl))

theorem unitRight_proj_zero :
    Γ.unitRight ι ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) 0 = 𝟙 _ :=
  Reading.lift_proj _ _ _ _ _ 0

theorem unitRight_proj_one :
    Γ.unitRight ι ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) 1 =
      dropAll ι Γ.hasValue _ ≫ Γ.unit :=
  Reading.lift_proj _ _ _ _ _ 1

/-- The straight paths of associativity and units give the associator and the inverse unitors. -/
structure IsAlgebra : Prop where
  assoc : Reading.cell (Γ.mulLeft ι ≫ Γ.mul) (Γ.mulRight ι ≫ Γ.mul)
    (Path.Homotopic.Quotient.mk planesAssocPath) = associatorCell A Γ.cocont
  leftUnit : Reading.cell (𝟙 (Frame.one Γ.hasValue)) (Γ.unitLeft ι ≫ Γ.mul)
    (Path.Homotopic.Quotient.mk planesLeftUnitPath) = Groupoid.inv (leftUnitorCell A Γ.cocont)
  rightUnit : Reading.cell (𝟙 (Frame.one Γ.hasValue)) (Γ.unitRight ι ≫ Γ.mul)
    (Path.Homotopic.Quotient.mk planesRightUnitPath) = Groupoid.inv (rightUnitorCell A Γ.cocont)

end PlaneMul

end FamPseudo

end FactorizationHomology.Bridge

end
