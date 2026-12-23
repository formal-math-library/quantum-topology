/-
Readings of the morphisms from a surface with three discs to the surface with two.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.Attach
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PushPaths
import Canon.Bridge.Proofs.FactorizationHomology.Families.FramedTuples

/-!
# Words in three discs

* `splitFirst`, `splitSecond`, `attachFirst`: multiplication of two of three discs and attachment
  of the first, beside the surface.
* The identities among their composites with the readings of the collar.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

/-- The surface and three planes. -/
abbrev fourMembers : V.Frame :=
  Frame.four hM Γ.hasValue Γ.hasValue Γ.hasValue

/-- The surface and two planes. -/
abbrev threeMembers : V.Frame :=
  Frame.three hM Γ.hasValue Γ.hasValue

/-- The components of `splitFirst`. -/
def splitFirstPart : ∀ j : Fin 3, fourMembers Γ hM ⟶ (threeMembers Γ hM).member j
  | 0 => Reading.proj ι (fourMembers Γ hM) 0
  | 1 => (forgetThree ι Γ.hasValue hM ≫ firstTwoPlanes ι Γ.hasValue) ≫ Γ.mul
  | 2 => Reading.proj ι (fourMembers Γ hM) 3

/-- The components of `splitSecond`. -/
def splitSecondPart : ∀ j : Fin 3, fourMembers Γ hM ⟶ (threeMembers Γ hM).member j
  | 0 => Reading.proj ι (fourMembers Γ hM) 0
  | 1 => Reading.proj ι (fourMembers Γ hM) 1
  | 2 => (forgetThree ι Γ.hasValue hM ≫ lastTwoPlanes ι Γ.hasValue) ≫ Γ.mul

/-- The components of `attachFirst`. -/
def attachFirstPart : ∀ j : Fin 3, fourMembers Γ hM ⟶ (threeMembers Γ hM).member j
  | 0 => (firstThreeMembers ι Γ.hasValue hM ≫ firstTwoMembers ι Γ.hasValue hM) ≫ attach Γ hM hc
  | 1 => Reading.proj ι (fourMembers Γ hM) 2
  | 2 => Reading.proj ι (fourMembers Γ hM) 3

theorem splitFirstHom_comp_inert (j : Fin 3) :
    splitFirstHom S ≫ (threeMembers Γ hM).inert j = (splitFirstPart Γ ι hM j).hom := by
  fin_cases j
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (fourMembers Γ hM).fam.1 0).symm)
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      (Subtype.ext (funext fun i => by fin_cases i <;> rfl))
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (fourMembers Γ hM).fam.1 3).symm)

theorem splitSecondHom_comp_inert (j : Fin 3) :
    splitSecondHom S ≫ (threeMembers Γ hM).inert j = (splitSecondPart Γ ι hM j).hom := by
  fin_cases j
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (fourMembers Γ hM).fam.1 0).symm)
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (fourMembers Γ hM).fam.1 1).symm)
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem attachFirstHom_comp_inert (j : Fin 3) :
    attachFirstHom c hc ≫ (threeMembers Γ hM).inert j =
      (attachFirstPart Γ ι hM hc j).hom := by
  fin_cases j
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      (Subtype.ext (funext fun i => by fin_cases i <;> rfl))
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (fourMembers Γ hM).fam.1 2).symm)
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (fourMembers Γ hM).fam.1 3).symm)

theorem index_splitFirstPart (i : Fin 4) (j : Fin 3) :
    OperadicNerve.Fam.Hom.index (splitFirstPart Γ ι hM j).hom i =
      if ![some (0 : Fin 3), some 1, some 1, some 2] i = some j then some 0 else none :=
  (congrArg (fun f => OperadicNerve.Fam.Hom.index f i)
    (splitFirstHom_comp_inert Γ ι hM j)).symm.trans <| by
      refine (congrArg (fun f => OperadicNerve.Fam.Hom.index
        (splitFirstHom S ≫ f) i) (inertHom_eq_pickHom (threeMembers Γ hM).fam.1 j)).trans ?_
      fin_cases i <;> fin_cases j <;> rfl

theorem index_splitSecondPart (i : Fin 4) (j : Fin 3) :
    OperadicNerve.Fam.Hom.index (splitSecondPart Γ ι hM j).hom i =
      if ![some (0 : Fin 3), some 1, some 2, some 2] i = some j then some 0 else none :=
  (congrArg (fun f => OperadicNerve.Fam.Hom.index f i)
    (splitSecondHom_comp_inert Γ ι hM j)).symm.trans <| by
      refine (congrArg (fun f => OperadicNerve.Fam.Hom.index
        (splitSecondHom S ≫ f) i) (inertHom_eq_pickHom (threeMembers Γ hM).fam.1 j)).trans ?_
      fin_cases i <;> fin_cases j <;> rfl

theorem index_attachFirstPart (i : Fin 4) (j : Fin 3) :
    OperadicNerve.Fam.Hom.index (attachFirstPart Γ ι hM hc j).hom i =
      if ![some (0 : Fin 3), some 0, some 1, some 2] i = some j then some 0 else none :=
  (congrArg (fun f => OperadicNerve.Fam.Hom.index f i)
    (attachFirstHom_comp_inert Γ ι hM hc j)).symm.trans <| by
      refine (congrArg (fun f => OperadicNerve.Fam.Hom.index
        (attachFirstHom c hc ≫ f) i) (inertHom_eq_pickHom (threeMembers Γ hM).fam.1 j)).trans ?_
      fin_cases i <;> fin_cases j <;> rfl

/-- The multiplication of the first two of three discs beside the surface. -/
def splitFirst : fourMembers Γ hM ⟶ threeMembers Γ hM :=
  Reading.lift (ι := ι) (splitFirstHom S)
    (tupleCats (X := (fourMembers Γ hM).cats) (Y := (threeMembers Γ hM).cats)
      ![some (0 : Fin 3), some 1, some 1, some 2] (fun j => (splitFirstPart Γ ι hM j).read)
      fun i j => (Reading.index_read (splitFirstPart Γ ι hM j) i).trans
        (index_splitFirstPart Γ ι hM i j))
    (splitFirstPart Γ ι hM) (splitFirstHom_comp_inert Γ ι hM) fun _ => tupleCats_comp_proj _ _ _ _

theorem splitFirst_proj (j : Fin 3) :
    splitFirst Γ ι hM ≫ Reading.proj ι (threeMembers Γ hM) j = splitFirstPart Γ ι hM j := by
  exact Reading.lift_proj (ι := ι) (G := threeMembers Γ hM) _ _ (splitFirstPart Γ ι hM) _ _ j

/-- The multiplication of the last two of three discs beside the surface. -/
def splitSecond : fourMembers Γ hM ⟶ threeMembers Γ hM :=
  Reading.lift (ι := ι) (splitSecondHom S)
    (tupleCats (X := (fourMembers Γ hM).cats) (Y := (threeMembers Γ hM).cats)
      ![some (0 : Fin 3), some 1, some 2, some 2] (fun j => (splitSecondPart Γ ι hM j).read)
      fun i j => (Reading.index_read (splitSecondPart Γ ι hM j) i).trans
        (index_splitSecondPart Γ ι hM i j))
    (splitSecondPart Γ ι hM) (splitSecondHom_comp_inert Γ ι hM)
    fun _ => tupleCats_comp_proj _ _ _ _

theorem splitSecond_proj (j : Fin 3) :
    splitSecond Γ ι hM ≫ Reading.proj ι (threeMembers Γ hM) j = splitSecondPart Γ ι hM j := by
  exact Reading.lift_proj (ι := ι) (G := threeMembers Γ hM) _ _ (splitSecondPart Γ ι hM) _ _ j

/-- The attachment of the first of three discs. -/
def attachFirst : fourMembers Γ hM ⟶ threeMembers Γ hM :=
  Reading.lift (ι := ι) (attachFirstHom c hc)
    (tupleCats (X := (fourMembers Γ hM).cats) (Y := (threeMembers Γ hM).cats)
      ![some (0 : Fin 3), some 0, some 1, some 2] (fun j => (attachFirstPart Γ ι hM hc j).read)
      fun i j => (Reading.index_read (attachFirstPart Γ ι hM hc j) i).trans
        (index_attachFirstPart Γ ι hM hc i j))
    (attachFirstPart Γ ι hM hc) (attachFirstHom_comp_inert Γ ι hM hc)
    fun _ => tupleCats_comp_proj _ _ _ _

theorem attachFirst_proj (j : Fin 3) :
    attachFirst Γ ι hM hc ≫ Reading.proj ι (threeMembers Γ hM) j =
      attachFirstPart Γ ι hM hc j := by
  exact Reading.lift_proj (ι := ι) (G := threeMembers Γ hM) _ _ (attachFirstPart Γ ι hM hc) _ _ j

/-! ### Identities among composites -/

theorem splitFirst_forgetTwo :
    splitFirst Γ ι hM ≫ forgetTwo ι Γ.hasValue hM =
      forgetThree ι Γ.hasValue hM ≫ Γ.mulLeft ι := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_0 ι Γ.hasValue hM)).trans
      (splitFirst_proj Γ ι hM 1)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Γ.mulLeft_proj_zero ι)).symm)
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_1 ι Γ.hasValue hM)).trans
      (splitFirst_proj Γ ι hM 2)).trans
      ((congrArg (_ ≫ ·) (Γ.mulLeft_proj_one ι)).trans (forgetThree_proj_2 ι Γ.hasValue hM)).symm

theorem splitSecond_forgetTwo :
    splitSecond Γ ι hM ≫ forgetTwo ι Γ.hasValue hM =
      forgetThree ι Γ.hasValue hM ≫ Γ.mulRight ι := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_0 ι Γ.hasValue hM)).trans
      (splitSecond_proj Γ ι hM 1)).trans
      ((congrArg (_ ≫ ·) (Γ.mulRight_proj_zero ι)).trans
        (forgetThree_proj_0 ι Γ.hasValue hM)).symm
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_1 ι Γ.hasValue hM)).trans
      (splitSecond_proj Γ ι hM 2)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Γ.mulRight_proj_one ι)).symm)

theorem attachFirst_forgetTwo :
    attachFirst Γ ι hM hc ≫ forgetTwo ι Γ.hasValue hM =
      forgetThree ι Γ.hasValue hM ≫ lastTwoPlanes ι Γ.hasValue := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_0 ι Γ.hasValue hM)).trans
      (attachFirst_proj Γ ι hM hc 1)).trans
      ((congrArg (_ ≫ ·) (lastTwoPlanes_proj_0 ι Γ.hasValue)).trans
        (forgetThree_proj_1 ι Γ.hasValue hM)).symm
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_1 ι Γ.hasValue hM)).trans
      (attachFirst_proj Γ ι hM hc 2)).trans
      ((congrArg (_ ≫ ·) (lastTwoPlanes_proj_1 ι Γ.hasValue)).trans
        (forgetThree_proj_2 ι Γ.hasValue hM)).symm

theorem firstThreeMembers_forgetTwo :
    firstThreeMembers ι Γ.hasValue hM ≫ forgetTwo ι Γ.hasValue hM =
      forgetThree ι Γ.hasValue hM ≫ firstTwoPlanes ι Γ.hasValue := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_0 ι Γ.hasValue hM)).trans
      (firstThreeMembers_proj_1 ι Γ.hasValue hM)).trans
      ((congrArg (_ ≫ ·) (firstTwoPlanes_proj_0 ι Γ.hasValue)).trans
        (forgetThree_proj_0 ι Γ.hasValue hM)).symm
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_1 ι Γ.hasValue hM)).trans
      (firstThreeMembers_proj_2 ι Γ.hasValue hM)).trans
      ((congrArg (_ ≫ ·) (firstTwoPlanes_proj_1 ι Γ.hasValue)).trans
        (forgetThree_proj_1 ι Γ.hasValue hM)).symm

theorem splitSecond_firstTwoMembers :
    splitSecond Γ ι hM ≫ firstTwoMembers ι Γ.hasValue hM =
      firstThreeMembers ι Γ.hasValue hM ≫ firstTwoMembers ι Γ.hasValue hM := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (firstTwoMembers_proj_0 ι Γ.hasValue hM)).trans
      (splitSecond_proj Γ ι hM 0)).trans
      ((congrArg (_ ≫ ·) (firstTwoMembers_proj_0 ι Γ.hasValue hM)).trans
        (firstThreeMembers_proj_0 ι Γ.hasValue hM)).symm
  · exact ((congrArg (_ ≫ ·) (firstTwoMembers_proj_1 ι Γ.hasValue hM)).trans
      (splitSecond_proj Γ ι hM 1)).trans
      ((congrArg (_ ≫ ·) (firstTwoMembers_proj_1 ι Γ.hasValue hM)).trans
        (firstThreeMembers_proj_1 ι Γ.hasValue hM)).symm

theorem splitFirst_firstTwoMembers :
    splitFirst Γ ι hM ≫ firstTwoMembers ι Γ.hasValue hM =
      firstThreeMembers ι Γ.hasValue hM ≫ attachMul Γ ι hM := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (firstTwoMembers_proj_0 ι Γ.hasValue hM)).trans
      (splitFirst_proj Γ ι hM 0)).trans
      ((congrArg (_ ≫ ·) (attachMul_proj_zero Γ ι hM)).trans
        (firstThreeMembers_proj_0 ι Γ.hasValue hM)).symm
  · exact ((congrArg (_ ≫ ·) (firstTwoMembers_proj_1 ι Γ.hasValue hM)).trans
      (splitFirst_proj Γ ι hM 1)).trans
      (((congrArg (_ ≫ ·) (attachMul_proj_one Γ ι hM)).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ Γ.mul) (firstThreeMembers_forgetTwo Γ ι hM))).symm

theorem attachFirst_firstTwoMembers :
    attachFirst Γ ι hM hc ≫ firstTwoMembers ι Γ.hasValue hM =
      firstThreeMembers ι Γ.hasValue hM ≫ attachLeft Γ ι hM hc := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (firstTwoMembers_proj_0 ι Γ.hasValue hM)).trans
      (attachFirst_proj Γ ι hM hc 0)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (attachLeft_proj_zero Γ ι hM hc)).symm)
  · exact ((congrArg (_ ≫ ·) (firstTwoMembers_proj_1 ι Γ.hasValue hM)).trans
      (attachFirst_proj Γ ι hM hc 1)).trans
      ((congrArg (_ ≫ ·) (attachLeft_proj_one Γ ι hM hc)).trans
        (firstThreeMembers_proj_2 ι Γ.hasValue hM)).symm

theorem splitSecond_attachLeft :
    splitSecond Γ ι hM ≫ attachLeft Γ ι hM hc =
      attachFirst Γ ι hM hc ≫ attachMul Γ ι hM := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact (((congrArg (_ ≫ ·) (attachLeft_proj_zero Γ ι hM hc)).trans
      (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ attach Γ hM hc) (splitSecond_firstTwoMembers Γ ι hM))).trans
      ((congrArg (_ ≫ ·) (attachMul_proj_zero Γ ι hM)).trans (attachFirst_proj Γ ι hM hc 0)).symm
  · exact ((congrArg (_ ≫ ·) (attachLeft_proj_one Γ ι hM hc)).trans
      (splitSecond_proj Γ ι hM 2)).trans
      (((congrArg (_ ≫ ·) (attachMul_proj_one Γ ι hM)).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ Γ.mul) (attachFirst_forgetTwo Γ ι hM hc))).symm

end FamPseudo

end FactorizationHomology.Bridge

end
