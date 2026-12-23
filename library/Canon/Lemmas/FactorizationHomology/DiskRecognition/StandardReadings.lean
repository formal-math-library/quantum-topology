/-
The standard maps of discs, read in a category.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.Category
import Canon.Lemmas.PrOperad.Reading.FrameIndex

/-!
# The standard maps of discs in a category

The multiplications of two of three planes, the units added to a plane and the exchange of two
planes correspond to the morphisms of families that the tensor product and the unit give:
`mulLeftReading`, `mulRightReading`, `unitLeftReading`, `unitRightReading` and `swapReading`, with
their morphisms of planes (`mulLeftReading_hom`) and of families (`mulLeftReading_read`).
-/

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory

noncomputable section

namespace FactorizationHomology.DiskRecognition.DiskFrame

open PrTensor PrTensor.PrOp.Fam Bridge CellMap Disk2Op

universe w

variable {k : Type w} [CommRing k] {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
  {A : CategoryTheory.Pr.{w, w, w+1} k} (F : DiskFrame D A)

/-- The frame of two planes. -/
abbrev frame₂ : Frame D :=
  F.isOperadic.frame₂ F.plane (isDiskFamily_planes 2)

/-- The frame of three planes. -/
abbrev frame₃ : Frame D :=
  F.isOperadic.frame ⟨planes 3, isDiskFamily_planes 3⟩ F.plane.three

/-- The projections of three planes. -/
def proj₃ (j : Fin 3) : F.frame₃ ⟶ (F.plane.three j).frame :=
  F.isOperadic.toMember (X := ⟨planes 3, isDiskFamily_planes 3⟩) F.plane.three j

theorem apart₃_proj₃ : Apart₃ (F := F) (G := F.frame₃) (F.proj₃ 0) (F.proj₃ 1) (F.proj₃ 2) where
  h₁ := F.isOperadic.apart_proj (X := ⟨planes 3, isDiskFamily_planes 3⟩) F.plane.three
    (i := 0) (j := 1) (by decide)
  h₂ := F.isOperadic.apart_proj (X := ⟨planes 3, isDiskFamily_planes 3⟩) F.plane.three
    (i := 0) (j := 2) (by decide)
  h₃ := F.isOperadic.apart_proj (X := ⟨planes 3, isDiskFamily_planes 3⟩) F.plane.three
    (i := 1) (j := 2) (by decide)

variable {F} in
theorem pair_hom {G : Frame D} (r s : G ⟶ F.plane.frame) (h : Apart r s) :
    (F.isOperadic.pair (isDiskFamily_planes 2) r s h).hom =
      OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![r.hom, s.hom] :=
  congrArg (OperadicNerve.Fam.Hom.tuple (Y := planes 2)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The multiplication of the first two of three planes. -/
def mulLeftReading : F.frame₃ ⟶ F.frame₂ :=
  F.isOperadic.pair (isDiskFamily_planes 2) (F.mul _ _ F.apart₃_proj₃.h₁) (F.proj₃ 2)
    (apart_mul_left _ F.apart₃_proj₃.h₂ F.apart₃_proj₃.h₃)

theorem mulLeftReading_hom : F.mulLeftReading.hom = mulLeftMap.toHom :=
  (pair_hom (F.mul _ _ F.apart₃_proj₃.h₁) (F.proj₃ 2) _).trans ((congrArg (fun f =>
    OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![f, OperadicNerve.Fam.memberHom (planes 3) 2])
    (F.mul_hom _ _ F.apart₃_proj₃.h₁)).trans toHom_mulLeftMap.symm)

/-- The multiplication of the last two of three planes. -/
def mulRightReading : F.frame₃ ⟶ F.frame₂ :=
  F.isOperadic.pair (isDiskFamily_planes 2) (F.proj₃ 0) (F.mul _ _ F.apart₃_proj₃.h₃)
    (apart_mul_right _ F.apart₃_proj₃.h₁ F.apart₃_proj₃.h₂)

theorem mulRightReading_hom : F.mulRightReading.hom = mulRightMap.toHom :=
  (pair_hom (F.proj₃ 0) (F.mul _ _ F.apart₃_proj₃.h₃) _).trans ((congrArg (fun f =>
    OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![OperadicNerve.Fam.memberHom (planes 3) 0, f])
    (F.mul_hom _ _ F.apart₃_proj₃.h₃)).trans toHom_mulRightMap.symm)

/-- The unit on the left of a plane. -/
def unitLeftReading : F.plane.frame ⟶ F.frame₂ :=
  F.isOperadic.pair (isDiskFamily_planes 2) (F.one _) (𝟙 F.plane.frame) (apart_one _)

theorem unitLeftReading_hom : F.unitLeftReading.hom = unitLeftMap.toHom :=
  (pair_hom (F.one _) (𝟙 F.plane.frame) _).trans ((congrArg (fun f =>
    OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![f, 𝟙 (planes 1)])
    (one_hom F.plane.frame)).trans toHom_unitLeftMap.symm)

/-- The unit on the right of a plane. -/
def unitRightReading : F.plane.frame ⟶ F.frame₂ :=
  F.isOperadic.pair (isDiskFamily_planes 2) (𝟙 F.plane.frame) (F.one _) (apart_one _).symm

theorem unitRightReading_hom : F.unitRightReading.hom = unitRightMap.toHom :=
  (pair_hom (𝟙 F.plane.frame) (F.one _) _).trans ((congrArg (fun f =>
    OperadicNerve.Fam.Hom.tuple (Y := planes 2) ![𝟙 (planes 1), f])
    (one_hom F.plane.frame)).trans toHom_unitRightMap.symm)

/-- The two projections of two planes are apart. -/
theorem apart_fst_snd : Apart (F.isOperadic.fst (a := F.plane) (isDiskFamily_planes 2))
    (F.isOperadic.snd (isDiskFamily_planes 2)) :=
  F.isOperadic.apart_proj (X := ⟨planes 2, isDiskFamily_planes 2⟩) F.plane.two
    (i := 0) (j := 1) (by decide)

/-- The exchange of two planes. -/
def swapReading : F.frame₂ ⟶ F.frame₂ :=
  F.isOperadic.pair (isDiskFamily_planes 2) _ _ F.apart_fst_snd.symm

theorem swapReading_hom : F.swapReading.hom = swapMap.toHom :=
  (pair_hom _ _ F.apart_fst_snd.symm).trans toHom_swapMap.symm

theorem mul_fst_snd : F.mul _ _ F.apart_fst_snd = F.product.reading :=
  (congrArg (· ≫ F.product.reading) (F.isOperadic.hom_ext₂ (isDiskFamily_planes 2)
    ((F.isOperadic.pair_comp_fst _ _ _ F.apart_fst_snd).trans (Category.id_comp _).symm)
    ((F.isOperadic.pair_comp_snd _ _ _ F.apart_fst_snd).trans (Category.id_comp _).symm))).trans
    (Category.id_comp _)

theorem couple_fst_snd_hom : (couple F.apart_fst_snd).hom = 𝟙 (planes 2) := by
  refine Eq.trans ?_ (OperadicNerve.Fam.Hom.tuple_memberHom (planes 2))
  exact congrArg (OperadicNerve.Fam.Hom.tuple (Y := planes 2))
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

theorem triple_proj₃_hom : (triple F.apart₃_proj₃).hom = 𝟙 (planes 3) := by
  refine Eq.trans ?_ (OperadicNerve.Fam.Hom.tuple_memberHom (planes 3))
  exact congrArg (OperadicNerve.Fam.Hom.tuple (Y := planes 3))
    (funext fun j => by fin_cases j <;> rfl)

theorem mulLeftReading_read : F.mulLeftReading.read =
    Hom.pairOfLeft F.product.tensor F.product.isMultilinear := by
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun j => ?_)
  · refine (F.isOperadic.index_read (F.isOperadic.isAligned_frame _ _)
      (F.isOperadic.isAligned_frame _ _) F.mulLeftReading i).trans ?_
    rw [F.mulLeftReading_hom]
    fin_cases i <;> rfl
  · fin_cases j <;> rfl

theorem mulRightReading_read : F.mulRightReading.read =
    Hom.pairOfRight F.product.tensor F.product.isMultilinear := by
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun j => ?_)
  · refine (F.isOperadic.index_read (F.isOperadic.isAligned_frame _ _)
      (F.isOperadic.isAligned_frame _ _) F.mulRightReading i).trans ?_
    rw [F.mulRightReading_hom]
    fin_cases i <;> rfl
  · fin_cases j <;> rfl

theorem unitLeftReading_read : F.unitLeftReading.read = Hom.pairInr F.unit := by
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun j => ?_)
  · refine (F.isOperadic.index_read (F.isOperadic.isAligned_member _)
      (F.isOperadic.isAligned_frame _ _) F.unitLeftReading i).trans ?_
    rw [F.unitLeftReading_hom]
    fin_cases i
    rfl
  · fin_cases j <;> rfl

theorem unitRightReading_read : F.unitRightReading.read = Hom.pairInl F.unit := by
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun j => ?_)
  · refine (F.isOperadic.index_read (F.isOperadic.isAligned_member _)
      (F.isOperadic.isAligned_frame _ _) F.unitRightReading i).trans ?_
    rw [F.unitRightReading_hom]
    fin_cases i
    rfl
  · fin_cases j <;> rfl

theorem swapReading_read : F.swapReading.read = Hom.swap A A := by
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun j => ?_)
  · refine (F.isOperadic.index_read (F.isOperadic.isAligned_frame _ _)
      (F.isOperadic.isAligned_frame _ _) F.swapReading i).trans ?_
    rw [F.swapReading_hom]
    fin_cases i <;> rfl
  · fin_cases j <;> rfl

end FactorizationHomology.DiskRecognition.DiskFrame

end
