/-
The endomorphism of a sheet that a state in its wells gives.
-/
import Canon.Lemmas.CircleCore.Labels.Filling
import Canon.Lemmas.CircleCore.Labels.Levels
import Canon.Lemmas.CircleCore.States.Descent

/-!
# The value of a state in the wells of a sheet

A state in the wells of a sheet gives an endomorphism of the sheet without wells: as wells can be
filled by states in an essentially unique way, the endomorphism that a sheet with filled wells gives
is a functor of the state, the sheet and what connects them. It does not change if a surface is
counted with the state or with the sheet.

## Main definitions and results

* `AdditionalLemmas.CircleCore.sheetValue`: the value of a sheet with states in its wells.
* `AdditionalLemmas.CircleCore.fillIso`: it is that of the sheet with filled wells.
* `AdditionalLemmas.CircleCore.faceIso`: the value does not change if a level is forgotten.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- A target of strict functors in which cells with given faces exist. -/
structure IsStrictTarget {n : ℕ} (R : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : Prop where
  fibrant : IsInjectivelyFibrant (Functor.uncurry.obj R)
  monoidal : IsSymmetricMonoidal R
  segal : ∀ m, IsNUpleSegal (R.obj m)
  point : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)

include hR in
theorem IsStrictTarget.rlp {x : (R.obj (1 : ℕ)).Obj} {a : SimplexCategory} {b : ℕ} :
    (MorphismProperty.monomorphisms _).rlp (toLabelledWells (R := R) (x := x) (a := a) (b := b)) :=
  rlp_toLabelledWells hR.fibrant hR.monoidal hR.segal hR.point

variable {x : (R.obj (1 : ℕ)).Obj} {D : Type*} [Category* D]
  (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ D)

/-- **The value of a sheet with states in its wells**: the endomorphism of the plain sheet that the
filled wells give, and its value under `F`. -/
def sheetValue (b : ℕ) : hoCat ((labelledWells b).space x ⦋1⦌) ⥤ D :=
  spanFunctor hR.rlp filledWells.long F

variable {b : ℕ}

/-- The value of a sheet with filled wells. -/
def fillIso (e : ((filledWells b).space x ⦋1⦌).Obj) {l : ((labelledWells b).space x ⦋1⦌).Obj}
    {t : (strictGrids x ⦋1⦌ ⦋1⦌).Obj} (h : objMap toLabelledWells e = l)
    (h' : objMap filledWells.long e = t) :
    (sheetValue hR F b).obj (hoCat.mk l) ≅ F.obj (hoCat.mk t) :=
  spanIso hR.rlp F e h h'

/-- The value of a sheet does not change if a level is forgotten, that is if a surface is counted
with the state or with the sheet. -/
def sheetValueFace (i : Fin (b + 2)) :
    hoCat.map (labelledWells.face i) ⋙ sheetValue hR F b ≅ sheetValue hR F (b + 1) :=
  spanMap hR.rlp F hR.rlp (face_comp_toLabelledWells i) (face_comp_long i)

/-- The value of a sheet and that of the same sheet without a level. -/
def faceIso (i : Fin (b + 2)) (M : ((labelledWells (b + 1)).space x ⦋1⦌).Obj)
    {l : ((labelledWells b).space x ⦋1⦌).Obj} (h : objMap (labelledWells.face i) M = l) :
    (sheetValue hR F b).obj (hoCat.mk l) ≅ (sheetValue hR F (b + 1)).obj (hoCat.mk M) :=
  spanMapIso hR.rlp F hR.rlp (face_comp_toLabelledWells i) (face_comp_long i) M h

variable {i : Fin (b + 2)} {l : ((labelledWells b).space x ⦋1⦌).Obj}
  {M : ((labelledWells (b + 1)).space x ⦋1⦌).Obj}

theorem faceIso_eq (h : objMap (labelledWells.face i) M = l)
    (e : ((filledWells (b + 1)).space x ⦋1⦌).Obj) {t : (strictGrids x ⦋1⦌ ⦋1⦌).Obj}
    (he : objMap toLabelledWells e = M) (ht : objMap filledWells.long e = t)
    (he' : objMap toLabelledWells (objMap (filledWells.face i) e) = l)
    (ht' : objMap filledWells.long (objMap (filledWells.face i) e) = t) : faceIso hR F i M h =
      fillIso hR F (objMap (filledWells.face i) e) he' ht' ≪≫ (fillIso hR F e he ht).symm :=
  spanMapIso_eq hR.rlp F hR.rlp (face_comp_toLabelledWells i) (face_comp_long i) e h he ht he' ht'

/-- The comparison is natural. -/
theorem faceIso_natural {Z : NUpleSimplicialSpace.{0} 1}
    {M : Z ⟶ (labelledWells (b + 1)).space x ⦋1⦌} {l : Z ⟶ (labelledWells b).space x ⦋1⦌}
    (h : M ≫ labelledWells.face i = l) {t t' : Z.Obj} (φ : hoCat.mk t ⟶ hoCat.mk t') :
    (sheetValue hR F b).map ((hoCat.map l).map φ) ≫
        (faceIso hR F i (objMap M t') (congrArg (fun f => objMap f t') h)).hom =
      (faceIso hR F i (objMap M t) (congrArg (fun f => objMap f t) h)).hom ≫
        (sheetValue hR F (b + 1)).map ((hoCat.map M).map φ) :=
  spanMapIso_natural hR.rlp F hR.rlp (face_comp_toLabelledWells i) (face_comp_long i) h φ

/-- Two levels may be forgotten in any order. -/
theorem faceIso_comp {i j : Fin (b + 2)} (hij : i ≤ j)
    (T : ((labelledWells (b + 2)).space x ⦋1⦌).Obj)
    {M M' : ((labelledWells (b + 1)).space x ⦋1⦌).Obj} (h : objMap (labelledWells.face i) M = l)
    (h' : objMap (labelledWells.face j) M' = l) (hM : objMap (labelledWells.face j.succ) T = M)
    (hM' : objMap (labelledWells.face i.castSucc) T = M') :
    faceIso hR F i M h ≪≫ faceIso hR F j.succ T hM =
      faceIso hR F j M' h' ≪≫ faceIso hR F i.castSucc T hM' :=
  (spanMapIso_comp hR.rlp F hR.rlp _ _ hR.rlp _ _ rfl rfl h hM).trans
    (spanMapIso_comp hR.rlp F hR.rlp _ _ hR.rlp _ _ (filledWells.face_comp_face hij).symm
      (labelledWells.face_comp_face hij).symm h' hM').symm

end AdditionalLemmas.CircleCore

end
