import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveLoop
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveOneFour

/-!
# The coupons of the move between the tetrahedra missing `0`, `1` and those missing `2`, `3`, `4`

The tetrahedra `0234`, `1234` meet in the face `234`; the strand of the face `124` is bent up
between them.  The three others go round in a cycle, and the strand of the face `012` is closed
round over everything.

* `DefectTQFT.NeutralBraiding.moveZeroOne_eq`: the identity.
* `DefectTQFT.NeutralBraiding.moveZeroOne_eq_opposite`: the identity with all signs changed.
-/

open CategoryTheory MonoidalCategory Opposite

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- Evaluating after a move is natural in what is moved. -/
theorem uninsert_natural {e e' : C} (ev : e ⊗ e' ⟶ 𝟙_ C) {U U' : C} (g : U ⟶ U') (Y : C)
    (hU : N.mem (e' ⊗ U)) (hU' : N.mem (e' ⊗ U')) :
    (e ⊗ Y) ◁ (e' ◁ g) ≫ N.uninsert ev U' Y hU' = N.uninsert ev U Y hU ≫ g ▷ Y := by
  have hn : Y ◁ (e' ◁ g) ≫ (N.β (e' ⊗ U') hU' Y).inv =
      (N.β (e' ⊗ U) hU Y).inv ≫ (e' ◁ g) ▷ Y := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left hU hU' (e' ◁ g) Y).symm
  calc (e ⊗ Y) ◁ (e' ◁ g) ≫ N.uninsert ev U' Y hU'
      = 𝟙 _ ⊗≫ e ◁ (Y ◁ (e' ◁ g) ≫ (N.β (e' ⊗ U') hU' Y).inv) ⊗≫
          ev ▷ (U' ⊗ Y) ⊗≫ 𝟙 _ := by simp [uninsert]; monoidal
    _ = 𝟙 _ ⊗≫ e ◁ (N.β (e' ⊗ U) hU Y).inv ⊗≫
          ((e ⊗ e') ◁ (g ▷ Y) ≫ ev ▷ (U' ⊗ Y)) ⊗≫ 𝟙 _ := by rw [hn]; monoidal
    _ = _ := by rw [whisker_exchange]; simp [uninsert]; monoidal

/-- Two evaluations, one inside what the other moves, may be made in turn. -/
theorem uninsert_nest {e e' f f' : C} (ev : e ⊗ e' ⟶ 𝟙_ C) (evf : f ⊗ f' ⟶ 𝟙_ C) (U Z Y : C)
    (h1 : N.mem (e' ⊗ U)) (h2 : N.mem (f' ⊗ (e ⊗ Z))) (h3 : N.mem (f' ⊗ (U ⊗ Z))) :
    𝟙 (((f ⊗ Y) ⊗ (f' ⊗ (e ⊗ Z))) ⊗ (e' ⊗ U)) ⊗≫
        (f ⊗ Y) ◁ (f' ◁ N.uninsert ev U Z h1) ⊗≫ N.uninsert evf (U ⊗ Z) Y h3 ⊗≫
        𝟙 (U ⊗ (Z ⊗ Y)) =
      (N.uninsert evf (e ⊗ Z) Y h2 ▷ (e' ⊗ U) ⊗≫ N.uninsert ev U (Z ⊗ Y) h1 ⊗≫
        𝟙 (U ⊗ (Z ⊗ Y))) := by
  have hW : N.mem ((f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U)) := N.tensor_mem h2 h1
  let r : (f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U) ⟶ f' ⊗ (U ⊗ Z) :=
    (α_ f' (e ⊗ Z) (e' ⊗ U)).hom ≫ f' ◁ N.uninsert ev U Z h1
  have hr : Y ◁ r ≫ (N.β (f' ⊗ (U ⊗ Z)) h3 Y).inv =
      (N.β ((f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U)) hW Y).inv ≫ r ▷ Y := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left hW h3 r Y).symm
  have hinv : (N.β ((f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U)) hW Y).inv = (α_ _ _ _).inv ≫
      (N.β (f' ⊗ (e ⊗ Z)) h2 Y).inv ▷ (e' ⊗ U) ≫ (α_ _ _ _).hom ≫
      (f' ⊗ (e ⊗ Z)) ◁ (N.β (e' ⊗ U) h1 Y).inv ≫ (α_ _ _ _).inv := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_left (f' ⊗ (e ⊗ Z)) (e' ⊗ U) h2 h1 hW Y]
    simp
  have hZY : (N.β (e' ⊗ U) h1 (Z ⊗ Y)).inv = (α_ _ _ _).hom ≫
      Z ◁ (N.β (e' ⊗ U) h1 Y).inv ≫ (α_ _ _ _).inv ≫ (N.β (e' ⊗ U) h1 Z).inv ▷ Y ≫
      (α_ _ _ _).hom := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_right (e' ⊗ U) h1 Z Y]
    simp
  calc 𝟙 _ ⊗≫ (f ⊗ Y) ◁ (f' ◁ N.uninsert ev U Z h1) ⊗≫ N.uninsert evf (U ⊗ Z) Y h3 ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ f ◁ (Y ◁ r ≫ (N.β (f' ⊗ (U ⊗ Z)) h3 Y).inv) ⊗≫
          evf ▷ ((U ⊗ Z) ⊗ Y) ⊗≫ 𝟙 _ := by simp [r, uninsert]; monoidal
    _ = 𝟙 _ ⊗≫ f ◁ (N.β (f' ⊗ (e ⊗ Z)) h2 Y).inv ▷ (e' ⊗ U) ⊗≫
          ((f ⊗ f') ◁ (𝟙 ((e ⊗ Z) ⊗ (Y ⊗ (e' ⊗ U))) ⊗≫ (e ⊗ Z) ◁ (N.β (e' ⊗ U) h1 Y).inv ⊗≫
              N.uninsert ev U Z h1 ▷ Y ⊗≫ 𝟙 ((U ⊗ Z) ⊗ Y)) ≫
            evf ▷ ((U ⊗ Z) ⊗ Y)) ⊗≫ 𝟙 _ := by rw [hr, hinv]; simp [r]; monoidal
    _ = _ := by rw [whisker_exchange]; simp [uninsert, hZY]; monoidal

/-- A pair split inside what is moved back may be inserted after the move. -/
theorem split_uninsert {e e' f f' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (evf : f ⊗ f' ⟶ 𝟙_ C) (V U Y : C)
    (h1 : N.mem (e' ⊗ U)) (h2 : N.mem (f' ⊗ (V ⊗ e))) (h3 : N.mem (f' ⊗ (V ⊗ U))) :
    𝟙 ((f ⊗ Y) ⊗ (f' ⊗ (V ⊗ U))) ⊗≫ (f ⊗ Y) ◁ split cv (f' ⊗ V) U ⊗≫
        N.uninsert evf (V ⊗ e) Y h2 ▷ (e' ⊗ U) ⊗≫ 𝟙 ((V ⊗ (e ⊗ Y)) ⊗ (e' ⊗ U)) =
      (N.uninsert evf (V ⊗ U) Y h3 ⊗≫ V ◁ N.insert cv U Y h1 ⊗≫
        𝟙 ((V ⊗ (e ⊗ Y)) ⊗ (e' ⊗ U))) := by
  have hW : N.mem ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) := N.tensor_mem h2 h1
  let r : f' ⊗ (V ⊗ U) ⟶ (f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U) :=
    𝟙 _ ⊗≫ split cv (f' ⊗ V) U ⊗≫ 𝟙 _
  have hr : Y ◁ r ≫ (N.β ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) hW Y).inv =
      (N.β (f' ⊗ (V ⊗ U)) h3 Y).inv ≫ r ▷ Y := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left h3 hW r Y).symm
  have hinv : (N.β ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) hW Y).inv = (α_ _ _ _).inv ≫
      (N.β (f' ⊗ (V ⊗ e)) h2 Y).inv ▷ (e' ⊗ U) ≫ (α_ _ _ _).hom ≫
      (f' ⊗ (V ⊗ e)) ◁ (N.β (e' ⊗ U) h1 Y).inv ≫ (α_ _ _ _).inv := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_left (f' ⊗ (V ⊗ e)) (e' ⊗ U) h2 h1 hW Y]
    simp
  calc 𝟙 _ ⊗≫ (f ⊗ Y) ◁ split cv (f' ⊗ V) U ⊗≫
        N.uninsert evf (V ⊗ e) Y h2 ▷ (e' ⊗ U) ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ f ◁ (Y ◁ r) ⊗≫
          f ◁ (N.β (f' ⊗ (V ⊗ e)) h2 Y).inv ▷ (e' ⊗ U) ⊗≫
          (f ⊗ (f' ⊗ (V ⊗ e))) ◁ ((N.β (e' ⊗ U) h1 Y).inv ≫ (N.β (e' ⊗ U) h1 Y).hom) ⊗≫
          evf ▷ ((V ⊗ e) ⊗ (Y ⊗ (e' ⊗ U))) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; simp [r, uninsert]; monoidal
    _ = 𝟙 _ ⊗≫ f ◁ (Y ◁ r ≫ (N.β ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) hW Y).inv) ⊗≫
          (f ⊗ (f' ⊗ (V ⊗ e))) ◁ (N.β (e' ⊗ U) h1 Y).hom ⊗≫
          evf ▷ ((V ⊗ e) ⊗ (Y ⊗ (e' ⊗ U))) ⊗≫ 𝟙 _ := by
        rw [hinv]; monoidal
    _ = 𝟙 _ ⊗≫ f ◁ (N.β (f' ⊗ (V ⊗ U)) h3 Y).inv ⊗≫
          ((f ⊗ f') ◁ (𝟙 ((V ⊗ U) ⊗ Y) ⊗≫ split cv V U ▷ Y ⊗≫
              (V ⊗ e) ◁ (N.β (e' ⊗ U) h1 Y).hom ⊗≫ 𝟙 ((V ⊗ e) ⊗ (Y ⊗ (e' ⊗ U)))) ≫
            evf ▷ ((V ⊗ e) ⊗ (Y ⊗ (e' ⊗ U)))) ⊗≫ 𝟙 _ := by
        rw [hr]; simp [r, split]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp [insert, uninsert, split]; monoidal

variable {x01 x01'' x02 x02' x02'' x03 x03' x04' x12 x12'' x13 x13' x14 x14' x23 x24 x24' x34
  D : C}

/-- The strand of the face `124` turned down at the left, its first edge evaluated. -/
def capRight (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C)
    (cvR : 𝟙_ C ⟶ triangle x14' x12 x24 ⊗ D) : 𝟙_ C ⟶ x12 ⊗ (x24 ⊗ (D ⊗ x14')) :=
  cv14 ⊗≫ x14 ◁ cvR ▷ x14' ⊗≫ ev14 ▷ (x12 ⊗ (x24 ⊗ (D ⊗ x14'))) ⊗≫ 𝟙 _

/-- The strand of the face `124` turned down at the right, its last edge evaluated. -/
def capLeft (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (cvL : 𝟙_ C ⟶ D ⊗ triangle x14' x12 x24) : 𝟙_ C ⟶ x24 ⊗ (D ⊗ (x14' ⊗ x12)) :=
  cv24 ⊗≫ x24 ◁ cvL ▷ x24' ⊗≫ (x24 ⊗ (D ⊗ (x14' ⊗ x12))) ◁ ev24 ⊗≫ 𝟙 _

/-- **The coupons of the move `{0, 1}`.**  The negative `0134`, the positive `0124` and the
negative `0123`, with the strand of `012` closed, have the value of the negative `0234` followed
by the positive `1234`, times the loop of the edge `01`. -/
theorem moveZeroOne_eq {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (h1 : N.mem (𝟙_ C))
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C)
    (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C)
    (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (cva : 𝟙_ C ⟶ x02'' ⊗ x02') (eva : x02'' ⊗ x02' ⟶ 𝟙_ C)
    (cvb : 𝟙_ C ⟶ x01'' ⊗ x01) (evb : x01'' ⊗ x01 ⟶ 𝟙_ C)
    (cvc : 𝟙_ C ⟶ x12'' ⊗ x12) (evc : x12'' ⊗ x12 ⟶ 𝟙_ C)
    (cvR : 𝟙_ C ⟶ triangle x14' x12 x24 ⊗ D) (cvL : 𝟙_ C ⟶ D ⊗ triangle x14' x12 x24)
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (h023 : N.mem (triangle x03' x02 x23)) (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (h012' : N.mem ((x12'' ⊗ x01'') ⊗ x02''))
    (hturn : N.turnIn cva ev02 (x12'' ⊗ x01'') h012' ≫
      N.turnOut cv02 eva (x12'' ⊗ x01'') h012' = 𝟙 (x02 ⊗ (x12'' ⊗ x01'')))
    (hcap : leftLoop cvc evc
        (𝟙 (x12 ⊗ 𝟙_ C) ⊗≫ capRight cv14 ev14 cvR ▷ x12 ⊗≫
          𝟙 (x12 ⊗ (x24 ⊗ (D ⊗ (x14' ⊗ x12))))) =
      capLeft cv24 ev24 cvL)
    {d : k} (hd : cvb ≫ evb = d • 𝟙 (𝟙_ C)) :
    leftLoop (coevThree cva cvb cvc) (evThree eva evb evc)
      ((N.β (triangle x02' x01 x12) h012
            (triangle x04' x03 x34 ⊗ triangle x03' x02 x23)).hom ≫ (α_ _ _ _).hom ≫
        triangle x04' x03 x34 ◁ N.tetraNeg x03' x01 x12 x23 ev02 cv13 h012 ≫ (α_ _ _ _).inv ≫
        N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫ (α_ _ _ _).hom ≫
        triangle x04' x01 x14 ◁ ((λ_ _).inv ≫
          cvR ▷ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
        N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷
          (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ≫
        (N.β (triangle x02' x01 x12) h012 (triangle x04' x02 x24)).inv ▷
          (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ≫ (α_ _ _ _).hom) =
      d • (N.tetraNeg x04' x02 x23 x34 ev03 cv24 h023 ≫
        triangle x04' x02 x24 ◁ ((λ_ _).inv ≫ cvL ▷ triangle x24' x23 x34 ≫ (α_ _ _ _).hom ≫
          D ◁ N.tetra x14' x12 x23 x34 ev24 cv13 h123)) := by
  let W := triangle x02' x01 x12
  let U := x01 ⊗ x12
  let Z := x23 ⊗ x34
  let K := x24 ⊗ (D ⊗ (x14' ⊗ x12))
  let q := capRight cv14 ev14 cvR
  let H : triangle x04' x03 x34 ⊗ triangle x03' x02 x23 ⟶ x04' ⊗ (x02 ⊗ Z) :=
    𝟙 _ ⊗≫ x04' ◁ N.uninsert ev03 (x02 ⊗ x23) x34 h023 ⊗≫ 𝟙 _
  let g : U ⟶ U ⊗ K := 𝟙 _ ⊗≫ x01 ◁ q ▷ x12 ⊗≫ 𝟙 _
  let core : (x02' ⊗ U) ⊗ x02 ⟶ (x02' ⊗ U) ⊗ (x02 ⊗ K) :=
    (N.β (x02' ⊗ U) h012 x02).hom ⊗≫ ev02 ▷ U ⊗≫ g ⊗≫ cv02 ▷ (U ⊗ K) ⊗≫
      (N.β (x02' ⊗ U) h012 x02).inv ▷ K ⊗≫ 𝟙 ((x02' ⊗ U) ⊗ (x02 ⊗ K))
  let coreZ : W ⊗ (x02 ⊗ Z) ⟶ W ⊗ ((x02 ⊗ K) ⊗ Z) :=
    (α_ W x02 Z).inv ≫ core ▷ Z ≫ (α_ W (x02 ⊗ K) Z).hom
  let out : x04' ⊗ ((x02 ⊗ K) ⊗ Z) ⟶
      triangle x04' x02 x24 ⊗ (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) :=
    𝟙 _ ⊗≫ (x04' ⊗ (x02 ⊗ (x24 ⊗ (D ⊗ x14')))) ◁ N.insert cv13 (x12 ⊗ x23) x34 h123 ⊗≫ 𝟙 _
  have hassoc := N.uninsert_natural ev03 (α_ x01 x12 x23).inv x34 hU hU'
  have hin : (𝟙 _ ⊗≫ triangle x04' x03 x34 ◁ N.tetraNeg x03' x01 x12 x23 ev02 cv13 h012 ⊗≫
        N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 :
      (triangle x04' x03 x34 ⊗ triangle x03' x02 x23) ⊗ W ⟶
        (triangle x04' x01 x14 ⊗ triangle x14' x13 x34) ⊗ triangle x13' x12 x23) =
      H ▷ W ⊗≫ x04' ◁ N.uninsert ev02 U Z h012 ⊗≫
        (x04' ⊗ x01) ◁ N.insert cv13 (x12 ⊗ x23) x34 h123 ⊗≫
        split cv14 (x04' ⊗ x01) (x13 ⊗ x34) ▷ triangle x13' x12 x23 ⊗≫ 𝟙 _ := by
    have hs : (𝟙 ((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) ⊗≫
          (x03 ⊗ x34) ◁ split cv13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
          N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ (x13' ⊗ (x12 ⊗ x23)) ⊗≫
          𝟙 ((x01 ⊗ (x13 ⊗ x34)) ⊗ (x13' ⊗ (x12 ⊗ x23)))) =
        (N.uninsert ev03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
          x01 ◁ N.insert cv13 (x12 ⊗ x23) x34 h123 ⊗≫
          𝟙 ((x01 ⊗ (x13 ⊗ x34)) ⊗ (x13' ⊗ (x12 ⊗ x23)))) := by
      refine (?_ : _ = _).trans
        ((N.split_uninsert cv13 ev03 x01 (x12 ⊗ x23) x34 h123 h013 hU).trans ?_) <;> monoidal
    have hn : (𝟙 (((x03 ⊗ x34) ⊗ (x03' ⊗ (x02 ⊗ x23))) ⊗ (x02' ⊗ (x01 ⊗ x12))) ⊗≫
          (x03 ⊗ x34) ◁ (x03' ◁ N.uninsert ev02 (x01 ⊗ x12) x23 h012) ⊗≫
          N.uninsert ev03 ((x01 ⊗ x12) ⊗ x23) x34 hU' ⊗≫ 𝟙 ((x01 ⊗ x12) ⊗ (x23 ⊗ x34))) =
        (N.uninsert ev03 (x02 ⊗ x23) x34 h023 ▷ (x02' ⊗ (x01 ⊗ x12)) ⊗≫
          N.uninsert ev02 (x01 ⊗ x12) (x23 ⊗ x34) h012 ⊗≫
          𝟙 ((x01 ⊗ x12) ⊗ (x23 ⊗ x34))) := by
      refine (?_ : _ = _).trans
        ((N.uninsert_nest ev02 ev03 (x01 ⊗ x12) x23 x34 h012 h023 hU').trans ?_) <;> monoidal
    calc _ = 𝟙 _ ⊗≫ triangle x04' x03 x34 ◁ (x03' ◁ N.uninsert ev02 (x01 ⊗ x12) x23 h012) ⊗≫
          x04' ◁ (𝟙 ((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) ⊗≫
            (x03 ⊗ x34) ◁ split cv13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
            N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ (x13' ⊗ (x12 ⊗ x23)) ⊗≫
            𝟙 ((x01 ⊗ (x13 ⊗ x34)) ⊗ (x13' ⊗ (x12 ⊗ x23)))) ⊗≫
          split cv14 (x04' ⊗ x01) (x13 ⊗ x34) ▷ triangle x13' x12 x23 ⊗≫ 𝟙 _ := by
          simp [tetraNeg]; monoidal
      _ = 𝟙 _ ⊗≫ x04' ◁ (𝟙 (((x03 ⊗ x34) ⊗ (x03' ⊗ (x02 ⊗ x23))) ⊗ (x02' ⊗ (x01 ⊗ x12))) ⊗≫
            (x03 ⊗ x34) ◁ (x03' ◁ N.uninsert ev02 (x01 ⊗ x12) x23 h012) ⊗≫
            N.uninsert ev03 ((x01 ⊗ x12) ⊗ x23) x34 hU' ⊗≫ 𝟙 ((x01 ⊗ x12) ⊗ (x23 ⊗ x34))) ⊗≫
          (x04' ⊗ x01) ◁ N.insert cv13 (x12 ⊗ x23) x34 h123 ⊗≫
          split cv14 (x04' ⊗ x01) (x13 ⊗ x34) ▷ triangle x13' x12 x23 ⊗≫ 𝟙 _ := by
          rw [hs]
          have e : N.uninsert ev03 (x01 ⊗ (x12 ⊗ x23)) x34 hU =
              (x03 ⊗ x34) ◁ (x03' ◁ (α_ x01 x12 x23).inv) ≫
                N.uninsert ev03 ((x01 ⊗ x12) ⊗ x23) x34 hU' ≫ (α_ x01 x12 x23).hom ▷ x34 := by
            rw [reassoc_of% hassoc]; simp
          rw [e]; monoidal
      _ = _ := by rw [hn]; simp [H, U, Z, W]; monoidal
  have hU24 : (N.β W h012 (triangle x04' x02 x24)).inv = (α_ x04' (x02 ⊗ x24) W).hom ≫
      x04' ◁ ((α_ x02 x24 W).hom ≫ x02 ◁ (N.β W h012 x24).inv ≫ (α_ x02 W x24).inv ≫
        (N.β W h012 x02).inv ▷ x24 ≫ (α_ W x02 x24).hom) ≫ (α_ x04' W (x02 ⊗ x24)).inv ≫
      (N.β W h012 x04').inv ▷ (x02 ⊗ x24) ≫ (α_ W x04' (x02 ⊗ x24)).hom := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_right W h012 x04' (x02 ⊗ x24), N.β_tensor_right W h012 x02 x24]
    simp
  have hX : (N.β (triangle x02' x01 x12) h012
            (triangle x04' x03 x34 ⊗ triangle x03' x02 x23)).hom ≫ (α_ _ _ _).hom ≫
        triangle x04' x03 x34 ◁ N.tetraNeg x03' x01 x12 x23 ev02 cv13 h012 ≫ (α_ _ _ _).inv ≫
        N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫ (α_ _ _ _).hom ≫
        triangle x04' x01 x14 ◁ ((λ_ _).inv ≫
          cvR ▷ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
        N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷
          (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ≫
        (N.β (triangle x02' x01 x12) h012 (triangle x04' x02 x24)).inv ▷
          (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ≫ (α_ _ _ _).hom =
      W ◁ H ≫
        (𝟙 (W ⊗ (x04' ⊗ (x02 ⊗ Z))) ⊗≫ (N.β W h012 x04').hom ▷ (x02 ⊗ Z) ⊗≫ x04' ◁ coreZ ⊗≫
          (N.β W h012 x04').inv ▷ ((x02 ⊗ K) ⊗ Z) ⊗≫
          𝟙 (W ⊗ (x04' ⊗ ((x02 ⊗ K) ⊗ Z)))) ≫ W ◁ out := by
    let Y0 := (x13 ⊗ x34) ⊗ triangle x13' x12 x23
    calc _ = 𝟙 _ ⊗≫ (N.β W h012 (triangle x04' x03 x34 ⊗ triangle x03' x02 x23)).hom ⊗≫
          (𝟙 _ ⊗≫ triangle x04' x03 x34 ◁ N.tetraNeg x03' x01 x12 x23 ev02 cv13 h012 ⊗≫
            N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 :
          (triangle x04' x03 x34 ⊗ triangle x03' x02 x23) ⊗ W ⟶
            (triangle x04' x01 x14 ⊗ triangle x14' x13 x34) ⊗ triangle x13' x12 x23) ⊗≫
          triangle x04' x01 x14 ◁ cvR ▷ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23) ⊗≫
          N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷
            (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ⊗≫
          (N.β W h012 (triangle x04' x02 x24)).inv ▷
            (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ⊗≫ 𝟙 _ := by
          simp [W]; monoidal
      _ = 𝟙 _ ⊗≫ ((N.β W h012 (triangle x04' x03 x34 ⊗ triangle x03' x02 x23)).hom ≫ H ▷ W) ⊗≫
          x04' ◁ N.uninsert ev02 U Z h012 ⊗≫
          (x04' ⊗ x01) ◁ (𝟙 _ ⊗≫ (𝟙_ C ◁ N.insert cv13 (x12 ⊗ x23) x34 h123 ≫ q ▷ Y0) ⊗≫
            𝟙 _ : (x12 ⊗ x23) ⊗ x34 ⟶ (x12 ⊗ (x24 ⊗ (D ⊗ x14'))) ⊗ Y0) ⊗≫
          x04' ◁ N.insert cv02 U x24 h012 ▷ (D ⊗ (x14' ⊗ Y0)) ⊗≫
          (N.β W h012 (triangle x04' x02 x24)).inv ▷
            (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ⊗≫ 𝟙 _ := by
          rw [hin]; simp [q, capRight, Y0, U, W, tetra, merge, split]; monoidal
      _ = 𝟙 _ ⊗≫ (W ◁ H ≫ (N.β W h012 (x04' ⊗ (x02 ⊗ Z))).hom) ⊗≫
          x04' ◁ N.uninsert ev02 U Z h012 ⊗≫
          (x04' ⊗ x01) ◁ (𝟙 ((x12 ⊗ x23) ⊗ x34) ⊗≫ q ▷ ((x12 ⊗ x23) ⊗ x34) ⊗≫
            𝟙 ((x12 ⊗ (x24 ⊗ (D ⊗ x14'))) ⊗ ((x12 ⊗ x23) ⊗ x34))) ⊗≫
          x04' ◁ ((U ⊗ x24) ◁ ((D ⊗ x14') ◁ N.insert cv13 (x12 ⊗ x23) x34 h123) ≫
            N.insert cv02 U x24 h012 ▷ ((D ⊗ x14') ⊗ Y0)) ⊗≫
          (N.β W h012 (triangle x04' x02 x24)).inv ▷
            (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ⊗≫ 𝟙 _ := by
          rw [N.natural_right, whisker_exchange q]; simp [U, W, Y0, Z]; monoidal
      _ = 𝟙 _ ⊗≫ W ◁ H ⊗≫ (N.β W h012 (x04' ⊗ (x02 ⊗ Z))).hom ⊗≫
          x04' ◁ N.uninsert ev02 U Z h012 ⊗≫
          (x04' ⊗ x01) ◁ (𝟙 ((x12 ⊗ x23) ⊗ x34) ⊗≫ q ▷ ((x12 ⊗ x23) ⊗ x34) ⊗≫
            𝟙 ((x12 ⊗ (x24 ⊗ (D ⊗ x14'))) ⊗ ((x12 ⊗ x23) ⊗ x34))) ⊗≫
          x04' ◁ N.insert cv02 U x24 h012 ▷ ((D ⊗ x14') ⊗ ((x12 ⊗ x23) ⊗ x34)) ⊗≫
          ((triangle x04' x02 x24 ⊗ W) ◁ ((D ⊗ x14') ◁ N.insert cv13 (x12 ⊗ x23) x34 h123) ≫
            (N.β W h012 (triangle x04' x02 x24)).inv ▷ ((D ⊗ x14') ⊗ Y0)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange (N.insert cv02 U x24 h012)]
          simp [U, W, Z, Y0, triangle]; monoidal
      _ = 𝟙 _ ⊗≫ W ◁ H ⊗≫ (N.β W h012 x04').hom ▷ (x02 ⊗ Z) ⊗≫
          x04' ◁ ((N.β W h012 x02).hom ▷ Z) ⊗≫
          (x04' ⊗ x02) ◁ (N.β W h012 Z).hom ⊗≫ (x04' ⊗ x02) ◁ (N.β W h012 Z).inv ⊗≫
          x04' ◁ ev02 ▷ (U ⊗ Z) ⊗≫ x04' ◁ g ▷ Z ⊗≫
          x04' ◁ cv02 ▷ ((U ⊗ K) ⊗ Z) ⊗≫
          (x04' ⊗ x02) ◁ (N.β W h012 x24).hom ▷ ((D ⊗ (x14' ⊗ x12)) ⊗ Z) ⊗≫
          (x04' ⊗ x02) ◁ (N.β W h012 x24).inv ▷ ((D ⊗ (x14' ⊗ x12)) ⊗ Z) ⊗≫
          x04' ◁ (N.β W h012 x02).inv ▷ (K ⊗ Z) ⊗≫
          ((N.β W h012 x04').inv ▷ ((x02 ⊗ K) ⊗ Z)) ⊗≫ W ◁ out ⊗≫ 𝟙 _ := by
          rw [whisker_exchange (N.β W h012 (triangle x04' x02 x24)).inv, hU24,
            N.β_tensor_right W h012 x04' (x02 ⊗ Z), N.β_tensor_right W h012 x02 Z]
          simp [uninsert, insert, g, out, U, W, Z, K, Y0, triangle]
          monoidal
      _ = 𝟙 _ ⊗≫ W ◁ H ⊗≫ (N.β W h012 x04').hom ▷ (x02 ⊗ Z) ⊗≫
          x04' ◁ ((N.β W h012 x02).hom ▷ Z) ⊗≫
          (x04' ⊗ x02) ◁ ((N.β W h012 Z).hom ≫ (N.β W h012 Z).inv) ⊗≫
          x04' ◁ ev02 ▷ (U ⊗ Z) ⊗≫ x04' ◁ g ▷ Z ⊗≫
          x04' ◁ cv02 ▷ ((U ⊗ K) ⊗ Z) ⊗≫
          (x04' ⊗ x02) ◁ ((N.β W h012 x24).hom ≫ (N.β W h012 x24).inv) ▷
            ((D ⊗ (x14' ⊗ x12)) ⊗ Z) ⊗≫
          x04' ◁ (N.β W h012 x02).inv ▷ (K ⊗ Z) ⊗≫
          ((N.β W h012 x04').inv ▷ ((x02 ⊗ K) ⊗ Z)) ⊗≫ W ◁ out ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [Iso.hom_inv_id, Iso.hom_inv_id]
          simp [coreZ, core, U, W, K, triangle]; monoidal
  have hloop : leftLoop (coevThree cva cvb cvc) (evThree eva evb evc)
        (𝟙 (W ⊗ (x04' ⊗ (x02 ⊗ Z))) ⊗≫ (N.β W h012 x04').hom ▷ (x02 ⊗ Z) ⊗≫ x04' ◁ coreZ ⊗≫
          (N.β W h012 x04').inv ▷ ((x02 ⊗ K) ⊗ Z) ⊗≫
          𝟙 (W ⊗ (x04' ⊗ ((x02 ⊗ K) ⊗ Z)))) =
      x04' ◁ leftLoop (coevThree cva cvb cvc) (evThree eva evb evc) coreZ := by
    refine (congrArg (leftLoop _ _) ?_).trans
      (N.leftLoop_conj h1 h012 h012' (coevThree cva cvb cvc) (evThree eva evb evc) x04' coreZ)
    simp [W]
    monoidal
  have hW'' : coevThree cva cvb cvc = (cvc ⊗≫ x12'' ◁ cvb ▷ x12 ⊗≫
      𝟙 ((x12'' ⊗ x01'') ⊗ (x01 ⊗ x12))) ⊗≫ (x12'' ⊗ x01'') ◁ cva ▷ (x01 ⊗ x12) ⊗≫
      𝟙 (((x12'' ⊗ x01'') ⊗ x02'') ⊗ (x02' ⊗ (x01 ⊗ x12))) := by
    simp [coevThree]; monoidal
  have hE'' : evThree eva evb evc = 𝟙 (((x12'' ⊗ x01'') ⊗ x02'') ⊗ (x02' ⊗ (x01 ⊗ x12))) ⊗≫
      (x12'' ⊗ x01'') ◁ eva ▷ (x01 ⊗ x12) ⊗≫
      (𝟙 ((x12'' ⊗ x01'') ⊗ (x01 ⊗ x12)) ⊗≫ x12'' ◁ evb ▷ x12 ⊗≫ evc) := by
    simp [evThree]; monoidal
  have hg : (ρ_ U).hom ≫ g = (α_ x01 x12 (𝟙_ C)).hom ≫
      x01 ◁ (𝟙 (x12 ⊗ 𝟙_ C) ⊗≫ q ▷ x12 ⊗≫ 𝟙 (x12 ⊗ (x24 ⊗ (D ⊗ (x14' ⊗ x12))))) ≫
      (α_ x01 x12 K).inv := by
    simp [g, U, K]; monoidal
  have hcore : leftLoop (coevThree cva cvb cvc) (evThree eva evb evc) core =
      d • ((ρ_ x02).inv ≫ x02 ◁ capLeft cv24 ev24 cvL) := by
    have h := N.leftLoop_turn h1 h012 h012' cv02 ev02 cva eva
      (cvc ⊗≫ x12'' ◁ cvb ▷ x12 ⊗≫ 𝟙 ((x12'' ⊗ x01'') ⊗ (x01 ⊗ x12)))
      (𝟙 ((x12'' ⊗ x01'') ⊗ (x01 ⊗ x12)) ⊗≫ x12'' ◁ evb ▷ x12 ⊗≫ evc) hturn g
    rw [hg, leftLoop_whiskerLeft cvb evb cvc evc _ hd, hcap, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul] at h
    refine (?_ : _ = _).trans h
    rw [hW'', hE'']
    dsimp only [core, U]
    congr 1 <;> monoidal
  rw [hX, leftLoop_natural, hloop]
  dsimp only [coreZ]
  rw [leftLoop_whiskerRight, hcore]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp]
  congr 1
  simp [H, out, capLeft, tetraNeg, tetra, merge, split]
  monoidal

/-- The strand of the face `124` turned up at the left, its first edge coevaluated. -/
def cupRight (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C)
    (evR : triangle x14' x12 x24 ⊗ D ⟶ 𝟙_ C) : x12 ⊗ (x24 ⊗ (D ⊗ x14')) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ cv14 ▷ (x12 ⊗ (x24 ⊗ (D ⊗ x14'))) ⊗≫ x14 ◁ evR ▷ x14' ⊗≫ ev14

/-- The strand of the face `124` turned up at the right, its last edge coevaluated. -/
def cupLeft (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (evL : D ⊗ triangle x14' x12 x24 ⟶ 𝟙_ C) : x24 ⊗ (D ⊗ (x14' ⊗ x12)) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ (x24 ⊗ (D ⊗ (x14' ⊗ x12))) ◁ cv24 ⊗≫ x24 ◁ evL ▷ x24' ⊗≫ ev24

attribute [local instance] CategoryTheory.Linear.opLinear
  TensorCat.BoxOp.monoidalPreadditive_op TensorCat.BoxOp.monoidalLinear_op

/-- **The coupons of the move `{0, 1}`, all signs changed.** -/
theorem moveZeroOne_eq_opposite {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (h1 : N.mem (𝟙_ C))
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv03 : 𝟙_ C ⟶ x03 ⊗ x03')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C)
    (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (cva : 𝟙_ C ⟶ x02'' ⊗ x02') (eva : x02'' ⊗ x02' ⟶ 𝟙_ C)
    (cvb : 𝟙_ C ⟶ x01'' ⊗ x01) (evb : x01'' ⊗ x01 ⟶ 𝟙_ C)
    (cvc : 𝟙_ C ⟶ x12'' ⊗ x12) (evc : x12'' ⊗ x12 ⟶ 𝟙_ C)
    (evR : triangle x14' x12 x24 ⊗ D ⟶ 𝟙_ C) (evL : D ⊗ triangle x14' x12 x24 ⟶ 𝟙_ C)
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (h023 : N.mem (triangle x03' x02 x23)) (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (h012' : N.mem ((x12'' ⊗ x01'') ⊗ x02''))
    (hturn : N.turnIn cva ev02 (x12'' ⊗ x01'') h012' ≫
      N.turnOut cv02 eva (x12'' ⊗ x01'') h012' = 𝟙 (x02 ⊗ (x12'' ⊗ x01'')))
    (hcup : leftLoop cvc evc
        (𝟙 (x12 ⊗ (x24 ⊗ (D ⊗ (x14' ⊗ x12)))) ⊗≫ cupRight cv14 ev14 evR ▷ x12 ⊗≫
          𝟙 (x12 ⊗ 𝟙_ C)) =
      cupLeft cv24 ev24 evL)
    {d : k} (hd : cvb ≫ evb = d • 𝟙 (𝟙_ C)) :
    leftLoop (coevThree cva cvb cvc) (evThree eva evb evc)
      ((α_ _ _ _).inv ≫
        (N.β (triangle x02' x01 x12) h012 (triangle x04' x02 x24)).hom ▷
          (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ≫
        N.tetraNeg x04' x01 x12 x24 ev02 cv14 h012 ▷
          (D ⊗ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23)) ≫ (α_ _ _ _).hom ≫
        triangle x04' x01 x14 ◁ ((α_ _ _ _).inv ≫
          evR ▷ (triangle x14' x13 x34 ⊗ triangle x13' x12 x23) ≫ (λ_ _).hom) ≫
        (α_ _ _ _).inv ≫
        N.tetra x04' x01 x13 x34 ev14 cv03 h013 ▷ triangle x13' x12 x23 ≫ (α_ _ _ _).hom ≫
        triangle x04' x03 x34 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 ≫ (α_ _ _ _).inv ≫
        (N.β (triangle x02' x01 x12) h012
            (triangle x04' x03 x34 ⊗ triangle x03' x02 x23)).inv) =
      d • (triangle x04' x02 x24 ◁ (D ◁ N.tetraNeg x14' x12 x23 x34 ev13 cv24 h123 ≫
          (α_ _ _ _).inv ≫ evL ▷ triangle x24' x23 x34 ≫ (λ_ _).hom) ≫
        N.tetra x04' x02 x23 x34 ev24 cv03 h023) := by
  have hturn' : N.op.turnIn (x := op x02) (x' := op x02') (x'' := op x02'') eva.op cv02.op
        (op (x12'' ⊗ x01'')) h012' ≫
      N.op.turnOut (x := op x02) (x' := op x02') (x'' := op x02'') ev02.op cva.op
        (op (x12'' ⊗ x01'')) h012' = 𝟙 _ := by
    refine Quiver.Hom.unop_inj ?_
    rw [unop_comp, turnIn_op, turnOut_op, hturn]
    rfl
  have hcap' : leftLoop (P := op x12) (P' := op x12'') evc.op cvc.op
        (𝟙 (op x12 ⊗ 𝟙_ Cᵒᵖ) ⊗≫ capRight (x14 := op x14) (x14' := op x14') (x12 := op x12)
            (x24 := op x24) (D := op D) ev14.op cv14.op evR.op ▷ op x12 ⊗≫
          𝟙 (op x12 ⊗ (op x24 ⊗ (op D ⊗ (op x14' ⊗ op x12))))) =
      capLeft (x24 := op x24) (x24' := op x24') (x14' := op x14') (x12 := op x12) (D := op D)
        ev24.op cv24.op evL.op := by
    refine Quiver.Hom.unop_inj ?_
    refine (?_ : _ = _).trans (hcup.trans ?_)
    · simp [leftLoop, capRight, cupRight, monoidalComp]
    · simp [capLeft, cupLeft, monoidalComp]
  have h := congrArg Quiver.Hom.unop (N.op.moveZeroOne_eq (k := k) (x01 := op x01)
    (x01'' := op x01'') (x02 := op x02) (x02' := op x02') (x02'' := op x02'') (x03 := op x03)
    (x03' := op x03') (x04' := op x04') (x12 := op x12) (x12'' := op x12'') (x13 := op x13)
    (x13' := op x13') (x14 := op x14) (x14' := op x14') (x23 := op x23) (x24 := op x24)
    (x24' := op x24') (x34 := op x34) (D := op D) h1
    ev02.op cv02.op cv03.op ev13.op ev14.op cv14.op ev24.op cv24.op eva.op cva.op evb.op cvb.op
    evc.op cvc.op evR.op evL.op h012 h013 h023 h123 hU hU' h012' hturn' hcap'
    (d := d) (Quiver.Hom.unop_inj hd))
  refine (?_ : _ = _).trans (h.trans ?_)
  · rw [← leftLoop_op]
    congr 2
    · simp [coevThree, evThree, monoidalComp]
    · simp [coevThree, evThree, monoidalComp]
    · refine Quiver.Hom.unop_inj ?_
      simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
        unop_inv_associator, unop_inv_leftUnitor, tetra_op, tetraNeg_op, Category.assoc]
      rfl
  · change d • Quiver.Hom.unop _ = _
    congr 1
    simp only [opEquiv, unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
      unop_inv_leftUnitor, tetra_op, tetraNeg_op, Category.assoc]
    rfl

end DefectTQFT.NeutralBraiding

end
