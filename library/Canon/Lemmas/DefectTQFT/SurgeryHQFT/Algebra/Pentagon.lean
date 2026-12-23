import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Coupon
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The two-to-three identity at tetrahedra

Of five vertices in increasing order, two tetrahedra with common face `024` act as the three
tetrahedra around the edge `13`, up to the loop of the object of that edge.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Evaluating a pair away is natural in the right neighbour. -/
theorem merge_natural_right {e e' : C} (ev : e ⊗ e' ⟶ 𝟙_ C) (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (X ⊗ e) ◁ (e' ◁ g) ≫ merge ev X Y' = merge ev X Y ≫ X ◁ g := by
  simpa using merge_natural ev (𝟙 X) g

variable (N : NeutralBraiding C)

/-- Inserting the first pair and then the third about an evaluated middle pair leaves the third
insertion beside the loop of the middle pair. -/
theorem insert_insert_merge {e e' f f' : C} (cve : 𝟙_ C ⟶ e ⊗ e') (eve : e ⊗ e' ⟶ 𝟙_ C)
    (cvf : 𝟙_ C ⟶ f ⊗ f') (V U Y : C) (h1 : N.mem (e' ⊗ U)) (h2 : N.mem (f' ⊗ (V ⊗ e)))
    (h3 : N.mem (f' ⊗ (V ⊗ U))) :
    𝟙 _ ⊗≫ V ◁ N.insert cve U Y h1 ⊗≫ N.insert cvf (V ⊗ e) Y h2 ▷ (e' ⊗ U) ⊗≫
        (f ⊗ Y) ◁ merge eve (f' ⊗ V) U ⊗≫ 𝟙 ((f ⊗ Y) ⊗ (f' ⊗ (V ⊗ U))) =
      (𝟙 ((V ⊗ U) ⊗ Y) ⊗≫ V ◁ (cve ≫ eve) ▷ (U ⊗ Y) ⊗≫ N.insert cvf (V ⊗ U) Y h3 ⊗≫
        𝟙 ((f ⊗ Y) ⊗ (f' ⊗ (V ⊗ U)))) := by
  have hW : N.mem ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) := N.tensor_mem h2 h1
  let m : (f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U) ⟶ f' ⊗ (V ⊗ U) :=
    𝟙 _ ⊗≫ merge eve (f' ⊗ V) U ⊗≫ 𝟙 _
  have hm : m ▷ Y ≫ (N.β (f' ⊗ (V ⊗ U)) h3 Y).hom =
      (N.β ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) hW Y).hom ≫ Y ◁ m := N.natural_left hW h3 m Y
  calc 𝟙 _ ⊗≫ V ◁ N.insert cve U Y h1 ⊗≫ N.insert cvf (V ⊗ e) Y h2 ▷ (e' ⊗ U) ⊗≫
        (f ⊗ Y) ◁ merge eve (f' ⊗ V) U ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ (𝟙 ((V ⊗ U) ⊗ Y) ⊗≫ V ◁ cve ▷ (U ⊗ Y) ⊗≫
            (V ⊗ e) ◁ (N.β (e' ⊗ U) h1 Y).hom ⊗≫ 𝟙 (((V ⊗ e) ⊗ Y) ⊗ (e' ⊗ U))) ≫
          cvf ▷ (((V ⊗ e) ⊗ Y) ⊗ (e' ⊗ U))) ⊗≫
          f ◁ (N.β (f' ⊗ (V ⊗ e)) h2 Y).hom ▷ (e' ⊗ U) ⊗≫ f ◁ (Y ◁ m) ⊗≫ 𝟙 _ := by
        simp [m, insert, merge]; monoidal
    _ = 𝟙 _ ⊗≫ (cvf ▷ ((V ⊗ U) ⊗ Y) ≫ (f ⊗ f') ◁ (𝟙 ((V ⊗ U) ⊗ Y) ⊗≫ V ◁ cve ▷ (U ⊗ Y) ⊗≫
            (V ⊗ e) ◁ (N.β (e' ⊗ U) h1 Y).hom ⊗≫ 𝟙 (((V ⊗ e) ⊗ Y) ⊗ (e' ⊗ U)))) ⊗≫
          f ◁ (N.β (f' ⊗ (V ⊗ e)) h2 Y).hom ▷ (e' ⊗ U) ⊗≫ f ◁ (Y ◁ m) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cvf ▷ ((V ⊗ U) ⊗ Y) ⊗≫ (f ⊗ (f' ⊗ V)) ◁ (cve ▷ (U ⊗ Y)) ⊗≫
          f ◁ ((N.β ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) hW Y).hom ≫ Y ◁ m) ⊗≫ 𝟙 _ := by
        rw [N.β_tensor_left (f' ⊗ (V ⊗ e)) (e' ⊗ U) h2 h1 hW]; monoidal
    _ = 𝟙 _ ⊗≫ cvf ▷ ((V ⊗ U) ⊗ Y) ⊗≫ (f ⊗ (f' ⊗ V)) ◁ (cve ▷ (U ⊗ Y)) ⊗≫
          f ◁ (m ▷ Y ≫ (N.β (f' ⊗ (V ⊗ U)) h3 Y).hom) ⊗≫ 𝟙 _ := by rw [hm]
    _ = 𝟙 _ ⊗≫ (cvf ▷ ((V ⊗ U) ⊗ Y) ≫
          (f ⊗ f') ◁ (𝟙 ((V ⊗ U) ⊗ Y) ⊗≫ V ◁ (cve ≫ eve) ▷ (U ⊗ Y) ⊗≫ 𝟙 ((V ⊗ U) ⊗ Y))) ⊗≫
          f ◁ (N.β (f' ⊗ (V ⊗ U)) h3 Y).hom ⊗≫ 𝟙 _ := by
        simp [m, merge]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (𝟙 ((V ⊗ U) ⊗ Y) ⊗≫ V ◁ (cve ≫ eve) ▷ (U ⊗ Y) ⊗≫
          𝟙 ((V ⊗ U) ⊗ Y)) ≫ cvf ▷ ((V ⊗ U) ⊗ Y)) ⊗≫
          f ◁ (N.β (f' ⊗ (V ⊗ U)) h3 Y).hom ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by simp [insert]; monoidal

/-- Two insertions one after the other are one insertion followed by one inside the object
moved. -/
theorem insert_insert {e e' f f' : C} (cve : 𝟙_ C ⟶ e ⊗ e') (cvf : 𝟙_ C ⟶ f ⊗ f') (U Y Z : C)
    (h1 : N.mem (e' ⊗ U)) (h2 : N.mem (f' ⊗ (e ⊗ Y))) (h3 : N.mem (f' ⊗ (U ⊗ Y))) :
    𝟙 _ ⊗≫ N.insert cve U (Y ⊗ Z) h1 ⊗≫ N.insert cvf (e ⊗ Y) Z h2 ▷ (e' ⊗ U) ⊗≫
        𝟙 ((f ⊗ Z) ⊗ ((f' ⊗ (e ⊗ Y)) ⊗ (e' ⊗ U))) =
      (𝟙 ((U ⊗ Y) ⊗ Z) ⊗≫ N.insert cvf (U ⊗ Y) Z h3 ⊗≫
        (f ⊗ Z) ◁ (f' ◁ N.insert cve U Y h1) ⊗≫
          𝟙 ((f ⊗ Z) ⊗ ((f' ⊗ (e ⊗ Y)) ⊗ (e' ⊗ U)))) := by
  have hW : N.mem ((f' ⊗ (e ⊗ Y)) ⊗ (e' ⊗ U)) := N.tensor_mem h2 h1
  let r : f' ⊗ (U ⊗ Y) ⟶ (f' ⊗ (e ⊗ Y)) ⊗ (e' ⊗ U) :=
    f' ◁ N.insert cve U Y h1 ≫ (α_ f' (e ⊗ Y) (e' ⊗ U)).inv
  have hr : r ▷ Z ≫ (N.β ((f' ⊗ (e ⊗ Y)) ⊗ (e' ⊗ U)) hW Z).hom =
      (N.β (f' ⊗ (U ⊗ Y)) h3 Z).hom ≫ Z ◁ r := N.natural_left h3 hW r Z
  calc 𝟙 _ ⊗≫ N.insert cve U (Y ⊗ Z) h1 ⊗≫ N.insert cvf (e ⊗ Y) Z h2 ▷ (e' ⊗ U) ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ (𝟙 ((U ⊗ Y) ⊗ Z) ⊗≫ cve ▷ (U ⊗ (Y ⊗ Z)) ⊗≫
            e ◁ (N.β (e' ⊗ U) h1 (Y ⊗ Z)).hom ⊗≫ 𝟙 (((e ⊗ Y) ⊗ Z) ⊗ (e' ⊗ U))) ≫
          cvf ▷ (((e ⊗ Y) ⊗ Z) ⊗ (e' ⊗ U))) ⊗≫
          f ◁ (N.β (f' ⊗ (e ⊗ Y)) h2 Z).hom ▷ (e' ⊗ U) ⊗≫ 𝟙 _ := by
        simp [insert]; monoidal
    _ = 𝟙 _ ⊗≫ (cvf ▷ ((U ⊗ Y) ⊗ Z) ≫ (f ⊗ f') ◁ (𝟙 ((U ⊗ Y) ⊗ Z) ⊗≫ cve ▷ (U ⊗ (Y ⊗ Z)) ⊗≫
            e ◁ (N.β (e' ⊗ U) h1 (Y ⊗ Z)).hom ⊗≫ 𝟙 (((e ⊗ Y) ⊗ Z) ⊗ (e' ⊗ U)))) ⊗≫
          f ◁ (N.β (f' ⊗ (e ⊗ Y)) h2 Z).hom ▷ (e' ⊗ U) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cvf ▷ ((U ⊗ Y) ⊗ Z) ⊗≫
          f ◁ (r ▷ Z ≫ (N.β ((f' ⊗ (e ⊗ Y)) ⊗ (e' ⊗ U)) hW Z).hom) ⊗≫ 𝟙 _ := by
        rw [N.β_tensor_left (f' ⊗ (e ⊗ Y)) (e' ⊗ U) h2 h1 hW, N.β_tensor_right (e' ⊗ U) h1 Y Z]
        simp [r, insert]; monoidal
    _ = 𝟙 _ ⊗≫ cvf ▷ ((U ⊗ Y) ⊗ Z) ⊗≫
          f ◁ ((N.β (f' ⊗ (U ⊗ Y)) h3 Z).hom ≫ Z ◁ r) ⊗≫ 𝟙 _ := by rw [hr]
    _ = _ := by simp [r, insert]; monoidal

variable {x01 x02 x02' x03 x03' x04' x12 x13 x13' x14 x14' x23 x24 x24' x34 : C}

/-- The evaluations of the two outer pairs that both sides of the two-to-three identity share. -/
def mergeTwo (x04' x01 x12 x23 x34 : C) (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C)
    (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C) :
    (triangle x04' x01 x14 ⊗ triangle x14' x12 x24) ⊗ triangle x24' x23 x34 ⟶
      (x04' ⊗ x01) ⊗ (x12 ⊗ (x23 ⊗ x34)) :=
  𝟙 _ ⊗≫ ((x04' ⊗ x01) ⊗ x14) ◁ merge ev24 (x14' ⊗ x12) (x23 ⊗ x34) ⊗≫
    merge ev14 (x04' ⊗ x01) (x12 ⊗ (x23 ⊗ x34)) ⊗≫ 𝟙 _

/-- The three tetrahedra around the edge `13` are the shared evaluations, the loop of the edge,
and two insertions. -/
theorem three_tetra (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cv03 : 𝟙_ C ⟶ x03 ⊗ x03')
    (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C) (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (h123 : N.mem (triangle x13' x12 x23)) (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) :
    (α_ _ _ _).hom ≫ triangle x04' x01 x14 ◁ N.tetra x14' x12 x23 x34 ev24 cv13 h123 ≫
        (α_ _ _ _).inv ≫ N.tetra x04' x01 x13 x34 ev14 cv03 h013 ▷ triangle x13' x12 x23 ≫
        (α_ _ _ _).hom ≫ triangle x04' x03 x34 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 =
      (mergeTwo x04' x01 x12 x23 x34 ev14 ev24 ⊗≫
        (x04' ⊗ x01) ◁ ((cv13 ≫ ev13) ▷ ((x12 ⊗ x23) ⊗ x34)) ⊗≫
        x04' ◁ N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
        triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫
        𝟙 (triangle x04' x03 x34 ⊗ (triangle x03' x02 x23 ⊗ triangle x02' x01 x12))) := by
  let g : x12 ⊗ (x23 ⊗ x34) ⟶ ((x13 ⊗ x34) ⊗ triangle x13' x12 x23) :=
    (α_ x12 x23 x34).inv ≫ N.insert cv13 (x12 ⊗ x23) x34 h123
  have key := N.insert_insert_merge cv13 ev13 cv03 x01 (x12 ⊗ x23) x34 h123 h013 hU
  calc (α_ _ _ _).hom ≫ triangle x04' x01 x14 ◁ N.tetra x14' x12 x23 x34 ev24 cv13 h123 ≫
        (α_ _ _ _).inv ≫ N.tetra x04' x01 x13 x34 ev14 cv03 h013 ▷ triangle x13' x12 x23 ≫
        (α_ _ _ _).hom ≫ triangle x04' x03 x34 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012
      = 𝟙 _ ⊗≫ ((x04' ⊗ x01) ⊗ x14) ◁ merge ev24 (x14' ⊗ x12) (x23 ⊗ x34) ⊗≫
          (((x04' ⊗ x01) ⊗ x14) ◁ (x14' ◁ g) ≫
            merge ev14 (x04' ⊗ x01) ((x13 ⊗ x34) ⊗ triangle x13' x12 x23)) ⊗≫
          (x04' ◁ N.insert cv03 (x01 ⊗ x13) x34 h013) ▷ triangle x13' x12 x23 ⊗≫
          triangle x04' x03 x34 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 ⊗≫ 𝟙 _ := by
        simp [g, tetra, merge]; monoidal
    _ = 𝟙 _ ⊗≫ ((x04' ⊗ x01) ⊗ x14) ◁ merge ev24 (x14' ⊗ x12) (x23 ⊗ x34) ⊗≫
          (merge ev14 (x04' ⊗ x01) (x12 ⊗ (x23 ⊗ x34)) ≫ (x04' ⊗ x01) ◁ g) ⊗≫
          (x04' ◁ N.insert cv03 (x01 ⊗ x13) x34 h013) ▷ triangle x13' x12 x23 ⊗≫
          triangle x04' x03 x34 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 ⊗≫ 𝟙 _ := by
        rw [merge_natural_right]
    _ = mergeTwo x04' x01 x12 x23 x34 ev14 ev24 ⊗≫
          x04' ◁ (𝟙 ((x01 ⊗ (x12 ⊗ x23)) ⊗ x34) ⊗≫
            x01 ◁ N.insert cv13 (x12 ⊗ x23) x34 h123 ⊗≫
            N.insert cv03 (x01 ⊗ x13) x34 h013 ▷ (x13' ⊗ (x12 ⊗ x23)) ⊗≫
            (x03 ⊗ x34) ◁ merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
            𝟙 ((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23))))) ⊗≫
          triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫ 𝟙 _ := by
        simp [g, tetra, mergeTwo]; monoidal
    _ = _ := by rw [key]; monoidal

/-- The two tetrahedra about the face `024` are the shared evaluations and two insertions. -/
theorem two_tetra (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cv03 : 𝟙_ C ⟶ x03 ⊗ x03')
    (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C) (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (h012 : N.mem (triangle x02' x01 x12)) (h023 : N.mem (triangle x03' x02 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23))) :
    N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷ triangle x24' x23 x34 ≫ (α_ _ _ _).hom ≫
        triangle x04' x02 x24 ◁ (N.β (triangle x02' x01 x12) h012 (triangle x24' x23 x34)).hom ≫
        (α_ _ _ _).inv ≫ N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷ triangle x02' x01 x12 ≫
        (α_ _ _ _).hom =
      (mergeTwo x04' x01 x12 x23 x34 ev14 ev24 ⊗≫
        x04' ◁ N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
        triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫
        𝟙 (triangle x04' x03 x34 ⊗ (triangle x03' x02 x23 ⊗ triangle x02' x01 x12))) := by
  have slide : (𝟙 (triangle x02' x01 x12 ⊗ x24 ⊗ x24' ⊗ (x23 ⊗ x34)) ⊗≫
        (N.β (triangle x02' x01 x12) h012 x24).hom ▷ (x24' ⊗ (x23 ⊗ x34)) ⊗≫
        x24 ◁ (N.β (triangle x02' x01 x12) h012 (x24' ⊗ (x23 ⊗ x34))).hom ⊗≫
        ev24 ▷ ((x23 ⊗ x34) ⊗ triangle x02' x01 x12) ⊗≫
        𝟙 ((x23 ⊗ x34) ⊗ triangle x02' x01 x12)) =
      (𝟙 (triangle x02' x01 x12 ⊗ x24 ⊗ x24' ⊗ (x23 ⊗ x34)) ⊗≫
        triangle x02' x01 x12 ◁ (ev24 ▷ (x23 ⊗ x34)) ⊗≫
        (N.β (triangle x02' x01 x12) h012 (x23 ⊗ x34)).hom ⊗≫
        𝟙 ((x23 ⊗ x34) ⊗ triangle x02' x01 x12)) := by
    refine (?_ : _ = _).trans
      ((β_evaluate N ev24 (triangle x02' x01 x12) h012 (x23 ⊗ x34)).trans ?_) <;> monoidal
  have key : (𝟙 (((x01 ⊗ x12) ⊗ x23) ⊗ x34) ⊗≫
        N.insert cv02 (x01 ⊗ x12) (x23 ⊗ x34) h012 ⊗≫
        N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ triangle x02' x01 x12 ⊗≫
        𝟙 ((x03 ⊗ x34) ⊗ ((x03' ⊗ (x02 ⊗ x23)) ⊗ (x02' ⊗ (x01 ⊗ x12))))) =
      (𝟙 (((x01 ⊗ x12) ⊗ x23) ⊗ x34) ⊗≫ N.insert cv03 ((x01 ⊗ x12) ⊗ x23) x34 hU' ⊗≫
        (x03 ⊗ x34) ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫
        𝟙 ((x03 ⊗ x34) ⊗ ((x03' ⊗ (x02 ⊗ x23)) ⊗ (x02' ⊗ (x01 ⊗ x12))))) := by
    refine (?_ : _ = _).trans
      ((N.insert_insert cv02 cv03 (x01 ⊗ x12) x23 x34 h012 h023 hU').trans ?_) <;> monoidal
  have hnat := N.insert_natural cv03 (α_ x01 x12 x23).hom x34 hU' hU
  calc N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷ triangle x24' x23 x34 ≫ (α_ _ _ _).hom ≫
        triangle x04' x02 x24 ◁ (N.β (triangle x02' x01 x12) h012 (triangle x24' x23 x34)).hom ≫
        (α_ _ _ _).inv ≫ N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷ triangle x02' x01 x12 ≫
        (α_ _ _ _).hom
      = 𝟙 _ ⊗≫ merge ev14 (x04' ⊗ x01) (x12 ⊗ x24) ▷ triangle x24' x23 x34 ⊗≫
          x04' ◁ (cv02 ▷ ((x01 ⊗ x12) ⊗ x24 ⊗ triangle x24' x23 x34) ⊗≫
            x02 ◁ (𝟙 (triangle x02' x01 x12 ⊗ x24 ⊗ x24' ⊗ (x23 ⊗ x34)) ⊗≫
              (N.β (triangle x02' x01 x12) h012 x24).hom ▷ (x24' ⊗ (x23 ⊗ x34)) ⊗≫
              x24 ◁ (N.β (triangle x02' x01 x12) h012 (x24' ⊗ (x23 ⊗ x34))).hom ⊗≫
              ev24 ▷ ((x23 ⊗ x34) ⊗ triangle x02' x01 x12) ⊗≫
              𝟙 ((x23 ⊗ x34) ⊗ triangle x02' x01 x12))) ⊗≫
          x04' ◁ N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ triangle x02' x01 x12 ⊗≫ 𝟙 _ := by
        simp [tetra, merge, insert]; monoidal
    _ = 𝟙 _ ⊗≫ merge ev14 (x04' ⊗ x01) (x12 ⊗ x24) ▷ triangle x24' x23 x34 ⊗≫
          x04' ◁ (cv02 ▷ ((x01 ⊗ x12) ⊗ x24 ⊗ triangle x24' x23 x34) ⊗≫
            x02 ◁ (𝟙 (triangle x02' x01 x12 ⊗ x24 ⊗ x24' ⊗ (x23 ⊗ x34)) ⊗≫
              triangle x02' x01 x12 ◁ (ev24 ▷ (x23 ⊗ x34)) ⊗≫
              (N.β (triangle x02' x01 x12) h012 (x23 ⊗ x34)).hom ⊗≫
              𝟙 ((x23 ⊗ x34) ⊗ triangle x02' x01 x12))) ⊗≫
          x04' ◁ N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ triangle x02' x01 x12 ⊗≫ 𝟙 _ := by
        rw [slide]
    _ = 𝟙 _ ⊗≫ merge ev14 (x04' ⊗ x01) (x12 ⊗ x24) ▷ triangle x24' x23 x34 ⊗≫
          x04' ◁ (cv02 ▷ (((x01 ⊗ x12) ⊗ x24 ⊗ x24') ⊗ (x23 ⊗ x34)) ≫
            (x02 ⊗ x02') ◁ (((x01 ⊗ x12) ◁ ev24) ▷ (x23 ⊗ x34))) ⊗≫
          (x04' ⊗ x02) ◁ (N.β (triangle x02' x01 x12) h012 (x23 ⊗ x34)).hom ⊗≫
          x04' ◁ N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ triangle x02' x01 x12 ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ merge ev14 (x04' ⊗ x01) (x12 ⊗ x24) ▷ triangle x24' x23 x34 ⊗≫
          x04' ◁ (𝟙_ C ◁ (((x01 ⊗ x12) ◁ ev24) ▷ (x23 ⊗ x34)) ≫
            cv02 ▷ (((x01 ⊗ x12) ⊗ 𝟙_ C) ⊗ (x23 ⊗ x34))) ⊗≫
          (x04' ⊗ x02) ◁ (N.β (triangle x02' x01 x12) h012 (x23 ⊗ x34)).hom ⊗≫
          x04' ◁ N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ triangle x02' x01 x12 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (x04' ⊗ x01) ◁ ((ev14 ▷ (x12 ⊗ x24 ⊗ triangle x24' x23 x34)) ≫
            𝟙_ C ◁ (x12 ◁ (𝟙 (x24 ⊗ triangle x24' x23 x34) ⊗≫ ev24 ▷ (x23 ⊗ x34) ⊗≫
              𝟙 (x23 ⊗ x34)))) ⊗≫
          x04' ◁ (𝟙 (((x01 ⊗ x12) ⊗ x23) ⊗ x34) ⊗≫
            N.insert cv02 (x01 ⊗ x12) (x23 ⊗ x34) h012 ⊗≫
            N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ triangle x02' x01 x12 ⊗≫
            𝟙 ((x03 ⊗ x34) ⊗ ((x03' ⊗ (x02 ⊗ x23)) ⊗ (x02' ⊗ (x01 ⊗ x12))))) ⊗≫ 𝟙 _ := by
        simp [merge, insert]; monoidal
    _ = 𝟙 _ ⊗≫ (x04' ⊗ x01) ◁ ((x14 ⊗ x14') ◁ (x12 ◁ (𝟙 (x24 ⊗ triangle x24' x23 x34) ⊗≫
              ev24 ▷ (x23 ⊗ x34) ⊗≫ 𝟙 (x23 ⊗ x34))) ≫ ev14 ▷ (x12 ⊗ (x23 ⊗ x34))) ⊗≫
          x04' ◁ (𝟙 (((x01 ⊗ x12) ⊗ x23) ⊗ x34) ⊗≫
            N.insert cv02 (x01 ⊗ x12) (x23 ⊗ x34) h012 ⊗≫
            N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ triangle x02' x01 x12 ⊗≫
            𝟙 ((x03 ⊗ x34) ⊗ ((x03' ⊗ (x02 ⊗ x23)) ⊗ (x02' ⊗ (x01 ⊗ x12))))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = mergeTwo x04' x01 x12 x23 x34 ev14 ev24 ⊗≫
          x04' ◁ ((α_ x01 x12 x23).inv ▷ x34 ≫ N.insert cv03 ((x01 ⊗ x12) ⊗ x23) x34 hU') ⊗≫
          triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫ 𝟙 _ := by
        rw [key]; simp [mergeTwo, merge]; monoidal
    _ = mergeTwo x04' x01 x12 x23 x34 ev14 ev24 ⊗≫
          x04' ◁ ((α_ x01 x12 x23).inv ▷ x34 ≫ (α_ x01 x12 x23).hom ▷ x34 ≫
            N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ≫
              (x03 ⊗ x34) ◁ (x03' ◁ (α_ x01 x12 x23).inv)) ⊗≫
          triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫ 𝟙 _ := by
        rw [reassoc_of% hnat, ← MonoidalCategory.whiskerLeft_comp,
          ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id]
        monoidal
    _ = _ := by monoidal

/-- **The two-to-three identity.** If the loop of the edge `13` is `d`, the three tetrahedra
around it are `d` times the two about the face `024`. -/
theorem three_eq_smul_two {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C) (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (h023 : N.mem (triangle x03' x02 x23)) (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)))
    {d : k} (hd : cv13 ≫ ev13 = d • 𝟙 (𝟙_ C)) :
    (α_ _ _ _).hom ≫ triangle x04' x01 x14 ◁ N.tetra x14' x12 x23 x34 ev24 cv13 h123 ≫
        (α_ _ _ _).inv ≫ N.tetra x04' x01 x13 x34 ev14 cv03 h013 ▷ triangle x13' x12 x23 ≫
        (α_ _ _ _).hom ≫ triangle x04' x03 x34 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 =
      d • (N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷ triangle x24' x23 x34 ≫ (α_ _ _ _).hom ≫
        triangle x04' x02 x24 ◁ (N.β (triangle x02' x01 x12) h012 (triangle x24' x23 x34)).hom ≫
        (α_ _ _ _).inv ≫ N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷ triangle x02' x01 x12 ≫
        (α_ _ _ _).hom) := by
  rw [N.three_tetra cv02 cv03 cv13 ev13 ev14 ev24 h012 h013 h123 hU,
    N.two_tetra cv02 cv03 ev14 ev24 h012 h023 hU hU', hd]
  simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp]
  congr 1
  monoidal

end DefectTQFT.NeutralBraiding

end
