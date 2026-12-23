import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Opposite
import Canon.Lemmas.TensorCat.TraceCasimir

/-!
# The coupons of the move between the tetrahedra missing `1`, `4` and those missing `0`, `2`, `3`

Of five vertices in increasing order, three tetrahedra around the edge `14` act as the two about
the face `023`, up to the loop of that edge.

* `DefectTQFT.NeutralBraiding.moveOneFour_eq`: the identity.
* `DefectTQFT.NeutralBraiding.moveOneFour_eq_opposite`: the identity with all signs changed.
-/

open CategoryTheory MonoidalCategory Opposite

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- Inserting a pair is natural in what is passed. -/
theorem insert_natural_right {e e' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (U : C) {Y Y' : C} (g : Y ⟶ Y')
    (hU : N.mem (e' ⊗ U)) :
    U ◁ g ≫ N.insert cv U Y' hU = N.insert cv U Y hU ≫ (e ◁ g) ▷ (e' ⊗ U) := by
  calc U ◁ g ≫ N.insert cv U Y' hU
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ (U ◁ g) ≫ cv ▷ (U ⊗ Y')) ⊗≫
          e ◁ (N.β (e' ⊗ U) hU Y').hom ⊗≫ 𝟙 _ := by simp [insert]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ (U ⊗ Y) ≫ (e ⊗ e') ◁ (U ◁ g)) ⊗≫
          e ◁ (N.β (e' ⊗ U) hU Y').hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cv ▷ (U ⊗ Y) ⊗≫
          e ◁ ((e' ⊗ U) ◁ g ≫ (N.β (e' ⊗ U) hU Y').hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [N.natural_right]; simp [insert]; monoidal

/-- A pair inserted into what is moved back may be inserted after the move. -/
theorem insert_uninsert_comm {e e' f f' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (ev : f ⊗ f' ⟶ 𝟙_ C)
    (U Z Y : C) (h1 : N.mem (e' ⊗ U)) (h2 : N.mem (f' ⊗ (e ⊗ Z)))
    (h3 : N.mem (f' ⊗ (U ⊗ Z))) :
    𝟙 _ ⊗≫ (f ⊗ Y) ◁ (f' ◁ N.insert cv U Z h1) ⊗≫
        N.uninsert ev (e ⊗ Z) Y h2 ▷ (e' ⊗ U) ⊗≫ 𝟙 ((e ⊗ (Z ⊗ Y)) ⊗ (e' ⊗ U)) =
      (𝟙 ((f ⊗ Y) ⊗ (f' ⊗ (U ⊗ Z))) ⊗≫ N.uninsert ev (U ⊗ Z) Y h3 ⊗≫
        N.insert cv U (Z ⊗ Y) h1 ⊗≫ 𝟙 ((e ⊗ (Z ⊗ Y)) ⊗ (e' ⊗ U))) := by
  have hW : N.mem ((f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U)) := N.tensor_mem h2 h1
  let r : f' ⊗ (U ⊗ Z) ⟶ (f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U) :=
    f' ◁ N.insert cv U Z h1 ≫ (α_ f' (e ⊗ Z) (e' ⊗ U)).inv
  have hr : Y ◁ r ≫ (N.β ((f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U)) hW Y).inv =
      (N.β (f' ⊗ (U ⊗ Z)) h3 Y).inv ≫ r ▷ Y := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left h3 hW r Y).symm
  have hinv : (N.β ((f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U)) hW Y).inv = (α_ _ _ _).inv ≫
      (N.β (f' ⊗ (e ⊗ Z)) h2 Y).inv ▷ (e' ⊗ U) ≫ (α_ _ _ _).hom ≫
      (f' ⊗ (e ⊗ Z)) ◁ (N.β (e' ⊗ U) h1 Y).inv ≫ (α_ _ _ _).inv := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_left (f' ⊗ (e ⊗ Z)) (e' ⊗ U) h2 h1 hW Y]
    simp
  calc 𝟙 _ ⊗≫ (f ⊗ Y) ◁ (f' ◁ N.insert cv U Z h1) ⊗≫
        N.uninsert ev (e ⊗ Z) Y h2 ▷ (e' ⊗ U) ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ f ◁ (Y ◁ r) ⊗≫
          f ◁ (N.β (f' ⊗ (e ⊗ Z)) h2 Y).inv ▷ (e' ⊗ U) ⊗≫
          (f ⊗ (f' ⊗ (e ⊗ Z))) ◁ ((N.β (e' ⊗ U) h1 Y).inv ≫ (N.β (e' ⊗ U) h1 Y).hom) ⊗≫
          ev ▷ ((e ⊗ Z) ⊗ (Y ⊗ (e' ⊗ U))) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; simp [r, uninsert]; monoidal
    _ = 𝟙 _ ⊗≫ f ◁ (Y ◁ r ≫ (N.β ((f' ⊗ (e ⊗ Z)) ⊗ (e' ⊗ U)) hW Y).inv) ⊗≫
          (f ⊗ (f' ⊗ (e ⊗ Z))) ◁ (N.β (e' ⊗ U) h1 Y).hom ⊗≫
          ev ▷ ((e ⊗ Z) ⊗ (Y ⊗ (e' ⊗ U))) ⊗≫ 𝟙 _ := by
        rw [hinv]; monoidal
    _ = 𝟙 _ ⊗≫ f ◁ (N.β (f' ⊗ (U ⊗ Z)) h3 Y).inv ⊗≫
          ((f ⊗ f') ◁ (𝟙 ((U ⊗ Z) ⊗ Y) ⊗≫ N.insert cv U Z h1 ▷ Y ⊗≫
              (e ⊗ Z) ◁ (N.β (e' ⊗ U) h1 Y).hom ⊗≫ 𝟙 ((e ⊗ Z) ⊗ (Y ⊗ (e' ⊗ U)))) ≫
            ev ▷ ((e ⊗ Z) ⊗ (Y ⊗ (e' ⊗ U)))) ⊗≫ 𝟙 _ := by
        rw [hr]; simp [r]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp [insert, uninsert, N.β_tensor_right (e' ⊗ U) h1 Z Y]; monoidal

variable {x01 x02 x02' x03 x03' x04' x12 x13 x13' x14 x14' x23 x24 x24' x34 : C}

/-- **The coupons of the move `{1, 4}`.**  The negative tetrahedra `0134`, `1234` and the positive
`0124` have the value of the positive `0123` followed by the negative `0234`, times the loop of
the edge `14`. -/
theorem moveOneFour_eq {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C) (cv24 : 𝟙_ C ⟶ x24 ⊗ x24')
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (h023 : N.mem (triangle x03' x02 x23)) (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)))
    {d : k} (hd : cv14 ≫ ev14 = d • 𝟙 (𝟙_ C)) :
    (α_ _ _ _).inv ≫ N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫
        (α_ _ _ _).hom ≫ triangle x04' x01 x14 ◁ N.tetraNeg x14' x12 x23 x34 ev13 cv24 h123 ≫
        (α_ _ _ _).inv ≫ N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷ triangle x24' x23 x34 ≫
        (α_ _ _ _).hom ≫ triangle x04' x02 x24 ◁
          (N.β (triangle x02' x01 x12) h012 (triangle x24' x23 x34)).hom =
      d • (triangle x04' x03 x34 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 ≫ (α_ _ _ _).inv ≫
        N.tetraNeg x04' x02 x23 x34 ev03 cv24 h023 ▷ triangle x02' x01 x12 ≫
        (α_ _ _ _).hom) := by
  let g : (x13 ⊗ x34) ⊗ triangle x13' x12 x23 ⟶ (x12 ⊗ x24) ⊗ triangle x24' x23 x34 :=
    N.uninsert ev13 (x12 ⊗ x23) x34 h123 ≫ (α_ x12 x23 x34).hom ≫ 𝟙 _ ⊗≫
      split cv24 x12 (x23 ⊗ x34) ⊗≫ 𝟙 _
  let c : x23 ⊗ x34 ⟶ x24 ⊗ triangle x24' x23 x34 :=
    𝟙 _ ⊗≫ cv24 ▷ (x23 ⊗ x34) ⊗≫ 𝟙 _
  let s : x04' ⊗ ((x01 ⊗ x12) ⊗ (x24 ⊗ triangle x24' x23 x34)) ⟶
      triangle x04' x02 x24 ⊗ (triangle x24' x23 x34 ⊗ triangle x02' x01 x12) :=
    x04' ◁ N.insert cv02 (x01 ⊗ x12) (x24 ⊗ triangle x24' x23 x34) h012 ⊗≫ 𝟙 _
  have key := N.uninsert_uninsert ev13 ev03 x01 (x12 ⊗ x23) x34 h123 h013 hU
  have hα := N.natural_left hU hU' (x03' ◁ (α_ x01 x12 x23).inv) x34
  have hU'' : (N.β (x03' ⊗ (x01 ⊗ (x12 ⊗ x23))) hU x34).inv =
      x34 ◁ (x03' ◁ (α_ x01 x12 x23).inv) ≫
        (N.β (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)) hU' x34).inv ≫
          (x03' ◁ (α_ x01 x12 x23).hom) ▷ x34 := by
    refine Iso.inv_ext ?_
    rw [← reassoc_of% hα]
    simp
  have comm : (𝟙 ((x03 ⊗ x34) ⊗ (x03' ⊗ ((x01 ⊗ x12) ⊗ x23))) ⊗≫
        N.uninsert ev03 ((x01 ⊗ x12) ⊗ x23) x34 hU' ⊗≫
        N.insert cv02 (x01 ⊗ x12) (x23 ⊗ x34) h012 ⊗≫
        𝟙 ((x02 ⊗ (x23 ⊗ x34)) ⊗ (x02' ⊗ (x01 ⊗ x12)))) =
      (𝟙 ((x03 ⊗ x34) ⊗ (x03' ⊗ ((x01 ⊗ x12) ⊗ x23))) ⊗≫
        (x03 ⊗ x34) ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫
        N.uninsert ev03 (x02 ⊗ x23) x34 h023 ▷ (x02' ⊗ (x01 ⊗ x12)) ⊗≫
        𝟙 ((x02 ⊗ (x23 ⊗ x34)) ⊗ (x02' ⊗ (x01 ⊗ x12)))) := by
    refine (?_ : _ = _).trans
      ((N.insert_uninsert_comm cv02 ev03 (x01 ⊗ x12) x23 x34 h012 h023 hU').symm.trans ?_) <;>
      monoidal
  calc _ = 𝟙 _ ⊗≫ x04' ◁ N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ triangle x13' x12 x23 ⊗≫
          (split cv14 (x04' ⊗ x01) ((x13 ⊗ x34) ⊗ triangle x13' x12 x23) ≫
            ((x04' ⊗ x01) ⊗ x14) ◁ (x14' ◁ g)) ⊗≫
          merge ev14 (x04' ⊗ x01) ((x12 ⊗ x24) ⊗ triangle x24' x23 x34) ⊗≫ s ⊗≫ 𝟙 _ := by
        simp [g, s, tetraNeg, tetra, split, merge, insert,
          N.β_tensor_right (triangle x02' x01 x12) h012 x24 (triangle x24' x23 x34)]
        monoidal
    _ = 𝟙 _ ⊗≫ x04' ◁ N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ triangle x13' x12 x23 ⊗≫
          ((x04' ⊗ x01) ◁ g ≫ split cv14 (x04' ⊗ x01) ((x12 ⊗ x24) ⊗ triangle x24' x23 x34)) ⊗≫
          merge ev14 (x04' ⊗ x01) ((x12 ⊗ x24) ⊗ triangle x24' x23 x34) ⊗≫ s ⊗≫ 𝟙 _ := by
        rw [split_natural_right]
    _ = 𝟙 _ ⊗≫ x04' ◁ (𝟙 (((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ x13))) ⊗ (x13' ⊗ (x12 ⊗ x23))) ⊗≫
            N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ triangle x13' x12 x23 ⊗≫
            x01 ◁ N.uninsert ev13 (x12 ⊗ x23) x34 h123 ⊗≫ 𝟙 ((x01 ⊗ (x12 ⊗ x23)) ⊗ x34)) ⊗≫
          (x04' ⊗ (x01 ⊗ x12)) ◁ c ⊗≫
          (x04' ⊗ x01) ◁ (cv14 ≫ ev14) ▷ ((x12 ⊗ x24) ⊗ triangle x24' x23 x34) ⊗≫ s ⊗≫
          𝟙 _ := by
        simp [g, c, merge, split]; monoidal
    _ = d • (𝟙 _ ⊗≫ x04' ◁ (𝟙 (((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ x13))) ⊗ (x13' ⊗ (x12 ⊗ x23))) ⊗≫
            (x03 ⊗ x34) ◁ merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
            N.uninsert ev03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫ 𝟙 ((x01 ⊗ (x12 ⊗ x23)) ⊗ x34)) ⊗≫
          x04' ◁ ((x01 ⊗ x12) ◁ c ≫
            N.insert cv02 (x01 ⊗ x12) (x24 ⊗ triangle x24' x23 x34) h012) ⊗≫ 𝟙 _) := by
        rw [key, hd]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
        congr 1
        simp [s]; monoidal
    _ = d • (𝟙 _ ⊗≫ triangle x04' x03 x34 ◁
            (𝟙 (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ⊗≫
              merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫ 𝟙 (x03' ⊗ ((x01 ⊗ x12) ⊗ x23))) ⊗≫
          x04' ◁ (𝟙 ((x03 ⊗ x34) ⊗ (x03' ⊗ ((x01 ⊗ x12) ⊗ x23))) ⊗≫
            N.uninsert ev03 ((x01 ⊗ x12) ⊗ x23) x34 hU' ⊗≫
            N.insert cv02 (x01 ⊗ x12) (x23 ⊗ x34) h012 ⊗≫
            𝟙 ((x02 ⊗ (x23 ⊗ x34)) ⊗ (x02' ⊗ (x01 ⊗ x12)))) ⊗≫
          x04' ◁ ((x02 ◁ c) ▷ triangle x02' x01 x12) ⊗≫ 𝟙 _) := by
        rw [N.insert_natural_right]
        congr 1
        simp [uninsert, hU'']; monoidal
    _ = _ := by
        rw [comm]
        congr 1
        simp [tetra, tetraNeg, split, c, merge]; monoidal

attribute [local instance] CategoryTheory.Linear.opLinear
  TensorCat.BoxOp.monoidalPreadditive_op TensorCat.BoxOp.monoidalLinear_op

/-- **The coupons of the move `{1, 4}`, all signs changed.** -/
theorem moveOneFour_eq_opposite {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C) (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (h023 : N.mem (triangle x03' x02 x23)) (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)))
    {d : k} (hd : cv14 ≫ ev14 = d • 𝟙 (𝟙_ C)) :
    triangle x04' x02 x24 ◁
          (N.β (triangle x02' x01 x12) h012 (triangle x24' x23 x34)).inv ≫
        (α_ _ _ _).inv ≫ N.tetraNeg x04' x01 x12 x24 ev02 cv14 h012 ▷ triangle x24' x23 x34 ≫
        (α_ _ _ _).hom ≫ triangle x04' x01 x14 ◁ N.tetra x14' x12 x23 x34 ev24 cv13 h123 ≫
        (α_ _ _ _).inv ≫ N.tetra x04' x01 x13 x34 ev14 cv03 h013 ▷ triangle x13' x12 x23 ≫
        (α_ _ _ _).hom =
      d • ((α_ _ _ _).inv ≫ N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷ triangle x02' x01 x12 ≫
        (α_ _ _ _).hom ≫ triangle x04' x03 x34 ◁ N.tetraNeg x03' x01 x12 x23 ev02 cv13 h012) := by
  have h := congrArg Quiver.Hom.unop (N.op.moveOneFour_eq (k := k) (x01 := op x01) (x02 := op x02)
    (x02' := op x02') (x03 := op x03) (x03' := op x03') (x04' := op x04') (x12 := op x12)
    (x13 := op x13) (x13' := op x13') (x14 := op x14) (x14' := op x14') (x23 := op x23)
    (x24 := op x24) (x24' := op x24') (x34 := op x34)
    ev02.op cv03.op cv13.op ev14.op cv14.op ev24.op h012 h013 h023 h123 hU hU'
    (d := d) (Quiver.Hom.unop_inj hd))
  refine (?_ : _ = _).trans (h.trans ?_)
  · simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
      unop_inv_associator, tetra_op, tetraNeg_op, Category.assoc]
    rfl
  · change d • Quiver.Hom.unop _ = _
    congr 1
    simp only [opEquiv, unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
      unop_inv_associator, tetra_op, tetraNeg_op,
      Category.assoc]
    rfl

end DefectTQFT.NeutralBraiding

end
