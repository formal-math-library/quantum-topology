import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveZeroOne

/-!
# The coupons of the move between the tetrahedra missing `3`, `4` and those missing `0`, `1`, `2`

The tetrahedra `0123`, `0124` meet in the face `012`; the strand of the face `023` is bent down
between them.  The three others go round in a cycle, and the strand of the face `234` is closed
round at the right.

* `DefectTQFT.NeutralBraiding.moveThreeFour_eq`: the identity.
* `DefectTQFT.NeutralBraiding.moveThreeFour_eq_opposite`: the identity with all signs changed.
-/

open CategoryTheory MonoidalCategory Opposite

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- The partial trace on the right with respect to a pair `P`, `P'`. -/
def rightLoop {P P' V V' : C} (cv : 𝟙_ C ⟶ P ⊗ P') (ev : P ⊗ P' ⟶ 𝟙_ C)
    (f : V ⊗ P ⟶ V' ⊗ P) : V ⟶ V' :=
  𝟙 _ ⊗≫ V ◁ cv ⊗≫ f ▷ P' ⊗≫ V' ◁ ev ⊗≫ 𝟙 _

/-- The partial trace on the right is natural in what is not closed up. -/
theorem rightLoop_natural {P P' V₀ V V' V₁ : C} (cv : 𝟙_ C ⟶ P ⊗ P') (ev : P ⊗ P' ⟶ 𝟙_ C)
    (a : V₀ ⟶ V) (f : V ⊗ P ⟶ V' ⊗ P) (b : V' ⟶ V₁) :
    rightLoop cv ev (a ▷ P ≫ f ≫ b ▷ P) = a ≫ rightLoop cv ev f ≫ b := by
  calc rightLoop cv ev (a ▷ P ≫ f ≫ b ▷ P)
      = 𝟙 _ ⊗≫ (V₀ ◁ cv ≫ a ▷ (P ⊗ P')) ⊗≫ f ▷ P' ⊗≫
          (b ▷ (P ⊗ P') ≫ V₁ ◁ ev) ⊗≫ 𝟙 _ := by simp [rightLoop]; monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ 𝟙_ C ≫ V ◁ cv) ⊗≫ f ▷ P' ⊗≫
          (V' ◁ ev ≫ b ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange, whisker_exchange]
    _ = _ := by simp [rightLoop]; monoidal

/-- The partial trace on the right passes what stands on the left. -/
theorem rightLoop_whiskerLeft {P P' V V' : C} (cv : 𝟙_ C ⟶ P ⊗ P') (ev : P ⊗ P' ⟶ 𝟙_ C)
    (f : V ⊗ P ⟶ V' ⊗ P) (X : C) :
    rightLoop cv ev ((α_ X V P).hom ≫ X ◁ f ≫ (α_ X V' P).inv) = X ◁ rightLoop cv ev f := by
  simp [rightLoop]; monoidal

/-- The coevaluation for the product `a ⊗ (b ⊗ c)`, on its right. -/
def coevThreeRight {a a' b b' c c' : C} (cva : 𝟙_ C ⟶ a ⊗ a') (cvb : 𝟙_ C ⟶ b ⊗ b')
    (cvc : 𝟙_ C ⟶ c ⊗ c') : 𝟙_ C ⟶ triangle a b c ⊗ ((c' ⊗ b') ⊗ a') :=
  cva ⊗≫ a ◁ cvb ▷ a' ⊗≫ (a ⊗ b) ◁ cvc ▷ (b' ⊗ a') ⊗≫ 𝟙 _

/-- The evaluation for the product `a ⊗ (b ⊗ c)`, on its right. -/
def evThreeRight {a a' b b' c c' : C} (eva : a ⊗ a' ⟶ 𝟙_ C) (evb : b ⊗ b' ⟶ 𝟙_ C)
    (evc : c ⊗ c' ⟶ 𝟙_ C) : triangle a b c ⊗ ((c' ⊗ b') ⊗ a') ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ (a ⊗ b) ◁ evc ▷ (b' ⊗ a') ⊗≫ a ◁ evb ▷ a' ⊗≫ eva

/-- The loop of the last factor of a closed product that is not touched comes out as a scalar. -/
theorem rightLoop_three {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {a a' b b' c c' V V' : C}
    (cva : 𝟙_ C ⟶ a ⊗ a') (eva : a ⊗ a' ⟶ 𝟙_ C) (cvb : 𝟙_ C ⟶ b ⊗ b') (evb : b ⊗ b' ⟶ 𝟙_ C)
    (cvc : 𝟙_ C ⟶ c ⊗ c') (evc : c ⊗ c' ⟶ 𝟙_ C) (f : V ⊗ (a ⊗ b) ⟶ V' ⊗ (a ⊗ b)) {d : k}
    (hd : cvc ≫ evc = d • 𝟙 (𝟙_ C)) :
    rightLoop (coevThreeRight cva cvb cvc) (evThreeRight eva evb evc)
        (𝟙 (V ⊗ triangle a b c) ⊗≫ f ▷ c ⊗≫ 𝟙 (V' ⊗ triangle a b c)) =
      d • rightLoop (cva ⊗≫ a ◁ cvb ▷ a' ⊗≫ 𝟙 ((a ⊗ b) ⊗ (b' ⊗ a')))
        (𝟙 ((a ⊗ b) ⊗ (b' ⊗ a')) ⊗≫ a ◁ evb ▷ a' ⊗≫ eva) f := by
  calc _ = 𝟙 _ ⊗≫ V ◁ cva ⊗≫ (V ⊗ a) ◁ cvb ▷ a' ⊗≫
          ((V ⊗ (a ⊗ b)) ◁ cvc ≫ f ▷ (c ⊗ c')) ▷ (b' ⊗ a') ⊗≫
          (V' ⊗ (a ⊗ b)) ◁ evc ▷ (b' ⊗ a') ⊗≫ (V' ⊗ a) ◁ evb ▷ a' ⊗≫ V' ◁ eva ⊗≫ 𝟙 _ := by
        simp [rightLoop, coevThreeRight, evThreeRight]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ cva ⊗≫ (V ⊗ a) ◁ cvb ▷ a' ⊗≫ f ▷ (b' ⊗ a') ⊗≫
          (V' ⊗ (a ⊗ b)) ◁ (cvc ≫ evc) ▷ (b' ⊗ a') ⊗≫
          (V' ⊗ a) ◁ evb ▷ a' ⊗≫ V' ◁ eva ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [hd]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
        congr 1
        simp [rightLoop]; monoidal

/-- The pair `x'`, `x` beside a new loop of `x`: the neutral pair is moved back across the return
`x'` of the loop, and both pairs are evaluated. -/
def swingEval {x x' : C} (cv : 𝟙_ C ⟶ x ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C)
    (h : N.mem (x' ⊗ x)) : x' ⊗ x ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ cv ▷ (x' ⊗ x) ⊗≫ x ◁ (N.β (x' ⊗ x) h x').inv ⊗≫ ev ▷ (x ⊗ x') ⊗≫ ev

/-- A member beside the pair may be taken out of the swung loop. -/
theorem swing_middle {x x' W : C} (hW : N.mem W) (hE : N.mem (x' ⊗ x))
    (hQ : N.mem (x' ⊗ (W ⊗ x))) (cv : 𝟙_ C ⟶ x ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C) :
    𝟙 (x' ⊗ (W ⊗ x)) ⊗≫ cv ▷ (x' ⊗ (W ⊗ x)) ⊗≫ x ◁ (N.β (x' ⊗ (W ⊗ x)) hQ x').inv ⊗≫
        ev ▷ ((W ⊗ x) ⊗ x') ⊗≫ W ◁ ev ⊗≫ 𝟙 W =
      (x' ◁ (N.β W hW x).hom ≫ (α_ x' x W).inv ≫ N.swingEval cv ev hE ▷ W ≫ (λ_ W).hom) := by
  have hR : N.mem ((x' ⊗ x) ⊗ W) := N.tensor_mem hE hW
  let f : (x' ⊗ x) ⊗ W ⟶ x' ⊗ (W ⊗ x) := (α_ x' x W).hom ≫ x' ◁ (N.β W hW x).inv
  let f' : x' ⊗ (W ⊗ x) ⟶ (x' ⊗ x) ⊗ W := x' ◁ (N.β W hW x).hom ≫ (α_ x' x W).inv
  have hff : f' ≫ f = 𝟙 _ := by simp [f, f']
  have hn : x' ◁ f ≫ (N.β (x' ⊗ (W ⊗ x)) hQ x').inv =
      (N.β ((x' ⊗ x) ⊗ W) hR x').inv ≫ f ▷ x' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left hR hQ f x').symm
  have hinv : (N.β ((x' ⊗ x) ⊗ W) hR x').inv = (α_ _ _ _).inv ≫
      (N.β (x' ⊗ x) hE x').inv ▷ W ≫ (α_ _ _ _).hom ≫
      (x' ⊗ x) ◁ (N.β W hW x').inv ≫ (α_ _ _ _).inv := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_left (x' ⊗ x) W hE hW hR x']
    simp
  have hev : 𝟙 ((x ⊗ x') ⊗ W) ⊗≫ ev ▷ W ⊗≫ 𝟙 W =
      (𝟙 ((x ⊗ x') ⊗ W) ⊗≫ x ◁ (N.β W hW x').inv ⊗≫ (N.β W hW x).inv ▷ x' ⊗≫
        W ◁ ev ⊗≫ 𝟙 W) := by
    have h := congrArg (fun t => (α_ x x' W).hom ≫ x ◁ (N.β W hW x').inv ≫ t)
      (N.β_ev ev W hW)
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc] at h
    refine (?_ : _ = _).trans (h.trans ?_) <;> monoidal
  calc _ = 𝟙 _ ⊗≫ cv ▷ (x' ⊗ (W ⊗ x)) ⊗≫
          ((x ⊗ x') ◁ (f' ≫ f) ≫ 𝟙 ((x ⊗ x') ⊗ (x' ⊗ (W ⊗ x)))) ⊗≫
          x ◁ (N.β (x' ⊗ (W ⊗ x)) hQ x').inv ⊗≫
          ev ▷ ((W ⊗ x) ⊗ x') ⊗≫ W ◁ ev ⊗≫ 𝟙 _ := by
        rw [hff]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ (x' ⊗ (W ⊗ x)) ≫ (x ⊗ x') ◁ f') ⊗≫
          x ◁ (x' ◁ f ≫ (N.β (x' ⊗ (W ⊗ x)) hQ x').inv) ⊗≫
          ev ▷ ((W ⊗ x) ⊗ x') ⊗≫ W ◁ ev ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f' ⊗≫ cv ▷ ((x' ⊗ x) ⊗ W) ⊗≫ x ◁ (N.β (x' ⊗ x) hE x').inv ▷ W ⊗≫
          (x ⊗ (x' ⊗ x)) ◁ (N.β W hW x').inv ⊗≫
          ((x ⊗ x') ◁ ((N.β W hW x).inv ▷ x') ≫ ev ▷ ((W ⊗ x) ⊗ x')) ⊗≫
          W ◁ ev ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, hn, hinv]; simp [f]; monoidal
    _ = 𝟙 _ ⊗≫ f' ⊗≫ cv ▷ ((x' ⊗ x) ⊗ W) ⊗≫ x ◁ (N.β (x' ⊗ x) hE x').inv ▷ W ⊗≫
          ((x ⊗ x') ◁ (x ◁ (N.β W hW x').inv) ≫ ev ▷ (x ⊗ (W ⊗ x'))) ⊗≫
          (N.β W hW x).inv ▷ x' ⊗≫ W ◁ ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f' ⊗≫ cv ▷ ((x' ⊗ x) ⊗ W) ⊗≫ x ◁ (N.β (x' ⊗ x) hE x').inv ▷ W ⊗≫
          ev ▷ ((x ⊗ x') ⊗ W) ⊗≫
          (𝟙 ((x ⊗ x') ⊗ W) ⊗≫ x ◁ (N.β W hW x').inv ⊗≫ (N.β W hW x).inv ▷ x' ⊗≫
            W ◁ ev ⊗≫ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [← hev]; simp [swingEval, f']; monoidal

variable {x01 x02 x02' x03 x03' x04' x12 x13 x13' x14 x14' x23 x23' x24 x24' x34 x34'' D : C}

/-- The two negative coupons `0134`, `1234`: their common edge evaluated, then `34` moved over,
then the two cups. -/
theorem tetraNeg_tetraNeg (x04' : C) (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (cv24 : 𝟙_ C ⟶ x24 ⊗ x24')
    (h013 : N.mem (triangle x03' x01 x13)) (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) :
    (α_ (triangle x04' x03 x34) (triangle x03' x01 x13) (triangle x13' x12 x23)).inv ≫
        N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫ (α_ _ _ _).hom ≫
        triangle x04' x01 x14 ◁ N.tetraNeg x14' x12 x23 x34 ev13 cv24 h123 =
      triangle x04' x03 x34 ◁ (𝟙 (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ⊗≫
          merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫ 𝟙 (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) ⊗≫
        x04' ◁ N.uninsert ev03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
        (x04' ⊗ (x01 ⊗ x12)) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫
        (x04' ⊗ x01) ◁ cv14 ▷ ((x12 ⊗ x24) ⊗ triangle x24' x23 x34) ⊗≫ 𝟙 _ := by
  have key := N.uninsert_uninsert ev13 ev03 x01 (x12 ⊗ x23) x34 h123 h013 hU
  let g' : (x13 ⊗ x34) ⊗ triangle x13' x12 x23 ⟶ (x12 ⊗ x24) ⊗ triangle x24' x23 x34 :=
    N.uninsert ev13 (x12 ⊗ x23) x34 h123 ≫ (α_ x12 x23 x34).hom ≫ 𝟙 _ ⊗≫
      split cv24 x12 (x23 ⊗ x34) ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ x04' ◁ N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ triangle x13' x12 x23 ⊗≫
          (split cv14 (x04' ⊗ x01) ((x13 ⊗ x34) ⊗ triangle x13' x12 x23) ≫
            ((x04' ⊗ x01) ⊗ x14) ◁ (x14' ◁ g')) ⊗≫ 𝟙 _ := by
        simp [g', tetraNeg, split]; monoidal
    _ = 𝟙 _ ⊗≫ x04' ◁ N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ triangle x13' x12 x23 ⊗≫
          ((x04' ⊗ x01) ◁ g' ≫
            split cv14 (x04' ⊗ x01) ((x12 ⊗ x24) ⊗ triangle x24' x23 x34)) ⊗≫ 𝟙 _ := by
        rw [split_natural_right]
    _ = 𝟙 _ ⊗≫ x04' ◁ (𝟙 (((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ x13))) ⊗ (x13' ⊗ (x12 ⊗ x23))) ⊗≫
          N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ (x13' ⊗ (x12 ⊗ x23)) ⊗≫
          x01 ◁ N.uninsert ev13 (x12 ⊗ x23) x34 h123 ⊗≫ 𝟙 ((x01 ⊗ (x12 ⊗ x23)) ⊗ x34)) ⊗≫
        (x04' ⊗ (x01 ⊗ x12)) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫
        (x04' ⊗ x01) ◁ cv14 ▷ ((x12 ⊗ x24) ⊗ triangle x24' x23 x34) ⊗≫ 𝟙 _ := by
        simp [g', split]; monoidal
    _ = _ := by rw [key]; simp [merge]; monoidal

/-- The cup and cap round a crossing strand, with a member evaluated between them, are that
member moved back across the strand. -/
theorem insert_evaluate_uninsert {e e' U V Y : C} (h1 : N.mem (𝟙_ C)) (cv : 𝟙_ C ⟶ e ⊗ e')
    (ev : e ⊗ e' ⟶ 𝟙_ C) (hD : N.mem D) (hT : N.mem (e' ⊗ U)) (hV : N.mem (e' ⊗ V))
    (hQ : N.mem (D ⊗ (e' ⊗ V))) (evR : (e' ⊗ U) ⊗ D ⟶ 𝟙_ C) :
    (𝟙 ((U ⊗ Y) ⊗ (D ⊗ (e' ⊗ V))) ⊗≫ N.insert cv U Y hT ▷ (D ⊗ (e' ⊗ V)) ⊗≫
        (e ⊗ Y) ◁ evR ▷ (e' ⊗ V) ⊗≫ N.uninsert ev V Y hV ⊗≫ 𝟙 (V ⊗ Y)) =
      (𝟙 ((U ⊗ Y) ⊗ (D ⊗ (e' ⊗ V))) ⊗≫ U ◁ (N.β (D ⊗ (e' ⊗ V)) hQ Y).inv ⊗≫
        (𝟙 (U ⊗ (D ⊗ (e' ⊗ V))) ⊗≫ (𝟙 (U ⊗ (D ⊗ e')) ⊗≫ cv ▷ (U ⊗ (D ⊗ e')) ⊗≫
          e ◁ evR ▷ e' ⊗≫ ev) ▷ V ⊗≫ 𝟙 V) ▷ Y ⊗≫ 𝟙 (V ⊗ Y)) := by
  have hinv : (N.β (D ⊗ (e' ⊗ V)) hQ Y).inv = (α_ _ _ _).inv ≫
      (N.β D hD Y).inv ▷ (e' ⊗ V) ≫ (α_ _ _ _).hom ≫
      D ◁ (N.β (e' ⊗ V) hV Y).inv ≫ (α_ _ _ _).inv := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_left D (e' ⊗ V) hD hV hQ Y]
    simp
  calc _ = 𝟙 _ ⊗≫ cv ▷ ((U ⊗ Y) ⊗ (D ⊗ (e' ⊗ V))) ⊗≫
          e ◁ ((N.β (e' ⊗ U) hT Y).hom ▷ D ≫ (α_ _ _ _).hom ≫
            Y ◁ evR ≫ (ρ_ Y).hom) ▷ (e' ⊗ V) ⊗≫
          e ◁ (N.β (e' ⊗ V) hV Y).inv ⊗≫ ev ▷ (V ⊗ Y) ⊗≫ 𝟙 _ := by
        simp [insert, uninsert]; monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ ((U ⊗ Y) ⊗ (D ⊗ (e' ⊗ V))) ⊗≫
          e ◁ ((e' ⊗ U) ◁ (N.β D hD Y).inv) ▷ (e' ⊗ V) ⊗≫
          e ◁ (evR ▷ (Y ⊗ (e' ⊗ V)) ≫ 𝟙_ C ◁ (N.β (e' ⊗ V) hV Y).inv) ⊗≫
          ev ▷ (V ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [N.β_turn h1 hT hD evR Y]; monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ ((U ⊗ Y) ⊗ (D ⊗ (e' ⊗ V))) ⊗≫
          e ◁ ((e' ⊗ U) ◁ (N.β D hD Y).inv) ▷ (e' ⊗ V) ⊗≫
          e ◁ (((e' ⊗ U) ⊗ D) ◁ (N.β (e' ⊗ V) hV Y).inv ≫ evR ▷ ((e' ⊗ V) ⊗ Y)) ⊗≫
          ev ▷ (V ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (cv ▷ (U ⊗ (Y ⊗ (D ⊗ (e' ⊗ V)))) ≫
          (e ⊗ e') ◁ (U ◁ (N.β (D ⊗ (e' ⊗ V)) hQ Y).inv)) ⊗≫
          e ◁ evR ▷ ((e' ⊗ V) ⊗ Y) ⊗≫ ev ▷ (V ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [hinv]; simp; monoidal
    _ = _ := by rw [← whisker_exchange]; simp; monoidal

/-- The strand closed through a pair is straightened. -/
theorem rightLoop_straighten {a b c y y' z z' Q : C} (hQ : N.mem Q) (cv23 : 𝟙_ C ⟶ y ⊗ y')
    (ev23 : y ⊗ y' ⟶ 𝟙_ C) (cv24 : 𝟙_ C ⟶ z ⊗ z') (ev24 : z ⊗ z' ⟶ 𝟙_ C)
    (cvL24 : 𝟙_ C ⟶ z' ⊗ z) (evL24 : z' ⊗ z ⟶ 𝟙_ C)
    (z24 : (𝟙 z ⊗≫ z ◁ cvL24 ⊗≫ ev24 ▷ z ⊗≫ 𝟙 z) = 𝟙 z)
    (z24' : (𝟙 z ⊗≫ cv24 ▷ z ⊗≫ z ◁ evL24 ⊗≫ 𝟙 z) = 𝟙 z)
    (G : (a ⊗ y) ⊗ Q ⟶ b ⊗ (c ⊗ y)) :
    rightLoop (cvL24 ⊗≫ z' ◁ cv23 ▷ z ⊗≫ 𝟙 ((z' ⊗ y) ⊗ (y' ⊗ z)))
        (𝟙 ((z' ⊗ y) ⊗ (y' ⊗ z)) ⊗≫ z' ◁ ev23 ▷ z ⊗≫ evL24)
        (𝟙 (((a ⊗ z) ⊗ Q) ⊗ (z' ⊗ y)) ⊗≫ (a ⊗ z) ◁ (N.β Q hQ (z' ⊗ y)).hom ⊗≫
          a ◁ ev24 ▷ (y ⊗ Q) ⊗≫ G ⊗≫ (b ⊗ c) ◁ cv24 ▷ y ⊗≫
          𝟙 ((b ⊗ (c ⊗ z)) ⊗ (z' ⊗ y))) =
      (α_ a z Q).hom ≫ a ◁ (N.β Q hQ z).inv ≫ (α_ a Q z).inv ≫
        (𝟙 (a ⊗ Q) ⊗≫ a ◁ (cv23 ▷ Q ≫ (α_ y y' Q).hom ≫ y ◁ (N.β Q hQ y').inv) ⊗≫
          G ▷ y' ⊗≫ (b ⊗ c) ◁ ev23 ⊗≫ 𝟙 (b ⊗ c)) ▷ z ≫ (α_ b c z).hom := by
  let cV : 𝟙_ C ⟶ (z' ⊗ y) ⊗ (y' ⊗ z) := cvL24 ⊗≫ z' ◁ cv23 ▷ z ⊗≫ 𝟙 _
  let eV : (z' ⊗ y) ⊗ (y' ⊗ z) ⟶ 𝟙_ C := 𝟙 _ ⊗≫ z' ◁ ev23 ▷ z ⊗≫ evL24
  have hinv : (N.β Q hQ (y' ⊗ z)).inv = (α_ _ _ _).hom ≫
      y' ◁ (N.β Q hQ z).inv ≫ (α_ _ _ _).inv ≫ (N.β Q hQ y').inv ▷ z ≫
      (α_ _ _ _).hom := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_right Q hQ y' z]
    simp
  calc _ = 𝟙 _ ⊗≫ (a ⊗ z) ◁ ((ρ_ Q).inv ≫ Q ◁ cV ≫ (α_ _ _ _).inv ≫
            (N.β Q hQ (z' ⊗ y)).hom ▷ (y' ⊗ z) ≫ (α_ _ _ _).hom) ⊗≫
          a ◁ ev24 ▷ ((y ⊗ Q) ⊗ (y' ⊗ z)) ⊗≫ G ▷ (y' ⊗ z) ⊗≫
          (b ⊗ c) ◁ cv24 ▷ (y ⊗ (y' ⊗ z)) ⊗≫ (b ⊗ (c ⊗ z)) ◁ eV ⊗≫ 𝟙 _ := by
        simp [rightLoop, cV, eV]; monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ z) ◁ cV ▷ Q ⊗≫
          ((a ⊗ (z ⊗ z')) ◁ (y ◁ (N.β Q hQ (y' ⊗ z)).inv) ≫
            (a ◁ ev24) ▷ (y ⊗ (Q ⊗ (y' ⊗ z)))) ⊗≫
          G ▷ (y' ⊗ z) ⊗≫
          ((b ⊗ c) ◁ (cv24 ▷ ((y ⊗ y') ⊗ z) ≫ (z ⊗ z') ◁ (ev23 ▷ z))) ⊗≫
          ((b ⊗ c) ⊗ z) ◁ evL24 ⊗≫ 𝟙 _ := by
        rw [N.β_coev cV Q hQ]; simp [eV]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ ((z ◁ cvL24) ▷ Q) ⊗≫
          a ◁ ((z ⊗ z') ◁ (cv23 ▷ (z ⊗ Q)) ≫
            ev24 ▷ ((y ⊗ y') ⊗ (z ⊗ Q))) ⊗≫
          (a ⊗ y) ◁ (N.β Q hQ (y' ⊗ z)).inv ⊗≫
          G ▷ (y' ⊗ z) ⊗≫ (b ⊗ c) ◁ ev23 ▷ z ⊗≫
          (b ⊗ c) ◁ (𝟙 z ⊗≫ cv24 ▷ z ⊗≫ z ◁ evL24 ⊗≫ 𝟙 z) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange cv24]
        simp [cV]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (𝟙 z ⊗≫ z ◁ cvL24 ⊗≫ ev24 ▷ z ⊗≫ 𝟙 z) ▷ Q ⊗≫
          a ◁ (cv23 ▷ (z ⊗ Q) ≫ (y ⊗ y') ◁ (N.β Q hQ z).inv) ⊗≫
          (a ⊗ y) ◁ (N.β Q hQ y').inv ▷ z ⊗≫
          G ▷ (y' ⊗ z) ⊗≫ (b ⊗ c) ◁ ev23 ▷ z ⊗≫ 𝟙 _ := by
        rw [z24', whisker_exchange, hinv]; monoidal
    _ = _ := by rw [z24, ← whisker_exchange]; monoidal

/-- The strand of `23` swung round the evaluated pair gives the middle of the positive `0123`. -/
theorem loop_swing (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C)
    (evL02 : x02' ⊗ x02 ⟶ 𝟙_ C) (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C)
    (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (evL23 : x23' ⊗ x23 ⟶ 𝟙_ C)
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ evL02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (evR : triangle x03' x02 x23 ⊗ D ⟶ 𝟙_ C) (evL : D ⊗ triangle x03' x02 x23 ⟶ 𝟙_ C)
    (κ : D ⊗ x03' ⟶ x23' ⊗ x02')
    (hκR : (𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫ cv03 ▷ ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫
        x03 ◁ evR ▷ x03' ⊗≫ ev03) =
      (𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫ (x02 ⊗ x23) ◁ κ ⊗≫ x02 ◁ ev23 ▷ x02' ⊗≫ ev02))
    (hκL : (α_ D x03' (x02 ⊗ x23)).hom ≫ evL =
      (κ ▷ (x02 ⊗ x23) ⊗≫ x23' ◁ evL02 ▷ x23 ⊗≫ evL23))
    (h012 : N.mem (triangle x02' x01 x12)) (hQ' : N.mem (D ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))))
    (hE : N.mem (x23' ⊗ x23)) (hQ : N.mem (x23' ⊗ (triangle x02' x01 x12 ⊗ x23)))
    (hswing : N.swingEval cv23 ev23 hE = evL23) :
    (𝟙 (x02 ⊗ (D ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23))))) ⊗≫
        x02 ◁ (cv23 ▷ (D ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) ≫ (α_ x23 x23' _).hom ≫
          x23 ◁ (N.β (D ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) hQ' x23').inv) ⊗≫
        (𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23))))) ⊗≫
          (𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫ cv03 ▷ ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫
            x03 ◁ evR ▷ x03' ⊗≫ ev03) ▷ (x01 ⊗ (x12 ⊗ x23)) ⊗≫
          𝟙 (x01 ⊗ (x12 ⊗ x23))) ▷ x23' ⊗≫
        (x01 ⊗ x12) ◁ ev23 ⊗≫ 𝟙 (x01 ⊗ x12)) =
      x02 ◁ (𝟙 (D ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) ⊗≫
          D ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫
          evL ▷ triangle x02' x01 x12 ⊗≫ 𝟙 (triangle x02' x01 x12)) ⊗≫
        ev02 ▷ (x01 ⊗ x12) ⊗≫ 𝟙 (x01 ⊗ x12) := by
  let U3 := x01 ⊗ (x12 ⊗ x23)
  let P' := x03' ⊗ U3
  let Q' := D ⊗ P'
  let U := x01 ⊗ x12
  let W := triangle x02' x01 x12
  let kQ : Q' ⟶ x23' ⊗ (W ⊗ x23) := 𝟙 _ ⊗≫ κ ▷ (U ⊗ x23) ⊗≫ 𝟙 _
  have hΩ : (𝟙 Q' ⊗≫ D ◁ (x03' ◁ N.insert cv02 U x23 h012) ⊗≫ evL ▷ W ⊗≫ 𝟙 W) =
      kQ ≫ x23' ◁ (N.β W h012 x23).hom ≫ (α_ x23' x23 W).inv ≫ evL23 ▷ W ≫ (λ_ W).hom := by
    calc _ = 𝟙 _ ⊗≫ (D ⊗ x03') ◁ (cv02 ▷ (U ⊗ x23) ⊗≫ x02 ◁ (N.β W h012 x23).hom) ⊗≫
            ((α_ D x03' (x02 ⊗ x23)).hom ≫ evL) ▷ W ⊗≫ 𝟙 _ := by
          simp [insert, Q', P', U3, U, W]; monoidal
      _ = 𝟙 _ ⊗≫ ((D ⊗ x03') ◁ (cv02 ▷ (U ⊗ x23) ⊗≫ x02 ◁ (N.β W h012 x23).hom ⊗≫
              𝟙 ((x02 ⊗ x23) ⊗ W)) ≫ κ ▷ ((x02 ⊗ x23) ⊗ W)) ⊗≫
            x23' ◁ evL02 ▷ (x23 ⊗ W) ⊗≫ evL23 ▷ W ⊗≫ 𝟙 _ := by
          rw [hκL]; monoidal
      _ = 𝟙 _ ⊗≫ κ ▷ (U ⊗ x23) ⊗≫ (x23' ⊗ x02') ◁ cv02 ▷ (U ⊗ x23) ⊗≫
            x23' ◁ ((x02' ⊗ x02) ◁ (N.β W h012 x23).hom ≫ evL02 ▷ (x23 ⊗ W)) ⊗≫
            evL23 ▷ W ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp [U, W]; monoidal
      _ = 𝟙 _ ⊗≫ κ ▷ (U ⊗ x23) ⊗≫
            x23' ◁ (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ evL02 ▷ x02' ⊗≫ 𝟙 x02') ▷ (U ⊗ x23) ⊗≫
            x23' ◁ (N.β W h012 x23).hom ⊗≫ evL23 ▷ W ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp [U, W]; monoidal
      _ = _ := by rw [z02]; simp [kQ, U, W]; monoidal
  show _ = x02 ◁ (𝟙 Q' ⊗≫ D ◁ (x03' ◁ N.insert cv02 U x23 h012) ⊗≫ evL ▷ W ⊗≫ 𝟙 W) ⊗≫
      ev02 ▷ U ⊗≫ 𝟙 U
  have hn : x23' ◁ kQ ≫ (N.β (x23' ⊗ (W ⊗ x23)) hQ x23').inv =
      (N.β Q' hQ' x23').inv ≫ kQ ▷ x23' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left hQ' hQ kQ x23').symm
  rw [hΩ, ← hswing, ← N.swing_middle h012 hE hQ cv23 ev23]
  calc _ = 𝟙 _ ⊗≫ x02 ◁ cv23 ▷ Q' ⊗≫ (x02 ⊗ x23) ◁ (N.β Q' hQ' x23').inv ⊗≫
          (𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫ cv03 ▷ ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫
            x03 ◁ evR ▷ x03' ⊗≫ ev03) ▷ (U3 ⊗ x23') ⊗≫ U ◁ ev23 ⊗≫ 𝟙 _ := by
        simp [Q', P', U3, U]; monoidal
    _ = 𝟙 _ ⊗≫ x02 ◁ cv23 ▷ Q' ⊗≫
          (x02 ⊗ x23) ◁ ((N.β Q' hQ' x23').inv ≫ kQ ▷ x23') ⊗≫
          x02 ◁ ev23 ▷ ((W ⊗ x23) ⊗ x23') ⊗≫
          (ev02 ▷ (U ⊗ (x23 ⊗ x23')) ≫ 𝟙_ C ◁ (U ◁ ev23)) ⊗≫ 𝟙 _ := by
        rw [hκR]; simp [kQ, Q', P', U3, U, W]; monoidal
    _ = 𝟙 _ ⊗≫ x02 ◁ (cv23 ▷ Q' ≫ (x23 ⊗ x23') ◁ kQ) ⊗≫
          (x02 ⊗ x23) ◁ (N.β (x23' ⊗ (W ⊗ x23)) hQ x23').inv ⊗≫
          x02 ◁ ev23 ▷ ((W ⊗ x23) ⊗ x23') ⊗≫
          ((x02 ⊗ x02') ◁ (U ◁ ev23) ≫ ev02 ▷ (U ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
        rw [← hn, ← whisker_exchange ev02]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp [W, U]; monoidal

/-- **The coupons of the move `{3, 4}`.**  The positive `0234` and the negative `0134`, `1234`,
with the strand of `234` closed, have the value of the positive `0123` followed by the negative
`0124`, times the loop of the edge `34`. -/
theorem moveThreeFour_eq {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (h1 : N.mem (𝟙_ C))
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (evL02 : x02' ⊗ x02 ⟶ 𝟙_ C)
    (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C)
    (evL23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (cvL24 : 𝟙_ C ⟶ x24' ⊗ x24) (evL24 : x24' ⊗ x24 ⟶ 𝟙_ C)
    (cv34 : 𝟙_ C ⟶ x34 ⊗ x34'') (ev34 : x34 ⊗ x34'' ⟶ 𝟙_ C)
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ evL02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z24 : (𝟙 x24 ⊗≫ x24 ◁ cvL24 ⊗≫ ev24 ▷ x24 ⊗≫ 𝟙 x24) = 𝟙 x24)
    (z24' : (𝟙 x24 ⊗≫ cv24 ▷ x24 ⊗≫ x24 ◁ evL24 ⊗≫ 𝟙 x24) = 𝟙 x24)
    (evR : triangle x03' x02 x23 ⊗ D ⟶ 𝟙_ C) (evL : D ⊗ triangle x03' x02 x23 ⟶ 𝟙_ C)
    (κ : D ⊗ x03' ⟶ x23' ⊗ x02')
    (hκR : (𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫ cv03 ▷ ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫
        x03 ◁ evR ▷ x03' ⊗≫ ev03) =
      (𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫ (x02 ⊗ x23) ◁ κ ⊗≫ x02 ◁ ev23 ▷ x02' ⊗≫ ev02))
    (hκL : (α_ D x03' (x02 ⊗ x23)).hom ≫ evL =
      (κ ▷ (x02 ⊗ x23) ⊗≫ x23' ◁ evL02 ▷ x23 ⊗≫ evL23))
    (hD : N.mem D) (h012 : N.mem (triangle x02' x01 x12))
    (h013 : N.mem (triangle x03' x01 x13)) (h023 : N.mem (triangle x03' x02 x23))
    (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hE : N.mem (x23' ⊗ x23)) (hQ : N.mem (x23' ⊗ (triangle x02' x01 x12 ⊗ x23)))
    (hswing : N.swingEval cv23 ev23 hE = evL23)
    {d : k} (hd : cv34 ≫ ev34 = d • 𝟙 (𝟙_ C)) :
    rightLoop (coevThreeRight cvL24 cv23 cv34) (evThreeRight evL24 ev23 ev34)
      ((α_ _ _ _).hom ≫ triangle x04' x02 x24 ◁
          (N.β (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23))
            (N.tensor_mem hD (N.tensor_mem h013 h123)) (triangle x24' x23 x34)).hom ≫
        (α_ _ _ _).inv ≫
        N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷
          (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23)) ≫ (α_ _ _ _).hom ≫
        triangle x04' x03 x34 ◁ ((α_ _ _ _).inv ≫
          evR ▷ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ≫ (λ_ _).hom) ≫
        (α_ _ _ _).inv ≫
        N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫ (α_ _ _ _).hom ≫
        triangle x04' x01 x14 ◁ N.tetraNeg x14' x12 x23 x34 ev13 cv24 h123 ≫ (α_ _ _ _).inv) =
      d • (triangle x04' x02 x24 ◁ (D ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 ≫
          (α_ _ _ _).inv ≫ evL ▷ triangle x02' x01 x12 ≫ (λ_ _).hom) ≫
        N.tetraNeg x04' x01 x12 x24 ev02 cv14 h012) := by
  let U3 := x01 ⊗ (x12 ⊗ x23)
  let P' := x03' ⊗ U3
  let Q' := D ⊗ P'
  let V := x24' ⊗ x23
  let B := x01 ⊗ (x12 ⊗ x24)
  have hQ' : N.mem Q' := N.tensor_mem hD hU
  let m : D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ⟶ Q' :=
    D ◁ (𝟙 (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ⊗≫
      merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫ 𝟙 P')
  let out : x04' ⊗ B ⟶ triangle x04' x01 x14 ⊗ triangle x14' x12 x24 :=
    𝟙 _ ⊗≫ split cv14 (x04' ⊗ x01) (x12 ⊗ x24) ⊗≫ 𝟙 _
  let G : (x02 ⊗ x23) ⊗ Q' ⟶ U3 :=
    𝟙 _ ⊗≫ (𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫ cv03 ▷ ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫
      x03 ◁ evR ▷ x03' ⊗≫ ev03) ▷ U3 ⊗≫ 𝟙 _
  let g : ((x02 ⊗ x24) ⊗ Q') ⊗ V ⟶ B ⊗ V :=
    𝟙 _ ⊗≫ (x02 ⊗ x24) ◁ (N.β Q' hQ' V).hom ⊗≫ x02 ◁ ev24 ▷ (x23 ⊗ Q') ⊗≫ G ⊗≫
      (x01 ⊗ x12) ◁ cv24 ▷ x23 ⊗≫ 𝟙 (B ⊗ V)
  let gx : (x04' ⊗ ((x02 ⊗ x24) ⊗ Q')) ⊗ V ⟶ (x04' ⊗ B) ⊗ V :=
    (α_ _ _ _).hom ≫ x04' ◁ g ≫ (α_ _ _ _).inv
  let inn : triangle x04' x02 x24 ⊗ (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23)) ⟶
      x04' ⊗ ((x02 ⊗ x24) ⊗ Q') :=
    triangle x04' x02 x24 ◁ m ≫ (α_ x04' (x02 ⊗ x24) Q').hom
  have hmid : (𝟙 (((x02 ⊗ x23) ⊗ x34) ⊗ Q') ⊗≫
        N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ Q' ⊗≫
        (x03 ⊗ x34) ◁ evR ▷ P' ⊗≫ N.uninsert ev03 U3 x34 hU ⊗≫ 𝟙 (U3 ⊗ x34)) =
      (𝟙 (((x02 ⊗ x23) ⊗ x34) ⊗ Q') ⊗≫ (x02 ⊗ x23) ◁ (N.β Q' hQ' x34).inv ⊗≫
        G ▷ x34 ⊗≫ 𝟙 (U3 ⊗ x34)) := by
    dsimp only [G, Q', P', U3]
    refine (?_ : _ = _).trans
      ((N.insert_evaluate_uninsert h1 cv03 ev03 hD h023 hU hQ' evR).trans ?_) <;> monoidal
  have hX : (α_ (triangle x04' x02 x24)
          (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23)) (triangle x24' x23 x34)).hom ≫
        triangle x04' x02 x24 ◁
          (N.β (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23))
            (N.tensor_mem hD (N.tensor_mem h013 h123)) (triangle x24' x23 x34)).hom ≫
        (α_ _ _ _).inv ≫
        N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷
          (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23)) ≫ (α_ _ _ _).hom ≫
        triangle x04' x03 x34 ◁ ((α_ _ _ _).inv ≫
          evR ▷ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ≫ (λ_ _).hom) ≫
        (α_ _ _ _).inv ≫
        N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫ (α_ _ _ _).hom ≫
        triangle x04' x01 x14 ◁ N.tetraNeg x14' x12 x23 x34 ev13 cv24 h123 ≫ (α_ _ _ _).inv =
      inn ▷ triangle x24' x23 x34 ≫
        (𝟙 ((x04' ⊗ ((x02 ⊗ x24) ⊗ Q')) ⊗ triangle x24' x23 x34) ⊗≫ gx ▷ x34 ⊗≫
          𝟙 ((x04' ⊗ B) ⊗ triangle x24' x23 x34)) ≫ out ▷ triangle x24' x23 x34 := by
    have hm := N.natural_left (N.tensor_mem hD (N.tensor_mem h013 h123)) hQ' m
      (triangle x24' x23 x34)
    let T := triangle x04' x03 x34 ⊗ triangle x03' x02 x23
    let m0 : triangle x03' x01 x13 ⊗ triangle x13' x12 x23 ⟶ P' :=
      𝟙 _ ⊗≫ merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫ 𝟙 _
    calc _ = 𝟙 _ ⊗≫ triangle x04' x02 x24 ◁
            (N.β (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23))
              (N.tensor_mem hD (N.tensor_mem h013 h123)) (triangle x24' x23 x34)).hom ⊗≫
            N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷
              (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23)) ⊗≫
            triangle x04' x03 x34 ◁
              evR ▷ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ⊗≫
            ((α_ (triangle x04' x03 x34) (triangle x03' x01 x13)
                (triangle x13' x12 x23)).inv ≫
              N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫
              (α_ _ _ _).hom ≫
              triangle x04' x01 x14 ◁ N.tetraNeg x14' x12 x23 x34 ev13 cv24 h123) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ triangle x04' x02 x24 ◁
            (N.β (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23))
              (N.tensor_mem hD (N.tensor_mem h013 h123)) (triangle x24' x23 x34)).hom ⊗≫
            N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷
              (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23)) ⊗≫
            triangle x04' x03 x34 ◁
              (evR ▷ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ≫ 𝟙_ C ◁ m0) ⊗≫
            x04' ◁ N.uninsert ev03 U3 x34 hU ⊗≫
            (x04' ⊗ (x01 ⊗ x12)) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫
            (x04' ⊗ x01) ◁ cv14 ▷ ((x12 ⊗ x24) ⊗ triangle x24' x23 x34) ⊗≫ 𝟙 _ := by
          rw [N.tetraNeg_tetraNeg x04' ev03 ev13 cv14 cv24 h013 h123 hU]
          simp [m0, U3, P']; monoidal
      _ = 𝟙 _ ⊗≫ triangle x04' x02 x24 ◁
            (N.β (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23))
              (N.tensor_mem hD (N.tensor_mem h013 h123)) (triangle x24' x23 x34)).hom ⊗≫
            (N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷
              (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23)) ≫ T ◁ m) ⊗≫
            triangle x04' x03 x34 ◁ evR ▷ P' ⊗≫
            x04' ◁ N.uninsert ev03 U3 x34 hU ⊗≫
            (x04' ⊗ (x01 ⊗ x12)) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫
            (x04' ⊗ x01) ◁ cv14 ▷ ((x12 ⊗ x24) ⊗ triangle x24' x23 x34) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp [m, m0, T, P', U3, Q']; monoidal
      _ = 𝟙 _ ⊗≫ triangle x04' x02 x24 ◁
            ((N.β (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23))
              (N.tensor_mem hD (N.tensor_mem h013 h123)) (triangle x24' x23 x34)).hom ≫
              triangle x24' x23 x34 ◁ m) ⊗≫
            N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷ Q' ⊗≫
            triangle x04' x03 x34 ◁ evR ▷ P' ⊗≫
            x04' ◁ N.uninsert ev03 U3 x34 hU ⊗≫
            (x04' ⊗ (x01 ⊗ x12)) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫
            (x04' ⊗ x01) ◁ cv14 ▷ ((x12 ⊗ x24) ⊗ triangle x24' x23 x34) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp [T, Q', P', U3]; monoidal
      _ = 𝟙 _ ⊗≫ inn ▷ triangle x24' x23 x34 ⊗≫
            (x04' ⊗ (x02 ⊗ x24)) ◁ (N.β Q' hQ' (triangle x24' x23 x34)).hom ⊗≫
            (x04' ⊗ x02) ◁ ev24 ▷ ((x23 ⊗ x34) ⊗ Q') ⊗≫
            x04' ◁ (𝟙 (((x02 ⊗ x23) ⊗ x34) ⊗ Q') ⊗≫
              N.insert cv03 (x02 ⊗ x23) x34 h023 ▷ Q' ⊗≫
              (x03 ⊗ x34) ◁ evR ▷ P' ⊗≫ N.uninsert ev03 U3 x34 hU ⊗≫ 𝟙 (U3 ⊗ x34)) ⊗≫
            (x04' ⊗ (x01 ⊗ x12)) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫ out ▷ triangle x24' x23 x34 ⊗≫
            𝟙 _ := by
          rw [← hm]; simp [inn, out, tetra, merge, split, Q', P', U3, B, triangle]; monoidal
      _ = 𝟙 _ ⊗≫ inn ▷ triangle x24' x23 x34 ⊗≫
            (x04' ⊗ (x02 ⊗ x24)) ◁ ((N.β Q' hQ' V).hom ▷ x34) ⊗≫
            (x04' ⊗ (x02 ⊗ x24) ⊗ V) ◁ (N.β Q' hQ' x34).hom ⊗≫
            ((x04' ⊗ x02) ◁ ev24 ▷ (x23 ⊗ (x34 ⊗ Q')) ≫
              (x04' ⊗ x02) ◁ (𝟙_ C ◁ (x23 ◁ (N.β Q' hQ' x34).inv))) ⊗≫
            x04' ◁ G ▷ x34 ⊗≫
            (x04' ⊗ (x01 ⊗ x12)) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫ out ▷ triangle x24' x23 x34 ⊗≫
            𝟙 _ := by
          rw [hmid, N.β_tensor_right Q' hQ' x24' (x23 ⊗ x34),
            N.β_tensor_right Q' hQ' x23 x34, N.β_tensor_right Q' hQ' x24' x23]
          simp [V, G]; monoidal
      _ = 𝟙 _ ⊗≫ inn ▷ triangle x24' x23 x34 ⊗≫
            (x04' ⊗ (x02 ⊗ x24)) ◁ ((N.β Q' hQ' V).hom ▷ x34) ⊗≫
            ((x04' ⊗ (x02 ⊗ x24)) ⊗ V) ◁ ((N.β Q' hQ' x34).hom ≫ (N.β Q' hQ' x34).inv) ⊗≫
            (x04' ⊗ x02) ◁ ev24 ▷ (x23 ⊗ (Q' ⊗ x34)) ⊗≫
            x04' ◁ G ▷ x34 ⊗≫
            (x04' ⊗ (x01 ⊗ x12)) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫ out ▷ triangle x24' x23 x34 ⊗≫
            𝟙 _ := by
          rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange]
          dsimp only [V, Q', P', U3, triangle]; monoidal
      _ = _ := by
          rw [Iso.hom_inv_id]
          simp [gx, g, V, B, U3, triangle]; monoidal
  rw [hX, rightLoop_natural]
  refine (congrArg (fun t => inn ≫ t ≫ out) ((congrArg (rightLoop _ _) (?_ : _ = _)).trans
    (rightLoop_three cvL24 evL24 cv23 ev23 cv34 ev34 gx hd))).trans ?_
  · monoidal
  -- the strands of `24` and `23` straightened
  rw [rightLoop_whiskerLeft]
  dsimp only [g, V, B]
  rw [N.rightLoop_straighten hQ' cv23 ev23 cv24 ev24 cvL24 evL24 z24 z24' G]
  dsimp only [G, Q', P', U3]
  refine (congrArg (fun t => inn ≫ (d • x04' ◁ ((α_ x02 x24 _).hom ≫
      x02 ◁ (N.β _ hQ' x24).inv ≫ (α_ x02 _ x24).inv ≫ t ▷ x24 ≫ (α_ x01 x12 x24).hom)) ≫ out)
    ((?_ : _ = _).trans (N.loop_swing cv02 ev02 evL02 cv03 ev03 cv23 ev23 evL23 z02 evR evL κ
      hκR hκL h012 hQ' hE hQ hswing))).trans ?_
  · monoidal
  let U := x01 ⊗ x12
  let W := triangle x02' x01 x12
  simp only [Linear.comp_smul, Linear.smul_comp]
  congr 1
  let Ω : Q' ⟶ W := 𝟙 Q' ⊗≫ D ◁ (x03' ◁ N.insert cv02 U x23 h012) ⊗≫ evL ▷ W ⊗≫ 𝟙 W
  have hΩn : x24 ◁ Ω ≫ (N.β W h012 x24).inv = (N.β Q' hQ' x24).inv ≫ Ω ▷ x24 := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left hQ' h012 Ω x24).symm
  calc _ = 𝟙 _ ⊗≫ inn ⊗≫
          (x04' ⊗ x02) ◁ ((N.β Q' hQ' x24).inv ≫ Ω ▷ x24) ⊗≫
          x04' ◁ ev02 ▷ (U ⊗ x24) ⊗≫ out ⊗≫ 𝟙 _ := by
        simp [Ω, W, U, B, Q', P', U3]; monoidal
    _ = 𝟙 _ ⊗≫ triangle x04' x02 x24 ◁ (D ◁ (𝟙 _ ⊗≫ merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
            𝟙 P' : triangle x03' x01 x13 ⊗ triangle x13' x12 x23 ⟶ P')) ⊗≫
          (triangle x04' x02 x24 ⊗ D) ◁ (x03' ◁ N.insert cv02 U x23 h012) ⊗≫
          triangle x04' x02 x24 ◁
            (evL ▷ W) ⊗≫ (x04' ⊗ x02) ◁ (N.β W h012 x24).inv ⊗≫
          x04' ◁ ev02 ▷ (U ⊗ x24) ⊗≫ out ⊗≫ 𝟙 _ := by
        rw [← hΩn]; simp [inn, m, Ω, U, W, Q', P', U3]; monoidal
    _ = _ := by
        simp [tetra, tetraNeg, uninsert, merge, split, out, U, W, P', U3, B]; monoidal

/-- The two coevaluations with the second neutral pair moved across the return of a loop of `x`,
the loop then evaluated. -/
def swingCoev {x x' : C} (cv : 𝟙_ C ⟶ x ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C)
    (h : N.mem (x' ⊗ x)) : 𝟙_ C ⟶ x' ⊗ x :=
  cv ⊗≫ cv ▷ (x ⊗ x') ⊗≫ x ◁ (N.β (x' ⊗ x) h x').hom ⊗≫ ev ▷ (x' ⊗ x) ⊗≫ 𝟙 _

/-- The partial trace on the right read backwards. -/
theorem rightLoop_op {P P' V V' : C} (cv : 𝟙_ C ⟶ P ⊗ P') (ev : P ⊗ P' ⟶ 𝟙_ C)
    (f : V ⊗ P ⟶ V' ⊗ P) :
    (rightLoop (P := op P) (P' := op P') ev.op cv.op
        (f.op : op V' ⊗ op P ⟶ op V ⊗ op P)).unop = rightLoop cv ev f := by
  simp [rightLoop, monoidalComp]

attribute [local instance] CategoryTheory.Linear.opLinear
  TensorCat.BoxOp.monoidalPreadditive_op TensorCat.BoxOp.monoidalLinear_op

/-- **The coupons of the move `{3, 4}`, all signs changed.** -/
theorem moveThreeFour_eq_opposite {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (h1 : N.mem (𝟙_ C))
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cvL02 : 𝟙_ C ⟶ x02' ⊗ x02)
    (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C)
    (cvL23 : 𝟙_ C ⟶ x23' ⊗ x23) (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (cvL24 : 𝟙_ C ⟶ x24' ⊗ x24) (evL24 : x24' ⊗ x24 ⟶ 𝟙_ C)
    (cv34 : 𝟙_ C ⟶ x34 ⊗ x34'') (ev34 : x34 ⊗ x34'' ⟶ 𝟙_ C)
    (z02 : (𝟙 x02' ⊗≫ cvL02 ▷ x02' ⊗≫ x02' ◁ ev02 ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z24 : (𝟙 x24 ⊗≫ x24 ◁ cvL24 ⊗≫ ev24 ▷ x24 ⊗≫ 𝟙 x24) = 𝟙 x24)
    (z24' : (𝟙 x24 ⊗≫ cv24 ▷ x24 ⊗≫ x24 ◁ evL24 ⊗≫ 𝟙 x24) = 𝟙 x24)
    (cvR : 𝟙_ C ⟶ triangle x03' x02 x23 ⊗ D) (cvL : 𝟙_ C ⟶ D ⊗ triangle x03' x02 x23)
    (κ : x23' ⊗ x02' ⟶ D ⊗ x03')
    (hκR : (cv03 ⊗≫ x03 ◁ cvR ▷ x03' ⊗≫ ev03 ▷ ((x02 ⊗ x23) ⊗ (D ⊗ x03')) ⊗≫
        𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03'))) =
      (cv02 ⊗≫ x02 ◁ cv23 ▷ x02' ⊗≫ (x02 ⊗ x23) ◁ κ ⊗≫ 𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ x03'))))
    (hκL : cvL ≫ (α_ D x03' (x02 ⊗ x23)).inv =
      (cvL23 ⊗≫ x23' ◁ cvL02 ▷ x23 ⊗≫ κ ▷ (x02 ⊗ x23)))
    (hD : N.mem D) (h012 : N.mem (triangle x02' x01 x12))
    (h013 : N.mem (triangle x03' x01 x13)) (h023 : N.mem (triangle x03' x02 x23))
    (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hE : N.mem (x23' ⊗ x23)) (hQ : N.mem (x23' ⊗ (triangle x02' x01 x12 ⊗ x23)))
    (hswing : N.swingCoev cv23 ev23 hE = cvL23)
    {d : k} (hd : cv34 ≫ ev34 = d • 𝟙 (𝟙_ C)) :
    rightLoop (coevThreeRight cvL24 cv23 cv34) (evThreeRight evL24 ev23 ev34)
      ((α_ _ _ _).hom ≫
        triangle x04' x01 x14 ◁ N.tetra x14' x12 x23 x34 ev24 cv13 h123 ≫ (α_ _ _ _).inv ≫
        N.tetra x04' x01 x13 x34 ev14 cv03 h013 ▷ triangle x13' x12 x23 ≫ (α_ _ _ _).hom ≫
        triangle x04' x03 x34 ◁ ((λ_ _).inv ≫
          cvR ▷ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
        N.tetraNeg x04' x02 x23 x34 ev03 cv24 h023 ▷
          (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23)) ≫ (α_ _ _ _).hom ≫
        triangle x04' x02 x24 ◁
          (N.β (D ⊗ (triangle x03' x01 x13 ⊗ triangle x13' x12 x23))
            (N.tensor_mem hD (N.tensor_mem h013 h123)) (triangle x24' x23 x34)).inv ≫
        (α_ _ _ _).inv) =
      d • (N.tetra x04' x01 x12 x24 ev14 cv02 h012 ≫
        triangle x04' x02 x24 ◁ ((λ_ _).inv ≫ cvL ▷ triangle x02' x01 x12 ≫ (α_ _ _ _).hom ≫
          D ◁ N.tetraNeg x03' x01 x12 x23 ev02 cv13 h012)) := by
  let oev02 : 𝟙_ Cᵒᵖ ⟶ op x02 ⊗ op x02' := ev02.op
  let ocvL02 : op x02' ⊗ op x02 ⟶ 𝟙_ Cᵒᵖ := cvL02.op
  let oevL24 : 𝟙_ Cᵒᵖ ⟶ op x24' ⊗ op x24 := evL24.op
  let ocv24 : op x24 ⊗ op x24' ⟶ 𝟙_ Cᵒᵖ := cv24.op
  let oev24 : 𝟙_ Cᵒᵖ ⟶ op x24 ⊗ op x24' := ev24.op
  let ocvL24 : op x24' ⊗ op x24 ⟶ 𝟙_ Cᵒᵖ := cvL24.op
  let oev03 : 𝟙_ Cᵒᵖ ⟶ op x03 ⊗ op x03' := ev03.op
  let ocvR : (op x03' ⊗ (op x02 ⊗ op x23)) ⊗ op D ⟶ 𝟙_ Cᵒᵖ := cvR.op
  let ocv03 : op x03 ⊗ op x03' ⟶ 𝟙_ Cᵒᵖ := cv03.op
  let oκ : op D ⊗ op x03' ⟶ op x23' ⊗ op x02' := κ.op
  let ocv23 : op x23 ⊗ op x23' ⟶ 𝟙_ Cᵒᵖ := cv23.op
  let ocv02 : op x02 ⊗ op x02' ⟶ 𝟙_ Cᵒᵖ := cv02.op
  let ocvL : op D ⊗ (op x03' ⊗ (op x02 ⊗ op x23)) ⟶ 𝟙_ Cᵒᵖ := cvL.op
  let ocvL23 : op x23' ⊗ op x23 ⟶ 𝟙_ Cᵒᵖ := cvL23.op
  let oev23 : 𝟙_ Cᵒᵖ ⟶ op x23 ⊗ op x23' := ev23.op
  have z02' : (𝟙 (op x02') ⊗≫ op x02' ◁ oev02 ⊗≫ ocvL02 ▷ op x02' ⊗≫ 𝟙 (op x02')) =
      𝟙 (op x02') := Quiver.Hom.unop_inj (by
    refine (?_ : _ = _).trans (z02.trans rfl)
    simp [monoidalComp, oev02, ocvL02])
  have za : (𝟙 (op x24) ⊗≫ op x24 ◁ oevL24 ⊗≫ ocv24 ▷ op x24 ⊗≫ 𝟙 (op x24)) =
      𝟙 (op x24) := Quiver.Hom.unop_inj (by
    refine (?_ : _ = _).trans (z24'.trans rfl)
    simp [monoidalComp, oevL24, ocv24])
  have zb : (𝟙 (op x24) ⊗≫ oev24 ▷ op x24 ⊗≫ op x24 ◁ ocvL24 ⊗≫ 𝟙 (op x24)) =
      𝟙 (op x24) := Quiver.Hom.unop_inj (by
    refine (?_ : _ = _).trans (z24.trans rfl)
    simp [monoidalComp, oev24, ocvL24])
  have hκR' : (𝟙 ((op x02 ⊗ op x23) ⊗ (op D ⊗ op x03')) ⊗≫
        oev03 ▷ ((op x02 ⊗ op x23) ⊗ (op D ⊗ op x03')) ⊗≫
        op x03 ◁ ocvR ▷ op x03' ⊗≫ ocv03) =
      (𝟙 ((op x02 ⊗ op x23) ⊗ (op D ⊗ op x03')) ⊗≫ (op x02 ⊗ op x23) ◁ oκ ⊗≫
        op x02 ◁ ocv23 ▷ op x02' ⊗≫ ocv02) := Quiver.Hom.unop_inj (by
    refine (?_ : _ = _).trans (hκR.trans ?_) <;>
      simp [monoidalComp, oev03, ocvR, ocv03, oκ, ocv23, ocv02])
  have hκL' : (α_ (op D) (op x03') (op x02 ⊗ op x23)).hom ≫ ocvL =
      (oκ ▷ (op x02 ⊗ op x23) ⊗≫ op x23' ◁ ocvL02 ▷ op x23 ⊗≫ ocvL23) :=
    Quiver.Hom.unop_inj (by
      refine (?_ : _ = _).trans (hκL.trans ?_) <;> simp [monoidalComp, ocvL02, oκ, ocvL, ocvL23])
  have hswing' : N.op.swingEval (x := op x23) (x' := op x23') oev23 ocv23 hE = ocvL23 :=
    Quiver.Hom.unop_inj (by
      refine (?_ : _ = _).trans hswing
      simp [swingEval, swingCoev, monoidalComp, ocv23, oev23]
      rfl)
  have h := congrArg Quiver.Hom.unop (N.op.moveThreeFour_eq (k := k) (x01 := op x01)
    (x02 := op x02) (x02' := op x02') (x03 := op x03) (x03' := op x03') (x04' := op x04')
    (x12 := op x12) (x13 := op x13) (x13' := op x13') (x14 := op x14) (x14' := op x14')
    (x23 := op x23) (x23' := op x23') (x24 := op x24) (x24' := op x24') (x34 := op x34)
    (x34'' := op x34'') (D := op D) h1
    ev02.op cv02.op cvL02.op ev03.op cv03.op cv13.op ev14.op ev23.op cv23.op cvL23.op
    ev24.op cv24.op evL24.op cvL24.op ev34.op cv34.op z02' za zb cvR.op cvL.op κ.op hκR' hκL'
    hD h012 h013 h023 h123 hU hE hQ hswing' (d := d) (Quiver.Hom.unop_inj hd))
  refine (?_ : _ = _).trans (h.trans ?_)
  · rw [← rightLoop_op]
    congr 2
    · simp [coevThreeRight, evThreeRight, monoidalComp]
    · simp [coevThreeRight, evThreeRight, monoidalComp]
    · refine Quiver.Hom.unop_inj ?_
      simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
        unop_inv_associator, unop_hom_leftUnitor, tetra_op, tetraNeg_op, Category.assoc]
      rfl
  · change d • Quiver.Hom.unop _ = _
    congr 1
    simp only [opEquiv, unop_comp, unop_whiskerRight, unop_whiskerLeft,
      unop_inv_associator, unop_hom_leftUnitor, tetra_op, tetraNeg_op, Category.assoc]
    rfl

end DefectTQFT.NeutralBraiding

end
