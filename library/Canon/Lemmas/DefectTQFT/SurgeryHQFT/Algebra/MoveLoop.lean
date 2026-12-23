import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Opposite
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Transpose

/-!
# A closed strand over everything

A closed neutral strand may be carried over what stands beside it.  One of its factors that is
paired with a strand beside it can be turned round, once the two ways of turning it are inverse.

* `DefectTQFT.NeutralBraiding.leftLoop_conj`: carrying a closed strand over.
* `DefectTQFT.NeutralBraiding.leftLoop_turn`: turning a factor round.
-/

open CategoryTheory MonoidalCategory Opposite

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- A copairing of two members is passed from the other side by moving the second back. -/
theorem β_turn_coev (h1 : N.mem (𝟙_ C)) {P P' : C} (hP : N.mem P) (hP' : N.mem P')
    (cv : 𝟙_ C ⟶ P ⊗ P') (Y : C) :
    (λ_ Y).inv ≫ cv ▷ Y ≫ (α_ P P' Y).hom ≫ P ◁ (N.β P' hP' Y).hom =
      (ρ_ Y).inv ≫ Y ◁ cv ≫ (α_ Y P P').inv ≫ (N.β P hP Y).inv ▷ P' ≫ (α_ P Y P').hom := by
  have hn := N.natural_left h1 (N.tensor_mem hP hP') cv Y
  rw [N.β_unit h1] at hn
  calc _ = 𝟙 _ ⊗≫ cv ▷ Y ⊗≫ P ◁ (N.β P' hP' Y).hom ⊗≫
          ((N.β P hP Y).hom ≫ (N.β P hP Y).inv) ▷ P' ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ Y ≫ (N.β (P ⊗ P') (N.tensor_mem hP hP') Y).hom) ⊗≫
          (N.β P hP Y).inv ▷ P' ⊗≫ 𝟙 _ := by
        rw [N.β_tensor_left P P' hP hP' (N.tensor_mem hP hP') Y]; monoidal
    _ = _ := by rw [hn]; monoidal

/-- A closed strand of a member that lies over `X` may be drawn beside it. -/
theorem leftLoop_conj (h1 : N.mem (𝟙_ C)) {W W' : C} (hW : N.mem W) (hW' : N.mem W')
    (cv : 𝟙_ C ⟶ W' ⊗ W) (ev : W' ⊗ W ⟶ 𝟙_ C) (X : C) {V V' : C} (f : W ⊗ V ⟶ W ⊗ V') :
    leftLoop cv ev (𝟙 (W ⊗ (X ⊗ V)) ⊗≫ (N.β W hW X).hom ▷ V ⊗≫ X ◁ f ⊗≫
        (N.β W hW X).inv ▷ V' ⊗≫ 𝟙 (W ⊗ (X ⊗ V'))) =
      X ◁ leftLoop cv ev f := by
  calc _ = 𝟙 _ ⊗≫ ((λ_ X).inv ≫ cv ▷ X ≫ (α_ W' W X).hom ≫ W' ◁ (N.β W hW X).hom) ▷ V ⊗≫
          (W' ⊗ X) ◁ f ⊗≫
          ((α_ W' X W).hom ≫ W' ◁ (N.β W hW X).inv ≫ (α_ W' W X).inv ≫ ev ▷ X ≫ (λ_ X).hom) ▷ V' ⊗≫ 𝟙 _ := by
        simp [leftLoop]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ cv ▷ V ⊗≫
          ((N.β W' hW' X).inv ▷ (W ⊗ V) ≫ (W' ⊗ X) ◁ f) ⊗≫
          (N.β W' hW' X).hom ▷ (W ⊗ V') ⊗≫ X ◁ ev ▷ V' ⊗≫ 𝟙 _ := by
        rw [N.β_turn_coev h1 hW' hW cv X, ← N.β_turn h1 hW' hW ev X]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ cv ▷ V ⊗≫ (X ⊗ W') ◁ f ⊗≫
          ((N.β W' hW' X).inv ≫ (N.β W' hW' X).hom) ▷ (W ⊗ V') ⊗≫
          X ◁ ev ▷ V' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; simp [leftLoop]; monoidal

variable {x x' x'' : C}

/-- The factor `x` on the left of `B` is turned to its right, past `B ⊗ x''`. -/
def turnIn (cva : 𝟙_ C ⟶ x'' ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C) (B : C) (h : N.mem (B ⊗ x'')) :
    x ⊗ B ⟶ B ⊗ x'' :=
  𝟙 _ ⊗≫ (x ⊗ B) ◁ cva ⊗≫ (N.β (B ⊗ x'') h x).inv ▷ x' ⊗≫ (B ⊗ x'') ◁ ev ⊗≫ 𝟙 _

/-- The factor `x''` on the right of `B` is turned to its left, past `B ⊗ x''`. -/
def turnOut (cv : 𝟙_ C ⟶ x ⊗ x') (eva : x'' ⊗ x' ⟶ 𝟙_ C) (B : C) (h : N.mem (B ⊗ x'')) :
    B ⊗ x'' ⟶ x ⊗ B :=
  𝟙 _ ⊗≫ (B ⊗ x'') ◁ cv ⊗≫ (N.β (B ⊗ x'') h x).hom ▷ x' ⊗≫ (x ⊗ B) ◁ eva ⊗≫ 𝟙 _

/-- **Turning a factor of a closed strand round.**  The strand of `x' ⊗ U` is closed and its
factor `x'` paired with `x` beside it, by passing over `x`; if the two turns of `x` are inverse,
only the strand of `U` stays closed. -/
theorem leftLoop_turn (h1 : N.mem (𝟙_ C)) {U U' K : C} (hW : N.mem (x' ⊗ U))
    (hW' : N.mem (U' ⊗ x'')) (cv : 𝟙_ C ⟶ x ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C)
    (cva : 𝟙_ C ⟶ x'' ⊗ x') (eva : x'' ⊗ x' ⟶ 𝟙_ C)
    (cvU : 𝟙_ C ⟶ U' ⊗ U) (evU : U' ⊗ U ⟶ 𝟙_ C)
    (hturn : N.turnIn cva ev U' hW' ≫ N.turnOut cv eva U' hW' = 𝟙 (x ⊗ U'))
    (g : U ⟶ U ⊗ K) :
    leftLoop (cvU ⊗≫ U' ◁ cva ▷ U ⊗≫ 𝟙 ((U' ⊗ x'') ⊗ (x' ⊗ U)))
        (𝟙 ((U' ⊗ x'') ⊗ (x' ⊗ U)) ⊗≫ U' ◁ eva ▷ U ⊗≫ evU)
        ((N.β (x' ⊗ U) hW x).hom ⊗≫ ev ▷ U ⊗≫ g ⊗≫ cv ▷ (U ⊗ K) ⊗≫
          (N.β (x' ⊗ U) hW x).inv ▷ K ⊗≫ 𝟙 ((x' ⊗ U) ⊗ (x ⊗ K))) =
      (ρ_ x).inv ≫ x ◁ leftLoop cvU evU ((ρ_ U).hom ≫ g) := by
  let W := x' ⊗ U
  let W' := U' ⊗ x''
  let cW : 𝟙_ C ⟶ W' ⊗ W := cvU ⊗≫ U' ◁ cva ▷ U ⊗≫ 𝟙 _
  let eW : W' ⊗ W ⟶ 𝟙_ C := 𝟙 _ ⊗≫ U' ◁ eva ▷ U ⊗≫ evU
  calc _ = 𝟙 _ ⊗≫ ((λ_ x).inv ≫ cW ▷ x ≫ (α_ W' W x).hom ≫ W' ◁ (N.β W hW x).hom) ⊗≫
          W' ◁ ev ▷ U ⊗≫ W' ◁ g ⊗≫ W' ◁ cv ▷ (U ⊗ K) ⊗≫
          ((α_ W' x W).hom ≫ W' ◁ (N.β W hW x).inv ≫ (α_ W' W x).inv ≫ eW ▷ x ≫ (λ_ x).hom) ▷ K ⊗≫ 𝟙 _ := by
        simp [leftLoop, cW, eW, W, W']; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ cvU ⊗≫ (N.turnIn cva ev U' hW' ▷ U ≫ W' ◁ g) ⊗≫
          N.turnOut cv eva U' hW' ▷ (U ⊗ K) ⊗≫ x ◁ evU ▷ K ⊗≫ 𝟙 _ := by
        rw [N.β_turn_coev h1 hW' hW cW x, ← N.β_turn h1 hW' hW eW x]
        simp [turnIn, turnOut, cW, eW, W, W']; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ cvU ⊗≫ (x ⊗ U') ◁ g ⊗≫
          (N.turnIn cva ev U' hW' ≫ N.turnOut cv eva U' hW') ▷ (U ⊗ K) ⊗≫
          x ◁ evU ▷ K ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hturn]; simp [leftLoop]; monoidal

/-- The loop of the first factor of a closed product that is not touched comes out as a scalar. -/
theorem leftLoop_whiskerLeft {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {b b' c c' V V' : C}
    (cvb : 𝟙_ C ⟶ b' ⊗ b) (evb : b' ⊗ b ⟶ 𝟙_ C) (cvc : 𝟙_ C ⟶ c' ⊗ c) (evc : c' ⊗ c ⟶ 𝟙_ C)
    (f : c ⊗ V ⟶ c ⊗ V') {d : k} (hd : cvb ≫ evb = d • 𝟙 (𝟙_ C)) :
    leftLoop (cvc ⊗≫ c' ◁ cvb ▷ c ⊗≫ 𝟙 ((c' ⊗ b') ⊗ (b ⊗ c)))
        (𝟙 ((c' ⊗ b') ⊗ (b ⊗ c)) ⊗≫ c' ◁ evb ▷ c ⊗≫ evc)
        ((α_ b c V).hom ≫ b ◁ f ≫ (α_ b c V').inv) =
      d • leftLoop cvc evc f := by
  calc _ = 𝟙 _ ⊗≫ cvc ▷ V ⊗≫ c' ◁ (cvb ▷ (c ⊗ V) ≫ (b' ⊗ b) ◁ f) ⊗≫
          c' ◁ evb ▷ (c ⊗ V') ⊗≫ evc ▷ V' ⊗≫ 𝟙 _ := by simp [leftLoop]; monoidal
    _ = 𝟙 _ ⊗≫ cvc ▷ V ⊗≫ c' ◁ f ⊗≫ c' ◁ (cvb ≫ evb) ▷ (c ⊗ V') ⊗≫ evc ▷ V' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [hd]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
        congr 1
        simp [leftLoop]; monoidal

/-- The partial trace passes what stands on the right. -/
theorem leftLoop_whiskerRight {P P' V V' : C} (cv : 𝟙_ C ⟶ P' ⊗ P) (ev : P' ⊗ P ⟶ 𝟙_ C)
    (f : P ⊗ V ⟶ P ⊗ V') (Z : C) :
    leftLoop cv ev ((α_ P V Z).inv ≫ f ▷ Z ≫ (α_ P V' Z).hom) = leftLoop cv ev f ▷ Z := by
  simp [leftLoop]; monoidal

/-- The partial trace read backwards. -/
theorem leftLoop_op {P P' V V' : C} (cv : 𝟙_ C ⟶ P' ⊗ P) (ev : P' ⊗ P ⟶ 𝟙_ C)
    (f : P ⊗ V ⟶ P ⊗ V') :
    (leftLoop (P := Opposite.op P) (P' := Opposite.op P') ev.op cv.op
        (f.op : Opposite.op P ⊗ Opposite.op V' ⟶ Opposite.op P ⊗ Opposite.op V)).unop =
      leftLoop cv ev f := by
  simp [leftLoop, monoidalComp]

/-- The first turn read backwards is the second. -/
theorem turnIn_op (cv : 𝟙_ C ⟶ x ⊗ x') (eva : x'' ⊗ x' ⟶ 𝟙_ C) (B : C)
    (h : N.mem (B ⊗ x'')) :
    (N.op.turnIn (x := Opposite.op x) (x' := Opposite.op x') (x'' := Opposite.op x'')
        eva.op cv.op (Opposite.op B) h).unop = N.turnOut cv eva B h := by
  simp [turnIn, turnOut, monoidalComp]
  monoidal

/-- The second turn read backwards is the first. -/
theorem turnOut_op (cva : 𝟙_ C ⟶ x'' ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C) (B : C)
    (h : N.mem (B ⊗ x'')) :
    (N.op.turnOut (x := Opposite.op x) (x' := Opposite.op x') (x'' := Opposite.op x'')
        ev.op cva.op (Opposite.op B) h).unop = N.turnIn cva ev B h := by
  simp [turnIn, turnOut, monoidalComp]
  monoidal

end DefectTQFT.NeutralBraiding

end
