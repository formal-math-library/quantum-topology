import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Pentagon

/-!
# The one-to-four identity at tetrahedra

A negative tetrahedron carries the mirror image of the coupon of a positive one. Of five
vertices in increasing order, the four tetrahedra around the last one act, with the strand of
the face `034` closed up, as the tetrahedron `0123`, up to the loops of the four new edges.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A pair `e`, `e'` is coevaluated between `X` and `Y`. -/
def split {e e' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (X Y : C) : X ⊗ Y ⟶ (X ⊗ e) ⊗ (e' ⊗ Y) :=
  𝟙 _ ⊗≫ X ◁ cv ▷ Y ⊗≫ 𝟙 _

/-- Coevaluating a pair is natural in the right neighbour. -/
theorem split_natural_right {e e' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    split cv X Y ≫ (X ⊗ e) ◁ (e' ◁ g) = X ◁ g ≫ split cv X Y' := by
  calc split cv X Y ≫ (X ⊗ e) ◁ (e' ◁ g)
      = 𝟙 _ ⊗≫ X ◁ (cv ▷ Y ≫ (e ⊗ e') ◁ g) ⊗≫ 𝟙 _ := by simp [split]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (𝟙_ C ◁ g ≫ cv ▷ Y') ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp [split]; monoidal

variable (N : NeutralBraiding C)

/-- The pair `e`, `e'` is evaluated away after `e' ⊗ U` has been moved back past `Y`. -/
def uninsert {e e' : C} (ev : e ⊗ e' ⟶ 𝟙_ C) (U Y : C) (hU : N.mem (e' ⊗ U)) :
    (e ⊗ Y) ⊗ (e' ⊗ U) ⟶ U ⊗ Y :=
  𝟙 _ ⊗≫ e ◁ (N.β (e' ⊗ U) hU Y).inv ⊗≫ ev ▷ (U ⊗ Y) ⊗≫ 𝟙 _

/-- The morphism at a negative tetrahedron `0 < 1 < 2 < 3`: from the triangles `023`, `012` to
`013`, `123`. -/
def tetraNeg {x02 x02' x13 x13' : C} (x03' x01 x12 x23 : C) (ev : x02 ⊗ x02' ⟶ 𝟙_ C)
    (cv : 𝟙_ C ⟶ x13 ⊗ x13') (h : N.mem (triangle x02' x01 x12)) :
    triangle x03' x02 x23 ⊗ triangle x02' x01 x12 ⟶
      triangle x03' x01 x13 ⊗ triangle x13' x12 x23 :=
  𝟙 _ ⊗≫ x03' ◁ N.uninsert ev (x01 ⊗ x12) x23 h ⊗≫ split cv (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫ 𝟙 _

/-- Two evaluations with their half-braidings, the second inside the object that the first frees,
are one such evaluation after the inner pair has been evaluated. -/
theorem uninsert_uninsert {e e' f f' : C} (eve : e ⊗ e' ⟶ 𝟙_ C) (evf : f ⊗ f' ⟶ 𝟙_ C)
    (V U Y : C) (h1 : N.mem (e' ⊗ U)) (h2 : N.mem (f' ⊗ (V ⊗ e)))
    (h3 : N.mem (f' ⊗ (V ⊗ U))) :
    𝟙 _ ⊗≫ N.uninsert evf (V ⊗ e) Y h2 ▷ (e' ⊗ U) ⊗≫ V ◁ N.uninsert eve U Y h1 ⊗≫
        𝟙 ((V ⊗ U) ⊗ Y) =
      (𝟙 (((f ⊗ Y) ⊗ (f' ⊗ (V ⊗ e))) ⊗ (e' ⊗ U)) ⊗≫ (f ⊗ Y) ◁ merge eve (f' ⊗ V) U ⊗≫
        N.uninsert evf (V ⊗ U) Y h3 ⊗≫ 𝟙 ((V ⊗ U) ⊗ Y)) := by
  have hW : N.mem ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) := N.tensor_mem h2 h1
  let m : (f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U) ⟶ f' ⊗ (V ⊗ U) :=
    𝟙 _ ⊗≫ merge eve (f' ⊗ V) U ⊗≫ 𝟙 _
  have hm : (N.β ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) hW Y).inv ≫ m ▷ Y =
      Y ◁ m ≫ (N.β (f' ⊗ (V ⊗ U)) h3 Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact N.natural_left hW h3 m Y
  have hinv : (N.β ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) hW Y).inv = (α_ _ _ _).inv ≫
      (N.β (f' ⊗ (V ⊗ e)) h2 Y).inv ▷ (e' ⊗ U) ≫ (α_ _ _ _).hom ≫
      (f' ⊗ (V ⊗ e)) ◁ (N.β (e' ⊗ U) h1 Y).inv ≫ (α_ _ _ _).inv := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_left (f' ⊗ (V ⊗ e)) (e' ⊗ U) h2 h1 hW Y]
    simp
  calc 𝟙 _ ⊗≫ N.uninsert evf (V ⊗ e) Y h2 ▷ (e' ⊗ U) ⊗≫ V ◁ N.uninsert eve U Y h1 ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ f ◁ (N.β (f' ⊗ (V ⊗ e)) h2 Y).inv ▷ (e' ⊗ U) ⊗≫
          (evf ▷ ((V ⊗ e) ⊗ (Y ⊗ (e' ⊗ U))) ≫ 𝟙_ C ◁ ((V ⊗ e) ◁ (N.β (e' ⊗ U) h1 Y).inv ⊗≫
            merge eve V U ▷ Y ⊗≫ 𝟙 ((V ⊗ U) ⊗ Y))) ⊗≫ 𝟙 _ := by
        simp [uninsert, merge]; monoidal
    _ = 𝟙 _ ⊗≫ f ◁ (N.β (f' ⊗ (V ⊗ e)) h2 Y).inv ▷ (e' ⊗ U) ⊗≫
          ((f ⊗ f') ◁ ((V ⊗ e) ◁ (N.β (e' ⊗ U) h1 Y).inv ⊗≫
            merge eve V U ▷ Y ⊗≫ 𝟙 ((V ⊗ U) ⊗ Y)) ≫ evf ▷ ((V ⊗ U) ⊗ Y)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ f ◁ ((N.β ((f' ⊗ (V ⊗ e)) ⊗ (e' ⊗ U)) hW Y).inv ≫ m ▷ Y) ⊗≫
          evf ▷ ((V ⊗ U) ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [hinv]; simp [m, merge]; monoidal
    _ = 𝟙 _ ⊗≫ f ◁ (Y ◁ m ≫ (N.β (f' ⊗ (V ⊗ U)) h3 Y).inv) ⊗≫
          evf ▷ ((V ⊗ U) ⊗ Y) ⊗≫ 𝟙 _ := by rw [hm]
    _ = _ := by simp [m, merge, uninsert]; monoidal

/-- The partial trace on the left with respect to a pair `P'`, `P`. -/
def leftLoop {P P' V V' : C} (cv : 𝟙_ C ⟶ P' ⊗ P) (ev : P' ⊗ P ⟶ 𝟙_ C)
    (f : P ⊗ V ⟶ P ⊗ V') : V ⟶ V' :=
  𝟙 _ ⊗≫ cv ▷ V ⊗≫ P' ◁ f ⊗≫ ev ▷ V' ⊗≫ 𝟙 _

/-- The partial trace is natural in what is not closed up. -/
theorem leftLoop_natural {P P' V₀ V V' V₁ : C} (cv : 𝟙_ C ⟶ P' ⊗ P) (ev : P' ⊗ P ⟶ 𝟙_ C)
    (a : V₀ ⟶ V) (f : P ⊗ V ⟶ P ⊗ V') (b : V' ⟶ V₁) :
    leftLoop cv ev (P ◁ a ≫ f ≫ P ◁ b) = a ≫ leftLoop cv ev f ≫ b := by
  calc leftLoop cv ev (P ◁ a ≫ f ≫ P ◁ b)
      = 𝟙 _ ⊗≫ (cv ▷ V₀ ≫ (P' ⊗ P) ◁ a) ⊗≫ P' ◁ f ⊗≫
          ((P' ⊗ P) ◁ b ≫ ev ▷ V₁) ⊗≫ 𝟙 _ := by simp [leftLoop]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ a ≫ cv ▷ V) ⊗≫ P' ◁ f ⊗≫
          (ev ▷ V' ≫ 𝟙_ C ◁ b) ⊗≫ 𝟙 _ := by rw [whisker_exchange, whisker_exchange]
    _ = _ := by simp [leftLoop]; monoidal

/-- The coevaluation for the product `a ⊗ (b ⊗ c)`. -/
def coevThree {a a' b b' c c' : C} (cva : 𝟙_ C ⟶ a' ⊗ a) (cvb : 𝟙_ C ⟶ b' ⊗ b)
    (cvc : 𝟙_ C ⟶ c' ⊗ c) : 𝟙_ C ⟶ ((c' ⊗ b') ⊗ a') ⊗ triangle a b c :=
  cvc ⊗≫ c' ◁ cvb ▷ c ⊗≫ (c' ⊗ b') ◁ cva ▷ (b ⊗ c) ⊗≫ 𝟙 _

/-- The evaluation for the product `a ⊗ (b ⊗ c)`. -/
def evThree {a a' b b' c c' : C} (eva : a' ⊗ a ⟶ 𝟙_ C) (evb : b' ⊗ b ⟶ 𝟙_ C)
    (evc : c' ⊗ c ⟶ 𝟙_ C) : ((c' ⊗ b') ⊗ a') ⊗ triangle a b c ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ (c' ⊗ b') ◁ eva ▷ (b ⊗ c) ⊗≫ c' ◁ evb ▷ c ⊗≫ evc

variable {x01 x02 x02' x03 x03' x03'' x04' x04'' x12 x13 x13' x14 x14' x23 x24 x24' x34 x34' : C}

/-- The loop around the four tetrahedra at the last vertex is, up to two loops, the evaluation of
the middle edge and a pair of opposite moves past `x34`. -/
theorem four_tetra {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C)
    (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (h023 : N.mem (triangle x03' x02 x23)) (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)))
    {d14 d24 : k} (hd14 : cv14 ≫ ev14 = d14 • 𝟙 (𝟙_ C)) (hd24 : cv24 ≫ ev24 = d24 • 𝟙 (𝟙_ C)) :
    (α_ _ _ _).inv ≫ N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫
        (α_ _ _ _).hom ≫ triangle x04' x01 x14 ◁ N.tetraNeg x14' x12 x23 x34 ev13 cv24 h123 ≫
        (α_ _ _ _).inv ≫
        (N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷ triangle x24' x23 x34 ≫ (α_ _ _ _).hom ≫
          triangle x04' x02 x24 ◁ (N.β (triangle x02' x01 x12) h012 (triangle x24' x23 x34)).hom ≫
          (α_ _ _ _).inv ≫ N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷ triangle x02' x01 x12 ≫
          (α_ _ _ _).hom) =
      (d14 * d24) •
        (triangle x04' x03 x34 ◁
            (𝟙 (triangle x03' x01 x13 ⊗ triangle x13' x12 x23) ⊗≫
              merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫ 𝟙 (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) ≫
          (𝟙 (triangle x04' x03 x34 ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) ⊗≫
            x04' ◁ (N.uninsert ev03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ≫
              N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU) ⊗≫
            𝟙 (triangle x04' x03 x34 ⊗ (x03' ⊗ (x01 ⊗ (x12 ⊗ x23))))) ≫
          triangle x04' x03 x34 ◁ (x03' ◁ ((α_ x01 x12 x23).inv ≫
              N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫
            𝟙 (triangle x03' x02 x23 ⊗ triangle x02' x01 x12))) := by
  rw [N.two_tetra cv02 cv03 ev14 ev24 h012 h023 hU hU']
  let g : (x13 ⊗ x34) ⊗ triangle x13' x12 x23 ⟶ (x12 ⊗ x24) ⊗ triangle x24' x23 x34 :=
    N.uninsert ev13 (x12 ⊗ x23) x34 h123 ≫ (α_ x12 x23 x34).hom ≫ 𝟙 _ ⊗≫
      split cv24 x12 (x23 ⊗ x34) ⊗≫ 𝟙 _
  have key := N.uninsert_uninsert ev13 ev03 x01 (x12 ⊗ x23) x34 h123 h013 hU
  calc _ = 𝟙 _ ⊗≫ x04' ◁ N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ triangle x13' x12 x23 ⊗≫
          (split cv14 (x04' ⊗ x01) ((x13 ⊗ x34) ⊗ triangle x13' x12 x23) ≫
            ((x04' ⊗ x01) ⊗ x14) ◁ (x14' ◁ g)) ⊗≫
          mergeTwo x04' x01 x12 x23 x34 ev14 ev24 ⊗≫
          x04' ◁ N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
          triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫ 𝟙 _ := by
        simp [g, tetraNeg, split]; monoidal
    _ = 𝟙 _ ⊗≫ x04' ◁ N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ triangle x13' x12 x23 ⊗≫
          ((x04' ⊗ x01) ◁ g ≫ split cv14 (x04' ⊗ x01) ((x12 ⊗ x24) ⊗ triangle x24' x23 x34)) ⊗≫
          mergeTwo x04' x01 x12 x23 x34 ev14 ev24 ⊗≫
          x04' ◁ N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
          triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫ 𝟙 _ := by
        rw [split_natural_right]
    _ = 𝟙 _ ⊗≫ x04' ◁ (𝟙 (((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ x13))) ⊗ (x13' ⊗ (x12 ⊗ x23))) ⊗≫
            N.uninsert ev03 (x01 ⊗ x13) x34 h013 ▷ triangle x13' x12 x23 ⊗≫
            x01 ◁ N.uninsert ev13 (x12 ⊗ x23) x34 h123 ⊗≫ 𝟙 ((x01 ⊗ (x12 ⊗ x23)) ⊗ x34)) ⊗≫
          (x04' ⊗ x01 ⊗ x12) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫
          (x04' ⊗ x01) ◁ (cv14 ▷ (x12 ⊗ x24 ⊗ x24' ⊗ (x23 ⊗ x34)) ≫
            (x14 ⊗ x14') ◁ (x12 ◁ (𝟙 (x24 ⊗ x24' ⊗ (x23 ⊗ x34)) ⊗≫ ev24 ▷ (x23 ⊗ x34) ⊗≫
              𝟙 (x23 ⊗ x34)))) ⊗≫
          (x04' ⊗ x01) ◁ ev14 ▷ (x12 ⊗ (x23 ⊗ x34)) ⊗≫
          x04' ◁ N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
          triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫ 𝟙 _ := by
        simp [g, mergeTwo, merge, split]; monoidal
    _ = 𝟙 _ ⊗≫ x04' ◁ (𝟙 (((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ x13))) ⊗ (x13' ⊗ (x12 ⊗ x23))) ⊗≫
            (x03 ⊗ x34) ◁ merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
            N.uninsert ev03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫ 𝟙 ((x01 ⊗ (x12 ⊗ x23)) ⊗ x34)) ⊗≫
          (x04' ⊗ x01 ⊗ x12) ◁ cv24 ▷ (x23 ⊗ x34) ⊗≫
          (x04' ⊗ x01) ◁ (𝟙_ C ◁ (x12 ◁ (𝟙 (x24 ⊗ x24' ⊗ (x23 ⊗ x34)) ⊗≫
              ev24 ▷ (x23 ⊗ x34) ⊗≫ 𝟙 (x23 ⊗ x34))) ≫ cv14 ▷ (x12 ⊗ (x23 ⊗ x34))) ⊗≫
          (x04' ⊗ x01) ◁ ev14 ▷ (x12 ⊗ (x23 ⊗ x34)) ⊗≫
          x04' ◁ N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
          triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫ 𝟙 _ := by
        rw [key, whisker_exchange]
    _ = 𝟙 _ ⊗≫ x04' ◁ (𝟙 (((x03 ⊗ x34) ⊗ (x03' ⊗ (x01 ⊗ x13))) ⊗ (x13' ⊗ (x12 ⊗ x23))) ⊗≫
            (x03 ⊗ x34) ◁ merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
            N.uninsert ev03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫ 𝟙 ((x01 ⊗ (x12 ⊗ x23)) ⊗ x34)) ⊗≫
          (x04' ⊗ x01 ⊗ x12) ◁ (cv24 ≫ ev24) ▷ (x23 ⊗ x34) ⊗≫
          (x04' ⊗ x01) ◁ (cv14 ≫ ev14) ▷ (x12 ⊗ (x23 ⊗ x34)) ⊗≫
          x04' ◁ N.insert cv03 (x01 ⊗ (x12 ⊗ x23)) x34 hU ⊗≫
          triangle x04' x03 x34 ◁ (x03' ◁ N.insert cv02 (x01 ⊗ x12) x23 h012) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [hd14, hd24]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul, Linear.smul_comp, smul_smul]
        congr 1
        monoidal

/-- A pair moved back past `Y` and moved out again, with the strand of `a ⊗ (e ⊗ Y)` closed up,
is the loops of `Y` and `a`, once the two ways of turning the strand of `e` round are inverse. -/
theorem leftLoop_uninsert_insert {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {a a'' e e' e'' Y Y' U : C}
    (cv : 𝟙_ C ⟶ e ⊗ e') (ev : e ⊗ e' ⟶ 𝟙_ C) (cvL : 𝟙_ C ⟶ e'' ⊗ e) (evL : e'' ⊗ e ⟶ 𝟙_ C)
    (cva : 𝟙_ C ⟶ a'' ⊗ a) (eva : a'' ⊗ a ⟶ 𝟙_ C) (cvY : 𝟙_ C ⟶ Y' ⊗ Y) (evY : Y' ⊗ Y ⟶ 𝟙_ C)
    (hU : N.mem (e' ⊗ U))
    (hturn : (𝟙 e' ⊗≫ cvL ▷ e' ⊗≫ e'' ◁ (ev ≫ cv) ⊗≫ evL ▷ e' ⊗≫ 𝟙 e') = 𝟙 e') {da dY : k}
    (hda : cva ≫ eva = da • 𝟙 (𝟙_ C)) (hdY : cvY ≫ evY = dY • 𝟙 (𝟙_ C)) :
    leftLoop (coevThree cva cvL cvY) (evThree eva evL evY)
        (𝟙 (triangle a e Y ⊗ (e' ⊗ U)) ⊗≫ a ◁ (N.uninsert ev U Y hU ≫ N.insert cv U Y hU) ⊗≫
          𝟙 (triangle a e Y ⊗ (e' ⊗ U))) =
      (dY * da) • 𝟙 (e' ⊗ U) := by
  let E := N.uninsert ev U Y hU ≫ N.insert cv U Y hU
  let W := e' ⊗ U
  calc _ = 𝟙 _ ⊗≫ cvY ▷ W ⊗≫ Y' ◁ cvL ▷ (Y ⊗ W) ⊗≫
        (Y' ⊗ e'') ◁ (cva ▷ ((e ⊗ Y) ⊗ W) ≫ (a'' ⊗ a) ◁ E) ⊗≫
        (Y' ⊗ e'') ◁ eva ▷ ((e ⊗ Y) ⊗ W) ⊗≫
        Y' ◁ evL ▷ (Y ⊗ W) ⊗≫ evY ▷ W ⊗≫ 𝟙 _ := by
          simp [leftLoop, coevThree, evThree]; monoidal
    _ = 𝟙 _ ⊗≫ cvY ▷ W ⊗≫ Y' ◁ cvL ▷ (Y ⊗ W) ⊗≫
        (Y' ⊗ e'') ◁ E ⊗≫ (Y' ⊗ e'') ◁ (cva ≫ eva) ▷ ((e ⊗ Y) ⊗ W) ⊗≫
        Y' ◁ evL ▷ (Y ⊗ W) ⊗≫ evY ▷ W ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
    _ = da • (𝟙 _ ⊗≫ cvY ▷ W ⊗≫ Y' ◁ (cvL ▷ (Y ⊗ W) ≫
          (e'' ⊗ e) ◁ (N.β W hU Y).inv) ⊗≫
        Y' ◁ (𝟙 ((e'' ⊗ e) ⊗ (W ⊗ Y)) ⊗≫ (e'' ◁ (ev ≫ cv)) ▷ (U ⊗ Y) ⊗≫
          𝟙 ((e'' ⊗ e) ⊗ (W ⊗ Y))) ⊗≫
        Y' ◁ ((e'' ⊗ e) ◁ (N.β W hU Y).hom ≫ evL ▷ (Y ⊗ W)) ⊗≫
        evY ▷ W ⊗≫ 𝟙 _) := by
          rw [hda]
          simp only [monoidalComp, MonoidalLinear.smul_whiskerRight,
            MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
          congr 1
          simp [E, uninsert, insert, W]; monoidal
    _ = da • (𝟙 _ ⊗≫ cvY ▷ W ⊗≫ Y' ◁ (𝟙_ C ◁ (N.β W hU Y).inv) ⊗≫
        Y' ◁ (𝟙 e' ⊗≫ cvL ▷ e' ⊗≫ e'' ◁ (ev ≫ cv) ⊗≫ evL ▷ e' ⊗≫
          𝟙 e') ▷ (U ⊗ Y) ⊗≫
        Y' ◁ (𝟙_ C ◁ (N.β W hU Y).hom) ⊗≫ evY ▷ W ⊗≫ 𝟙 _) := by
          have h₁ : cvL ▷ (Y ⊗ W) ≫ (e'' ⊗ e) ◁ (N.β W hU Y).inv =
              𝟙_ C ◁ (N.β W hU Y).inv ≫ cvL ▷ (W ⊗ Y) := (whisker_exchange _ _).symm
          have h₂ : (e'' ⊗ e) ◁ (N.β W hU Y).hom ≫ evL ▷ (Y ⊗ W) =
              evL ▷ (W ⊗ Y) ≫ 𝟙_ C ◁ (N.β W hU Y).hom := whisker_exchange _ _
          rw [h₁, h₂]
          congr 1
          simp [W]; monoidal
    _ = da • (𝟙 _ ⊗≫ cvY ▷ W ⊗≫ Y' ◁ ((N.β W hU Y).inv ≫ (N.β W hU Y).hom) ⊗≫
        evY ▷ W ⊗≫ 𝟙 _) := by
          rw [hturn]
          congr 1
          dsimp only [W]; monoidal
    _ = da • (𝟙 _ ⊗≫ (cvY ≫ evY) ▷ W ⊗≫ 𝟙 _) := by
          rw [Iso.inv_hom_id]
          congr 1
          monoidal
    _ = _ := by
          rw [hdY]
          simp only [monoidalComp, MonoidalLinear.smul_whiskerRight,
            MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul,
            mul_comm da dY]
          congr 1
          monoidal

/-- **The one-to-four identity.** With the loops `d04`, `d14`, `d24`, `d34` of the new edges, and
the two ways of turning the strand of `03` round inverse to each other, the four tetrahedra at
the vertex `4` with the strand of `034` closed up are `d04 d14 d24 d34` times the tetrahedron
`0123`. -/
theorem four_eq_smul_one {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C)
    (cv03L : 𝟙_ C ⟶ x03'' ⊗ x03) (ev03L : x03'' ⊗ x03 ⟶ 𝟙_ C)
    (cv04L : 𝟙_ C ⟶ x04'' ⊗ x04') (ev04L : x04'' ⊗ x04' ⟶ 𝟙_ C)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv14 : 𝟙_ C ⟶ x14 ⊗ x14') (ev14 : x14 ⊗ x14' ⟶ 𝟙_ C)
    (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (cv34L : 𝟙_ C ⟶ x34' ⊗ x34) (ev34L : x34' ⊗ x34 ⟶ 𝟙_ C)
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (h023 : N.mem (triangle x03' x02 x23)) (h123 : N.mem (triangle x13' x12 x23))
    (hU : N.mem (x03' ⊗ (x01 ⊗ (x12 ⊗ x23)))) (hU' : N.mem (x03' ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (hturn : (𝟙 x03' ⊗≫ cv03L ▷ x03' ⊗≫ x03'' ◁ (ev03 ≫ cv03) ⊗≫ ev03L ▷ x03' ⊗≫ 𝟙 x03') =
      𝟙 x03')
    {d04 d14 d24 d34 : k} (hd04 : cv04L ≫ ev04L = d04 • 𝟙 (𝟙_ C))
    (hd14 : cv14 ≫ ev14 = d14 • 𝟙 (𝟙_ C)) (hd24 : cv24 ≫ ev24 = d24 • 𝟙 (𝟙_ C))
    (hd34 : cv34L ≫ ev34L = d34 • 𝟙 (𝟙_ C)) :
    leftLoop (coevThree cv04L cv03L cv34L) (evThree ev04L ev03L ev34L)
      ((α_ _ _ _).inv ≫ N.tetraNeg x04' x01 x13 x34 ev03 cv14 h013 ▷ triangle x13' x12 x23 ≫
        (α_ _ _ _).hom ≫ triangle x04' x01 x14 ◁ N.tetraNeg x14' x12 x23 x34 ev13 cv24 h123 ≫
        (α_ _ _ _).inv ≫
        (N.tetra x04' x01 x12 x24 ev14 cv02 h012 ▷ triangle x24' x23 x34 ≫ (α_ _ _ _).hom ≫
          triangle x04' x02 x24 ◁ (N.β (triangle x02' x01 x12) h012 (triangle x24' x23 x34)).hom ≫
          (α_ _ _ _).inv ≫ N.tetra x04' x02 x23 x34 ev24 cv03 h023 ▷ triangle x02' x01 x12 ≫
          (α_ _ _ _).hom)) =
      (d04 * d14 * d24 * d34) • N.tetra x03' x01 x12 x23 ev13 cv02 h012 := by
  rw [N.four_tetra cv02 cv03 ev03 ev13 cv14 ev14 cv24 ev24 h012 h013 h023 h123 hU hU' hd14 hd24]
  have hsmul : ∀ (a : k) {V V' : C} (f : triangle x04' x03 x34 ⊗ V ⟶ triangle x04' x03 x34 ⊗ V'),
      leftLoop (coevThree cv04L cv03L cv34L) (evThree ev04L ev03L ev34L) (a • f) =
        a • leftLoop (coevThree cv04L cv03L cv34L) (evThree ev04L ev03L ev34L) f := fun a _ _ f => by
    simp only [leftLoop, monoidalComp, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp]
  rw [hsmul, leftLoop_natural]
  rw [N.leftLoop_uninsert_insert cv03 ev03 cv03L ev03L cv04L ev04L cv34L ev34L hU hturn hd04 hd34]
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul]
  congr 1
  · simp only [mul_comm, mul_assoc, mul_left_comm]
  · simp [tetra, merge]; monoidal

/-- **The pillow.** Two opposite tetrahedra `0234` glued along the faces at the vertex `4`, with
the strand of `034` closed up, are the loops of the three edges at `4` times the face `023`. -/
theorem pillow_eq_smul_id {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C)
    (cv03L : 𝟙_ C ⟶ x03'' ⊗ x03) (ev03L : x03'' ⊗ x03 ⟶ 𝟙_ C)
    (cv04L : 𝟙_ C ⟶ x04'' ⊗ x04') (ev04L : x04'' ⊗ x04' ⟶ 𝟙_ C)
    (cv24 : 𝟙_ C ⟶ x24 ⊗ x24') (ev24 : x24 ⊗ x24' ⟶ 𝟙_ C)
    (cv34L : 𝟙_ C ⟶ x34' ⊗ x34) (ev34L : x34' ⊗ x34 ⟶ 𝟙_ C)
    (h023 : N.mem (triangle x03' x02 x23))
    (hturn : (𝟙 x03' ⊗≫ cv03L ▷ x03' ⊗≫ x03'' ◁ (ev03 ≫ cv03) ⊗≫ ev03L ▷ x03' ⊗≫ 𝟙 x03') =
      𝟙 x03')
    {d04 d24 d34 : k} (hd04 : cv04L ≫ ev04L = d04 • 𝟙 (𝟙_ C))
    (hd24 : cv24 ≫ ev24 = d24 • 𝟙 (𝟙_ C)) (hd34 : cv34L ≫ ev34L = d34 • 𝟙 (𝟙_ C)) :
    leftLoop (coevThree cv04L cv03L cv34L) (evThree ev04L ev03L ev34L)
      (N.tetraNeg x04' x02 x23 x34 ev03 cv24 h023 ≫
        N.tetra x04' x02 x23 x34 ev24 cv03 h023) =
      (d04 * d24 * d34) • 𝟙 (triangle x03' x02 x23) := by
  let E := N.uninsert ev03 (x02 ⊗ x23) x34 h023 ≫ N.insert cv03 (x02 ⊗ x23) x34 h023
  have hmid : N.tetraNeg x04' x02 x23 x34 ev03 cv24 h023 ≫
      N.tetra x04' x02 x23 x34 ev24 cv03 h023 =
      d24 • (𝟙 (triangle x04' x03 x34 ⊗ triangle x03' x02 x23) ⊗≫ x04' ◁ E ⊗≫
        𝟙 (triangle x04' x03 x34 ⊗ triangle x03' x02 x23)) := by
    calc _ = 𝟙 _ ⊗≫ x04' ◁ N.uninsert ev03 (x02 ⊗ x23) x34 h023 ⊗≫
          (x04' ⊗ x02) ◁ (cv24 ≫ ev24) ▷ (x23 ⊗ x34) ⊗≫
          x04' ◁ N.insert cv03 (x02 ⊗ x23) x34 h023 ⊗≫ 𝟙 _ := by
          simp [tetraNeg, tetra, split, merge]; monoidal
      _ = _ := by
          rw [hd24]
          simp only [monoidalComp, MonoidalLinear.smul_whiskerRight,
            MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
          congr 1
          simp [E]
  have hsmul : ∀ (c : k) {V V' : C} (f : triangle x04' x03 x34 ⊗ V ⟶ triangle x04' x03 x34 ⊗ V'),
      leftLoop (coevThree cv04L cv03L cv34L) (evThree ev04L ev03L ev34L) (c • f) =
        c • leftLoop (coevThree cv04L cv03L cv34L) (evThree ev04L ev03L ev34L) f := fun c _ _ f => by
    simp only [leftLoop, monoidalComp, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp]
  rw [hmid, hsmul, N.leftLoop_uninsert_insert cv03 ev03 cv03L ev03L cv04L ev04L cv34L ev34L h023
    hturn hd04 hd34, smul_smul]
  congr 1
  simp only [mul_comm, mul_left_comm, mul_assoc]

end DefectTQFT.NeutralBraiding

end
