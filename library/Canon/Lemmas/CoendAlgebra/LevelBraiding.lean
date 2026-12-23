import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendCrossing
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Braidings of strands at levels

In a braided category, strands that carry levels in a linear order pass each other by the braiding
when the left one is at the higher level and by the inverse braiding otherwise. Such crossings
satisfy the Yang–Baxter equation for any three different levels, and so do the crossings of pairs
of strands formed from them. These are the crossings of the handles of a gluing pattern, the
levels being the feet.

## Main results

* `CategoryTheory.BraidedCategory.slides_pairCrossing`: the Yang–Baxter equation for pairs.
* `CategoryTheory.BraidedCategory.slides_coendBraid`: the braid of the product of the coend algebra
  slides over a pair at other levels.
* `CategoryTheory.BraidedCategory.pairCrossing_eq_linkedBraid`, `pairCrossing_eq_nestedBraid`,
  `pairCrossing_eq_braiding`: the crossings of linked, nested and unlinked pairs.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The crossing of `X ⊗ X'` with `Y`, from crossings of the two factors with `Y`. -/
def crossLeft {X X' Y : C} (f : X ⊗ Y ≅ Y ⊗ X) (f' : X' ⊗ Y ≅ Y ⊗ X') :
    (X ⊗ X') ⊗ Y ≅ Y ⊗ (X ⊗ X') :=
  α_ X X' Y ≪≫ whiskerLeftIso X f' ≪≫ (α_ X Y X').symm ≪≫ whiskerRightIso f X' ≪≫ α_ Y X X'

/-- The crossing of `X` with `Y ⊗ Y'`, from crossings of `X` with the two factors. -/
def crossRight {X Y Y' : C} (g : X ⊗ Y ≅ Y ⊗ X) (g' : X ⊗ Y' ≅ Y' ⊗ X) :
    X ⊗ (Y ⊗ Y') ≅ (Y ⊗ Y') ⊗ X :=
  (α_ X Y Y').symm ≪≫ whiskerRightIso g Y' ≪≫ α_ Y X Y' ≪≫ whiskerLeftIso Y g' ≪≫ (α_ Y Y' X).symm

/-- The inverse of a crossing of a product on the left is one of a product on the right. -/
theorem crossLeft_symm {X X' Y : C} (f : X ⊗ Y ≅ Y ⊗ X) (f' : X' ⊗ Y ≅ Y ⊗ X') :
    (crossLeft f f').symm = crossRight f.symm f'.symm := by
  ext; simp [crossLeft, crossRight]

/-- The inverse of a crossing of a product on the right is one of a product on the left. -/
theorem crossRight_symm {X Y Y' : C} (g : X ⊗ Y ≅ Y ⊗ X) (g' : X ⊗ Y' ≅ Y' ⊗ X) :
    (crossRight g g').symm = crossLeft g.symm g'.symm := by
  ext; simp [crossLeft, crossRight]

/-- The four crossings of two products compose in either grouping. -/
theorem crossLeft_crossRight {X X' Y Y' : C} (g : X ⊗ Y ≅ Y ⊗ X) (g' : X ⊗ Y' ≅ Y' ⊗ X)
    (h : X' ⊗ Y ≅ Y ⊗ X') (h' : X' ⊗ Y' ≅ Y' ⊗ X') :
    crossLeft (crossRight g g') (crossRight h h') =
      crossRight (crossLeft g h) (crossLeft g' h') := by
  ext
  simp only [crossLeft, crossRight, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ h.hom ▷ Y' ⊗≫ ((X ⊗ Y) ◁ h'.hom ≫ g.hom ▷ (Y' ⊗ X')) ⊗≫
          Y ◁ g'.hom ▷ X' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A map `r` slides under the strand `Z`, which crosses its source by `c` and its target by
`c'`. With `r` a crossing this is the Yang–Baxter equation. -/
def Slides {A B Z : C} (r : A ⟶ B) (c : A ⊗ Z ≅ Z ⊗ A) (c' : B ⊗ Z ≅ Z ⊗ B) : Prop :=
  r ▷ Z ≫ c'.hom = c.hom ≫ Z ◁ r

namespace Slides

variable {A B D Z Z' : C}

/-- Slides compose. -/
theorem comp {r : A ⟶ B} {s : B ⟶ D} {c : A ⊗ Z ≅ Z ⊗ A} {c' : B ⊗ Z ≅ Z ⊗ B}
    {c'' : D ⊗ Z ≅ Z ⊗ D} (h : Slides r c c') (h' : Slides s c' c'') :
    Slides (r ≫ s) c c'' := by
  unfold Slides at *
  rw [comp_whiskerRight, Category.assoc, h', ← Category.assoc, h, Category.assoc,
    whiskerLeft_comp]

/-- The inverse of a sliding isomorphism slides. -/
theorem inv {r : A ≅ B} {c : A ⊗ Z ≅ Z ⊗ A} {c' : B ⊗ Z ≅ Z ⊗ B} (h : Slides r.hom c c') :
    Slides r.inv c' c := by
  unfold Slides at *
  rw [← cancel_mono (Z ◁ r.hom), Category.assoc, Category.assoc, ← whiskerLeft_comp,
    Iso.inv_hom_id, whiskerLeft_id, Category.comp_id, ← h, inv_hom_whiskerRight_assoc]

/-- A slide next to a strand on the right. -/
theorem whiskerRight {W : C} {r : A ⟶ B} {c : A ⊗ Z ≅ Z ⊗ A} {c' : B ⊗ Z ≅ Z ⊗ B}
    (w : W ⊗ Z ≅ Z ⊗ W) (h : Slides r c c') :
    Slides (r ▷ W) (BraidedCategory.crossLeft c w) (BraidedCategory.crossLeft c' w) := by
  unfold Slides at *
  simp only [BraidedCategory.crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (r ▷ (W ⊗ Z) ≫ B ◁ w.hom) ⊗≫ c'.hom ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ w.hom ⊗≫ (r ▷ Z ≫ c'.hom) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

/-- A slide next to a strand on the left. -/
theorem whiskerLeft {W : C} {r : A ⟶ B} {c : A ⊗ Z ≅ Z ⊗ A} {c' : B ⊗ Z ≅ Z ⊗ B}
    (w : W ⊗ Z ≅ Z ⊗ W) (h : Slides r c c') :
    Slides (W ◁ r) (BraidedCategory.crossLeft w c) (BraidedCategory.crossLeft w c') := by
  unfold Slides at *
  simp only [BraidedCategory.crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ W ◁ (r ▷ Z ≫ c'.hom) ⊗≫ w.hom ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ c.hom ⊗≫ ((W ⊗ Z) ◁ r ≫ w.hom ▷ B) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The associator slides. -/
theorem associator {X Y W : C} (x : X ⊗ Z ≅ Z ⊗ X) (y : Y ⊗ Z ≅ Z ⊗ Y) (w : W ⊗ Z ≅ Z ⊗ W) :
    Slides (α_ X Y W).hom (BraidedCategory.crossLeft (BraidedCategory.crossLeft x y) w)
      (BraidedCategory.crossLeft x (BraidedCategory.crossLeft y w)) := by
  simp only [Slides, BraidedCategory.crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  monoidal

/-- A slide under two strands is a slide under their product. -/
theorem tensor_strand {r : A ⟶ B} {c : A ⊗ Z ≅ Z ⊗ A} {c' : B ⊗ Z ≅ Z ⊗ B}
    {d : A ⊗ Z' ≅ Z' ⊗ A} {d' : B ⊗ Z' ≅ Z' ⊗ B} (h : Slides r c c') (h' : Slides r d d') :
    Slides r (BraidedCategory.crossRight c d) (BraidedCategory.crossRight c' d') := by
  unfold Slides at *
  simp only [BraidedCategory.crossRight, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (r ▷ Z ≫ c'.hom) ▷ Z' ⊗≫ Z ◁ d'.hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c.hom ▷ Z' ⊗≫ Z ◁ (r ▷ Z' ≫ d'.hom) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [h']; monoidal

variable {X X' Y Y' : C}

/-- The Yang–Baxter equation for a product as first strand, from those of its factors. -/
theorem crossLeft {f : X ⊗ Y ≅ Y ⊗ X} {f' : X' ⊗ Y ≅ Y ⊗ X'} {gX : X ⊗ Z ≅ Z ⊗ X}
    {gX' : X' ⊗ Z ≅ Z ⊗ X'} {gY : Y ⊗ Z ≅ Z ⊗ Y}
    (h : Slides f.hom (BraidedCategory.crossLeft gX gY) (BraidedCategory.crossLeft gY gX))
    (h' : Slides f'.hom (BraidedCategory.crossLeft gX' gY) (BraidedCategory.crossLeft gY gX')) :
    Slides (BraidedCategory.crossLeft f f').hom
      (BraidedCategory.crossLeft (BraidedCategory.crossLeft gX gX') gY)
      (BraidedCategory.crossLeft gY (BraidedCategory.crossLeft gX gX')) :=
  (associator gX gX' gY).comp ((h'.whiskerLeft gX).comp
    (((associator gX gY gX').inv).comp ((h.whiskerRight gX').comp (associator gY gX gX'))))

/-- The Yang–Baxter equation for a product as second strand, from those of its factors. -/
theorem crossRight {g : X ⊗ Y ≅ Y ⊗ X} {g' : X ⊗ Y' ≅ Y' ⊗ X} {gX : X ⊗ Z ≅ Z ⊗ X}
    {gY : Y ⊗ Z ≅ Z ⊗ Y} {gY' : Y' ⊗ Z ≅ Z ⊗ Y'}
    (h : Slides g.hom (BraidedCategory.crossLeft gX gY) (BraidedCategory.crossLeft gY gX))
    (h' : Slides g'.hom (BraidedCategory.crossLeft gX gY') (BraidedCategory.crossLeft gY' gX)) :
    Slides (BraidedCategory.crossRight g g').hom
      (BraidedCategory.crossLeft gX (BraidedCategory.crossLeft gY gY'))
      (BraidedCategory.crossLeft (BraidedCategory.crossLeft gY gY') gX) :=
  (associator gX gY gY').inv.comp ((h.whiskerRight gY').comp
    ((associator gY gX gY').comp ((h'.whiskerLeft gY).comp (associator gY gY' gX).inv)))

/-- The Yang–Baxter equation for a product as third strand, from those of its factors. -/
theorem third {r : A ⊗ D ⟶ D ⊗ A} {g : A ⊗ Z ≅ Z ⊗ A} {h : D ⊗ Z ≅ Z ⊗ D}
    {g' : A ⊗ Z' ≅ Z' ⊗ A} {h' : D ⊗ Z' ≅ Z' ⊗ D}
    (e : Slides r (BraidedCategory.crossLeft g h) (BraidedCategory.crossLeft h g))
    (e' : Slides r (BraidedCategory.crossLeft g' h') (BraidedCategory.crossLeft h' g')) :
    Slides r
      (BraidedCategory.crossLeft (BraidedCategory.crossRight g g')
        (BraidedCategory.crossRight h h'))
      (BraidedCategory.crossLeft (BraidedCategory.crossRight h h')
        (BraidedCategory.crossRight g g')) := by
  rw [crossLeft_crossRight, crossLeft_crossRight]
  exact e.tensor_strand e'

end Slides

variable [BraidedCategory C] {ι : Type*} [LinearOrder ι]

/-- The crossing of a strand `X` at level `p` with a strand `Y` at level `q` on its right: the
braiding when `q < p`, the inverse braiding otherwise. -/
def levelBraiding (p q : ι) (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  if q < p then β_ X Y else (β_ Y X).symm

/-- A higher strand passes by the braiding. -/
theorem levelBraiding_of_lt {p q : ι} (h : q < p) (X Y : C) :
    levelBraiding p q X Y = β_ X Y := if_pos h

/-- A lower strand passes by the inverse braiding. -/
theorem levelBraiding_of_gt {p q : ι} (h : p < q) (X Y : C) :
    levelBraiding p q X Y = (β_ Y X).symm := if_neg h.not_gt

/-- Crossings of two levels undo each other. -/
theorem levelBraiding_symm {p q : ι} (h : p ≠ q) (X Y : C) :
    (levelBraiding p q X Y).symm = levelBraiding q p Y X := by
  rcases h.lt_or_gt with h | h
  · rw [levelBraiding_of_gt h, levelBraiding_of_lt h]; rfl
  · rw [levelBraiding_of_lt h, levelBraiding_of_gt h]

/-- A product at one level crosses as its factors do. -/
theorem levelBraiding_tensor_left (p q : ι) (X X' Y : C) :
    levelBraiding p q (X ⊗ X') Y =
      crossLeft (levelBraiding p q X Y) (levelBraiding p q X' Y) := by
  ext
  unfold levelBraiding
  split_ifs <;> simp [crossLeft, braiding_tensor_left_hom, braiding_tensor_right_inv]

/-- A crossing of levels is natural in its first strand. -/
theorem slides_levelBraiding {X X' : C} (r : X ⟶ X') (p q : ι) (Y : C) :
    Slides r (levelBraiding p q X Y) (levelBraiding p q X' Y) := by
  unfold Slides levelBraiding
  split_ifs
  · exact braiding_naturality_left r Y
  · exact braiding_inv_naturality_left r Y

/-- A map between strands at one level slides under a strand at another. -/
theorem slides_sameLevel {X X' W W' : C} (r : X ⊗ X' ⟶ W ⊗ W') (p q : ι) (Y : C) :
    Slides r (crossLeft (levelBraiding p q X Y) (levelBraiding p q X' Y))
      (crossLeft (levelBraiding p q W Y) (levelBraiding p q W' Y)) := by
  rw [← levelBraiding_tensor_left, ← levelBraiding_tensor_left]
  exact slides_levelBraiding r p q Y

/-- The Yang–Baxter equation for two braidings and an inverse braiding. -/
theorem slides_braiding_mixed (X Y Z : C) :
    Slides (β_ X Y).hom (crossLeft (β_ X Z) (β_ Z Y).symm)
      (crossLeft (β_ Z Y).symm (β_ X Z)) := by
  simp only [Slides, crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = (α_ X Y Z).hom ≫ ((β_ X (Y ⊗ Z)).hom ≫ (β_ Z Y).inv ▷ X) ≫ (α_ Z Y X).hom := by
      rw [braiding_tensor_right_hom]; monoidal
    _ = (α_ X Y Z).hom ≫ X ◁ (β_ Z Y).inv ≫ (β_ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom := by
      rw [← braiding_naturality_right, Category.assoc]
    _ = _ := by rw [braiding_tensor_right_hom]; monoidal

/-- The Yang–Baxter equation for three strands at different levels. -/
theorem slides_levelBraiding_three {p q r : ι} (hpr : p ≠ r) (hqr : q ≠ r)
    (X Y Z : C) :
    Slides (levelBraiding p q X Y).hom
      (crossLeft (levelBraiding p r X Z) (levelBraiding q r Y Z))
      (crossLeft (levelBraiding q r Y Z) (levelBraiding p r X Z)) := by
  rcases hpr.lt_or_gt with h | h <;> rcases hqr.lt_or_gt with h' | h'
  · simp only [levelBraiding_of_gt h, levelBraiding_of_gt h']
    have := slides_sameLevel (levelBraiding p q X Y).hom p r Z
    simpa only [levelBraiding_of_gt h] using this
  · have hq : p < q := h.trans h'
    simp only [levelBraiding_of_gt h, levelBraiding_of_lt h', levelBraiding_of_gt hq,
      Iso.symm_hom]
    exact (slides_braiding_mixed Y X Z).inv
  · have hq : q < p := h'.trans h
    simp only [levelBraiding_of_lt h, levelBraiding_of_gt h', levelBraiding_of_lt hq]
    exact slides_braiding_mixed X Y Z
  · simp only [levelBraiding_of_lt h, levelBraiding_of_lt h']
    have := slides_sameLevel (levelBraiding p q X Y).hom p r Z
    simpa only [levelBraiding_of_lt h] using this

/-- The crossing of a pair `a ⊗ b` at the levels `p` with a pair `c ⊗ d` at the levels `q` on
its right. -/
def pairCrossing (p q : ι × ι) (a b c d : C) : (a ⊗ b) ⊗ (c ⊗ d) ≅ (c ⊗ d) ⊗ (a ⊗ b) :=
  crossLeft (crossRight (levelBraiding p.1 q.1 a c) (levelBraiding p.1 q.2 a d))
    (crossRight (levelBraiding p.2 q.1 b c) (levelBraiding p.2 q.2 b d))

/-- Two pairs of levels have no level in common. -/
def IsApart (p q : ι × ι) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The crossing of two pairs read from the other side. -/
theorem pairCrossing_symm {p q : ι × ι} (h : IsApart p q) (a b c d : C) :
    (pairCrossing p q a b c d).symm = pairCrossing q p c d a b := by
  simp only [pairCrossing, crossLeft_symm, crossRight_symm, levelBraiding_symm h.1,
    levelBraiding_symm h.2.1, levelBraiding_symm h.2.2.1, levelBraiding_symm h.2.2.2]
  exact (crossLeft_crossRight _ _ _ _).symm

/-- Linked pairs cross by the linked braid. -/
theorem pairCrossing_eq_linkedBraid {p q : ι × ι} (h₁ : q.1 < p.1) (h₂ : p.1 < q.2)
    (h₃ : q.2 < p.2) (a b c d : C) : pairCrossing p q a b c d = linkedBraid a b c d := by
  ext
  rw [pairCrossing, levelBraiding_of_lt h₁, levelBraiding_of_gt h₂,
    levelBraiding_of_lt (h₁.trans (h₂.trans h₃)), levelBraiding_of_lt h₃]
  simp only [crossLeft, crossRight, linkedBraid, tensorμ, tensorδ, tensorHom_def',
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  monoidal

/-- A nested pair crosses the outer one by the nested braid. -/
theorem pairCrossing_eq_nestedBraid {p q : ι × ι} (h₁ : q.1 < p.1) (h₂ : p.1 < p.2)
    (h₃ : p.2 < q.2) (a b c d : C) : pairCrossing p q a b c d = nestedBraid a b c d := by
  rw [pairCrossing, crossLeft_crossRight, levelBraiding_of_lt h₁,
    levelBraiding_of_lt (h₁.trans h₂), levelBraiding_of_gt (h₂.trans h₃),
    levelBraiding_of_gt h₃]
  ext
  simp only [crossRight, nestedBraid, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, braiding_tensor_left_hom, braiding_tensor_right_inv]
  simp only [crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- A pair after another one crosses it by the braiding. -/
theorem pairCrossing_eq_braiding {p q : ι × ι} (h₁ : q.1 < q.2) (h₂ : q.2 < p.1)
    (h₃ : p.1 < p.2) (a b c d : C) : pairCrossing p q a b c d = β_ (a ⊗ b) (c ⊗ d) := by
  rw [pairCrossing, crossLeft_crossRight, levelBraiding_of_lt (h₁.trans h₂), levelBraiding_of_lt h₂,
    levelBraiding_of_lt (h₁.trans (h₂.trans h₃)), levelBraiding_of_lt (h₂.trans h₃)]
  ext
  simp only [crossLeft, crossRight, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, braiding_tensor_left_hom, braiding_tensor_right_hom]

/-- The Yang–Baxter equation for three pairs of strands, no two of which share a level. -/
theorem slides_pairCrossing {p q r : ι × ι} (hpq : IsApart p q) (hpr : IsApart p r)
    (hqr : IsApart q r) (a b c d e f : C) :
    Slides (pairCrossing p q a b c d).hom
      (crossLeft (pairCrossing p r a b e f) (pairCrossing q r c d e f))
      (crossLeft (pairCrossing q r c d e f) (pairCrossing p r a b e f)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hpq
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hpr
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hqr
  exact Slides.crossLeft
    (Slides.crossRight
      (.third (slides_levelBraiding_three g₁ k₁ a c e)
        (slides_levelBraiding_three g₂ k₂ a c f))
      (.third (slides_levelBraiding_three g₁ k₃ a d e)
        (slides_levelBraiding_three g₂ k₄ a d f)))
    (Slides.crossRight
      (.third (slides_levelBraiding_three g₃ k₁ b c e)
        (slides_levelBraiding_three g₄ k₂ b c f))
      (.third (slides_levelBraiding_three g₃ k₃ b d e)
        (slides_levelBraiding_three g₄ k₄ b d f)))

/-- The braid of the product of the coend algebra, at the two levels `p` of one pair, slides under
a pair at other levels: two pairs at `p` cross it as their product does. -/
theorem slides_coendBraid {p q : ι × ι} (hp : p.1 < p.2) (h : IsApart p q) (a b c d e f : C) :
    Slides (coendBraid a b c d)
      (crossLeft (pairCrossing p q a b e f) (pairCrossing p q c d e f))
      (pairCrossing p q (c ⊗ a) (b ⊗ d) e f) := by
  let s : ∀ (l : ι) (X : C), X ⊗ (e ⊗ f) ≅ (e ⊗ f) ⊗ X := fun l X =>
    crossRight (levelBraiding l q.1 X e) (levelBraiding l q.2 X f)
  have hs : ∀ (l : ι) (X X' : C), s l (X ⊗ X') = crossLeft (s l X) (s l X') := fun l X X' => by
    simp only [s, levelBraiding_tensor_left, ← crossLeft_crossRight]
  have hac : Slides (β_ a c).hom (crossLeft (s p.1 a) (s p.1 c))
      (crossLeft (s p.1 c) (s p.1 a)) :=
    .third (slides_sameLevel _ _ _ _) (slides_sameLevel _ _ _ _)
  have hbc : Slides (β_ b c).hom (crossLeft (s p.2 b) (s p.1 c))
      (crossLeft (s p.1 c) (s p.2 b)) := by
    rw [← levelBraiding_of_lt hp]
    exact .third (slides_levelBraiding_three h.2.2.1 h.1 b c e)
      (slides_levelBraiding_three h.2.2.2 h.2.1 b c f)
  show Slides _ (crossLeft (crossLeft (s p.1 a) (s p.2 b)) (crossLeft (s p.1 c) (s p.2 d)))
    (crossLeft (s p.1 (c ⊗ a)) (s p.2 (b ⊗ d)))
  rw [hs, hs]
  have hβ : β_ (a ⊗ b) c = crossLeft (β_ a c) (β_ b c) := by
    ext
    simp only [crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      braiding_tensor_left_hom]
  rw [coendBraid, hβ]
  exact (Slides.associator _ _ _).inv.comp
    (((hac.crossLeft hbc).whiskerRight (s p.2 d)).comp
      ((Slides.associator _ _ _).comp
        (((Slides.associator _ _ _).whiskerLeft (s p.1 c)).comp
          (Slides.associator _ _ _).inv)))

end CategoryTheory.BraidedCategory
