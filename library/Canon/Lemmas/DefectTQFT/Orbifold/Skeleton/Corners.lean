/-
Strands that pass a coupon at one of its corners.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendCoaction
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Strips

/-!
# Strands round a coupon

A coupon has two lines below and two lines above.  The strands of a plane network on a disc between
two of these lines go past the coupon from one line to the other.  When the morphism of the coupon
is linear for the two actions on this disc, a piece of the network may be moved past the coupon
along the strands.

## Main definitions

* `DefectTQFT.passLeft`, `DefectTQFT.passRight`: strands on the left and on the right of a coupon.
* `DefectTQFT.passUp`, `DefectTQFT.passDown`: strands from the first line below to the second above,
  and from the second below to the first above.
* `DefectTQFT.passBelow`, `DefectTQFT.passAbove`: strands between the two lines below and between
  the two lines above.

## Main results

* `DefectTQFT.strip_passLeft`, `DefectTQFT.strip_passRight`, `DefectTQFT.strip_passUp`,
  `DefectTQFT.strip_passDown`, `DefectTQFT.strip_passBelow`, `DefectTQFT.strip_passAbove`: a piece
  of the network passes the coupon.
* `DefectTQFT.passLeft_natural` and the same for the other places: maps of the lines.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M M₁ M₂ N₁ N₂ w w' v v' Z : C}

/-- A coupon with strands on its left. -/
def passLeft (w : C) (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) : (w ⊗ M₁) ⊗ M₂ ⟶ (w ⊗ N₁) ⊗ N₂ :=
  (α_ w M₁ M₂).hom ≫ w ◁ f ≫ (α_ w N₁ N₂).inv

/-- A coupon with strands on its right. -/
def passRight (w : C) (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) : M₁ ⊗ (M₂ ⊗ w) ⟶ N₁ ⊗ (N₂ ⊗ w) :=
  (α_ M₁ M₂ w).inv ≫ f ▷ w ≫ (α_ N₁ N₂ w).hom

/-- A piece of a network on the left passes a coupon that is linear on this side. -/
theorem strip_passLeft {l : A ⊗ M₁ ⟶ M₁} {l' : A ⊗ N₁ ⟶ N₁} {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
    (hf : actFirstLeft l M₂ ≫ f = A ◁ f ≫ actFirstLeft l' N₂) (t : w ⟶ w' ⊗ A) :
    stripLeft l t ▷ M₂ ≫ passLeft w' f = passLeft w f ≫ stripLeft l' t ▷ N₂ := by
  have h := stripLeft_natural hf t
  rw [stripLeft_actFirstLeft, stripLeft_actFirstLeft] at h
  rw [← cancel_epi (α_ w M₁ M₂).inv, ← cancel_mono (α_ w' N₁ N₂).hom]
  simpa [passLeft] using h

/-- A piece of a network on the right passes a coupon that is linear on this side. -/
theorem strip_passRight {r : M₂ ⊗ A ⟶ M₂} {r' : N₂ ⊗ A ⟶ N₂} {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
    (hf : actSecondRight r M₁ ≫ f = f ▷ A ≫ actSecondRight r' N₁) (s : w ⟶ A ⊗ w') :
    M₁ ◁ stripRight r s ≫ passRight w' f = passRight w f ≫ N₁ ◁ stripRight r' s := by
  have h := stripRight_natural hf s
  rw [stripRight_actSecondRight, stripRight_actSecondRight] at h
  rw [← cancel_epi (α_ M₁ M₂ w).hom, ← cancel_mono (α_ N₁ N₂ w').inv]
  simpa [passRight] using h

/-- A coupon with strands between its two lines below, joined in pairs by `e`. -/
def passBelow (e : w ⊗ v ⟶ 𝟙_ C) (f : M₁ ⊗ M₂ ⟶ Z) : (M₁ ⊗ w) ⊗ (v ⊗ M₂) ⟶ Z :=
  𝟙 _ ⊗≫ M₁ ◁ e ▷ M₂ ⊗≫ f

/-- A coupon with strands between its two lines above, joined in pairs by `c`. -/
def passAbove (c : 𝟙_ C ⟶ w ⊗ v) (f : Z ⟶ N₁ ⊗ N₂) : Z ⟶ (N₁ ⊗ w) ⊗ (v ⊗ N₂) :=
  f ⊗≫ N₁ ◁ c ▷ N₂ ⊗≫ 𝟙 _

/-- A piece of a network goes from the first line below a coupon to the second, where it is turned
upside down. -/
theorem strip_passBelow {r : M₁ ⊗ A ⟶ M₁} {l : A ⊗ M₂ ⟶ M₂} {f : M₁ ⊗ M₂ ⟶ Z}
    (hf : IsBalancedPairing r l f) {s : w ⟶ A ⊗ w'} {t : v' ⟶ v ⊗ A} {e : w ⊗ v ⟶ 𝟙_ C}
    {e' : w' ⊗ v' ⟶ 𝟙_ C}
    (hst : s ▷ v' ≫ (α_ A w' v').hom ≫ A ◁ e' ≫ (ρ_ A).hom =
      w ◁ t ≫ (α_ w v A).inv ≫ e ▷ A ≫ (λ_ A).hom) :
    stripRight r s ▷ (v' ⊗ M₂) ≫ passBelow e' f = (M₁ ⊗ w) ◁ stripLeft l t ≫ passBelow e f := by
  simp only [stripRight, stripLeft, passBelow]
  calc
    _ = 𝟙 _ ⊗≫ M₁ ◁ s ▷ v' ▷ M₂ ⊗≫ (r ▷ (w' ⊗ v') ≫ M₁ ◁ e') ▷ M₂ ⊗≫ f := by monoidal
    _ = 𝟙 _ ⊗≫ M₁ ◁ (s ▷ v' ≫ (α_ A w' v').hom ≫ A ◁ e' ≫ (ρ_ A).hom) ▷ M₂ ⊗≫
        (r ▷ M₂ ≫ f) := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M₁ ◁ w ◁ t ▷ M₂ ⊗≫ M₁ ◁ (e ▷ (A ⊗ M₂) ≫ 𝟙_ C ◁ l) ⊗≫ f := by
      rw [hst, show r ▷ M₂ ≫ f = _ from hf]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

section Above

variable [FrobeniusObj A]

/-- The strands above a piece of a network on the right, from the strands below and one of `A` that
comes from the line. -/
def coStripRight (s : w ⟶ A ⊗ w') : A ⊗ w ⟶ w' :=
  A ◁ s ≫ (α_ A A w').inv ≫ (μ[A] ≫ ε[A]) ▷ w' ≫ (λ_ w').hom

/-- The strands above a piece of a network on the left, from the strands below and one of `A` that
comes from the line. -/
def coStripLeft (t : w ⟶ w' ⊗ A) : w ⊗ A ⟶ w' :=
  t ▷ A ≫ (α_ w' A A).hom ≫ w' ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ w').hom

/-- A piece of a network on the right through the coaction of the line. -/
theorem stripRight_eq_coRight {r : M ⊗ A ⟶ M} (s : w ⟶ A ⊗ w') :
    stripRight r s = coRight r ▷ w ≫ (α_ M A w).hom ≫ M ◁ coStripRight s := by
  simp only [stripRight, coRight, coStripRight]
  symm
  calc
    _ = 𝟙 (M ⊗ w) ⊗≫ M ◁ (η[A] ≫ Δ[A]) ▷ w ⊗≫ (r ▷ (A ⊗ w) ≫ M ◁ (A ◁ s)) ⊗≫
        M ◁ ((μ[A] ≫ ε[A]) ▷ w') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 (M ⊗ w) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ w ≫ (A ⊗ A) ◁ s) ⊗≫
        (r ▷ (A ⊗ A ⊗ w') ≫ M ◁ ((α_ A A w').inv ≫ (μ[A] ≫ ε[A]) ▷ w')) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = M ◁ s ⊗≫ M ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫
        A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom) ▷ w' ⊗≫ r ▷ w' := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = _ := by rw [copairing_form_right]; monoidal

/-- A piece of a network on the left through the coaction of the line. -/
theorem stripLeft_eq_coLeft {l : A ⊗ M ⟶ M} (t : w ⟶ w' ⊗ A) :
    stripLeft l t = w ◁ coLeft l ≫ (α_ w A M).inv ≫ coStripLeft t ▷ M := by
  simp only [stripLeft, coLeft, coStripLeft]
  symm
  calc
    _ = 𝟙 (w ⊗ M) ⊗≫ w ◁ (η[A] ≫ Δ[A]) ▷ M ⊗≫ ((w ⊗ A) ◁ l ≫ (t ▷ A) ▷ M) ⊗≫
        (w' ◁ (μ[A] ≫ ε[A])) ▷ M ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 (w ⊗ M) ⊗≫ (w ◁ (η[A] ≫ Δ[A]) ≫ t ▷ (A ⊗ A)) ▷ M ⊗≫
        ((w' ⊗ A ⊗ A) ◁ l ≫ (w' ◁ (μ[A] ≫ ε[A])) ▷ M) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = t ▷ M ⊗≫ w' ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫
        (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom) ▷ M ⊗≫ w' ◁ l := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = _ := by rw [copairing_form_left]; monoidal

/-- A piece of a network goes from the first line above a coupon to the second, where it is turned
upside down. -/
theorem strip_passAbove {r : N₁ ⊗ A ⟶ N₁} {l : A ⊗ N₂ ⟶ N₂} {f : Z ⟶ N₁ ⊗ N₂}
    (hf : f ≫ coRight r ▷ N₂ ≫ (α_ N₁ A N₂).hom = f ≫ N₁ ◁ coLeft l) {s : w ⟶ A ⊗ w'}
    {t : v' ⟶ v ⊗ A} {c : 𝟙_ C ⟶ w ⊗ v} {c' : 𝟙_ C ⟶ w' ⊗ v'}
    (hst : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A w v).inv ≫ coStripRight s ▷ v =
      (λ_ A).inv ≫ c' ▷ A ≫ (α_ w' v' A).hom ≫ w' ◁ coStripLeft t) :
    passAbove c f ≫ stripRight r s ▷ (v ⊗ N₂) = passAbove c' f ≫ (N₁ ⊗ w') ◁ stripLeft l t := by
  rw [stripRight_eq_coRight, stripLeft_eq_coLeft]
  simp only [passAbove]
  calc
    _ = f ⊗≫ (N₁ ◁ c ≫ coRight r ▷ (w ⊗ v)) ▷ N₂ ⊗≫ (N₁ ◁ (coStripRight s ▷ v)) ▷ N₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = (f ≫ coRight r ▷ N₂ ≫ (α_ N₁ A N₂).hom) ⊗≫
        N₁ ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A w v).inv ≫ coStripRight s ▷ v) ▷ N₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = f ⊗≫ N₁ ◁ (𝟙_ C ◁ coLeft l ≫ c' ▷ (A ⊗ N₂)) ⊗≫
        N₁ ◁ (w' ◁ (coStripLeft t ▷ N₂)) ⊗≫ 𝟙 _ := by rw [hf, hst]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Above

section Braided

variable [BraidedCategory C] (ov : Bool)

/-- A coupon with strands from its first line below to its second line above, over the second line
below if `ov` and under it otherwise. -/
def passUp (w : C) (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) : (M₁ ⊗ w) ⊗ M₂ ⟶ N₁ ⊗ (N₂ ⊗ w) :=
  (α_ M₁ w M₂).hom ≫ M₁ ◁ (crossLeftwards ov w M₂).inv ≫ passRight w f

/-- A coupon with strands from its second line below to its first line above, over the second line
above if `ov` and under it otherwise. -/
def passDown (w : C) (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) : M₁ ⊗ (M₂ ⊗ w) ⟶ (N₁ ⊗ w) ⊗ N₂ :=
  passRight w f ≫ N₁ ◁ (crossLeftwards ov w N₂).hom ≫ (α_ N₁ w N₂).inv

/-- A piece of a network passes a coupon from the first line below to the second line above. -/
theorem strip_passUp {r : M₁ ⊗ A ⟶ M₁} {r' : N₂ ⊗ A ⟶ N₂} {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
    (hf : actFirstRight ov r M₂ ≫ f = f ▷ A ≫ actSecondRight r' N₁) (s : w ⟶ A ⊗ w') :
    stripRight r s ▷ M₂ ≫ passUp ov w' f = passUp ov w f ≫ N₁ ◁ stripRight r' s := by
  have h := stripRight_natural hf s
  rw [stripRight_actFirstRight, stripRight_actSecondRight] at h
  rw [← cancel_epi ((α_ M₁ M₂ w).hom ≫ M₁ ◁ (crossLeftwards ov w M₂).hom ≫ (α_ M₁ w M₂).inv),
    ← cancel_mono (α_ N₁ N₂ w').inv]
  simpa [passUp, passRight] using h

/-- A piece of a network passes a coupon from the second line below to the first line above. -/
theorem strip_passDown {r : M₂ ⊗ A ⟶ M₂} {r' : N₁ ⊗ A ⟶ N₁} {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
    (hf : actSecondRight r M₁ ≫ f = f ▷ A ≫ actFirstRight ov r' N₂) (s : w ⟶ A ⊗ w') :
    M₁ ◁ stripRight r s ≫ passDown ov w' f = passDown ov w f ≫ stripRight r' s ▷ N₂ := by
  have h := stripRight_natural hf s
  rw [stripRight_actFirstRight, stripRight_actSecondRight] at h
  rw [← cancel_epi (α_ M₁ M₂ w).hom, ← cancel_mono ((α_ N₁ w' N₂).hom ≫
    N₁ ◁ (crossLeftwards ov w' N₂).inv ≫ (α_ N₁ N₂ w').inv)]
  simpa [passDown, passRight] using h

end Braided

section Natural

variable {M₁' M₂' N₁' N₂' Z' : C} (a : M₁' ⟶ M₁) (b : M₂' ⟶ M₂) (c : N₁ ⟶ N₁') (d : N₂ ⟶ N₂')

/-- Strands on the left are natural in the lines. -/
theorem passLeft_natural (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) : passLeft w ((a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d)) =
    (w ◁ a ⊗ₘ b) ≫ passLeft w f ≫ (w ◁ c ⊗ₘ d) := by
  simp only [passLeft, tensorHom_def]
  monoidal

/-- Strands on the right are natural in the lines. -/
theorem passRight_natural (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) : passRight w ((a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d)) =
    (a ⊗ₘ b ▷ w) ≫ passRight w f ≫ (c ⊗ₘ d ▷ w) := by
  simp only [passRight, tensorHom_def]
  monoidal

/-- Strands between the lines below are natural in the lines. -/
theorem passBelow_natural (e : w ⊗ v ⟶ 𝟙_ C) (f : M₁ ⊗ M₂ ⟶ Z) (c : Z ⟶ Z') :
    passBelow e ((a ⊗ₘ b) ≫ f ≫ c) = (a ▷ w ⊗ₘ v ◁ b) ≫ passBelow e f ≫ c := by
  simp only [passBelow, tensorHom_def]
  symm
  calc
    _ = 𝟙 _ ⊗≫ a ▷ (w ⊗ v ⊗ M₂') ⊗≫ M₁ ◁ ((w ⊗ v) ◁ b ≫ e ▷ M₂) ⊗≫ f ≫ c := by monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ (w ⊗ v) ≫ M₁ ◁ e) ▷ M₂' ⊗≫ M₁ ◁ b ≫ f ≫ c := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Strands between the lines above are natural in the lines. -/
theorem passAbove_natural (e : 𝟙_ C ⟶ w ⊗ v) (a : Z' ⟶ Z) (f : Z ⟶ N₁ ⊗ N₂) :
    passAbove e (a ≫ f ≫ (c ⊗ₘ d)) = a ≫ passAbove e f ≫ (c ▷ w ⊗ₘ v ◁ d) := by
  simp only [passAbove, tensorHom_def]
  calc
    _ = a ≫ f ⊗≫ c ▷ N₂ ⊗≫ N₁' ◁ (𝟙_ C ◁ d ≫ e ▷ N₂') ⊗≫ 𝟙 _ := by monoidal
    _ = a ≫ f ⊗≫ (c ▷ 𝟙_ C ≫ N₁' ◁ e) ▷ N₂ ⊗≫ N₁' ◁ (w ⊗ v) ◁ d ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable [BraidedCategory C] (ov : Bool)

/-- Strands from the first line below to the second above are natural in the lines. -/
theorem passUp_natural (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) : passUp ov w ((a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d)) =
    (a ▷ w ⊗ₘ b) ≫ passUp ov w f ≫ (c ⊗ₘ d ▷ w) := by
  have h : (crossLeftwards ov w M₂').inv ≫ b ▷ w = w ◁ b ≫ (crossLeftwards ov w M₂).inv := by
    cases ov <;> simp [crossLeftwards]
  rw [passUp, passRight_natural, passUp]
  simp only [tensorHom_def, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (M₁' ◁ (crossLeftwards ov w M₂').inv ≫ a ▷ (M₂' ⊗ w)) ⊗≫
        M₁ ◁ (b ▷ w) ≫ passRight w f ≫ c ▷ _ ≫ N₁' ◁ (d ▷ w) := by monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (w ⊗ M₂') ⊗≫ M₁ ◁ ((crossLeftwards ov w M₂').inv ≫ b ▷ w) ≫
        passRight w f ≫ c ▷ _ ≫ N₁' ◁ (d ▷ w) := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

/-- Strands from the second line below to the first above are natural in the lines. -/
theorem passDown_natural (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) : passDown ov w ((a ⊗ₘ b) ≫ f ≫ (c ⊗ₘ d)) =
    (a ⊗ₘ b ▷ w) ≫ passDown ov w f ≫ (c ▷ w ⊗ₘ d) := by
  have h : d ▷ w ≫ (crossLeftwards ov w N₂').hom = (crossLeftwards ov w N₂).hom ≫ w ◁ d := by
    cases ov <;> simp [crossLeftwards]
  rw [passDown, passRight_natural, passDown]
  simp only [tensorHom_def, Category.assoc]
  calc
    _ = a ▷ _ ≫ M₁ ◁ (b ▷ w) ≫ passRight w f ≫ c ▷ _ ≫
        N₁' ◁ (d ▷ w ≫ (crossLeftwards ov w N₂').hom) ⊗≫ 𝟙 _ := by monoidal
    _ = a ▷ _ ≫ M₁ ◁ (b ▷ w) ≫ passRight w f ≫ (c ▷ (N₂ ⊗ w) ≫
        N₁' ◁ (crossLeftwards ov w N₂).hom) ⊗≫ N₁' ◁ (w ◁ d) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Natural

end DefectTQFT
