/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Passing

/-!
# The programme of a letter between the flips to the pipes

The pipes of two neighbouring slots are reached from the triangles of their window by five flips,
and after a letter left by five flips.  When seven identities of three neighbouring flips hold,
pentagons, the programme of the letter between them is four flips, one for each outer line of the
left pipe and each of the right one, between two remainders at the slots and two pairs of flips
with the outer lines beside the window.  No other property of the flips is used.

## Main definitions

* `FieldTheoryResults.Orbifold.windowOpen`, `FieldTheoryResults.Orbifold.windowClose`: the flips to and from pipes.
* `FieldTheoryResults.Orbifold.windowCross`: the four flips.

## Main results

* `FieldTheoryResults.Orbifold.windowOpen_programme_windowClose`: the reduction.
-/

open CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.BookCells

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃ :
    C}
  {P₀ Ga Hi Ea Eb Gc Hc Ec Ee Q₀ Gc' Ga' Hi' Ea' Eb' Ec' Ee' Za Zb Zt Ez : C}

/-- **The five flips from the pipes to the triangles of a window.** -/
def windowOpen (k₁ : P₀ ⊗ Ga ⟶ A₀ ⊗ A₁) (k₂ : Hc ⊗ Ec ⟶ A₆ ⊗ Ee) (k₃ : Hi ⊗ Ea ⟶ A₃ ⊗ Eb)
    (k₄ : Eb ⊗ Gc ⟶ A₄ ⊗ A₅) (k₅ : Ee ⊗ Q₀ ⟶ A₈ ⊗ A₉) (Aᵢ A₂ A₇ Aⱼ R : C) :
    P₀ ⊗ (Ga ⊗ (Hi ⊗ (Aᵢ ⊗ (A₂ ⊗ (Ea ⊗ (Gc ⊗ (A₇ ⊗ (Aⱼ ⊗ (Hc ⊗ (Ec ⊗ (Q₀ ⊗ R))))))))))) ⟶
      A₀ ⊗ (A₁ ⊗ (A₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ (A₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))))) :=
  couponFront k₁ _ ≫ A₀ ◁ A₁ ◁ (slitFlip k₃ Aᵢ A₂ _ ≫ A₃ ◁ Aᵢ ◁ A₂ ◁ (couponFront k₄ _ ≫
    A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ (couponFront k₂ _ ≫ A₆ ◁ couponFront k₅ R)))

/-- **The five flips from the triangles of a window after a letter to the pipes.** -/
def windowClose (l₁ : I₅ ⊗ D₁ ⟶ P₀ ⊗ Gc') (la : J₃ ⊗ H₄ ⟶ Ee' ⊗ Ga')
    (lb : J₀ ⊗ Ee' ⟶ Hc ⊗ Ec') (l₅ : E₈ ⊗ G₉ ⟶ Eb' ⊗ Q₀) (l₃ : H₆ ⊗ Eb' ⟶ Hi' ⊗ Ea')
    (Aᵢ A₂ A₇ Aⱼ R : C) :
    I₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ (J₀ ⊗ (J₃ ⊗ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))))))) ⟶
      P₀ ⊗ (Gc' ⊗ (A₇ ⊗ (Aⱼ ⊗ (Hc ⊗ (Ec' ⊗ (Ga' ⊗ (Hi' ⊗ (Aᵢ ⊗ (A₂ ⊗ (Ea' ⊗ (Q₀ ⊗ R))))))))))) :=
  couponFront l₁ _ ≫ P₀ ◁ Gc' ◁ A₇ ◁ Aⱼ ◁ (J₀ ◁ couponFront la _ ≫ couponFront lb _ ≫
    Hc ◁ Ec' ◁ Ga' ◁ (H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront l₅ R ≫ slitFlip l₃ Aᵢ A₂ _))

/-- **The four flips of two pipes that cross**, the left one in front. -/
def windowCross (fA : Ea ⊗ Gc ⟶ B₅ ⊗ Za) (fL : Ga ⊗ B₅ ⟶ Gc' ⊗ I₀)
    (fB : Za ⊗ Ec ⟶ Zt ⊗ Ez) (fC : I₀ ⊗ Zt ⟶ Ec' ⊗ Ga') (P₀ Hi Aᵢ A₂ A₇ Aⱼ Hc R : C) :
    P₀ ⊗ (Ga ⊗ (Hi ⊗ (Aᵢ ⊗ (A₂ ⊗ (Ea ⊗ (Gc ⊗ (A₇ ⊗ (Aⱼ ⊗ (Hc ⊗ (Ec ⊗ R)))))))))) ⟶
      P₀ ⊗ (Gc' ⊗ (A₇ ⊗ (Aⱼ ⊗ (Hc ⊗ (Ec' ⊗ (Ga' ⊗ (Hi ⊗ (Aᵢ ⊗ (A₂ ⊗ (Ez ⊗ R)))))))))) :=
  P₀ ◁ (Ga ◁ (Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fA _ ≫ pullThree Hi Aᵢ A₂ B₅ _) ≫ couponFront fL _ ≫
    Gc' ◁ (I₀ ◁ pullFour Hi Aᵢ A₂ Za A₇ _ ≫ passFront I₀ A₇ _ ≫
      A₇ ◁ (I₀ ◁ pullFour Hi Aᵢ A₂ Za Aⱼ _ ≫ passFront I₀ Aⱼ _ ≫
        Aⱼ ◁ (I₀ ◁ pullFour Hi Aᵢ A₂ Za Hc _ ≫ passFront I₀ Hc _ ≫
          Hc ◁ (I₀ ◁ (Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fB R ≫ pullThree Hi Aᵢ A₂ Zt _) ≫
            couponFront fC _)))))

/-- The flips of the right end of a window among the others. -/
theorem flips_rightEnd {k₅ : Ee ⊗ Q₀ ⟶ A₈ ⊗ A₉} {n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄}
    {n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉} {l₅ : E₈ ⊗ G₉ ⟶ Eb' ⊗ Q₀} {fR : C₄ ⊗ Ee ⟶ G₄ ⊗ Eb'}
    {cR : Eb' ⊗ Q₀ ⟶ Eb' ⊗ Q₀}
    (hR : ∀ R, C₄ ◁ couponFront k₅ R ≫ couponFront n₃ (A₉ ⊗ R) ≫ E₈ ◁ couponFront n₅ R ≫
      passFront E₈ G₄ (G₉ ⊗ R) ≫ G₄ ◁ couponFront l₅ R =
        couponFront fR (Q₀ ⊗ R) ≫ G₄ ◁ couponFront cR R)
    (n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆) (n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆) (R : C) :
    C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ (C₄ ◁ couponFront k₅ R ≫ couponFront n₃ (A₉ ⊗ R)) ≫
        couponFront n₄ _ ≫
        F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ (G₉ ⊗ R)) ≫
          F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _) ≫
        F₃ ◁ H₄ ◁ H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront l₅ R =
      C₆ ◁ B₃ ◁ (Aᵢ ◁ A₂ ◁ couponFront fR (Q₀ ⊗ R) ≫ pullTwo Aᵢ A₂ G₄ _) ≫
        couponFront n₄ _ ≫ F₃ ◁ couponFront n₆ _ ≫
          F₃ ◁ H₄ ◁ H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront cR R := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp F₃, ← whisker_couponFront n₆,
    MonoidalCategory.whiskerLeft_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc F₃ (F₆ ◁ pullTwo Aᵢ A₂ G₄ _),
    ← MonoidalCategory.whiskerLeft_comp F₆ (pullTwo Aᵢ A₂ G₄ _), ← whisker_pullTwo]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_couponFront_assoc, ← whisker_couponFront_assoc, ← whisker_couponFront_assoc,
    ← whisker_couponFront_assoc]
  have e := congrArg (fun t => C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ t ≫
    C₆ ◁ B₃ ◁ pullTwo Aᵢ A₂ G₄ (Eb' ⊗ Q₀ ⊗ R) ≫ couponFront n₄ _ ≫ F₃ ◁ couponFront n₆ _) (hR R)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e
  refine e.trans ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc C₆ (B₃ ◁ Aᵢ ◁ A₂ ◁ G₄ ◁ _),
    ← MonoidalCategory.whiskerLeft_comp B₃, whisker_pullTwo]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_couponFront_assoc n₄, ← MonoidalCategory.whiskerLeft_comp F₃, whisker_couponFront n₆,
    MonoidalCategory.whiskerLeft_comp]

/-- The flips of a letter to the right of the bottom line of its left pipe. -/
theorem flips_slot {k₂ : Hc ⊗ Ec ⟶ A₆ ⊗ Ee} {k₅ : Ee ⊗ Q₀ ⟶ A₈ ⊗ A₉}
    {n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄} {n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄} {n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆}
    {n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉} {n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆} {n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃}
    {la : J₃ ⊗ H₄ ⟶ Ee' ⊗ Ga'} {lb : J₀ ⊗ Ee' ⟶ Hc ⊗ Ec'} {l₅ : E₈ ⊗ G₉ ⟶ Eb' ⊗ Q₀}
    {l₃ : H₆ ⊗ Eb' ⟶ Hi' ⊗ Ea'} {cR : Eb' ⊗ Q₀ ⟶ Eb' ⊗ Q₀} {fR : C₄ ⊗ Ee ⟶ G₄ ⊗ Eb'} {fE : F₃ ⊗ H₄ ⟶ Hc ⊗ Zt}
    {fC : I₀ ⊗ Zt ⟶ Ec' ⊗ Ga'} {fG : C₆ ⊗ G₄ ⟶ Hc ⊗ Zb} {dB : Zb ⊗ B₃ ⟶ Zt ⊗ H₆}
    {u₂ : A₆ ⊗ Ee ⟶ Hc ⊗ Ec} {dC : A₄ ⊗ Ec ⟶ Zb ⊗ Eb'} {dD : Hi ⊗ Za ⟶ B₃ ⊗ A₄}
    {fB : Za ⊗ Ec ⟶ Zt ⊗ Ez} {u₃ : Hi ⊗ Ez ⟶ H₆ ⊗ Eb'}
    (hR : ∀ R, C₄ ◁ couponFront k₅ R ≫ couponFront n₃ (A₉ ⊗ R) ≫ E₈ ◁ couponFront n₅ R ≫
      passFront E₈ G₄ (G₉ ⊗ R) ≫ G₄ ◁ couponFront l₅ R =
        couponFront fR (Q₀ ⊗ R) ≫ G₄ ◁ couponFront cR R)
    (hA : ∀ R, couponFront n₈ (H₄ ⊗ R) ≫ J₀ ◁ couponFront la R ≫ couponFront lb (Ga' ⊗ R) =
      I₀ ◁ couponFront fE R ≫ passFront I₀ Hc (Zt ⊗ R) ≫ Hc ◁ couponFront fC R)
    (hB : ∀ R, couponFront n₄ (G₄ ⊗ R) ≫ F₃ ◁ couponFront n₆ R ≫ couponFront fE (H₆ ⊗ R) =
      C₆ ◁ passFront B₃ G₄ R ≫ couponFront fG (B₃ ⊗ R) ≫ Hc ◁ couponFront dB R)
    (hC : ∀ R, couponFront n₀ (Ee ⊗ R) ≫ C₆ ◁ couponFront fR R ≫ couponFront fG (Eb' ⊗ R) =
      A₄ ◁ couponFront u₂ R ≫ passFront A₄ Hc (Ec ⊗ R) ≫ Hc ◁ couponFront dC R)
    (hE : ∀ R, couponFront dD (Ec ⊗ R) ≫ B₃ ◁ couponFront dC R ≫ passFront B₃ Zb (Eb' ⊗ R) ≫
      couponFront dB (Eb' ⊗ R) =
        Hi ◁ couponFront fB R ≫ passFront Hi Zt (Ez ⊗ R) ≫ Zt ◁ couponFront u₃ R)
    (R : C) :
    I₀ ◁ (slitFlip dD Aᵢ A₂ _ ≫
        B₃ ◁ Aᵢ ◁ A₂ ◁ (A₄ ◁ (couponFront k₂ _ ≫ A₆ ◁ couponFront k₅ R) ≫ couponFront n₀ _) ≫
        pullThree B₃ Aᵢ A₂ C₆ _ ≫ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ couponFront n₄ _ ≫
        F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ _) ≫
          F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _)) ≫
      couponFront n₈ _ ≫ J₀ ◁ couponFront la _ ≫ couponFront lb _ ≫
        Hc ◁ Ec' ◁ Ga' ◁ (H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront l₅ R ≫ slitFlip l₃ Aᵢ A₂ (Q₀ ⊗ R)) =
    I₀ ◁ (Hi ◁ Aᵢ ◁ A₂ ◁ Za ◁ couponFront (k₂ ≫ u₂) (Q₀ ⊗ R) ≫
        pullFour Hi Aᵢ A₂ Za Hc _) ≫ passFront I₀ Hc _ ≫
      Hc ◁ (I₀ ◁ (Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fB _ ≫ pullThree Hi Aᵢ A₂ Zt _) ≫
        couponFront fC _ ≫ Ec' ◁ Ga' ◁ (slitFlip u₃ Aᵢ A₂ (Q₀ ⊗ R) ≫
          H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront cR R ≫ slitFlip l₃ Aᵢ A₂ (Q₀ ⊗ R))) := by
  have triple : ∀ Y : C, slitFlip dD Aᵢ A₂ (Ec ⊗ Y) ≫
      B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront dC Y ≫ pullThree B₃ Aᵢ A₂ Zb _ ≫ couponFront dB _ =
      Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fB Y ≫ pullThree Hi Aᵢ A₂ Zt _ ≫
        Zt ◁ slitFlip u₃ Aᵢ A₂ Y := fun Y => by
    rw [← slitFlip_triple dD dC ((β_ B₃ Zb).hom ≫ dB) fB u₃ (fun Z => by
      rw [← couponFront_comp, ← passFront_eq]; exact hE Z) Aᵢ A₂ Y]
    simp only [pullThree, Category.assoc, ← couponFront_comp, ← passFront_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_couponFront_assoc lb, ← MonoidalCategory.whiskerLeft_comp_assoc J₀,
    ← whisker_couponFront, MonoidalCategory.whiskerLeft_comp_assoc,
    ← whisker_couponFront_assoc n₈]
  rw [reassoc_of% hA]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc I₀, ← MonoidalCategory.whiskerLeft_comp Hc]
  simp only [← MonoidalCategory.whiskerLeft_comp Ec', ← MonoidalCategory.whiskerLeft_comp Ga']
  rw [← whisker_couponFront fC, ← whisker_couponFront fC]
  simp only [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  simp only [← whisker_passFront_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc I₀]
  refine congrArg (· ≫ _) (congrArg (I₀ ◁ ·) ?_)
  have past : ∀ {X : C} (h : C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R)))))) ⟶ X),
      B₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₆ ◁ couponFront k₅ R ≫ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫
          pullThree B₃ Aᵢ A₂ C₆ _ ≫ h =
        B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _ ≫
          C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ C₄ ◁ couponFront k₅ R ≫ h := fun h => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, whisker_couponFront]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_pullThree_assoc]
  have right := flips_rightEnd (Aᵢ := Aᵢ) (A₂ := A₂) hR n₄ n₆ R
  have cross := hB (Aᵢ ⊗ (A₂ ⊗ (Eb' ⊗ (Q₀ ⊗ R))))
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at right
  rw [past, reassoc_of% right, whisker_couponFront_assoc fE (t := H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront cR R),
    reassoc_of% cross,
    ← MonoidalCategory.whiskerLeft_comp_assoc C₆ (B₃ ◁ pullTwo Aᵢ A₂ G₄ _), ← pullThree,
    ← whisker_pullThree_assoc, ← pullThree_pair_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc B₃, ← MonoidalCategory.whiskerLeft_comp Aᵢ,
    ← MonoidalCategory.whiskerLeft_comp A₂]
  rw [hC]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc A₄, couponFront_comp]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_pullThree_assoc, ← reassoc_of% (pullFour.eq_1 B₃ Aᵢ A₂ A₄ Hc (Ec ⊗ (Q₀ ⊗ R))),
    ← whisker_slitFlip_assoc, slitFlip_pullFour_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp Hc]
  rw [reassoc_of% triple]

/-- **The programme of a letter between the flips to the pipes is the four flips of pipes that
cross**, between the remainders `k₂ ≫ u₂` and `u₃`, `l₃` at the slots and the pairs `cL`, `cR` at
the outer lines, when the seven identities hold. -/
theorem windowOpen_programme_windowClose
    {k₁ : P₀ ⊗ Ga ⟶ A₀ ⊗ A₁} {k₂ : Hc ⊗ Ec ⟶ A₆ ⊗ Ee} {k₃ : Hi ⊗ Ea ⟶ A₃ ⊗ Eb}
    {k₄ : Eb ⊗ Gc ⟶ A₄ ⊗ A₅} {k₅ : Ee ⊗ Q₀ ⟶ A₈ ⊗ A₉}
    {n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄} {n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃} {n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁}
    {n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄} {n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆} {n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉}
    {n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆} {n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀} {n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃}
    {l₁ : I₅ ⊗ D₁ ⟶ P₀ ⊗ Gc'} {la : J₃ ⊗ H₄ ⟶ Ee' ⊗ Ga'} {lb : J₀ ⊗ Ee' ⟶ Hc ⊗ Ec'}
    {l₅ : E₈ ⊗ G₉ ⟶ Eb' ⊗ Q₀} {l₃ : H₆ ⊗ Eb' ⟶ Hi' ⊗ Ea'} {fA : Ea ⊗ Gc ⟶ B₅ ⊗ Za}
    {fL : Ga ⊗ B₅ ⟶ Gc' ⊗ I₀} {fB : Za ⊗ Ec ⟶ Zt ⊗ Ez} {fC : I₀ ⊗ Zt ⟶ Ec' ⊗ Ga'}
    {fR : C₄ ⊗ Ee ⟶ G₄ ⊗ Eb'} {fE : F₃ ⊗ H₄ ⟶ Hc ⊗ Zt} {fG : C₆ ⊗ G₄ ⟶ Hc ⊗ Zb}
    {dB : Zb ⊗ B₃ ⟶ Zt ⊗ H₆} {u₂ : A₆ ⊗ Ee ⟶ Hc ⊗ Ec} {dC : A₄ ⊗ Ec ⟶ Zb ⊗ Eb'}
    {dD : Hi ⊗ Za ⟶ B₃ ⊗ A₄} {u₃ : Hi ⊗ Ez ⟶ H₆ ⊗ Eb'} {cR : Eb' ⊗ Q₀ ⟶ Eb' ⊗ Q₀}
    {cL : P₀ ⊗ Gc' ⟶ P₀ ⊗ Gc'}
    (hL : ∀ R, couponFront k₁ (B₅ ⊗ R) ≫ A₀ ◁ couponFront n₂ R ≫ couponFront n₇ (D₁ ⊗ R) ≫
      I₅ ◁ passFront I₀ D₁ R ≫ couponFront l₁ (I₀ ⊗ R) =
        P₀ ◁ couponFront fL R ≫ couponFront cL (I₀ ⊗ R))
    (hD : ∀ R, couponFront k₃ (Gc ⊗ R) ≫ A₃ ◁ couponFront k₄ R ≫ A₃ ◁ passFront A₄ A₅ R ≫
      couponFront n₁ (A₄ ⊗ R) =
        Hi ◁ couponFront fA R ≫ passFront Hi B₅ (Za ⊗ R) ≫ B₅ ◁ couponFront dD R)
    (hR : ∀ R, C₄ ◁ couponFront k₅ R ≫ couponFront n₃ (A₉ ⊗ R) ≫ E₈ ◁ couponFront n₅ R ≫
      passFront E₈ G₄ (G₉ ⊗ R) ≫ G₄ ◁ couponFront l₅ R =
        couponFront fR (Q₀ ⊗ R) ≫ G₄ ◁ couponFront cR R)
    (hA : ∀ R, couponFront n₈ (H₄ ⊗ R) ≫ J₀ ◁ couponFront la R ≫ couponFront lb (Ga' ⊗ R) =
      I₀ ◁ couponFront fE R ≫ passFront I₀ Hc (Zt ⊗ R) ≫ Hc ◁ couponFront fC R)
    (hB : ∀ R, couponFront n₄ (G₄ ⊗ R) ≫ F₃ ◁ couponFront n₆ R ≫ couponFront fE (H₆ ⊗ R) =
      C₆ ◁ passFront B₃ G₄ R ≫ couponFront fG (B₃ ⊗ R) ≫ Hc ◁ couponFront dB R)
    (hC : ∀ R, couponFront n₀ (Ee ⊗ R) ≫ C₆ ◁ couponFront fR R ≫ couponFront fG (Eb' ⊗ R) =
      A₄ ◁ couponFront u₂ R ≫ passFront A₄ Hc (Ec ⊗ R) ≫ Hc ◁ couponFront dC R)
    (hE : ∀ R, couponFront dD (Ec ⊗ R) ≫ B₃ ◁ couponFront dC R ≫ passFront B₃ Zb (Eb' ⊗ R) ≫
      couponFront dB (Eb' ⊗ R) =
        Hi ◁ couponFront fB R ≫ passFront Hi Zt (Ez ⊗ R) ≫ Zt ◁ couponFront u₃ R)
    (R : C) :
    windowOpen k₁ k₂ k₃ k₄ k₅ Aᵢ A₂ A₇ Aⱼ R ≫
        saddleProgrammeBack (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial R ≫
          flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial
            trivial trivial R ≫
            windowClose l₁ la lb l₅ l₃ Aᵢ A₂ A₇ Aⱼ R =
      P₀ ◁ Ga ◁ Hi ◁ Aᵢ ◁ A₂ ◁ Ea ◁ Gc ◁ A₇ ◁ Aⱼ ◁ couponFront (k₂ ≫ u₂) (Q₀ ⊗ R) ≫
        windowCross fA fL fB fC P₀ Hi Aᵢ A₂ A₇ Aⱼ Hc (Q₀ ⊗ R) ≫
          P₀ ◁ Gc' ◁ A₇ ◁ Aⱼ ◁ Hc ◁ Ec' ◁ Ga' ◁ (slitFlip u₃ Aᵢ A₂ (Q₀ ⊗ R) ≫
            H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront cR R ≫ slitFlip l₃ Aᵢ A₂ (Q₀ ⊗ R)) ≫
            couponFront cL _ := by
  have hs : saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
      (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial R =
      A₀ ◁ A₁ ◁ (A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ _ ≫ A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫
        couponFront n₁ _ ≫ B₅ ◁ (pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ A₇ ◁ (pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫
          Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _)))) := by
    simp only [saddleProgrammeBack, pullFour, pullThree, pullTwo,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hf : flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
      (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R =
      A₀ ◁ couponFront n₂ _ ≫ A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁
          (C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ couponFront n₄ _ ≫
            F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ _) ≫
              F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _)) ≫
        couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫ I₅ ◁ D₁ ◁ (passFront I₀ A₇ _ ≫
          A₇ ◁ (passFront I₀ Aⱼ _ ≫ Aⱼ ◁ couponFront n₈ _)) := by
    simp only [flipProgrammeBack, pullTwo, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have triple : ∀ Y : C, slitFlip k₃ Aᵢ A₂ (Gc ⊗ Y) ≫ A₃ ◁ Aᵢ ◁ A₂ ◁ couponFront k₄ Y ≫
      A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ Y ≫ A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫ couponFront n₁ _ =
      Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fA Y ≫ pullThree Hi Aᵢ A₂ B₅ _ ≫
        B₅ ◁ slitFlip dD Aᵢ A₂ Y := fun Y => by
    rw [← slitFlip_triple k₃ (k₄ ≫ (β_ A₄ A₅).hom) n₁ fA dD (fun Z => by
      rw [← couponFront_comp, ← passFront_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact hD Z) Aᵢ A₂ Y]
    simp only [← couponFront_comp, ← passFront_eq, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  have hX : slitFlip k₃ Aᵢ A₂ _ ≫ A₃ ◁ Aᵢ ◁ A₂ ◁ (couponFront k₄ _ ≫
        A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ (couponFront k₂ _ ≫ A₆ ◁ couponFront k₅ R)) ≫
      A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ _ ≫ A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫ couponFront n₁ _ ≫
        B₅ ◁ (pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ A₇ ◁ (pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫
          Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _))) =
      Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fA _ ≫ pullThree Hi Aᵢ A₂ B₅ _ ≫
        B₅ ◁ (pullFour Hi Aᵢ A₂ Za A₇ _ ≫ A₇ ◁ (pullFour Hi Aᵢ A₂ Za Aⱼ _ ≫
          Aⱼ ◁ (slitFlip dD Aᵢ A₂ _ ≫ B₃ ◁ Aᵢ ◁ A₂ ◁ (A₄ ◁ (couponFront k₂ _ ≫
            A₆ ◁ couponFront k₅ R) ≫ couponFront n₀ _) ≫ pullThree B₃ Aᵢ A₂ C₆ _))) := by
    have move : ∀ {Y Y' Z : C} (t : Y ⟶ Y')
        (h : B₅ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ Y')))) ⟶ Z),
        A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ t ≫ A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ Y' ≫
            A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫ couponFront n₁ _ ≫ h =
          A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ Y ≫ A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫ couponFront n₁ _ ≫
            B₅ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ t ≫ h := fun t h => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, whisker_passFront]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc A₃ (Aᵢ ◁ A₂ ◁ A₅ ◁ A₄ ◁ t),
        whisker_pullTwo]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_couponFront_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [move, move, reassoc_of% triple]
    simp only [← MonoidalCategory.whiskerLeft_comp B₅]
    rw [whisker_pullFour_assoc, whisker_pullFour_assoc, slitFlip_pullFour_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp A₇]
    rw [whisker_pullFour_assoc, whisker_pullFour_assoc, slitFlip_pullFour_assoc]
  rw [hs, hf]
  simp only [windowOpen, windowClose, windowCross, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A₀ (A₁ ◁ _), ← MonoidalCategory.whiskerLeft_comp A₁]
  simp only [Category.assoc]
  rw [hX]
  have rim : ∀ {Y Y' Z : C} (V : Y ⟶ Y') (u : I₀ ⊗ Y' ⟶ Z),
      A₀ ◁ A₁ ◁ B₅ ◁ V ≫ A₀ ◁ couponFront n₂ Y' ≫ couponFront n₇ _ ≫
          I₅ ◁ passFront I₀ D₁ Y' ≫ I₅ ◁ D₁ ◁ u ≫ couponFront l₁ Z =
        A₀ ◁ couponFront n₂ Y ≫ couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ Y ≫
          couponFront l₁ _ ≫ P₀ ◁ Gc' ◁ (I₀ ◁ V ≫ u) := fun V u => by
    rw [← whisker_couponFront, ← MonoidalCategory.whiskerLeft_comp_assoc A₀, whisker_couponFront,
      MonoidalCategory.whiskerLeft_comp_assoc, whisker_couponFront_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc I₅ (I₀ ◁ D₁ ◁ V), whisker_passFront]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have deep : ∀ {Y Y' Z : C} (t : Y ⟶ Y') (h : I₅ ⊗ (D₁ ⊗ (I₀ ⊗ Y')) ⟶ Z),
      A₀ ◁ D₅ ◁ D₁ ◁ t ≫ couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ Y' ≫ h =
        couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ Y ≫ I₅ ◁ D₁ ◁ I₀ ◁ t ≫ h := fun t h => by
    rw [whisker_couponFront_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc I₅ (I₀ ◁ D₁ ◁ t),
      whisker_passFront, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [deep, ← MonoidalCategory.whiskerLeft_comp_assoc I₅ (D₁ ◁ _),
    ← MonoidalCategory.whiskerLeft_comp D₁]
  rw [MonoidalCategory.whiskerLeft_comp A₁, MonoidalCategory.whiskerLeft_comp A₁,
    MonoidalCategory.whiskerLeft_comp A₀, MonoidalCategory.whiskerLeft_comp A₀]
  simp only [Category.assoc]
  rw [reassoc_of% rim, ← whisker_couponFront_assoc k₁, ← whisker_couponFront_assoc k₁,
    reassoc_of% hL]
  rw [← MonoidalCategory.whiskerLeft_comp P₀ (Gc' ◁ _) (Gc' ◁ _),
    ← MonoidalCategory.whiskerLeft_comp Gc', ← whisker_couponFront cL]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc P₀, Category.assoc]
  refine congrArg (fun t => P₀ ◁ t ≫ _) ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  conv_rhs =>
    rw [← MonoidalCategory.whiskerLeft_comp_assoc Ga, ← MonoidalCategory.whiskerLeft_comp Hi,
      ← MonoidalCategory.whiskerLeft_comp Aᵢ, ← MonoidalCategory.whiskerLeft_comp A₂,
      whisker_couponFront]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc Ga (Hi ◁ Aᵢ ◁ A₂ ◁ B₅ ◁ _), whisker_pullThree,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_couponFront_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp Gc', Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc I₀, whisker_pullFour]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc Gc' (I₀ ◁ A₇ ◁ _), whisker_passFront]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp Gc']
  refine congrArg (fun t => Ga ◁ _ ≫ Ga ◁ _ ≫ couponFront fL _ ≫ Gc' ◁ t) ?_
  refine congrArg (fun t => I₀ ◁ _ ≫ t) ?_
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc I₀, ← MonoidalCategory.whiskerLeft_comp A₇]
  rw [whisker_passFront_assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (fun t => passFront I₀ A₇ _ ≫ A₇ ◁ t) ?_
  conv_rhs =>
    rw [whisker_pullFour, MonoidalCategory.whiskerLeft_comp_assoc, whisker_passFront_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine congrArg (I₀ ◁ pullFour Hi Aᵢ A₂ Za Aⱼ _ ≫ ·) ?_
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc I₀, ← MonoidalCategory.whiskerLeft_comp Aⱼ]
  rw [whisker_passFront_assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (fun t => passFront I₀ Aⱼ _ ≫ Aⱼ ◁ t) ?_
  have slot := flips_slot (Aᵢ := Aᵢ) (A₂ := A₂) (l₃ := l₃) (k₂ := k₂) hR hA hB hC hE R
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at slot ⊢
  exact slot

end FieldTheoryResults.Orbifold

end
