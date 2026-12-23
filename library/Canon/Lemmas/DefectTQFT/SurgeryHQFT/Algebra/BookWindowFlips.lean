/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowSaddles

/-!
# The other seven flips of a crossing

After the two saddles each of the other flips meets two triangles that follow each other in the
sweep, once one triangle has been moved left past the left slit and another right past the right
one.  The sweep they leave is that of the window with the names of the slits exchanged.

## Main definitions

* `DefectTQFT.BookCells.flipProgramme`: what is done to the objects of the window.

## Main results

* `DefectTQFT.BookCells.flipProgramme_saddleRun`: the programme carries one sweep to the other.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C)
  {gi gj gz : G}
  {Bp pT Ba ap aT ab ab' Bb cb cT ce ce' eT Be Bq qe qT ac be Zi Zj : C}
  {Bn cp ae aN bN qb En : C}
  {A₀ A₁ A₂ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃ : C}

/-- What the seven flips do to the objects of the window, from those after them to those
before. -/
def flipProgramme (N : NeutralBraiding C) (m₂ : D₅ ⊗ D₁ ⟶ A₁ ⊗ B₅) (m₃ : E₈ ⊗ E₄ ⟶ C₄ ⊗ A₈)
    (m₄ : F₃ ⊗ F₆ ⟶ C₆ ⊗ B₃) (m₅ : G₄ ⊗ G₉ ⟶ E₄ ⊗ A₉) (m₆ : H₄ ⊗ H₆ ⟶ F₆ ⊗ G₄)
    (m₇ : I₅ ⊗ I₀ ⟶ A₀ ⊗ D₅) (m₈ : J₀ ⊗ J₃ ⟶ I₀ ⊗ F₃)
    (hᵢ : N.mem Aᵢ) (h₂ : N.mem A₂) (hE₈ : N.mem E₈) (hI₀ : N.mem I₀) (R : C) :
    I₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ (J₀ ⊗ (J₃ ⊗ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))))))) ⟶
      A₀ ⊗ (A₁ ⊗ (B₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))))) :=
  I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront m₈ _ ≫
  I₅ ◁ D₁ ◁ A₇ ◁ swapFrontInv N hI₀ Aⱼ _ ≫
  I₅ ◁ D₁ ◁ swapFrontInv N hI₀ A₇ _ ≫
  I₅ ◁ swapFrontInv N hI₀ D₁ _ ≫
  couponFront m₇ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ couponFront m₆ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ swapFrontInv N hᵢ G₄ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ swapFrontInv N h₂ G₄ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ swapFrontInv N hE₈ G₄ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ E₈ ◁ couponFront m₅ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront m₄ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront m₃ _ ≫
  A₀ ◁ couponFront m₂ _

/-- **The other seven flips of a crossing.** -/
theorem flipProgramme_saddleRun {d₂ d₃ d₄ d₅ d₆ d₇ d₈ : k}
    (hBa : S.grading.component gi (path [Ba]))
    (hBac : S.grading.component (gz * gj) (path [Ba, ac]))
    (hBn : S.grading.component (gz * gj) (path [Bn]))
    (c₀ : path [Bp] ⊗ A₀ ⟶ path [Ba, ap]) (h₀ : S.grading.component 1 A₀)
    (c₁ : path [ap, pT] ⊗ A₁ ⟶ path [aT]) (e₅ : path [aT] ⊗ B₅ ⟶ path [ac, cT])
    (c₇ : path [cT] ⊗ A₇ ⟶ path [ce, eT])
    (cⱼ : path [ce] ⊗ Aⱼ ⟶ path [Zj, ce']) (hⱼ : S.grading.component 1 Aⱼ)
    (e₆ : path [ce'] ⊗ C₆ ⟶ path [cb, be]) (hC₆ : S.grading.component 1 C₆)
    (e₃ : path [ac, cb] ⊗ B₃ ⟶ path [ab]) (hB₃ : S.grading.component 1 B₃)
    (cᵢ : path [ab] ⊗ Aᵢ ⟶ path [Zi, ab']) (hᵢ : S.grading.component 1 Aᵢ)
    (c₂ : path [Ba, ab'] ⊗ A₂ ⟶ path [Bb]) (h₂ : S.grading.component 1 A₂)
    (e₄ : path [Bb, be] ⊗ C₄ ⟶ path [Be]) (hC₄ : S.grading.component 1 C₄)
    (c₈ : path [Be] ⊗ A₈ ⟶ path [Bq, qe]) (h₈ : S.grading.component 1 A₈)
    (c₉ : path [qe, eT] ⊗ A₉ ⟶ path [qT])
    (f₅ : path [ap] ⊗ D₅ ⟶ path [ac, cp]) (hD₅ : S.grading.component 1 D₅)
    (f₁ : path [cp, pT] ⊗ D₁ ⟶ path [cT])
    (p₈ : path [Bb] ⊗ E₈ ⟶ path [Bq, qb]) (hE₈ : S.grading.component 1 E₈)
    (p₄ : path [qb, be] ⊗ E₄ ⟶ path [qe]) (hE₄ : S.grading.component 1 E₄)
    (q₃ : path [ac, ce'] ⊗ F₃ ⟶ path [ae]) (hF₃ : S.grading.component 1 F₃)
    (q₆ : path [ae] ⊗ F₆ ⟶ path [ab, be]) (hF₆ : S.grading.component 1 F₆)
    (r₄ : path [be, eT] ⊗ G₄ ⟶ path [bN]) (r₉ : path [qb, bN] ⊗ G₉ ⟶ path [qT])
    (s₄ : path [ae, eT] ⊗ H₄ ⟶ path [aN]) (s₆ : path [aN] ⊗ H₆ ⟶ path [ab, bN])
    (t₅ : path [Bp] ⊗ I₅ ⟶ path [Bn, cp]) (hI₅ : S.grading.component 1 I₅)
    (t₀ : path [Bn] ⊗ I₀ ⟶ path [Ba, ac]) (hI₀ : S.grading.component 1 I₀)
    (u₀ : path [Bn, ce'] ⊗ J₀ ⟶ path [En]) (hJ₀ : S.grading.component 1 J₀)
    (u₃ : path [En] ⊗ J₃ ⟶ path [Ba, ae]) (hJ₃ : S.grading.component 1 J₃)
    (m₂ : D₅ ⊗ D₁ ⟶ A₁ ⊗ B₅) (m₃ : E₈ ⊗ E₄ ⟶ C₄ ⊗ A₈) (m₄ : F₃ ⊗ F₆ ⟶ C₆ ⊗ B₃)
    (m₅ : G₄ ⊗ G₉ ⟶ E₄ ⊗ A₉) (m₆ : H₄ ⊗ H₆ ⟶ F₆ ⊗ G₄) (m₇ : I₅ ⊗ I₀ ⟶ A₀ ⊗ D₅)
    (m₈ : J₀ ⊗ J₃ ⟶ I₀ ⊗ F₃)
    (hm₂ : path [ap, pT] ◁ m₂ ≫ pairCell c₁ e₅ =
      d₂ • pairCell (before (.ofCrossed S) f₅ hD₅ [pT]) (behind [ac] f₁))
    (hm₃ : path [Bb, be] ◁ m₃ ≫ pairCell e₄ c₈ =
      d₃ • pairCell (before (.ofCrossed S) p₈ hE₈ [be]) (behind [Bq] p₄))
    (hm₄ : path [ac, ce'] ◁ m₄ ≫
        pairCell (behind [ac] e₆) (before (.ofCrossed S) e₃ hB₃ [be]) =
      d₄ • pairCell q₃ q₆)
    (hm₅ : path [qb, be, eT] ◁ m₅ ≫ pairCell (before (.ofCrossed S) p₄ hE₄ [eT]) c₉ =
      d₅ • pairCell (behind [qb] r₄) r₉)
    (hm₆ : path [ae, eT] ◁ m₆ ≫ pairCell (before (.ofCrossed S) q₆ hF₆ [eT]) (behind [ab] r₄) =
      d₆ • pairCell s₄ s₆)
    (hm₇ : path [Bp] ◁ m₇ ≫ pairCell c₀ (behind [Ba] f₅) =
      d₇ • pairCell t₅ (before (.ofCrossed S) t₀ hI₀ [cp]))
    (hm₈ : path [Bn, ce'] ◁ m₈ ≫
        pairCell (before (.ofCrossed S) t₀ hI₀ [ce']) (behind [Ba] q₃) =
      d₈ • pairCell u₀ u₃) (R : C) :
    path [Bp, pT] ◁ flipProgramme (.ofCrossed S) m₂ m₃ m₄ m₅ m₆ m₇ m₈ hᵢ h₂ hE₈ hI₀ R ≫
        saddleRun S hBa hBac c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄
          c₈ h₈ c₉ R =
      (d₂ * d₃ * d₄ * d₅ * d₆ * d₇ * d₈) •
        windowRun S hBn hBa t₅ hI₅ f₁ c₇ cⱼ hⱼ u₀ hJ₀ u₃ hJ₃ s₄ s₆ cᵢ hᵢ c₂ h₂ p₈ hE₈ r₉ R := by
  let N := NeutralBraiding.ofCrossed S
  let Zi' := (S.action.F gi).obj Zi
  let Zj' := (S.action.F (gz * gj)).obj Zj
  have r17 := fun R => couponFront_sweep (behind_flip [Ba] hm₂) R
  have r18 := fun R => couponFront_sweep
    (behind_flip [Zj', Zi'] (before_flip N hm₃ hC₄ h₈ hE₈ hE₄ [eT])) R
  have r19 := fun R => couponFront_sweep
    (behind_flip [Zj', Ba] (before_flip N hm₄ hC₆ hB₃ hF₃ hF₆ [eT])) R
  have r20 := fun R => couponFront_sweep (behind_flip [Zj', Zi', Bq] hm₅) R
  have r21 := fun R => swapFrontInv_sweep N
    (behind_exchange [Zj', Zi'] (path_interchange N p₈ r₄ hE₈)) R
  have r22 := fun R => swapFrontInv_sweep N
    (behind_exchange [Zj', Zi'] (path_interchange N c₂ r₄ h₂)) R
  have r23 := fun R => swapFrontInv_sweep N
    (behind_exchange [Zj'] (path_interchange N (carry S (P := [Ba]) cᵢ hBa) r₄ hᵢ)) R
  have r24 := fun R => couponFront_sweep (behind_flip [Zj', Ba] hm₆) R
  have r25 := fun R => couponFront_sweep (before_flip N hm₇ h₀ hD₅ hI₅ hI₀ [pT]) R
  have r26 := fun R => swapFrontInv_sweep N (path_interchange N t₀ f₁ hI₀) R
  have r27 := fun R => swapFrontInv_sweep N (path_interchange N t₀ c₇ hI₀) R
  have r28 := fun R => swapFrontInv_sweep N (hA := hI₀)
    (carry_interchange S t₀ hI₀ (before N cⱼ hⱼ [eT]) hBn hBac) R
  have r29 := fun R => couponFront_sweep
    (behind_flip [Zj'] (before_flip N hm₈ hI₀ hF₃ hJ₀ hJ₃ [eT])) R
  simp only [N, Zi', Zj', behind_cons, behind_nil, List.cons_append, List.nil_append, List.append,
    before_before_one N p₈ hE₈, before_before_two N e₃ hB₃, before_before_one N t₀ hI₀,
    before_behind N Ba f₅ hD₅, before_behind N Ba q₃ hF₃, before_behind N Bq p₄ hE₄,
    before_behind N ac e₆ hC₆, before_carry]
      at r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29
  simp only [flipProgramme, windowRun, saddleRun, behind_cons, behind_nil, List.cons_append,
    List.nil_append, List.append, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [whiskerLeft_sweep_assoc, reassoc_of% r17, reassoc_of% r18, reassoc_of% r19,
    r20, reassoc_of% r21, reassoc_of% r22, reassoc_of% r23, reassoc_of% r24, reassoc_of% r25,
    reassoc_of% r26, reassoc_of% r27, reassoc_of% r28, reassoc_of% r29, Linear.comp_smul,
    Linear.smul_comp, smul_smul, Category.assoc]

end DefectTQFT.BookCells
