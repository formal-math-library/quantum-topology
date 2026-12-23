/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowRun

/-!
# The two saddles of a crossing

The first two flips of a crossing turn the edges at the two slits.  To meet them the triangle `5`
is bent and moved left past the left slit, and after them the triangle `7` with the right slit is
moved left past the left slit; the two things left behind cross there.

## Main definitions

* `DefectTQFT.BookCells.saddleProgramme`: what is done to the objects of the window.
* `DefectTQFT.BookCells.saddleRun`: the sweep after the two saddles.

## Main results

* `DefectTQFT.BookCells.saddleProgramme_windowRun`: the programme carries one sweep to the other.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C)
  {gi gj gz : G} {Bp pT Ba ap aT ab ab' bT Bb Bc cb cb' cT ce ce' eT Be Bq qe qT ac be Zi Zj : C}
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ : C}

/-- The sweep after the two saddles. -/
def saddleRun (hBa : S.grading.component gi (path [Ba]))
    (hBac : S.grading.component (gz * gj) (path [Ba, ac]))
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
    (c₉ : path [qe, eT] ⊗ A₉ ⟶ path [qT]) (R : C) :
    path [Bp, pT] ⊗
        (A₀ ⊗ (A₁ ⊗ (B₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R)))))))))))) ⟶
      path [(S.action.F (gz * gj)).obj Zj, (S.action.F gi).obj Zi, Bq, qT] ⊗ R :=
  let N := NeutralBraiding.ofCrossed S
  let Zi' := (S.action.F gi).obj Zi
  let Zj' := (S.action.F (gz * gj)).obj Zj
  sweep (before N c₀ h₀ [pT]) _ ≫ sweep (behind [Ba] c₁) _ ≫ sweep (behind [Ba] e₅) _ ≫
    sweep (behind [Ba, ac] c₇) _ ≫
    sweep (carry S (P := [Ba, ac]) (before N cⱼ hⱼ [eT]) hBac) _ ≫
    sweep (behind [Zj', Ba, ac] (before N e₆ hC₆ [eT])) _ ≫
    sweep (behind [Zj', Ba] (before N e₃ hB₃ [be, eT])) _ ≫
    sweep (behind [Zj'] (carry S (P := [Ba]) (before N cᵢ hᵢ [be, eT]) hBa)) _ ≫
    sweep (behind [Zj', Zi'] (before N c₂ h₂ [be, eT])) _ ≫
    sweep (behind [Zj', Zi'] (before N e₄ hC₄ [eT])) _ ≫
    sweep (behind [Zj', Zi'] (before N c₈ h₈ [eT])) _ ≫
    sweep (behind [Zj', Zi', Bq] c₉) R

/-- What the two saddles do to the objects of the window, from those after them to those
before. -/
def saddleProgramme (N : NeutralBraiding C) (m₀ : C₆ ⊗ C₄ ⟶ A₄ ⊗ A₆) (m₁ : B₅ ⊗ B₃ ⟶ A₃ ⊗ A₅)
    (hᵢ : N.mem Aᵢ) (h₂ : N.mem A₂) (h₄ : N.mem A₄) (hB₃ : N.mem B₃) (R : C) :
    A₀ ⊗ (A₁ ⊗ (B₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))))) ⟶
      A₀ ⊗ (A₁ ⊗ (A₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ (A₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))))) :=
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ swapFrontInv N hB₃ C₆ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ B₃ ◁ swapFrontInv N hᵢ C₆ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ B₃ ◁ Aᵢ ◁ swapFrontInv N h₂ C₆ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront m₀ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ swapFrontInv N hB₃ Aⱼ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ B₃ ◁ swapFrontInv N hᵢ Aⱼ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ B₃ ◁ Aᵢ ◁ swapFrontInv N h₂ Aⱼ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ swapFrontInv N h₄ Aⱼ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ swapFrontInv N hB₃ A₇ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ B₃ ◁ swapFrontInv N hᵢ A₇ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ B₃ ◁ Aᵢ ◁ swapFrontInv N h₂ A₇ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ swapFrontInv N h₄ A₇ _ ≫
  A₀ ◁ A₁ ◁ couponFront m₁ _ ≫
  A₀ ◁ A₁ ◁ A₃ ◁ swapFrontInv N hᵢ A₅ _ ≫
  A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ swapFrontInv N h₂ A₅ _ ≫
  A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ swapFrontInv N h₄ A₅ _

/-- **The two saddles of a crossing.** -/
theorem saddleProgramme_windowRun {d₀ d₁ : k}
    (hBa : S.grading.component gi (path [Ba])) (hBc : S.grading.component gj (path [Bc]))
    (hBbcb : S.grading.component gj (path [Bb, cb']))
    (hBab'cb : S.grading.component gj (path [Ba, ab', cb']))
    (hBabcb : S.grading.component (gz * gj) (path [Ba, ab, cb']))
    (hBac : S.grading.component (gz * gj) (path [Ba, ac]))
    (hZ : S.grading.component gz ((S.action.F gi).obj Zi))
    (c₀ : path [Bp] ⊗ A₀ ⟶ path [Ba, ap]) (h₀ : S.grading.component 1 A₀)
    (c₁ : path [ap, pT] ⊗ A₁ ⟶ path [aT]) (c₃ : path [aT] ⊗ A₃ ⟶ path [ab, bT])
    (cᵢ : path [ab] ⊗ Aᵢ ⟶ path [Zi, ab']) (hᵢ : S.grading.component 1 Aᵢ)
    (c₂ : path [Ba, ab'] ⊗ A₂ ⟶ path [Bb]) (h₂ : S.grading.component 1 A₂)
    (c₄ : path [Bb] ⊗ A₄ ⟶ path [Bc, cb]) (h₄ : S.grading.component 1 A₄)
    (c₅ : path [cb, bT] ⊗ A₅ ⟶ path [cT])
    (c₇ : path [cT] ⊗ A₇ ⟶ path [ce, eT])
    (cⱼ : path [ce] ⊗ Aⱼ ⟶ path [Zj, ce']) (hⱼ : S.grading.component 1 Aⱼ)
    (c₆ : path [Bc, ce'] ⊗ A₆ ⟶ path [Be]) (h₆ : S.grading.component 1 A₆)
    (c₈ : path [Be] ⊗ A₈ ⟶ path [Bq, qe]) (h₈ : S.grading.component 1 A₈)
    (c₉ : path [qe, eT] ⊗ A₉ ⟶ path [qT])
    (δ : path [bT] ⊗ A₅ ⟶ path [cb', cT]) (ω : path [Bb, cb'] ⊗ A₄ ⟶ path [Bc])
    (e₅ : path [aT] ⊗ B₅ ⟶ path [ac, cT]) (χ : path [ac] ⊗ B₃ ⟶ path [ab, cb'])
    (γ : path [cb', ce'] ⊗ C₆ ⟶ path [be]) (e₄ : path [Bb, be] ⊗ C₄ ⟶ path [Be])
    (e₆ : path [ce'] ⊗ C₆ ⟶ path [cb, be]) (hC₆ : S.grading.component 1 C₆)
    (e₃ : path [ac, cb] ⊗ B₃ ⟶ path [ab]) (hB₃ : S.grading.component 1 B₃)
    (hC₄ : S.grading.component 1 C₄)
    (m₀ : C₆ ⊗ C₄ ⟶ A₄ ⊗ A₆) (m₁ : B₅ ⊗ B₃ ⟶ A₃ ⊗ A₅)
    (hδ : pairCell (before (.ofCrossed S) c₄ h₄ [bT]) (behind [Bc] c₅) =
      path [Bb, bT] ◁ ((NeutralBraiding.ofCrossed S).β A₄ h₄ A₅).hom ≫
        pairCell (behind [Bb] δ) (before (.ofCrossed S) ω h₄ [cT]))
    (hγ : pairCell (before (.ofCrossed S) χ hB₃ [ce']) (behind [ab] γ) =
      path [ac, ce'] ◁ ((NeutralBraiding.ofCrossed S).β B₃ hB₃ C₆).hom ≫
        pairCell (behind [ac] e₆) (before (.ofCrossed S) e₃ hB₃ [be]))
    (hm₁ : path [aT] ◁ m₁ ≫ pairCell c₃ (behind [ab] δ) =
      d₁ • pairCell e₅ (before (.ofCrossed S) χ hB₃ [cT]))
    (hm₀ : path [Bb, cb', ce'] ◁ m₀ ≫ pairCell (before (.ofCrossed S) ω h₄ [ce']) c₆ =
      d₀ • pairCell (behind [Bb] γ) e₄) (R : C) :
    path [Bp, pT] ◁ saddleProgramme (.ofCrossed S) m₀ m₁ hᵢ h₂ h₄ hB₃ R ≫
        windowRun S hBa hBc c₀ h₀ c₁ c₃ cᵢ hᵢ c₂ h₂ c₄ h₄ c₅ c₇ cⱼ hⱼ c₆ h₆ c₈ h₈ c₉ R ≫
          crossFront S hZ Zj gj [Bq, qT] ▷ R =
      (d₁ * d₀) • saddleRun S hBa hBac c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄
        c₈ h₈ c₉ R := by
  let N := NeutralBraiding.ofCrossed S
  let Zi' := (S.action.F gi).obj Zi
  let Zj' := (S.action.F (gz * gj)).obj Zj
  have r1 := fun R => swapFrontInv_sweep N (behind_exchange [Zi'] hδ) R
  have r2 := fun R => swapFrontInv_sweep N (behind_exchange [Zi'] (path_interchange N c₂ δ h₂)) R
  have r3 := fun R => swapFrontInv_sweep N (path_interchange N (carry S (P := [Ba]) cᵢ hBa) δ hᵢ) R
  have r4 := fun R => couponFront_sweep (behind_flip [Ba] hm₁) R
  have r5 := fun R => swapFrontInv_sweep N (behind_exchange [Zi'] (path_interchange N ω c₇ h₄)) R
  have r6 := fun R => swapFrontInv_sweep N
    (behind_exchange [Zi'] (path_interchange N c₂ (behind [cb'] c₇) h₂)) R
  have r7 := fun R => swapFrontInv_sweep N
    (path_interchange N (carry S (P := [Ba]) cᵢ hBa) (behind [cb'] c₇) hᵢ) R
  have r8 := fun R => swapFrontInv_sweep N (behind_exchange [Ba] (path_interchange N χ c₇ hB₃)) R
  have r9 := fun R => swapFrontInv_sweep N (hA := h₄)
    (behind_exchange [Zi'] (carry_interchange S ω h₄ (before N cⱼ hⱼ [eT]) hBbcb hBc)) R
  have r10 := fun R => swapFrontInv_sweep N (hA := h₂)
    (behind_exchange [Zi'] (carry_interchange S (before N c₂ h₂ [cb']) h₂ (before N cⱼ hⱼ [eT])
      hBab'cb hBbcb)) R
  have hole := hole_interchange S hᵢ (V₀ := [Ba, ab', cb'])
    (before N (carry S (P := [Ba]) cᵢ hBa) hᵢ [cb']) (before N cⱼ hⱼ [eT]) hBabcb hZ hBab'cb
  have hole' : pairCell
      (before N (before N (carry S (P := [Ba]) cᵢ hBa) hᵢ [cb']) hᵢ [ce, eT])
      (behind [Zi'] (carry S (P := [Ba, ab', cb']) (before N cⱼ hⱼ [eT]) hBab'cb) ≫
        crossFront S hZ Zj gj [Ba, ab', cb', ce', eT]) =
      path [Ba, ab, cb', ce, eT] ◁ (N.β Aᵢ hᵢ Aⱼ).hom ≫
        pairCell (carry S (P := [Ba, ab, cb']) (before N cⱼ hⱼ [eT]) hBabcb)
          (behind [Zj'] (before N (before N (carry S (P := [Ba]) cᵢ hBa) hᵢ [cb']) hᵢ
            [ce', eT])) := by
    refine Eq.trans ?_ hole
    simp only [pairCell, Category.assoc]
    rfl
  have r11 := fun R => swapFrontInv_sweep N hole' R
  have r12 := fun R => swapFrontInv_sweep N (hA := hB₃)
    (carry_interchange S (behind [Ba] χ) hB₃ (before N cⱼ hⱼ [eT]) hBac hBabcb) R
  have r13 := fun R => couponFront_sweep
    (behind_flip [Zj', Zi'] (before_flip N hm₀ h₄ h₆ hC₆ hC₄ [eT])) R
  have r14 := fun R => swapFrontInv_sweep N
    (behind_exchange [Zj', Zi'] (path_interchange N c₂ (before N γ hC₆ [eT]) h₂)) R
  have r15 := fun R => swapFrontInv_sweep N (behind_exchange [Zj']
    (path_interchange N (carry S (P := [Ba]) cᵢ hBa) (before N γ hC₆ [eT]) hᵢ)) R
  have r16 := fun R => swapFrontInv_sweep N
    (behind_exchange [Zj', Ba] (before_exchange N hγ hB₃ hC₆ [eT])) R
  have x₉ := fun R => crossFront_sweep S (h := gj) (X := Zj) (U := [Bq, qe, eT]) (V := [Bq, qT]) hZ
    (behind [Bq] c₉) R
  have x₈ := fun R => crossFront_sweep S (h := gj) (X := Zj) (U := [Be, eT]) (V := [Bq, qe, eT]) hZ
    (before N c₈ h₈ [eT]) R
  have x₆ := fun R => crossFront_sweep S (h := gj) (X := Zj) (U := [Bc, ce', eT]) (V := [Be, eT]) hZ
    (before N c₆ h₆ [eT]) R
  have xω := fun R => crossFront_sweep S (h := gj) (X := Zj) (U := [Bb, cb', ce', eT])
    (V := [Bc, ce', eT]) hZ (before N ω h₄ [ce', eT]) R
  have x₂ := fun R => crossFront_sweep S (h := gj) (X := Zj) (U := [Ba, ab', cb', ce', eT])
    (V := [Bb, cb', ce', eT]) hZ (before N c₂ h₂ [cb', ce', eT]) R
  have split : ∀ {U V W A R : C} (φ : U ⊗ A ⟶ V) (f : V ⟶ W),
      sweep (φ ≫ f) R = sweep φ R ≫ f ▷ R := fun φ f => by simp [sweep]
  simp only [N, Zi', Zj', behind_cons, behind_nil, List.cons_append, List.nil_append, List.append,
    before_before_one N χ hB₃, before_before_two N c₂ h₂, before_before_two N ω h₄,
    before_before_two N e₃ hB₃, before_before_one N cᵢ hᵢ,
    before_behind N Ba χ hB₃, before_behind N Bb γ hC₆, before_behind N ab γ hC₆,
    before_behind N ac e₆ hC₆, before_carry, split]
      at x₂ x₆ x₈ x₉ xω r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
  simp only [saddleProgramme, windowRun, saddleRun, behind_cons, behind_nil, List.cons_append,
    List.nil_append, List.append, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [x₉, reassoc_of% x₈, reassoc_of% x₆, reassoc_of% xω, reassoc_of% x₂,
    whiskerLeft_sweep_assoc,
    reassoc_of% r1, reassoc_of% r2, reassoc_of% r3, reassoc_of% r4, reassoc_of% r5,
    reassoc_of% r6, reassoc_of% r7, reassoc_of% r8, reassoc_of% r9, reassoc_of% r10,
    reassoc_of% r11, reassoc_of% r12, reassoc_of% r13, reassoc_of% r14, reassoc_of% r15,
    reassoc_of% r16, Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc]

end DefectTQFT.BookCells
