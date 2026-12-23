/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookBackProgramme

/-!
# The window of a crossing, the letter run backwards

Run backwards, the programme of a crossing takes the sweep with the names of the slits exchanged
to the sweep after the saddles and that to the sweep of the window followed by the crossing of
the two things left behind, up to scalars, when each undone flip does so on its two cells.

## Main results

* `DefectTQFT.BookCells.saddleProgrammeBack_saddleRun`: the two saddles undone.
* `DefectTQFT.BookCells.flipProgrammeBack_windowRun`: the seven other flips undone.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Saddles

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C)
  {gi gj gz : G} {Bp pT Ba ap aT ab ab' bT Bb Bc cb cb' cT ce ce' eT Be Bq qe qT ac be Zi Zj : C}
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ : C}

/-- **The two saddles of a crossing undone.** -/
theorem saddleProgrammeBack_saddleRun {d₀ d₁ : k}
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
    (n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄) (n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃)
    (hδ : pairCell (before (.ofCrossed S) c₄ h₄ [bT]) (behind [Bc] c₅) =
      path [Bb, bT] ◁ ((NeutralBraiding.ofCrossed S).β A₄ h₄ A₅).hom ≫
        pairCell (behind [Bb] δ) (before (.ofCrossed S) ω h₄ [cT]))
    (hγ : pairCell (before (.ofCrossed S) χ hB₃ [ce']) (behind [ab] γ) =
      path [ac, ce'] ◁ ((NeutralBraiding.ofCrossed S).β B₃ hB₃ C₆).hom ≫
        pairCell (behind [ac] e₆) (before (.ofCrossed S) e₃ hB₃ [be]))
    (hn₁ : path [aT] ◁ n₁ ≫ pairCell e₅ (before (.ofCrossed S) χ hB₃ [cT]) =
      d₁ • pairCell c₃ (behind [ab] δ))
    (hn₀ : path [Bb, cb', ce'] ◁ n₀ ≫ pairCell (behind [Bb] γ) e₄ =
      d₀ • pairCell (before (.ofCrossed S) ω h₄ [ce']) c₆) (R : C) :
    path [Bp, pT] ◁ saddleProgrammeBack (.ofCrossed S) n₀ n₁ hᵢ h₂ h₄ hB₃ R ≫
        saddleRun S hBa hBac c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄ c₈ h₈ c₉ R =
      (d₀ * d₁) • (windowRun S hBa hBc c₀ h₀ c₁ c₃ cᵢ hᵢ c₂ h₂ c₄ h₄ c₅ c₇ cⱼ hⱼ c₆ h₆ c₈ h₈ c₉ R ≫
        crossFront S hZ Zj gj [Bq, qT] ▷ R) := by
  let N := NeutralBraiding.ofCrossed S
  let Zi' := (S.action.F gi).obj Zi
  let Zj' := (S.action.F (gz * gj)).obj Zj
  have r1 := fun R => swapFront_sweep N (behind_exchange [Zi'] hδ) R
  have r2 := fun R => swapFront_sweep N (behind_exchange [Zi'] (path_interchange N c₂ δ h₂)) R
  have r3 := fun R => swapFront_sweep N (path_interchange N (carry S (P := [Ba]) cᵢ hBa) δ hᵢ) R
  have r4 := fun R => couponFront_sweep (behind_flip [Ba] hn₁) R
  have r5 := fun R => swapFront_sweep N (behind_exchange [Zi'] (path_interchange N ω c₇ h₄)) R
  have r6 := fun R => swapFront_sweep N
    (behind_exchange [Zi'] (path_interchange N c₂ (behind [cb'] c₇) h₂)) R
  have r7 := fun R => swapFront_sweep N
    (path_interchange N (carry S (P := [Ba]) cᵢ hBa) (behind [cb'] c₇) hᵢ) R
  have r8 := fun R => swapFront_sweep N (behind_exchange [Ba] (path_interchange N χ c₇ hB₃)) R
  have r9 := fun R => swapFront_sweep N (hA := h₄)
    (behind_exchange [Zi'] (carry_interchange S ω h₄ (before N cⱼ hⱼ [eT]) hBbcb hBc)) R
  have r10 := fun R => swapFront_sweep N (hA := h₂)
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
  have r11 := fun R => swapFront_sweep N hole' R
  have r12 := fun R => swapFront_sweep N (hA := hB₃)
    (carry_interchange S (behind [Ba] χ) hB₃ (before N cⱼ hⱼ [eT]) hBac hBabcb) R
  have r13 := fun R => couponFront_sweep
    (behind_flip [Zj', Zi'] (before_flip N hn₀ hC₆ hC₄ h₄ h₆ [eT])) R
  have r14 := fun R => swapFront_sweep N
    (behind_exchange [Zj', Zi'] (path_interchange N c₂ (before N γ hC₆ [eT]) h₂)) R
  have r15 := fun R => swapFront_sweep N (behind_exchange [Zj']
    (path_interchange N (carry S (P := [Ba]) cᵢ hBa) (before N γ hC₆ [eT]) hᵢ)) R
  have r16 := fun R => swapFront_sweep N
    (behind_exchange [Zj', Ba] (before_exchange N hγ hB₃ hC₆ [eT])) R
  have x₉ := fun R => (crossFront_sweep S (h := gj) (X := Zj) (U := [Bq, qe, eT]) (V := [Bq, qT]) hZ
    (behind [Bq] c₉) R).symm
  have x₈ := fun R => (crossFront_sweep S (h := gj) (X := Zj) (U := [Be, eT]) (V := [Bq, qe, eT]) hZ
    (before N c₈ h₈ [eT]) R).symm
  have x₆ := fun R => (crossFront_sweep S (h := gj) (X := Zj) (U := [Bc, ce', eT]) (V := [Be, eT])
    hZ (before N c₆ h₆ [eT]) R).symm
  have xω := fun R => (crossFront_sweep S (h := gj) (X := Zj) (U := [Bb, cb', ce', eT])
    (V := [Bc, ce', eT]) hZ (before N ω h₄ [ce', eT]) R).symm
  have x₂ := fun R => (crossFront_sweep S (h := gj) (X := Zj) (U := [Ba, ab', cb', ce', eT])
    (V := [Bb, cb', ce', eT]) hZ (before N c₂ h₂ [cb', ce', eT]) R).symm
  have split : ∀ {U V W A R : C} (φ : U ⊗ A ⟶ V) (f : V ⟶ W),
      sweep (φ ≫ f) R = sweep φ R ≫ f ▷ R := fun φ f => by simp [sweep]
  simp only [N, Zi', Zj', behind_cons, behind_nil, List.cons_append, List.nil_append, List.append,
    before_before_one N χ hB₃, before_before_two N c₂ h₂, before_before_two N ω h₄,
    before_before_two N e₃ hB₃, before_before_one N cᵢ hᵢ,
    before_behind N Ba χ hB₃, before_behind N Bb γ hC₆, before_behind N ab γ hC₆,
    before_behind N ac e₆ hC₆, before_carry, split]
      at x₂ x₆ x₈ x₉ xω r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
  simp only [saddleProgrammeBack, windowRun, saddleRun, behind_cons, behind_nil, List.cons_append,
    List.nil_append, List.append, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [x₉, reassoc_of% x₈, reassoc_of% x₆, reassoc_of% xω, reassoc_of% x₂,
    whiskerLeft_sweep_assoc,
    reassoc_of% r1, reassoc_of% r2, reassoc_of% r3, reassoc_of% r4, reassoc_of% r5,
    reassoc_of% r6, reassoc_of% r7, reassoc_of% r8, reassoc_of% r9, reassoc_of% r10,
    reassoc_of% r11, reassoc_of% r12, reassoc_of% r13, reassoc_of% r14, reassoc_of% r15,
    reassoc_of% r16, Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc]

end Saddles

section Flips

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C)
  {gi gj gz : G}
  {Bp pT Ba ap aT ab ab' Bb cb cT ce ce' eT Be Bq qe qT ac be Zi Zj : C}
  {Bn cp ae aN bN qb En : C}
  {A₀ A₁ A₂ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃ : C}

/-- **The other seven flips of a crossing undone.** -/
theorem flipProgrammeBack_windowRun {d₂ d₃ d₄ d₅ d₆ d₇ d₈ : k}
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
    (n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁) (n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄) (n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆)
    (n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉) (n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆) (n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀)
    (n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃)
    (hn₂ : path [ap, pT] ◁ n₂ ≫
        pairCell (before (.ofCrossed S) f₅ hD₅ [pT]) (behind [ac] f₁) = d₂ • pairCell c₁ e₅)
    (hn₃ : path [Bb, be] ◁ n₃ ≫
        pairCell (before (.ofCrossed S) p₈ hE₈ [be]) (behind [Bq] p₄) = d₃ • pairCell e₄ c₈)
    (hn₄ : path [ac, ce'] ◁ n₄ ≫ pairCell q₃ q₆ =
      d₄ • pairCell (behind [ac] e₆) (before (.ofCrossed S) e₃ hB₃ [be]))
    (hn₅ : path [qb, be, eT] ◁ n₅ ≫ pairCell (behind [qb] r₄) r₉ =
      d₅ • pairCell (before (.ofCrossed S) p₄ hE₄ [eT]) c₉)
    (hn₆ : path [ae, eT] ◁ n₆ ≫ pairCell s₄ s₆ =
      d₆ • pairCell (before (.ofCrossed S) q₆ hF₆ [eT]) (behind [ab] r₄))
    (hn₇ : path [Bp] ◁ n₇ ≫ pairCell t₅ (before (.ofCrossed S) t₀ hI₀ [cp]) =
      d₇ • pairCell c₀ (behind [Ba] f₅))
    (hn₈ : path [Bn, ce'] ◁ n₈ ≫ pairCell u₀ u₃ =
      d₈ • pairCell (before (.ofCrossed S) t₀ hI₀ [ce']) (behind [Ba] q₃)) (R : C) :
    path [Bp, pT] ◁ flipProgrammeBack (.ofCrossed S) n₂ n₃ n₄ n₅ n₆ n₇ n₈ hᵢ h₂ hE₈ hI₀ R ≫
        windowRun S hBn hBa t₅ hI₅ f₁ c₇ cⱼ hⱼ u₀ hJ₀ u₃ hJ₃ s₄ s₆ cᵢ hᵢ c₂ h₂ p₈ hE₈ r₉ R =
      (d₈ * d₇ * d₆ * d₅ * d₄ * d₃ * d₂) •
        saddleRun S hBa hBac c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄
          c₈ h₈ c₉ R := by
  let N := NeutralBraiding.ofCrossed S
  let Zi' := (S.action.F gi).obj Zi
  let Zj' := (S.action.F (gz * gj)).obj Zj
  have r17 := fun R => couponFront_sweep (behind_flip [Ba] hn₂) R
  have r18 := fun R => couponFront_sweep
    (behind_flip [Zj', Zi'] (before_flip N hn₃ hE₈ hE₄ hC₄ h₈ [eT])) R
  have r19 := fun R => couponFront_sweep
    (behind_flip [Zj', Ba] (before_flip N hn₄ hF₃ hF₆ hC₆ hB₃ [eT])) R
  have r20 := fun R => couponFront_sweep (behind_flip [Zj', Zi', Bq] hn₅) R
  have r21 := fun R => swapFront_sweep N
    (behind_exchange [Zj', Zi'] (path_interchange N p₈ r₄ hE₈)) R
  have r22 := fun R => swapFront_sweep N
    (behind_exchange [Zj', Zi'] (path_interchange N c₂ r₄ h₂)) R
  have r23 := fun R => swapFront_sweep N
    (behind_exchange [Zj'] (path_interchange N (carry S (P := [Ba]) cᵢ hBa) r₄ hᵢ)) R
  have r24 := fun R => couponFront_sweep (behind_flip [Zj', Ba] hn₆) R
  have r25 := fun R => couponFront_sweep (before_flip N hn₇ hI₅ hI₀ h₀ hD₅ [pT]) R
  have r26 := fun R => swapFront_sweep N (path_interchange N t₀ f₁ hI₀) R
  have r27 := fun R => swapFront_sweep N (path_interchange N t₀ c₇ hI₀) R
  have r28 := fun R => swapFront_sweep N (hA := hI₀)
    (carry_interchange S t₀ hI₀ (before N cⱼ hⱼ [eT]) hBn hBac) R
  have r29 := fun R => couponFront_sweep
    (behind_flip [Zj'] (before_flip N hn₈ hJ₀ hJ₃ hI₀ hF₃ [eT])) R
  simp only [N, Zi', Zj', behind_cons, behind_nil, List.cons_append, List.nil_append, List.append,
    before_before_one N p₈ hE₈, before_before_two N e₃ hB₃, before_before_one N t₀ hI₀,
    before_behind N Ba f₅ hD₅, before_behind N Ba q₃ hF₃, before_behind N Bq p₄ hE₄,
    before_behind N ac e₆ hC₆, before_carry]
      at r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29
  simp only [flipProgrammeBack, windowRun, saddleRun, behind_cons, behind_nil, List.cons_append,
    List.nil_append, List.append, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [whiskerLeft_sweep_assoc, reassoc_of% r17, reassoc_of% r18, reassoc_of% r19,
    r20, reassoc_of% r21, reassoc_of% r22, reassoc_of% r23, reassoc_of% r24, reassoc_of% r25,
    reassoc_of% r26, reassoc_of% r27, reassoc_of% r28, reassoc_of% r29, Linear.comp_smul,
    Linear.smul_comp, smul_smul, Category.assoc]

end Flips

end DefectTQFT.BookCells

end
