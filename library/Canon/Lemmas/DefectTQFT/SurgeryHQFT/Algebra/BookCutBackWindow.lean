/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookBackProgramme
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutFlipWindow

/-!
# The flips of a crossing undone, with cuts

The programme of the letter run backwards carries the sweeps back, up to what is left behind, when
each of its flips and exchanges does so on its two cells.

## Main results

* `DefectTQFT.BookCells.saddleProgrammeBack_factors`, `flipProgrammeBack_factors`: the two halves.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open DefectTQFT.BookCells.Run (twoSteps frontMap Factors)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Saddles

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {ga gb gc gq gac gab gab' gab'cb gBbcb gBaab'cb gabcb gBaab' z₂ zᵢ zω zχ : G}
  {Bp pT Ba ap aT ab ab' bT Bb Bc cb cb' cT ce ce' eT Be Bq qe qT ac be : C}
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ : C}
  {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z₈ Z₉ Zᵢ Zⱼ Zδ Zω Zχ Zγ Y₃ Y₄ Y₅ Y₆ : C}

/-- **The two saddles of a crossing undone, with cuts.** -/
theorem saddleProgrammeBack_factors [MonoidalPreadditive C] [MonoidalLinear k C]
    (hBa : S.grading.component ga (path [Ba])) (hBa' : S.grading.component ga Ba)
    (hBb : S.grading.component gb (path [Bb])) (hBc : S.grading.component gc (path [Bc]))
    (hBq : S.grading.component gq (path [Bq]))
    (hac : S.grading.component gac (path [ac])) (hab : S.grading.component gab (path [ab]))
    (hab' : S.grading.component gab' (path [ab']))
    (hBaab' : S.grading.component gBaab' (path [Ba, ab']))
    (hab'cb : S.grading.component gab'cb (path [ab', cb']))
    (habcb : S.grading.component gabcb (path [ab, cb']))
    (hBbcb : S.grading.component gBbcb (path [Bb, cb']))
    (hBaab'cb : S.grading.component gBaab'cb (path [Ba, ab', cb']))
    (hZ₂ : S.grading.component z₂ Z₂) (hZᵢ : S.grading.component zᵢ Zᵢ)
    (hZω : S.grading.component zω Zω) (hZχ : S.grading.component zχ Zχ)
    (d₂ : z₂ * gb = gBaab') (d₂' : z₂ * gBbcb = gBaab'cb) (dBa : ga * gab' = gBaab')
    (dBa' : ga * gab'cb = gBaab'cb) (dᵢ : zᵢ * gab' = gab) (dᵢ' : zᵢ * gab'cb = gabcb)
    (dω : zω * gc = gBbcb) (dχ : zχ * gabcb = gac)
    (c₀ : path [Bp] ⊗ A₀ ⟶ path [Z₀, Ba, ap]) (h₀ : S.grading.component 1 A₀)
    (c₁ : path [ap, pT] ⊗ A₁ ⟶ path [Z₁, aT]) (c₃ : path [aT] ⊗ A₃ ⟶ path [Z₃, ab, bT])
    (cᵢ : path [ab] ⊗ Aᵢ ⟶ path [Zᵢ, ab']) (hᵢ : S.grading.component 1 Aᵢ)
    (c₂ : path [Ba, ab'] ⊗ A₂ ⟶ path [Z₂, Bb]) (h₂ : S.grading.component 1 A₂)
    (c₄ : path [Bb] ⊗ A₄ ⟶ path [Z₄, Bc, cb]) (h₄ : S.grading.component 1 A₄)
    (c₅ : path [cb, bT] ⊗ A₅ ⟶ path [Z₅, cT]) (c₇ : path [cT] ⊗ A₇ ⟶ path [Z₇, ce, eT])
    (cⱼ : path [ce] ⊗ Aⱼ ⟶ path [Zⱼ, ce']) (hⱼ : S.grading.component 1 Aⱼ)
    (c₆ : path [Bc, ce'] ⊗ A₆ ⟶ path [Z₆, Be]) (h₆ : S.grading.component 1 A₆)
    (c₈ : path [Be] ⊗ A₈ ⟶ path [Z₈, Bq, qe]) (h₈ : S.grading.component 1 A₈)
    (c₉ : path [qe, eT] ⊗ A₉ ⟶ path [Z₉, qT])
    (δ : path [bT] ⊗ A₅ ⟶ path [Zδ, cb', cT]) (ω : path [Bb, cb'] ⊗ A₄ ⟶ path [Zω, Bc])
    (e₅ : path [aT] ⊗ B₅ ⟶ path [Y₅, ac, cT]) (χ : path [ac] ⊗ B₃ ⟶ path [Zχ, ab, cb'])
    (γ : path [cb', ce'] ⊗ C₆ ⟶ path [Zγ, be]) (e₄ : path [Bb, be] ⊗ C₄ ⟶ path [Y₄, Be])
    (e₆ : path [ce'] ⊗ C₆ ⟶ path [Y₆, cb, be]) (hC₆ : S.grading.component 1 C₆)
    (e₃ : path [ac, cb] ⊗ B₃ ⟶ path [Y₃, ab]) (hB₃ : S.grading.component 1 B₃)
    (hC₄ : S.grading.component 1 C₄)
    (n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄) (n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃)
    (hδ : ∃ τ, path [Bb, bT] ◁ ((NeutralBraiding.ofCrossed S).β A₄ h₄ A₅).hom ≫
        twoSteps (carry S (P := [Bb]) δ hBb) (before (NeutralBraiding.ofCrossed S) ω h₄ [cT]) =
      twoSteps (before (NeutralBraiding.ofCrossed S) c₄ h₄ [bT]) (carry S (P := [Bc]) c₅ hBc) ≫ frontMap τ [Bc, cT])
    (hγ : ∃ τ, path [ac, ce'] ◁ ((NeutralBraiding.ofCrossed S).β B₃ hB₃ C₆).hom ≫
        twoSteps (carry S (P := [ac]) e₆ hac) (before (NeutralBraiding.ofCrossed S) e₃ hB₃ [be]) =
      twoSteps (before (NeutralBraiding.ofCrossed S) χ hB₃ [ce']) (carry S (P := [ab]) γ hab) ≫
        frontMap τ [ab, be])
    (hn₁ : ∃ τ, path [aT] ◁ n₁ ≫ twoSteps e₅ (before (NeutralBraiding.ofCrossed S) χ hB₃ [cT]) =
      twoSteps c₃ (carry S (P := [ab]) δ hab) ≫ frontMap τ [ab, cb', cT])
    (hn₀ : ∃ τ, path [Bb, cb', ce'] ◁ n₀ ≫ twoSteps (carry S (P := [Bb]) γ hBb) e₄ =
      twoSteps (before (NeutralBraiding.ofCrossed S) ω h₄ [ce']) c₆ ≫ frontMap τ [Be])
    (R : C) :
    Factors
      (cutSaddleWindow S hBa hac hBq c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄
        c₈ h₈ c₉)
      (cutWindow S hBa hBc hBq c₀ h₀ c₁ c₃ cᵢ hᵢ c₂ h₂ c₄ h₄ c₅ c₇ cⱼ hⱼ c₆ h₆ c₈ h₈ c₉)
      (saddleProgrammeBack (.ofCrossed S) n₀ n₁ hᵢ h₂ h₄ hB₃ R) := by
  let N := NeutralBraiding.ofCrossed S
  have e₂ := fun R => before_before_hole N c₂ h₂ (q := cb') R
  have eω := fun R => before_before_hole N ω h₄ (q := ce') R
  have e₃' := fun R => before_before_hole N e₃ hB₃ (q := be) R
  have eᵢ := fun R => before_before_one N cᵢ hᵢ (q := cb') R
  have eχ := fun R => before_before_hole_one N χ hB₃ (q := ce') R
  obtain ⟨_, s₁⟩ := hδ
  obtain ⟨_, s₂, -⟩ := exchange_twoSteps S c₂ h₂ (R := [bT]) δ d₂ hBaab' hZ₂ hBb
  obtain ⟨_, -, t₂⟩ := carry_cons S δ dBa hBa' hBa hab' hBaab'
  obtain ⟨_, s₃', -⟩ := exchange_twoSteps S cᵢ hᵢ (R := [bT]) δ dᵢ hab hZᵢ hab'
  have s₃ := carry_twoSteps S s₃' hBa
  obtain ⟨_, s₄'⟩ := hn₁
  have s₄ := carry_twoSteps S s₄' hBa
  obtain ⟨_, s₅, -⟩ := exchange_twoSteps S ω h₄ (R := [cT]) c₇ dω hBbcb hZω hBc
  obtain ⟨_, s₆, -⟩ := exchange_twoSteps S (V := [Bb, cb']) (before N c₂ h₂ [cb']) h₂ (R := [cT])
    c₇ d₂' hBaab'cb hZ₂ hBbcb
  obtain ⟨_, -, t₆⟩ := carry_cons S c₇ dBa' hBa' hBa hab'cb hBaab'cb
  obtain ⟨_, s₇', -⟩ := exchange_twoSteps S (V := [ab', cb']) (before N cᵢ hᵢ [cb']) hᵢ (R := [cT])
    c₇ dᵢ' habcb hZᵢ hab'cb
  have s₇ := carry_twoSteps S s₇' hBa
  obtain ⟨_, s₈', -⟩ := exchange_twoSteps S χ hB₃ (R := [cT]) c₇ dχ hac hZχ habcb
  have s₈ := carry_twoSteps S s₈' hBa
  let cⱼ' : path [ce, eT] ⊗ Aⱼ ⟶ path [Zⱼ, ce', eT] := before N cⱼ hⱼ [eT]
  obtain ⟨_, s₉, -⟩ := exchange_twoSteps S ω h₄ (R := [ce, eT]) cⱼ' dω hBbcb hZω hBc
  obtain ⟨_, s₁₀, -⟩ := exchange_twoSteps S (V := [Bb, cb']) (before N c₂ h₂ [cb']) h₂
    (R := [ce, eT]) cⱼ' d₂' hBaab'cb hZ₂ hBbcb
  obtain ⟨_, -, t₁₀⟩ := carry_cons S cⱼ' dBa' hBa' hBa hab'cb hBaab'cb
  obtain ⟨_, s₁₁', -⟩ := exchange_twoSteps S (V := [ab', cb']) (before N cᵢ hᵢ [cb']) hᵢ
    (R := [ce, eT]) cⱼ' dᵢ' habcb hZᵢ hab'cb
  have s₁₁ := carry_twoSteps S s₁₁' hBa
  obtain ⟨_, s₁₂', -⟩ := exchange_twoSteps S χ hB₃ (R := [ce, eT]) cⱼ' dχ hac hZχ habcb
  have s₁₂ := carry_twoSteps S s₁₂' hBa
  obtain ⟨_, s₁₃'⟩ := hn₀
  have s₁₃ := before_twoSteps N s₁₃' hC₆ hC₄ h₄ h₆ [eT]
  let γ' : path [cb', ce', eT] ⊗ C₆ ⟶ path [Zγ, be, eT] := before N γ hC₆ [eT]
  obtain ⟨_, s₁₄, -⟩ := exchange_twoSteps S c₂ h₂ (R := [cb', ce', eT]) γ' d₂ hBaab' hZ₂ hBb
  obtain ⟨_, -, t₁₄⟩ := carry_cons S γ' dBa hBa' hBa hab' hBaab'
  obtain ⟨_, s₁₅', -⟩ := exchange_twoSteps S cᵢ hᵢ (R := [cb', ce', eT]) γ' dᵢ hab hZᵢ hab'
  have s₁₅ := carry_twoSteps S s₁₅' hBa
  obtain ⟨_, s₁₆'⟩ := hγ
  have s₁₆ := carry_twoSteps S (before_twoSteps N s₁₆' hC₆ hB₃ hB₃ hC₆ [eT]) hBa
  simp only [N, γ', cⱼ', List.cons_append, List.nil_append, e₂, eω, e₃', eᵢ, eχ, before_carry]
    at s₂ t₂ s₆ s₇ s₉ s₁₀ s₁₁ s₁₃ s₁₄ s₁₅ s₁₆ t₆ t₁₀ t₁₄ s₁₂
  have a₀ := Factors.refl (R := R) (cutSaddleWindow S hBa hac hBq c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃
    hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄ c₈ h₈ c₉)
  dsimp only [cutWindow, cutSaddleWindow] at a₀ ⊢
  have a₁ := a₀.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.pair s₁₆ _
  have a₂ := a₁.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.pair s₁₅ _
  have a₃ := a₂.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₁₄ _
  have a₄ := a₃.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.pair s₁₄ _
  have a₅ := a₄.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₁₃ _
  have a₆ := a₅.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₁₂ _
  have a₇ := a₆.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.pair s₁₁ _
  have a₈ := a₇.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Run.Factors.step t₁₀ _
  have a₉ := a₈.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.pair s₁₀ _
  have a₁₀ := a₉.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.pair s₉ _
  have a₁₁ := a₁₀.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₈ _
  have a₁₂ := a₁₁.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₇ _
  have a₁₃ := a₁₂.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Run.Factors.step t₆ _
  have a₁₄ := a₁₃.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.pair s₆ _
  have a₁₅ := a₁₄.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.pair s₅ _
  have a₁₆ := a₁₅.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.pair s₄ _
  have a₁₇ := a₁₆.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₃ _
  have a₁₈ := a₁₇.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₂ _
  have a₁₉ := a₁₈.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₂ _
  have a₂₀ := a₁₉.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.pair s₁ _
  obtain ⟨τ, hτ⟩ := a₂₀
  refine ⟨τ, Eq.trans ?_ hτ⟩
  congr 2
  simp only [saddleProgrammeBack, swapFront, couponFront, NeutralBraiding.ofCrossed]
  monoidal


end Saddles

section Flips

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C)
  {ga gb gn gq gqb gac gab gab' gBaab' gBaac gBqqb z₂ zᵢ z₀ z₈ : G}
  {Bp pT Ba ap aT ab ab' Bb cb cT ce ce' eT Be Bq qe qT ac be : C}
  {Bn cp ae aN bN qb En : C}
  {A₀ A₁ A₂ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃ : C}
  {Z₀ Z₁ Z₂ Z₇ Z₈ Z₉ Zᵢ Zⱼ Y₃ Y₄ Y₅ Y₆ X₁ X₅ W₄ W₈ V₃ V₆ U₄ U₉ T₄ T₆ S₀ S₅ P₀ P₃ : C}

/-- **The other seven flips of a crossing undone, with cuts.** -/
theorem flipProgrammeBack_factors
    (hBa : S.grading.component ga (path [Ba])) (hBa' : S.grading.component ga Ba)
    (hBb : S.grading.component gb (path [Bb])) (hBn : S.grading.component gn (path [Bn]))
    (hBq : S.grading.component gq (path [Bq])) (hBq' : S.grading.component gq Bq)
    (hqb : S.grading.component gqb (path [qb])) (hac : S.grading.component gac (path [ac]))
    (hab : S.grading.component gab (path [ab])) (hab' : S.grading.component gab' (path [ab']))
    (hBaab' : S.grading.component gBaab' (path [Ba, ab']))
    (hBaac : S.grading.component gBaac (path [Ba, ac]))
    (hBqqb : S.grading.component gBqqb (path [Bq, qb]))
    (hZ₂ : S.grading.component z₂ Z₂) (hZᵢ : S.grading.component zᵢ Zᵢ)
    (hS₀ : S.grading.component z₀ S₀) (hW₈ : S.grading.component z₈ W₈)
    (d₂ : z₂ * gb = gBaab') (dᵢ : zᵢ * gab' = gab) (d₀ : z₀ * gBaac = gn)
    (d₈ : z₈ * gBqqb = gb) (dBa : ga * gab' = gBaab') (dac : ga * gac = gBaac)
    (dBq : gq * gqb = gBqqb)
    (c₀ : path [Bp] ⊗ A₀ ⟶ path [Z₀, Ba, ap]) (h₀ : S.grading.component 1 A₀)
    (c₁ : path [ap, pT] ⊗ A₁ ⟶ path [Z₁, aT]) (e₅ : path [aT] ⊗ B₅ ⟶ path [Y₅, ac, cT])
    (c₇ : path [cT] ⊗ A₇ ⟶ path [Z₇, ce, eT])
    (cⱼ : path [ce] ⊗ Aⱼ ⟶ path [Zⱼ, ce']) (hⱼ : S.grading.component 1 Aⱼ)
    (e₆ : path [ce'] ⊗ C₆ ⟶ path [Y₆, cb, be]) (hC₆ : S.grading.component 1 C₆)
    (e₃ : path [ac, cb] ⊗ B₃ ⟶ path [Y₃, ab]) (hB₃ : S.grading.component 1 B₃)
    (cᵢ : path [ab] ⊗ Aᵢ ⟶ path [Zᵢ, ab']) (hᵢ : S.grading.component 1 Aᵢ)
    (c₂ : path [Ba, ab'] ⊗ A₂ ⟶ path [Z₂, Bb]) (h₂ : S.grading.component 1 A₂)
    (e₄ : path [Bb, be] ⊗ C₄ ⟶ path [Y₄, Be]) (hC₄ : S.grading.component 1 C₄)
    (c₈ : path [Be] ⊗ A₈ ⟶ path [Z₈, Bq, qe]) (h₈ : S.grading.component 1 A₈)
    (c₉ : path [qe, eT] ⊗ A₉ ⟶ path [Z₉, qT])
    (f₅ : path [ap] ⊗ D₅ ⟶ path [X₅, ac, cp]) (hD₅ : S.grading.component 1 D₅)
    (f₁ : path [cp, pT] ⊗ D₁ ⟶ path [X₁, cT])
    (p₈ : path [Bb] ⊗ E₈ ⟶ path [W₈, Bq, qb]) (hE₈ : S.grading.component 1 E₈)
    (p₄ : path [qb, be] ⊗ E₄ ⟶ path [W₄, qe]) (hE₄ : S.grading.component 1 E₄)
    (q₃ : path [ac, ce'] ⊗ F₃ ⟶ path [V₃, ae]) (hF₃ : S.grading.component 1 F₃)
    (q₆ : path [ae] ⊗ F₆ ⟶ path [V₆, ab, be]) (hF₆ : S.grading.component 1 F₆)
    (r₄ : path [be, eT] ⊗ G₄ ⟶ path [U₄, bN]) (r₉ : path [qb, bN] ⊗ G₉ ⟶ path [U₉, qT])
    (s₄ : path [ae, eT] ⊗ H₄ ⟶ path [T₄, aN]) (s₆ : path [aN] ⊗ H₆ ⟶ path [T₆, ab, bN])
    (t₅ : path [Bp] ⊗ I₅ ⟶ path [S₅, Bn, cp]) (hI₅ : S.grading.component 1 I₅)
    (t₀ : path [Bn] ⊗ I₀ ⟶ path [S₀, Ba, ac]) (hI₀ : S.grading.component 1 I₀)
    (u₀ : path [Bn, ce'] ⊗ J₀ ⟶ path [P₀, En]) (hJ₀ : S.grading.component 1 J₀)
    (u₃ : path [En] ⊗ J₃ ⟶ path [P₃, Ba, ae]) (hJ₃ : S.grading.component 1 J₃)
    (n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁) (n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄) (n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆)
    (n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉) (n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆) (n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀)
    (n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃)
    (hn₂ : ∃ τ, path [ap, pT] ◁ n₂ ≫
        twoSteps (before (NeutralBraiding.ofCrossed S) f₅ hD₅ [pT]) (carry S (P := [ac]) f₁ hac) =
      twoSteps c₁ e₅ ≫
        frontMap τ [ac, cT])
    (hn₃ : ∃ τ, path [Bb, be] ◁ n₃ ≫
        twoSteps (before (NeutralBraiding.ofCrossed S) p₈ hE₈ [be]) (carry S (P := [Bq]) p₄ hBq) =
      twoSteps e₄ c₈ ≫
        frontMap τ [Bq, qe])
    (hn₄ : ∃ τ, path [ac, ce'] ◁ n₄ ≫
        twoSteps q₃ q₆ =
      twoSteps (carry S (P := [ac]) e₆ hac) (before (NeutralBraiding.ofCrossed S) e₃ hB₃ [be]) ≫
        frontMap τ [ab, be])
    (hn₅ : ∃ τ, path [qb, be, eT] ◁ n₅ ≫
        twoSteps (carry S (P := [qb]) r₄ hqb) r₉ =
      twoSteps (before (NeutralBraiding.ofCrossed S) p₄ hE₄ [eT]) c₉ ≫
        frontMap τ [qT])
    (hn₆ : ∃ τ, path [ae, eT] ◁ n₆ ≫
        twoSteps s₄ s₆ =
      twoSteps (before (NeutralBraiding.ofCrossed S) q₆ hF₆ [eT]) (carry S (P := [ab]) r₄ hab) ≫
        frontMap τ [ab, bN])
    (hn₇ : ∃ τ, path [Bp] ◁ n₇ ≫
        twoSteps t₅ (before (NeutralBraiding.ofCrossed S) t₀ hI₀ [cp]) =
      twoSteps c₀ (carry S (P := [Ba]) f₅ hBa) ≫
        frontMap τ [Ba, ac, cp])
    (hn₈ : ∃ τ, path [Bn, ce'] ◁ n₈ ≫
        twoSteps u₀ u₃ =
      twoSteps (before (NeutralBraiding.ofCrossed S) t₀ hI₀ [ce']) (carry S (P := [Ba]) q₃ hBa) ≫
        frontMap τ [Ba, ae])
    (R : C) :
    Factors
      (cutWindow S hBn hBa hBq t₅ hI₅ f₁ c₇ cⱼ hⱼ u₀ hJ₀ u₃ hJ₃ s₄ s₆ cᵢ hᵢ c₂ h₂ p₈ hE₈ r₉)
      (cutSaddleWindow S hBa hac hBq c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄
        c₈ h₈ c₉)
      (flipProgrammeBack (.ofCrossed S) n₂ n₃ n₄ n₅ n₆ n₇ n₈ hᵢ h₂ hE₈ hI₀ R) := by
  let N := NeutralBraiding.ofCrossed S
  have e₃' := fun R => before_before_hole N e₃ hB₃ (q := be) R
  have e₈' := fun R => before_before_hole_one N p₈ hE₈ (q := be) R
  have e₀ := fun R => before_before_hole_one N t₀ hI₀ (q := cp) R
  have e₀' := fun R => before_before_hole_one N t₀ hI₀ (q := ce') R
  obtain ⟨_, k₁'⟩ := hn₂
  have k₁ := carry_twoSteps S k₁' hBa
  obtain ⟨_, k₂'⟩ := hn₃
  have k₂ := before_twoSteps N k₂' hE₈ hE₄ hC₄ h₈ [eT]
  obtain ⟨_, k₃'⟩ := hn₄
  have k₃ := carry_twoSteps S (before_twoSteps N k₃' hF₃ hF₆ hC₆ hB₃ [eT]) hBa
  obtain ⟨_, k₄'⟩ := hn₅
  have k₄ := carry_twoSteps S k₄' hBq
  obtain ⟨_, t₄, -⟩ := carry_cons S r₄ dBq hBq' hBq hqb hBqqb
  obtain ⟨_, k₅, -⟩ := exchange_twoSteps S p₈ hE₈ (R := [be, eT]) r₄ d₈ hBb hW₈ hBqqb
  obtain ⟨_, k₆, -⟩ := exchange_twoSteps S c₂ h₂ (R := [be, eT]) r₄ d₂ hBaab' hZ₂ hBb
  obtain ⟨_, -, t₆⟩ := carry_cons S r₄ dBa hBa' hBa hab' hBaab'
  obtain ⟨_, k₇', -⟩ := exchange_twoSteps S cᵢ hᵢ (R := [be, eT]) r₄ dᵢ hab hZᵢ hab'
  have k₇ := carry_twoSteps S k₇' hBa
  obtain ⟨_, k₈'⟩ := hn₆
  have k₈ := carry_twoSteps S k₈' hBa
  obtain ⟨_, k₉'⟩ := hn₇
  have k₉ := before_twoSteps N k₉' hI₅ hI₀ h₀ hD₅ [pT]
  obtain ⟨_, t₁₀, -⟩ := carry_cons S f₁ dac hBa' hBa hac hBaac
  obtain ⟨_, k₁₀, -⟩ := exchange_twoSteps S t₀ hI₀ (R := [cp, pT]) f₁ d₀ hBn hS₀ hBaac
  obtain ⟨_, t₁₁, -⟩ := carry_cons S c₇ dac hBa' hBa hac hBaac
  obtain ⟨_, k₁₁, -⟩ := exchange_twoSteps S t₀ hI₀ (R := [cT]) c₇ d₀ hBn hS₀ hBaac
  let cⱼ' : path [ce, eT] ⊗ Aⱼ ⟶ path [Zⱼ, ce', eT] := before N cⱼ hⱼ [eT]
  obtain ⟨_, t₁₂, -⟩ := carry_cons S cⱼ' dac hBa' hBa hac hBaac
  obtain ⟨_, k₁₂, -⟩ := exchange_twoSteps S t₀ hI₀ (R := [ce, eT]) cⱼ' d₀ hBn hS₀ hBaac
  obtain ⟨_, k₁₃'⟩ := hn₈
  have k₁₃ := before_twoSteps N k₁₃' hJ₀ hJ₃ hI₀ hF₃ [eT]
  simp only [N, cⱼ', List.cons_append, List.nil_append, e₃', e₈', e₀, e₀', before_carry]
    at k₁ k₂ k₃ k₄ t₄ k₅ k₆ t₆ k₇ k₈ k₉ t₁₀ k₁₀ t₁₁ k₁₁ t₁₂ k₁₂ k₁₃
  have a₀ := Factors.refl (R := R) (cutWindow S hBn hBa hBq t₅ hI₅ f₁ c₇ cⱼ hⱼ u₀ hJ₀ u₃ hJ₃ s₄ s₆
    cᵢ hᵢ c₂ h₂ p₈ hE₈ r₉)
  dsimp only [cutWindow, cutSaddleWindow] at a₀ ⊢
  have a₁ := a₀.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₁₃ _
  have a₂ := a₁.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₁₂ _
  have a₃ := a₂.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₁₂ _
  have a₄ := a₃.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.pair k₁₁ _
  have a₅ := a₄.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₁₁ _
  have a₆ := a₅.trans <|
    Factors.cons _ <| Factors.pair k₁₀ _
  have a₇ := a₆.trans <|
    Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₁₀ _
  have a₈ := a₇.trans <|
    Factors.pair k₉ _
  have a₉ := a₈.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.pair k₈ _
  have a₁₀ := a₉.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.pair k₇ _
  have a₁₁ := a₁₀.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₆ _
  have a₁₂ := a₁₁.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₆ _
  have a₁₃ := a₁₂.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₅ _
  have a₁₄ := a₁₃.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Run.Factors.step t₄ _
  have a₁₅ := a₁₄.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.pair k₄ _
  have a₁₆ := a₁₅.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.pair k₃ _
  have a₁₇ := a₁₆.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₂ _
  have a₁₈ := a₁₇.trans <|
    Factors.cons _ <| Factors.pair k₁ _
  obtain ⟨τ, hτ⟩ := a₁₈
  refine ⟨τ, Eq.trans ?_ hτ⟩
  congr 2
  simp only [flipProgrammeBack, swapFront, couponFront, NeutralBraiding.ofCrossed]
  monoidal


end Flips

end DefectTQFT.BookCells

end
