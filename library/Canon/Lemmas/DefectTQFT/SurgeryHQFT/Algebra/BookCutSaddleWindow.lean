/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutRules
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowSaddles

/-!
# The two saddles of a crossing, with cuts

Every cell of the window may leave something behind.  The saddle programme then carries the sweep
of the window to that after the two saddles up to what is left behind, when the two flips and the
two exchanges at them do so.

## Main definitions

* `DefectTQFT.BookCells.cutWindow`, `cutSaddleWindow`: the two sweeps.

## Main results

* `DefectTQFT.BookCells.saddleProgramme_factors`: the factorisation.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open DefectTQFT.BookCells.Run (twoSteps frontMap Factors)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

/-- A cell with a hole before an edge and then before others. -/
theorem before_before_hole {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (N : NeutralBraiding C) {A u u' z v q : C} (φ : path [u, u'] ⊗ A ⟶ path [z, v]) (hA : N.mem A)
    (R : List C) :
    before N (U := [u, u', q]) (V := [z, v, q]) (before N φ hA [q]) hA R =
      before N φ hA (q :: R) := by
  simp only [before, rightCell, path, List.cons_append, List.nil_append, appIso_cons_hom,
    appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, β_inv_tensor_right, β_inv_unit]
  monoidal

/-- A cell with a hole before an edge and then before others, one edge pushed to two. -/
theorem before_before_hole_one {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (N : NeutralBraiding C) {A u z v v' q : C} (φ : path [u] ⊗ A ⟶ path [z, v, v']) (hA : N.mem A)
    (R : List C) :
    before N (U := [u, q]) (V := [z, v, v', q]) (before N φ hA [q]) hA R =
      before N φ hA (q :: R) := by
  simp only [before, rightCell, path, List.cons_append, List.nil_append, appIso_cons_hom,
    appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, β_inv_tensor_right, β_inv_unit]
  monoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {ga gb gc gq gac gab gab' gab'cb gBbcb gBaab'cb gabcb gBaab' z₂ zᵢ zω zχ : G}
  {Bp pT Ba ap aT ab ab' bT Bb Bc cb cb' cT ce ce' eT Be Bq qe qT ac be : C}
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ : C}
  {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z₈ Z₉ Zᵢ Zⱼ Zδ Zω Zχ Zγ Y₃ Y₄ Y₅ Y₆ : C}

/-- The sweep of a window whose cells may leave something behind. -/
def cutWindow (hBa : S.grading.component ga (path [Ba])) (hBc : S.grading.component gc (path [Bc]))
    (hBq : S.grading.component gq (path [Bq]))
    (c₀ : path [Bp] ⊗ A₀ ⟶ path [Z₀, Ba, ap]) (h₀ : S.grading.component 1 A₀)
    (c₁ : path [ap, pT] ⊗ A₁ ⟶ path [Z₁, aT]) (c₃ : path [aT] ⊗ A₃ ⟶ path [Z₃, ab, bT])
    (cᵢ : path [ab] ⊗ Aᵢ ⟶ path [Zᵢ, ab']) (hᵢ : S.grading.component 1 Aᵢ)
    (c₂ : path [Ba, ab'] ⊗ A₂ ⟶ path [Z₂, Bb]) (h₂ : S.grading.component 1 A₂)
    (c₄ : path [Bb] ⊗ A₄ ⟶ path [Z₄, Bc, cb]) (h₄ : S.grading.component 1 A₄)
    (c₅ : path [cb, bT] ⊗ A₅ ⟶ path [Z₅, cT]) (c₇ : path [cT] ⊗ A₇ ⟶ path [Z₇, ce, eT])
    (cⱼ : path [ce] ⊗ Aⱼ ⟶ path [Zⱼ, ce']) (hⱼ : S.grading.component 1 Aⱼ)
    (c₆ : path [Bc, ce'] ⊗ A₆ ⟶ path [Z₆, Be]) (h₆ : S.grading.component 1 A₆)
    (c₈ : path [Be] ⊗ A₈ ⟶ path [Z₈, Bq, qe]) (h₈ : S.grading.component 1 A₈)
    (c₉ : path [qe, eT] ⊗ A₉ ⟶ path [Z₉, qT]) : Run [Bp, pT] [Bq, qT] :=
  let N := NeutralBraiding.ofCrossed S
  .cons (before N c₀ h₀ [pT]) <| .cons (carry S (P := [Ba]) c₁ hBa) <|
  .cons (carry S (P := [Ba]) c₃ hBa) <|
  .cons (carry S (P := [Ba]) (before N cᵢ hᵢ [bT]) hBa) <|
  .cons (before N c₂ h₂ [bT]) <| .cons (before N c₄ h₄ [bT]) <|
  .cons (carry S (P := [Bc]) c₅ hBc) <| .cons (carry S (P := [Bc]) c₇ hBc) <|
  .cons (carry S (P := [Bc]) (before N cⱼ hⱼ [eT]) hBc) <|
  .cons (before N c₆ h₆ [eT]) <| .cons (before N c₈ h₈ [eT]) <|
  .cons (carry S (P := [Bq]) c₉ hBq) (.nil _)

/-- The sweep after the two saddles, whose cells may leave something behind. -/
def cutSaddleWindow (hBa : S.grading.component ga (path [Ba]))
    (hac : S.grading.component gac (path [ac])) (hBq : S.grading.component gq (path [Bq]))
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
    (c₉ : path [qe, eT] ⊗ A₉ ⟶ path [Z₉, qT]) : Run [Bp, pT] [Bq, qT] :=
  let N := NeutralBraiding.ofCrossed S
  .cons (before N c₀ h₀ [pT]) <| .cons (carry S (P := [Ba]) c₁ hBa) <|
  .cons (carry S (P := [Ba]) e₅ hBa) <|
  .cons (carry S (P := [Ba]) (carry S (P := [ac]) c₇ hac) hBa) <|
  .cons (carry S (P := [Ba]) (carry S (P := [ac]) (before N cⱼ hⱼ [eT]) hac) hBa) <|
  .cons (carry S (P := [Ba]) (carry S (P := [ac]) (before N e₆ hC₆ [eT]) hac) hBa) <|
  .cons (carry S (P := [Ba]) (before N e₃ hB₃ [be, eT]) hBa) <|
  .cons (carry S (P := [Ba]) (before N cᵢ hᵢ [be, eT]) hBa) <|
  .cons (before N c₂ h₂ [be, eT]) <| .cons (before N e₄ hC₄ [eT]) <|
  .cons (before N c₈ h₈ [eT]) <| .cons (carry S (P := [Bq]) c₉ hBq) (.nil _)

/-- **The two saddles of a crossing with cuts.** -/
theorem saddleProgramme_factors [MonoidalPreadditive C] [MonoidalLinear k C]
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
    (m₀ : C₆ ⊗ C₄ ⟶ A₄ ⊗ A₆) (m₁ : B₅ ⊗ B₃ ⟶ A₃ ⊗ A₅)
    (hδ : ∃ τ, path [Bb, bT] ◁ ((NeutralBraiding.ofCrossed S).β A₄ h₄ A₅).inv ≫
        twoSteps (before (.ofCrossed S) c₄ h₄ [bT]) (carry S (P := [Bc]) c₅ hBc) =
      twoSteps (carry S (P := [Bb]) δ hBb) (before (.ofCrossed S) ω h₄ [cT]) ≫ frontMap τ [Bc, cT])
    (hγ : ∃ τ, path [ac, ce'] ◁ ((NeutralBraiding.ofCrossed S).β B₃ hB₃ C₆).inv ≫
        twoSteps (before (.ofCrossed S) χ hB₃ [ce']) (carry S (P := [ab]) γ hab) =
      twoSteps (carry S (P := [ac]) e₆ hac) (before (.ofCrossed S) e₃ hB₃ [be]) ≫
        frontMap τ [ab, be])
    (hm₁ : ∃ τ, path [aT] ◁ m₁ ≫ twoSteps c₃ (carry S (P := [ab]) δ hab) =
      twoSteps e₅ (before (.ofCrossed S) χ hB₃ [cT]) ≫ frontMap τ [ab, cb', cT])
    (hm₀ : ∃ τ, path [Bb, cb', ce'] ◁ m₀ ≫ twoSteps (before (.ofCrossed S) ω h₄ [ce']) c₆ =
      twoSteps (carry S (P := [Bb]) γ hBb) e₄ ≫ frontMap τ [Be])
    (R : C) :
    Factors (cutWindow S hBa hBc hBq c₀ h₀ c₁ c₃ cᵢ hᵢ c₂ h₂ c₄ h₄ c₅ c₇ cⱼ hⱼ c₆ h₆ c₈ h₈ c₉)
      (cutSaddleWindow S hBa hac hBq c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄
        c₈ h₈ c₉)
      (saddleProgramme (.ofCrossed S) m₀ m₁ hᵢ h₂ h₄ hB₃ R) := by
  let N := NeutralBraiding.ofCrossed S
  have e₂ := fun R => before_before_hole N c₂ h₂ (q := cb') R
  have eω := fun R => before_before_hole N ω h₄ (q := ce') R
  have e₃' := fun R => before_before_hole N e₃ hB₃ (q := be) R
  have eᵢ := fun R => before_before_one N cᵢ hᵢ (q := cb') R
  have eχ := fun R => before_before_hole_one N χ hB₃ (q := ce') R
  obtain ⟨_, s₁⟩ := hδ
  obtain ⟨_, -, s₂⟩ := exchange_twoSteps S c₂ h₂ (R := [bT]) δ d₂ hBaab' hZ₂ hBb
  obtain ⟨_, t₂, -⟩ := carry_cons S δ dBa hBa' hBa hab' hBaab'
  obtain ⟨_, -, s₃'⟩ := exchange_twoSteps S cᵢ hᵢ (R := [bT]) δ dᵢ hab hZᵢ hab'
  have s₃ := carry_twoSteps S s₃' hBa
  obtain ⟨_, s₄'⟩ := hm₁
  have s₄ := carry_twoSteps S s₄' hBa
  obtain ⟨_, -, s₅⟩ := exchange_twoSteps S ω h₄ (R := [cT]) c₇ dω hBbcb hZω hBc
  obtain ⟨_, -, s₆⟩ := exchange_twoSteps S (V := [Bb, cb']) (before N c₂ h₂ [cb']) h₂ (R := [cT])
    c₇ d₂' hBaab'cb hZ₂ hBbcb
  obtain ⟨_, t₆, -⟩ := carry_cons S c₇ dBa' hBa' hBa hab'cb hBaab'cb
  obtain ⟨_, -, s₇'⟩ := exchange_twoSteps S (V := [ab', cb']) (before N cᵢ hᵢ [cb']) hᵢ (R := [cT])
    c₇ dᵢ' habcb hZᵢ hab'cb
  have s₇ := carry_twoSteps S s₇' hBa
  obtain ⟨_, -, s₈'⟩ := exchange_twoSteps S χ hB₃ (R := [cT]) c₇ dχ hac hZχ habcb
  have s₈ := carry_twoSteps S s₈' hBa
  let cⱼ' : path [ce, eT] ⊗ Aⱼ ⟶ path [Zⱼ, ce', eT] := before N cⱼ hⱼ [eT]
  obtain ⟨_, -, s₉⟩ := exchange_twoSteps S ω h₄ (R := [ce, eT]) cⱼ' dω hBbcb hZω hBc
  obtain ⟨_, -, s₁₀⟩ := exchange_twoSteps S (V := [Bb, cb']) (before N c₂ h₂ [cb']) h₂
    (R := [ce, eT]) cⱼ' d₂' hBaab'cb hZ₂ hBbcb
  obtain ⟨_, t₁₀, -⟩ := carry_cons S cⱼ' dBa' hBa' hBa hab'cb hBaab'cb
  obtain ⟨_, -, s₁₁'⟩ := exchange_twoSteps S (V := [ab', cb']) (before N cᵢ hᵢ [cb']) hᵢ
    (R := [ce, eT]) cⱼ' dᵢ' habcb hZᵢ hab'cb
  have s₁₁ := carry_twoSteps S s₁₁' hBa
  obtain ⟨_, -, s₁₂'⟩ := exchange_twoSteps S χ hB₃ (R := [ce, eT]) cⱼ' dχ hac hZχ habcb
  have s₁₂ := carry_twoSteps S s₁₂' hBa
  obtain ⟨_, s₁₃'⟩ := hm₀
  have s₁₃ := before_twoSteps N s₁₃' h₄ h₆ hC₆ hC₄ [eT]
  let γ' : path [cb', ce', eT] ⊗ C₆ ⟶ path [Zγ, be, eT] := before N γ hC₆ [eT]
  obtain ⟨_, -, s₁₄⟩ := exchange_twoSteps S c₂ h₂ (R := [cb', ce', eT]) γ' d₂ hBaab' hZ₂ hBb
  obtain ⟨_, t₁₄, -⟩ := carry_cons S γ' dBa hBa' hBa hab' hBaab'
  obtain ⟨_, -, s₁₅'⟩ := exchange_twoSteps S cᵢ hᵢ (R := [cb', ce', eT]) γ' dᵢ hab hZᵢ hab'
  have s₁₅ := carry_twoSteps S s₁₅' hBa
  obtain ⟨_, s₁₆'⟩ := hγ
  have s₁₆ := carry_twoSteps S (before_twoSteps N s₁₆' hB₃ hC₆ hC₆ hB₃ [eT]) hBa
  simp only [N, γ', cⱼ', List.cons_append, List.nil_append, e₂, eω, e₃', eᵢ, eχ, before_carry]
    at s₂ t₂ s₆ s₇ s₉ s₁₀ s₁₁ s₁₃ s₁₄ s₁₅ s₁₆ t₆ t₁₀ t₁₄ s₁₂
  dsimp only [cutWindow, cutSaddleWindow]
  have a₁ := (Factors.refl (R := R) _).trans
    ((((((Factors.pair s₁ (Run.cons (carry S (P := [Bc]) c₇ hBc) (Run.cons
      (carry S (P := [Bc]) (before N cⱼ hⱼ [eT]) hBc) (Run.cons (before N c₆ h₆ [eT])
      (Run.cons (before N c₈ h₈ [eT]) (Run.cons (carry S (P := [Bq]) c₉ hBq)
        (Run.nil [Bq, qT]))))))).cons (before N c₂ h₂ [bT])).cons
          (carry S (P := [Ba]) (before N cᵢ hᵢ [bT]) hBa)).cons (carry S (P := [Ba]) c₃ hBa)).cons
            (carry S (P := [Ba]) c₁ hBa)).cons (before N c₀ h₀ [pT]))
  have a₂ := a₁.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₂ _)
  have a₂' := a₂.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Run.Factors.step t₂ _)
  have a₃ := a₂'.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₃ _)
  have a₄ := a₃.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.pair s₄ _)
  have a₅ := a₄.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.cons _ <| Factors.pair s₅ _)
  have a₆ := a₅.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.pair s₆ _)
  have a₆' := a₆.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Run.Factors.step t₆ _)
  have a₇ := a₆'.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₇ _)
  have a₈ := a₇.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₈ _)
  have a₉ := a₈.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.cons _ <| Factors.cons _ <| Factors.pair s₉ _)
  have a₁₀ := a₉.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.cons _ <| Factors.pair s₁₀ _)
  have a₁₀' := a₁₀.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.cons _ <| Run.Factors.step t₁₀ _)
  have a₁₁ := a₁₀'.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.pair s₁₁ _)
  have a₁₂ := a₁₁.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₁₂ _)
  have a₁₃ := a₁₂.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair s₁₃ _)
  have a₁₄ := a₁₃.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.cons _ <| Factors.cons _ <| Factors.pair s₁₄ _)
  have a₁₄' := a₁₄.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₁₄ _)
  have a₁₅ := a₁₄'.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.cons _ <| Factors.pair s₁₅ _)
  have a₁₆ := a₁₅.trans
    (Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
      Factors.pair s₁₆ _)
  obtain ⟨τ, hτ⟩ := a₁₆
  refine ⟨τ, Eq.trans ?_ hτ⟩
  congr 2
  simp [saddleProgramme, swapFrontInv, couponFront, NeutralBraiding.ofCrossed]

end DefectTQFT.BookCells

end
