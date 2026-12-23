/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutSaddleWindow
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowFlips

/-!
# The other seven flips of a crossing, with cuts

After the two saddles the seven other flips carry the sweep to that of the window with the names
of the slits exchanged, up to what is left behind, when each of them does so on its two cells.

## Main results

* `DefectTQFT.BookCells.flipProgramme_factors`: the factorisation.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open DefectTQFT.BookCells.Run (twoSteps frontMap Factors)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C)
  {ga gb gn gq gqb gac gab gab' gBaab' gBaac gBqqb z₂ zᵢ z₀ z₈ : G}
  {Bp pT Ba ap aT ab ab' Bb cb cT ce ce' eT Be Bq qe qT ac be : C}
  {Bn cp ae aN bN qb En : C}
  {A₀ A₁ A₂ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃ : C}
  {Z₀ Z₁ Z₂ Z₇ Z₈ Z₉ Zᵢ Zⱼ Y₃ Y₄ Y₅ Y₆ X₁ X₅ W₄ W₈ V₃ V₆ U₄ U₉ T₄ T₆ S₀ S₅ P₀ P₃ : C}

/-- **The other seven flips of a crossing with cuts.** -/
theorem flipProgramme_factors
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
    (m₂ : D₅ ⊗ D₁ ⟶ A₁ ⊗ B₅) (m₃ : E₈ ⊗ E₄ ⟶ C₄ ⊗ A₈) (m₄ : F₃ ⊗ F₆ ⟶ C₆ ⊗ B₃)
    (m₅ : G₄ ⊗ G₉ ⟶ E₄ ⊗ A₉) (m₆ : H₄ ⊗ H₆ ⟶ F₆ ⊗ G₄) (m₇ : I₅ ⊗ I₀ ⟶ A₀ ⊗ D₅)
    (m₈ : J₀ ⊗ J₃ ⟶ I₀ ⊗ F₃)
    (hm₂ : ∃ τ, path [ap, pT] ◁ m₂ ≫ twoSteps c₁ e₅ =
      twoSteps (before (.ofCrossed S) f₅ hD₅ [pT]) (carry S (P := [ac]) f₁ hac) ≫
        frontMap τ [ac, cT])
    (hm₃ : ∃ τ, path [Bb, be] ◁ m₃ ≫ twoSteps e₄ c₈ =
      twoSteps (before (.ofCrossed S) p₈ hE₈ [be]) (carry S (P := [Bq]) p₄ hBq) ≫
        frontMap τ [Bq, qe])
    (hm₄ : ∃ τ, path [ac, ce'] ◁ m₄ ≫
        twoSteps (carry S (P := [ac]) e₆ hac) (before (.ofCrossed S) e₃ hB₃ [be]) =
      twoSteps q₃ q₆ ≫ frontMap τ [ab, be])
    (hm₅ : ∃ τ, path [qb, be, eT] ◁ m₅ ≫ twoSteps (before (.ofCrossed S) p₄ hE₄ [eT]) c₉ =
      twoSteps (carry S (P := [qb]) r₄ hqb) r₉ ≫ frontMap τ [qT])
    (hm₆ : ∃ τ, path [ae, eT] ◁ m₆ ≫
        twoSteps (before (.ofCrossed S) q₆ hF₆ [eT]) (carry S (P := [ab]) r₄ hab) =
      twoSteps s₄ s₆ ≫ frontMap τ [ab, bN])
    (hm₇ : ∃ τ, path [Bp] ◁ m₇ ≫ twoSteps c₀ (carry S (P := [Ba]) f₅ hBa) =
      twoSteps t₅ (before (.ofCrossed S) t₀ hI₀ [cp]) ≫ frontMap τ [Ba, ac, cp])
    (hm₈ : ∃ τ, path [Bn, ce'] ◁ m₈ ≫
        twoSteps (before (.ofCrossed S) t₀ hI₀ [ce']) (carry S (P := [Ba]) q₃ hBa) =
      twoSteps u₀ u₃ ≫ frontMap τ [Ba, ae])
    (R : C) :
    Factors
      (cutSaddleWindow S hBa hac hBq c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆ hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄
        c₈ h₈ c₉)
      (cutWindow S hBn hBa hBq t₅ hI₅ f₁ c₇ cⱼ hⱼ u₀ hJ₀ u₃ hJ₃ s₄ s₆ cᵢ hᵢ c₂ h₂ p₈ hE₈ r₉)
      (flipProgramme (.ofCrossed S) m₂ m₃ m₄ m₅ m₆ m₇ m₈ hᵢ h₂ hE₈ hI₀ R) := by
  let N := NeutralBraiding.ofCrossed S
  have e₃' := fun R => before_before_hole N e₃ hB₃ (q := be) R
  have e₈' := fun R => before_before_hole_one N p₈ hE₈ (q := be) R
  have e₀ := fun R => before_before_hole_one N t₀ hI₀ (q := cp) R
  have e₀' := fun R => before_before_hole_one N t₀ hI₀ (q := ce') R
  obtain ⟨_, k₁'⟩ := hm₂
  have k₁ := carry_twoSteps S k₁' hBa
  obtain ⟨_, k₂'⟩ := hm₃
  have k₂ := before_twoSteps N k₂' hC₄ h₈ hE₈ hE₄ [eT]
  obtain ⟨_, k₃'⟩ := hm₄
  have k₃ := carry_twoSteps S (before_twoSteps N k₃' hC₆ hB₃ hF₃ hF₆ [eT]) hBa
  obtain ⟨_, k₄'⟩ := hm₅
  have k₄ := carry_twoSteps S k₄' hBq
  obtain ⟨_, -, t₄⟩ := carry_cons S r₄ dBq hBq' hBq hqb hBqqb
  obtain ⟨_, -, k₅⟩ := exchange_twoSteps S p₈ hE₈ (R := [be, eT]) r₄ d₈ hBb hW₈ hBqqb
  obtain ⟨_, -, k₆⟩ := exchange_twoSteps S c₂ h₂ (R := [be, eT]) r₄ d₂ hBaab' hZ₂ hBb
  obtain ⟨_, t₆, -⟩ := carry_cons S r₄ dBa hBa' hBa hab' hBaab'
  obtain ⟨_, -, k₇'⟩ := exchange_twoSteps S cᵢ hᵢ (R := [be, eT]) r₄ dᵢ hab hZᵢ hab'
  have k₇ := carry_twoSteps S k₇' hBa
  obtain ⟨_, k₈'⟩ := hm₆
  have k₈ := carry_twoSteps S k₈' hBa
  obtain ⟨_, k₉'⟩ := hm₇
  have k₉ := before_twoSteps N k₉' h₀ hD₅ hI₅ hI₀ [pT]
  obtain ⟨_, -, t₁₀⟩ := carry_cons S f₁ dac hBa' hBa hac hBaac
  obtain ⟨_, -, k₁₀⟩ := exchange_twoSteps S t₀ hI₀ (R := [cp, pT]) f₁ d₀ hBn hS₀ hBaac
  obtain ⟨_, -, t₁₁⟩ := carry_cons S c₇ dac hBa' hBa hac hBaac
  obtain ⟨_, -, k₁₁⟩ := exchange_twoSteps S t₀ hI₀ (R := [cT]) c₇ d₀ hBn hS₀ hBaac
  let cⱼ' : path [ce, eT] ⊗ Aⱼ ⟶ path [Zⱼ, ce', eT] := before N cⱼ hⱼ [eT]
  obtain ⟨_, -, t₁₂⟩ := carry_cons S cⱼ' dac hBa' hBa hac hBaac
  obtain ⟨_, -, k₁₂⟩ := exchange_twoSteps S t₀ hI₀ (R := [ce, eT]) cⱼ' d₀ hBn hS₀ hBaac
  obtain ⟨_, k₁₃'⟩ := hm₈
  have k₁₃ := before_twoSteps N k₁₃' hI₀ hF₃ hJ₀ hJ₃ [eT]
  simp only [N, cⱼ', List.cons_append, List.nil_append, e₃', e₈', e₀, e₀', before_carry]
    at k₁ k₂ k₃ k₄ t₄ k₅ k₆ t₆ k₇ k₈ k₉ t₁₀ k₁₀ t₁₁ k₁₁ t₁₂ k₁₂ k₁₃
  have a₀ := Factors.refl (R := R) (cutSaddleWindow S hBa hac hBq c₀ h₀ c₁ e₅ c₇ cⱼ hⱼ e₆
    hC₆ e₃ hB₃ cᵢ hᵢ c₂ h₂ e₄ hC₄ c₈ h₈ c₉)
  dsimp only [cutSaddleWindow] at a₀ ⊢
  have a₁ := a₀.trans <|
    Factors.cons _ <| Factors.pair k₁ _
  have a₂ := a₁.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₂ _
  have a₃ := a₂.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.pair k₃ _
  have a₄ := a₃.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.pair k₄ _
  have a₅ := a₄.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Run.Factors.step t₄ _
  have a₆ := a₅.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₅ _
  have a₇ := a₆.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₆ _
  have a₈ := a₇.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₆ _
  have a₉ := a₈.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.cons _ <| Factors.pair k₇ _
  have a₁₀ := a₉.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <|
    Factors.cons _ <| Factors.pair k₈ _
  have a₁₁ := a₁₀.trans <|
    Factors.pair k₉ _
  have a₁₂ := a₁₁.trans <|
    Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₁₀ _
  have a₁₃ := a₁₂.trans <|
    Factors.cons _ <| Factors.pair k₁₀ _
  have a₁₄ := a₁₃.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₁₁ _
  have a₁₅ := a₁₄.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.pair k₁₁ _
  have a₁₆ := a₁₅.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Run.Factors.step t₁₂ _
  have a₁₇ := a₁₆.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₁₂ _
  have a₁₈ := a₁₇.trans <|
    Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.cons _ <| Factors.pair k₁₃ _
  obtain ⟨τ, hτ⟩ := a₁₈
  refine ⟨τ, Eq.trans ?_ hτ⟩
  congr 2
  simp only [flipProgramme, swapFrontInv, couponFront, NeutralBraiding.ofCrossed]
  monoidal

end DefectTQFT.BookCells

end
