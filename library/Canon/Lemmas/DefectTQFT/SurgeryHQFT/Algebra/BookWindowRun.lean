/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPathRules

/-!
# The sweep of the window of a crossing

The window has the corners `B` and `T` below and above, the two slits `a b` and `c e` between
`p` and `q`.  Its ten triangles and the two slits are swept from the left path `B p T` to the
right path `B q T` in the forced order; each takes its object off the front of the row.  A slit
leaves its object behind, moved by the path from `B` to it.  After a crossing the window is swept
in the same way with the names of the slits exchanged.

## Main definitions

* `DefectTQFT.BookCells.windowRun`: the sweep of the window.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {gi gj : G} {Bp pT Ba ap aT ab ab' bT Bb Bc cb cT ce ce' eT Be Bq qe qT Zi Zj : C}
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ : C}

/-- **The sweep of the window**, taking the objects in the order `0 1 3 i 2 4 5 7 j 6 8 9`. -/
def windowRun (hBa : S.grading.component gi (path [Ba]))
    (hBc : S.grading.component gj (path [Bc]))
    (c₀ : path [Bp] ⊗ A₀ ⟶ path [Ba, ap]) (h₀ : S.grading.component 1 A₀)
    (c₁ : path [ap, pT] ⊗ A₁ ⟶ path [aT]) (c₃ : path [aT] ⊗ A₃ ⟶ path [ab, bT])
    (cᵢ : path [ab] ⊗ Aᵢ ⟶ path [Zi, ab']) (hᵢ : S.grading.component 1 Aᵢ)
    (c₂ : path [Ba, ab'] ⊗ A₂ ⟶ path [Bb]) (h₂ : S.grading.component 1 A₂)
    (c₄ : path [Bb] ⊗ A₄ ⟶ path [Bc, cb]) (h₄ : S.grading.component 1 A₄)
    (c₅ : path [cb, bT] ⊗ A₅ ⟶ path [cT]) (c₇ : path [cT] ⊗ A₇ ⟶ path [ce, eT])
    (cⱼ : path [ce] ⊗ Aⱼ ⟶ path [Zj, ce']) (hⱼ : S.grading.component 1 Aⱼ)
    (c₆ : path [Bc, ce'] ⊗ A₆ ⟶ path [Be]) (h₆ : S.grading.component 1 A₆)
    (c₈ : path [Be] ⊗ A₈ ⟶ path [Bq, qe]) (h₈ : S.grading.component 1 A₈)
    (c₉ : path [qe, eT] ⊗ A₉ ⟶ path [qT]) (R : C) :
    path [Bp, pT] ⊗
        (A₀ ⊗ (A₁ ⊗ (A₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ (A₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R)))))))))))) ⟶
      path [(S.action.F gi).obj Zi, (S.action.F gj).obj Zj, Bq, qT] ⊗ R :=
  let N := NeutralBraiding.ofCrossed S
  let Zi' := (S.action.F gi).obj Zi
  let Zj' := (S.action.F gj).obj Zj
  sweep (before N c₀ h₀ [pT]) _ ≫ sweep (behind [Ba] c₁) _ ≫ sweep (behind [Ba] c₃) _ ≫
    sweep (carry S (P := [Ba]) (before N cᵢ hᵢ [bT]) hBa) _ ≫
    sweep (behind [Zi'] (before N c₂ h₂ [bT])) _ ≫
    sweep (behind [Zi'] (before N c₄ h₄ [bT])) _ ≫
    sweep (behind [Zi', Bc] c₅) _ ≫ sweep (behind [Zi', Bc] c₇) _ ≫
    sweep (behind [Zi'] (carry S (P := [Bc]) (before N cⱼ hⱼ [eT]) hBc)) _ ≫
    sweep (behind [Zi', Zj'] (before N c₆ h₆ [eT])) _ ≫
    sweep (behind [Zi', Zj'] (before N c₈ h₈ [eT])) _ ≫
    sweep (behind [Zi', Zj', Bq] c₉) R

end DefectTQFT.BookCells
