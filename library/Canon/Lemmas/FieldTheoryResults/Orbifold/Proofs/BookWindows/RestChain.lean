/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestBook

/-!
# Excursions in a chain of windows at rest over any ribbon category

The windows at rest stand one under another with bands beside their germs and nothing happening
between them.  The bands at the outer ends of an excursion pass nobody and those between a flip
and its inverse undo each other, so an excursion has the two germs as its value; through a corner
the bands add the crossings that carry the output of the corner to the inner flip and back.  The
category and its colours play no part in this.

## Main definitions

* `FieldTheoryResults.Orbifold.IsRestColumn`: the rows, bands and stretches.

## Main results

* `FieldTheoryResults.Orbifold.IsRestColumn.excursion`: an excursion of one kind.
* `FieldTheoryResults.Orbifold.IsRestColumn.throughCorner`: an excursion through a corner.
-/

open CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (RestKind restFlip bandSlabWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (staticFlips)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A B : Boundary C} {D : Diagram A B} {n : ℕ}

/-- **The rows, bands and stretches of the windows at rest**: the window `m` is between
`R (m + 1)` below and `R m` above, its germ between `P m 0` and `P m 1`, and `P m 2` is its upper
end. -/
structure IsRestColumn (hθ : TensorCat.IsRibbon θ) (W : Finset (ℝ × ℝ)) (L : Set ℝ) (n : ℕ)
    (germ : ℕ → StagedGerm D) (P : ℕ → Fin 3 → D.Row) (R : ℕ → D.Row) : Prop where
  subset : L ⊆ Set.Ioo 0 1
  germ_bottom : ∀ m < (staticFlips n).length, (P m 0).height = (germ m).rowHeight false 0
  germ_top : ∀ m < (staticFlips n).length, (P m 1).height = (germ m).rowHeight true 0
  lower : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    HasRestBand hθ D W L s back true (R (m + 1)) (P m 0)
  upper : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    HasRestBand hθ D W L s back false (P m 1) (P m 2)
  gap : ∀ m < (staticFlips n).length, HasBraidValue hθ D W L [] (P m 2) (R m)
  mem : ∀ m < (staticFlips n).length, ∀ i, (P m i).height ∈ L
  mem_between : ∀ m, 0 < m → m < (staticFlips n).length → (R m).height ∈ L
  top_mem : (R 0).height ∈ insert 1 L
  bottom_mem : (R (staticFlips n).length).height ∈ insert 0 L
  lt_lower : ∀ m < (staticFlips n).length, (R (m + 1)).height < (P m 0).height
  lt_upper : ∀ m < (staticFlips n).length, (P m 1).height < (P m 2).height
  lt_gap : ∀ m < (staticFlips n).length, (P m 2).height < (R m).height

variable {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
  {germ : ℕ → StagedGerm D} {P : ℕ → Fin 3 → D.Row} {R : ℕ → D.Row}

namespace IsRestColumn

variable (hC : IsRestColumn hθ W L n germ P R)
include hC

/-- A germ has an extent. -/
theorem lt_germ {m : ℕ} (hm : m < (staticFlips n).length) :
    (P m 0).height < (P m 1).height := by
  rw [hC.germ_bottom m hm, hC.germ_top m hm]
  exact Cell.rowHeight_false_lt_true _ 0 0

/-- A germ is below the upper row of its window. -/
theorem lt_window {m : ℕ} (hm : m < (staticFlips n).length) :
    (P m 1).height < (R m).height :=
  (hC.lt_upper m hm).trans (hC.lt_gap m hm)

/-- The top of a germ is below the bottom of that of the window above it. -/
theorem lt_next {m : ℕ} (hm : m + 1 < (staticFlips n).length) :
    (P (m + 1) 1).height < (P m 0).height :=
  (hC.lt_window hm).trans (hC.lt_lower m (by omega))

/-- Later windows are lower. -/
theorem lt_between {i j : ℕ} (hij : i < j) :
    j ≤ (staticFlips n).length → (R j).height < (R i).height := by
  induction j, hij using Nat.le_induction with
  | base => exact fun h => (hC.lt_lower i h).trans ((hC.lt_germ h).trans (hC.lt_window h))
  | succ j _ ih =>
    exact fun h =>
      ((hC.lt_lower j h).trans ((hC.lt_germ h).trans (hC.lt_window h))).trans (ih (by omega))

/-- A row between windows is a cut or at the bottom. -/
theorem mem_bottom {m : ℕ} (hm : m ≤ (staticFlips n).length) (h₀ : 0 < m) :
    (R m).height ∈ insert 0 L := by
  rcases hm.lt_or_eq with h | rfl
  exacts [Or.inr (hC.mem_between m h₀ h), hC.bottom_mem]

/-- A row between windows is a cut or at the top. -/
theorem mem_top {m : ℕ} (hm : m < (staticFlips n).length) : (R m).height ∈ insert 1 L := by
  rcases m.eq_zero_or_pos with rfl | h
  exacts [hC.top_mem, Or.inr (hC.mem_between m h hm)]

/-- **The outer bands of an excursion** keep its value. -/
theorem wrap {M : Type*} {o : M → C} {i j : ℕ} {s : RestKind n} (hij : i < j)
    (hi : (staticFlips n)[i]? = some (restFlip s false))
    (hj : (staticFlips n)[j]? = some (restFlip s true)) (hs : s.prep = []) {l m : List M}
    {f : listObj o l ⟶ listObj o m} (hf : HasSignedValue hθ D W L o (P j 0) (P i 1) f) :
    HasSignedValue hθ D W L o (R (j + 1)) (R i) f := by
  obtain ⟨ki, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨kj, -⟩ := List.getElem?_eq_some_iff.1 hj
  have hlt : (P j 0).height < (P i 1).height := by
    refine (((hC.lt_germ kj).trans (hC.lt_window kj)).trans_le ?_).trans
      ((hC.lt_lower i ki).trans (hC.lt_germ ki))
    rcases (Nat.succ_le_of_lt hij).lt_or_eq with h | h
    exacts [(hC.lt_between h kj.le).le, le_of_eq (by rw [← h])]
  have u₁ := (hC.upper i s false hi).2
  have l₁ := (hC.lower j s true hj).2
  rw [Cell.bandSlabWord_outer s hs] at u₁ l₁
  have v₁ := u₁.trans_nil hf (hC.mem i ki 1) (Or.inr (hC.mem j kj 0)) (Or.inr (hC.mem i ki 2))
    hC.subset hlt (hC.lt_upper i ki)
  have v₂ := (hC.gap i ki).trans_nil v₁ (hC.mem i ki 2) (Or.inr (hC.mem j kj 0)) (hC.mem_top ki)
    hC.subset (hlt.trans (hC.lt_upper i ki)) (hC.lt_gap i ki)
  exact l₁.nil_trans v₂ (hC.mem j kj 0) (hC.mem_bottom kj (by omega)) (hC.mem_top ki) hC.subset
    (hC.lt_lower j kj) (hlt.trans (hC.lt_window ki))

/-- **The bands between a flip and its inverse undo each other.** -/
theorem inner {i : ℕ} {s : RestKind n} (hi : (staticFlips n)[i]? = some (restFlip s false))
    (hj : (staticFlips n)[i + 1]? = some (restFlip s true)) :
    HasBraidValue hθ D W L [] (P (i + 1) 1) (P i 0) := by
  obtain ⟨ki, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨kj, -⟩ := List.getElem?_eq_some_iff.1 hj
  have hl := hC.lower i s false hi
  have hu := hC.upper (i + 1) s true hj
  have hm := hC.mem_between (i + 1) i.succ_pos kj
  have h := ((hu.2.trans (hC.gap (i + 1) kj) (hC.mem _ kj 2) (Or.inr (hC.mem _ kj 1))
      (Or.inr hm) hC.subset (hC.lt_upper _ kj) (hC.lt_gap _ kj)).trans hl.2 hm
      (Or.inr (hC.mem _ kj 1)) (Or.inr (hC.mem _ ki 0)) hC.subset
      ((hC.lt_upper _ kj).trans (hC.lt_gap _ kj)) (hC.lt_lower i ki))
  rw [List.append_nil] at h
  obtain ⟨-, -, hnext, hfirst⟩ := Cell.restBand_spec s true false
  obtain ⟨hd, e, hnd⟩ := Cell.isLayered_bendWord_back _ _ _ hnext hfirst
  refine HasBraidValue.undo (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints
    (Cell.spectatorRun s)) hnd _ hd e hu.1 ?_
  have e' : Cell.restBandBlocks s false true false =
      braidList (Cell.restBandWord s true false) (Cell.restBandBlocks s true false false) :=
    (Cell.braidList_restBandWord s true false).symm
  simp only [bandSlabWord, e'] at h
  exact h

/-- **A flip at rest and its inverse** compose. -/
theorem pair {M : Type*} {o : M → C} {i : ℕ} {s : RestKind n}
    (hi : (staticFlips n)[i]? = some (restFlip s false))
    (hj : (staticFlips n)[i + 1]? = some (restFlip s true)) {x y x' y' x'' y'' : M}
    {l : List (Option M)} {g₁ : o x ⊗ o y ⟶ o x' ⊗ o y'} {g₂ : o x' ⊗ o y' ⟶ o x'' ⊗ o y''}
    (h₁ : HasSignedValue hθ D W L o (P (i + 1) 0) (P (i + 1) 1) (pairAct o g₁ l))
    (h₂ : HasSignedValue hθ D W L o (P i 0) (P i 1) (pairAct o g₂ l)) :
    HasSignedValue hθ D W L o (P (i + 1) 0) (P i 1) (pairAct o (g₁ ≫ g₂) l) := by
  obtain ⟨ki, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨kj, -⟩ := List.getElem?_eq_some_iff.1 hj
  exact HasSignedValue.there_and_back h₁ ((hC.inner hi hj).hasSignedValue h₁.snd.fst rfl) h₂
    hC.subset (Or.inr (hC.mem _ kj 0)) (hC.mem _ kj 1) (hC.mem _ ki 0) (Or.inr (hC.mem _ ki 1))
    (hC.lt_germ kj) (hC.lt_next kj) (hC.lt_germ ki)

/-- **An excursion of one kind**: its two germs. -/
theorem excursion {M : Type*} {o : M → C} {i : ℕ} {s : RestKind n}
    (hi : (staticFlips n)[i]? = some (restFlip s false))
    (hj : (staticFlips n)[i + 1]? = some (restFlip s true)) (hs : s.prep = [])
    {x y x' y' x'' y'' : M} {l : List (Option M)} {g₁ : o x ⊗ o y ⟶ o x' ⊗ o y'}
    {g₂ : o x' ⊗ o y' ⟶ o x'' ⊗ o y''}
    (h₁ : HasSignedValue hθ D W L o (P (i + 1) 0) (P (i + 1) 1) (pairAct o g₁ l))
    (h₂ : HasSignedValue hθ D W L o (P i 0) (P i 1) (pairAct o g₂ l)) :
    HasSignedValue hθ D W L o (R (i + 2)) (R i) (pairAct o (g₁ ≫ g₂) l) :=
  hC.wrap (Nat.lt_succ_self i) hi hj hs (hC.pair hi hj h₁ h₂)

omit hC in
/-- **An excursion through a corner**: the corner up to its crossing, the crossings that carry its
output to the inner flip, the inner flip and back. -/
theorem throughCorner (hC : IsRestColumn hθ W L 1 germ P R) {m : ℕ} {right : Bool}
    {c₀ s : RestKind 1} (hc₀ : c₀ = bif right then .cornerRight 1 else .cornerLeft 1)
    (h₀ : (staticFlips 1)[m]? = some (restFlip c₀ false))
    (h₁ : (staticFlips 1)[m + 1]? = some (restFlip s false))
    (h₂ : (staticFlips 1)[m + 2]? = some (restFlip s true))
    (h₃ : (staticFlips 1)[m + 3]? = some (restFlip c₀ true))
    (hS₀ : Cell.IsWindowCut (germ m) (Cell.restPlan c₀ false) W L)
    (hS₃ : Cell.IsWindowCut (germ (m + 3)) (Cell.restPlan c₀ true) W L)
    (hi₀ : (germ m).toGerm.leftWord.length = bif right then 7 else 0)
    (hi₃ : (germ (m + 3)).toGerm.leftWord.length = bif right then 7 else 0)
    {v v' : List (ℕ × Bool)} {l l' : List (Fin 11)}
    (hv : Cell.IsStretchWord right false s v l) (hv' : Cell.IsStretchWord right true s v' l')
    {M : Type*} {o : M → C} {l₀ l₁ l₂ l₃ l₄ l₅ : List M} {f₀ : listObj o l₀ ⟶ listObj o l₁}
    {f₂ : listObj o l₂ ⟶ listObj o l₃} {f₄ : listObj o l₄ ⟶ listObj o l₅}
    (hf₀ : ∀ Q : D.Row, Q.height = (germ (m + 3)).rowHeight true 1 →
      HasSignedValue hθ D W L o (P (m + 3) 0) Q f₀)
    (hf₂ : HasSignedValue hθ D W L o (P (m + 2) 0) (P (m + 1) 1) f₂)
    (hf₄ : ∀ Q : D.Row, Q.height = (germ m).rowHeight false 1 →
      HasSignedValue hθ D W L o Q (P m 1) f₄)
    (hd : braidList v l₁ = l₂) (hu : braidList v' l₃ = l₄) :
    HasSignedValue hθ D W L o (R (m + 4)) (R m)
      (f₀ ≫ braidTo o v hd ≫ f₂ ≫ braidTo o v' hu ≫ f₄) := by
  obtain ⟨k₀, -⟩ := List.getElem?_eq_some_iff.1 h₀
  obtain ⟨k₁, -⟩ := List.getElem?_eq_some_iff.1 h₁
  obtain ⟨k₂, -⟩ := List.getElem?_eq_some_iff.1 h₂
  obtain ⟨k₃, -⟩ := List.getElem?_eq_some_iff.1 h₃
  have hcs : c₀ = .cornerLeft 1 ∨ c₀ = .cornerRight 1 := by cases right <;> simp [hc₀]
  have hp : c₀.prep = [] := by cases right <;> subst hc₀ <;> rfl
  let Q₃ : D.Row := (hS₃.isRow_corner hcs).isRowOf.row
  let Q₀ : D.Row := (hS₀.isRow_corner hcs).isRowOf.row
  have eQ₃ : Q₃.height = (germ (m + 3)).rowHeight true 1 := rfl
  have eQ₀ : Q₀.height = (germ m).rowHeight false 1 := rfl
  have m₃ : Q₃.height ∈ L := eQ₃ ▸ hS₃.level_mem true 1 (by omega)
  have m₀ : Q₀.height ∈ L := eQ₀ ▸ hS₀.level_mem false 1 (by omega)
  have b₃ : (P (m + 3) 0).height < Q₃.height := by
    rw [hC.germ_bottom _ k₃, eQ₃]
    exact Cell.rowHeight_false_lt_true _ 0 1
  have t₃ : Q₃.height < (P (m + 3) 1).height := by
    rw [hC.germ_top _ k₃, eQ₃]
    exact (Cell.rowHeight_lt _ Nat.zero_lt_one (by omega)).2
  have b₀ : (P m 0).height < Q₀.height := by
    rw [hC.germ_bottom _ k₀, eQ₀]
    exact (Cell.rowHeight_lt _ Nat.zero_lt_one (by omega)).1
  have t₀ : Q₀.height < (P m 1).height := by
    rw [hC.germ_top _ k₀, eQ₀]
    exact Cell.rowHeight_false_lt_true _ 1 0
  have u₃ := (hC.lt_upper _ k₃).trans (hC.lt_gap _ k₃)
  have u₁ := (hC.lt_upper _ k₁).trans (hC.lt_gap _ k₁)
  have n₃ := hC.mem_between (m + 3) (by omega) (by omega)
  have n₁ := hC.mem_between (m + 1) (by omega) (by omega)
  have c₃ : HasBraidValue hθ D W L [(bif right then 7 else 0, false)] Q₃ (P (m + 3) 1) :=
    hS₃.hasBraidValue_corner hcs hi₃ eQ₃ (hC.germ_top _ k₃)
  have c₀' : HasBraidValue hθ D W L [(bif right then 7 else 0, true)] (P m 0) Q₀ :=
    hS₀.hasBraidValue_corner hcs hi₀ (hC.germ_bottom _ k₀) eQ₀
  have a₃ := hC.upper (m + 3) c₀ true h₃
  have a₂ := hC.lower (m + 2) s true h₂
  have a₁ := hC.upper (m + 1) s false h₁
  have a₀ := hC.lower m c₀ false h₀
  have down := ((c₃.trans a₃.2 (hC.mem _ k₃ 1) (Or.inr m₃) (Or.inr (hC.mem _ k₃ 2)) hC.subset t₃
      (hC.lt_upper _ k₃)).trans (hC.gap _ k₃) (hC.mem _ k₃ 2) (Or.inr m₃) (Or.inr n₃) hC.subset
      (t₃.trans (hC.lt_upper _ k₃)) (hC.lt_gap _ k₃)).trans a₂.2 n₃ (Or.inr m₃)
      (Or.inr (hC.mem _ k₂ 0)) hC.subset (t₃.trans u₃) (hC.lt_lower _ k₂)
  have up := ((a₁.2.trans (hC.gap _ k₁) (hC.mem _ k₁ 2) (Or.inr (hC.mem _ k₁ 1)) (Or.inr n₁)
      hC.subset (hC.lt_upper _ k₁) (hC.lt_gap _ k₁)).trans a₀.2 n₁ (Or.inr (hC.mem _ k₁ 1))
      (Or.inr (hC.mem _ k₀ 0)) hC.subset u₁ (hC.lt_lower _ k₀)).trans c₀' (hC.mem _ k₀ 0)
      (Or.inr (hC.mem _ k₁ 1)) (Or.inr m₀) hC.subset (u₁.trans (hC.lt_lower _ k₀)) b₀
  obtain ⟨hnd, hlen, hlay, hlayv, e⟩ := hv
  obtain ⟨hnd', hlen', hlay', hlayv', e'⟩ := hv'
  have e₃ : Q₃.word.length = l.length := by
    rw [hlen, ← c₃.length_word, a₃.1, Cell.length_bandBlocks]
  have e₁ : (P (m + 1) 1).word.length = l'.length := by
    rw [hlen', a₁.1, Cell.length_bandBlocks]
  subst hc₀
  have down' : HasBraidValue hθ D W L v Q₃ (P (m + 2) 0) := down.congr hnd e₃ _ hlay hlayv e
  have up' : HasBraidValue hθ D W L v' (P (m + 1) 1) Q₀ := up.congr hnd' e₁ _ hlay' hlayv' e'
  have v₀ := hf₀ Q₃ eQ₃
  have w₁ : Q₃.height < (P (m + 2) 0).height := (t₃.trans u₃).trans (hC.lt_lower _ k₂)
  have w₂ : (P (m + 2) 0).height < (P (m + 1) 1).height :=
    ((hC.lt_germ k₂).trans (hC.lt_next k₂)).trans (hC.lt_germ k₁)
  have w₃ : (P (m + 1) 1).height < Q₀.height := (hC.lt_next k₁).trans b₀
  refine hC.wrap (j := m + 3) (by omega) h₀ h₃ hp (HasSignedValue.trans_five
    (P := fun j => [P (m + 3) 0, Q₃, P (m + 2) 0, P (m + 1) 1, Q₀, P m 1].getD j (P m 1))
    v₀ (down'.hasSignedValue v₀.snd.fst hd) hf₂ (up'.hasSignedValue hf₂.snd.fst hu) (hf₄ Q₀ eQ₀)
    hC.subset (Or.inr (hC.mem _ k₃ 0)) (Or.inr (hC.mem _ k₀ 1)) (fun j hj hj' => ?_)
    fun j hj => ?_)
  · interval_cases j
    exacts [m₃, hC.mem _ k₂ 0, hC.mem _ k₁ 1, m₀]
  · interval_cases j
    exacts [b₃, w₁, w₂, w₃, t₀]

end IsRestColumn

end FieldTheoryResults.Orbifold

end
