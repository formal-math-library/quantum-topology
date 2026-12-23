/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookCuts
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.DoubleWindow
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.RowExists

/-!
# The rows and the windows at the levels of a book

At the levels of the germs of the windows of a book the diagram has rows: no double point is at
such a level and no ribbon is horizontal there.  With rows at the two outer levels of each window
every slab then has its double points in one window or in those of its germ.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsPlanned.exists_row`: the row at a level of a germ.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.exists_rowAtLevel`: the rows at all levels.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.exists_bookWindows`: the windows of all slabs.
-/

open Set RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {P : WindowPlan} {G : D.StagedGerm}

/-- **No double point is at a level of a planned germ.** -/
theorem IsPlanned.height_ne_rowHeight (hG : IsPlanned G P)
    (heven : ∀ c ∈ P.crossings, c.1 % 2 = 0) (hcores : HasApartCores G) (hP : P.HasRows) (σ : Bool)
    {i : ℕ} (hi : i ≤ 4) {r r' : Fin D.graph.ribbons} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (e : (D.strand r t).2 = (D.strand r' t').2)
    (hne : (r, t) ≠ (r', t')) : (D.strand r t).2.2 ≠ G.rowHeight σ i := fun hx => by
  rcases hi.lt_or_eq with hlt | rfl
  · obtain ⟨V, hV, hd⟩ := hG.exists_slabWindows heven hcores hP σ hlt
    obtain ⟨x, hxV, hm⟩ := hd r r' t ht t' ht' e hne (hx ▸ right_mem_uIcc)
    have := (hV x hxV _ (Ioo_subset_Icc_self hm)).2
    rw [hx] at this
    exact absurd this right_notMem_uIoo
  · refine hG.not_double_middle heven hcores ht ht' e hne ?_
    rw [hx]
    have hle : G.rowHeight false 4 ≤ G.rowHeight true 4 := by
      have := mul_pos G.scale_pos (G.level_pos 4)
      simp [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward]
      linarith
    cases σ
    exacts [left_mem_Icc.2 hle, right_mem_Icc.2 hle]

/-- **A level of a planned germ has its row.** -/
theorem IsPlanned.exists_row (hG : IsPlanned G P) (heven : ∀ c ∈ P.crossings, c.1 % 2 = 0)
    (hcores : HasApartCores G) (hP : P.HasRows) (σ : Bool) {i : ℕ} (hi : i ≤ 4) :
    ∃ R : D.Row, R.height = G.rowHeight σ i := by
  refine exists_row_of_injOn ((D.finite_passes (finite_singleton (G.rowHeight σ i))
    fun r t ht hm => G.deriv_ne_zero_rowHeight σ hi r t ht hm).subset fun _ h => h) ?_
  rintro ⟨r, t⟩ ⟨ht, hz⟩ ⟨r', t'⟩ ⟨ht', hz'⟩ e
  by_contra hne
  exact hG.height_ne_rowHeight heven hcores hP σ hi ht ht' (Prod.ext e (hz.trans hz'.symm)) hne hz

namespace BookScene

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} {E : BookScene C}
  {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C']
  {A A' : Boundary C'} {D : Diagram A A'} {Q : D.ShowsPieces E.curve}
  {P : Fin (bookFlips w).length → WindowPlan}
  {G : Fin (bookFlips w).length → D.StagedGerm} (h : ∀ k, E.IsGermOf Q k (P k) (G k))
  (houter : ∀ k i, i = 0 ∨ i = 11 → ∃ R : D.Row, R.height = (germLevels h).level k i)

include houter

/-- **Every level has its row**, once the outer levels have theirs. -/
theorem exists_rowAtLevel (k : Fin (bookFlips w).length) (i : Fin 12) :
    ∃ R : D.Row, R.height = (germLevels h).level k i := by
  have hrow : ∀ σ {j : ℕ}, j ≤ 4 → ∃ R : D.Row, R.height = (G k).rowHeight σ j := fun σ _ hj =>
    (h k).planned.exists_row (h k).plan.crossing_even (h k).cores (h k).plan.hasRows σ hj
  fin_cases i
  · exact houter k 0 (.inl rfl)
  all_goals first
    | exact houter k 11 (.inr rfl)
    | exact hrow _ (by norm_num)

variable (hforward : ∀ a, Q.forward (.inl a) = leaves (bookFlips w)[a.1.1] a.2)
  {K : Fin (bookFlips w).length ≃ Fin D.graph.coupons}
  (hplaque : ∀ m, D.plaque (K m) =
    shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten E.map m)
  (hlegs : ∀ m top, D.graph.legs (K m) top = (facePorts (bookFlips w)[m.1].positive top).map
    fun j => (Q.ribbon (.inl (m, j)), !top))

include hforward hplaque hlegs

/-- **The windows of all slabs of a book**: inside their slabs, with all double points, cutting
each germ at its levels, and with every coupon inside a slab. -/
theorem exists_bookWindows (hD : D.IsFrontPicture) (hA : A.IsCentred) (hA' : A'.IsCentred) :
    ∃ W : BookLevels.Slab (bookFlips w).length → Finset (ℝ × ℝ),
      (∀ t, ∀ x ∈ W t, Icc x.1 x.2 ⊆ Ioo ((germLevels h).slabLo t) ((germLevels h).slabHi t)) ∧
      (∀ t, ∀ r r', ∀ a ∈ Icc (0 : ℝ) 1, ∀ a' ∈ Icc (0 : ℝ) 1,
        (D.strand r a).2 = (D.strand r' a').2 → (r, a) ≠ (r', a') →
          (D.strand r a).2.2 ∈ Icc ((germLevels h).slabLo t) ((germLevels h).slabHi t) →
          ∃ x ∈ W t, (D.strand r a).2.2 ∈ Ioo x.1 x.2) ∧
      (∀ k, IsWindowCut (G k) (P k) (Finset.univ.biUnion W) (germLevels h).levels) ∧
      ∀ c, ∃ t, ∀ q ∈ unitSquare,
        (D.plaque c q).2.2 ∈ Ioo ((germLevels h).slabLo t) ((germLevels h).slabHi t) := by
  have hends : ∀ top : Bool, ∃ R : D.Row, R.height = RibbonGraphB.level top := fun top =>
    exists_row_level hD.annular top (by cases top <;> assumption)
  have hrow : ∀ z, z ∈ insert 0 (germLevels h).levels ∨ z ∈ insert 1 (germLevels h).levels →
      ∃ R : D.Row, R.height = z := by
    rintro z ((rfl | ⟨⟨k, i⟩, rfl⟩) | (rfl | ⟨⟨k, i⟩, rfl⟩))
    exacts [hends false, exists_rowAtLevel h houter k i, hends true,
      exists_rowAtLevel h houter k i]
  have hwin : ∀ t, ∃ x : ℝ × ℝ,
      Icc x.1 x.2 ⊆ Ioo ((germLevels h).slabLo t) ((germLevels h).slabHi t) ∧
      ∀ r r', ∀ a ∈ Icc (0 : ℝ) 1, ∀ a' ∈ Icc (0 : ℝ) 1,
        (D.strand r a).2 = (D.strand r' a').2 → (r, a) ≠ (r', a') →
          (D.strand r a).2.2 ∈ Icc ((germLevels h).slabLo t) ((germLevels h).slabHi t) →
          (D.strand r a).2.2 ∈ Ioo x.1 x.2 := by
    intro t
    obtain ⟨R, hR⟩ := hrow _ (.inl ((germLevels h).slabLo_mem t))
    obtain ⟨R', hR'⟩ := hrow _ (.inr ((germLevels h).slabHi_mem t))
    obtain ⟨x, h₁, -, h₂, hd⟩ :=
      hD.exists_doubleWindow R R' (hR ▸ hR' ▸ (germLevels h).slabLo_lt_slabHi t)
    rw [hR, hR'] at hd
    exact ⟨x, fun y hy => ⟨(hR ▸ h₁).trans_le hy.1, hy.2.trans_lt (hR' ▸ h₂)⟩, hd⟩
  choose x hx hd using hwin
  obtain ⟨W, hgap, hrim, hin, hinner, hcut⟩ := exists_windows h hforward hplaque hlegs hD
    (fun t => {x t}) (fun g y hy => Finset.mem_singleton.1 hy ▸ hx _)
    (fun k i _ y hy => Finset.mem_singleton.1 hy ▸ hx _)
  refine ⟨W, hin, fun t r r' a ha a' ha' e hne hm => ?_, hcut,
    fun c => exists_plaque_slab h hforward hplaque hlegs hD c⟩
  rcases t with g | ⟨k, i⟩
  · exact ⟨x _, by simp [hgap], hd _ r r' a ha a' ha' e hne hm⟩
  · by_cases hi : i = 0 ∨ i = 10
    · exact ⟨x _, by simp [hrim k i hi], hd _ r r' a ha a' ha' e hne hm⟩
    · push Not at hi
      exact hinner k i hi.1 hi.2 r r' a ha a' ha' e hne hm

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
