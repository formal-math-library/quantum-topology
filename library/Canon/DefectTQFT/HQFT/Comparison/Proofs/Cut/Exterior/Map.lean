/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.CutPlace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.LinkBook
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Presentation

/-!
# The cut book onto the exterior of the drawn graph

In the manifold of a surgery presentation the drawn book without the discs about the link is the
straightened book of the link, so the cut book of its layout is placed onto the complement of the
interior of the graph.

## Main definitions

* `FieldTheoryResults.CutExterior.linkPlace`: the drawn book without the discs about the link in the
  manifold.
* `FieldTheoryResults.CutExterior.bookPlace`: the cut book in the manifold.

## Main results

* `FieldTheoryResults.CutExterior.bookPlace_injective`, `range_bookPlace`: it is the exterior of the graph.
* `FieldTheoryResults.CutExterior.bookPlace_eq_drawnPlace`, `bookPlace_of_notMem_box`: where it is the drawn
  book.
-/

open Set Function Complex CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT HQFTExterior
open DefectTQFT.SurgeryHQFT.OpenBook (page CutBook cutQuot)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

namespace Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-- Away from the strands, in the middle of the turn and at its start off the rectangles, nothing
moves. -/
theorem coe_pushedPoint_of_far {x : page n × Icc (0 : ℝ) 1}
    (ht : (x.2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) ∨
      (x.2 : ℝ) = 0 ∧ ∀ c, (x.1 : ℂ) ∉ L.openRect c)
    (hfar : ∀ k ∈ L.arcSlots, 6 / 25 ≤ ‖(turnedPoint w x).1 - strandAt w k x.2‖) :
    (L.pushedPoint x : ℂ × ℝ) = turnedPoint w x := by
  set X := turnedPoint w x with hX
  have hX2 : X.2 = (x.2 : ℝ) := rfl
  have ho : L.opened X = X := by
    rw [L.opened_of_far fun p => ?_]
    · refine Prod.ext rfl ?_
      rcases ht with ht | ht
      · exact shiftTime_mid (by rw [hX2]; exact ht.1) (by rw [hX2]; linarith [ht.2])
      · show shiftTime _ _ X.2 = X.2
        rw [hX2, ht.1, shiftTime_zero le_rfl, hX, turnedPoint_zero ht.1,
          L.totalRamp_eq_zero ht.2, zero_div]
    · rw [holeAt_eq, hX2]
      linarith [hfar _ (L.leg_mem_arcSlots p)]
  rw [coe_pushedPoint, ← hX, ho]
  refine L.pushMove_away ?_ fun k hk => hfar k hk
  refine ht.imp (fun ht => ?_) fun ht => ht.1
  show 1 / 4 ≤ |(x.2 : ℝ) - round (x.2 : ℝ)|
  rcases le_or_gt (round (x.2 : ℝ)) 0 with h | h
  · have h0 : (round (x.2 : ℝ) : ℝ) ≤ 0 := by exact_mod_cast h
    exact le_trans (by linarith [ht.1]) (le_abs_self _)
  · have h1 : (1 : ℝ) ≤ round (x.2 : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith [ht.2]) (neg_le_abs _)

/-- Outside the box about the slots nothing moves at any time. -/
theorem coe_pushedPoint_of_notMem_box {x : page n × Icc (0 : ℝ) 1}
    (h : (x.1 : ℂ) ∉ DefectTQFT.SurgeryHQFT.OpenBook.box n) :
    (L.pushedPoint x : ℂ × ℝ) = ((x.1 : ℂ), (x.2 : ℝ)) := by
  have hX : turnedPoint w x = ((x.1 : ℂ), (x.2 : ℝ)) :=
    Prod.ext (DefectTQFT.SurgeryHQFT.OpenBook.turn_of_notMem_box w _ h) rfl
  have hoff : ∀ k : Fin n, ∀ T, 1 / 4 < ‖(x.1 : ℂ) - strandAt w k T‖ := fun k T => by
    by_contra hle
    have h₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans (not_lt.1 hle))
    have h₂ := abs_le.1 ((Complex.abs_im_le_norm _).trans (not_lt.1 hle))
    have h₃ := strandAt_re_mem w k T
    have h₄ := abs_le.1 (abs_im_strandAt_le w k T)
    simp only [Complex.sub_re, Complex.sub_im] at h₁ h₂
    exact h ⟨by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hR : ∀ c, (x.1 : ℂ) ∉ L.openRect c := fun c hc => by
    obtain ⟨a₁, a₂, b₁, b₂⟩ := L.mem_openRect.1 hc
    have h₁ : (L.first c : ℝ) + L.size c ≤ n := by exact_mod_cast L.first_add_le c
    exact h ⟨by linarith [(Nat.cast_nonneg (L.first c) : (0 : ℝ) ≤ L.first c)], by linarith,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  rw [coe_pushedPoint, hX, L.opened_of_far fun p => by
      rw [holeAt_eq]
      linarith [hoff ((Braid.strandPerm w ^ (p.2 : ℕ)) (L.slot p.1)) (x.2 : ℝ)],
    L.totalRamp_eq_zero hR, shiftTime_of_zero]
  exact L.pushMove_outside h _

end Layout

/-! ### In a presentation -/

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

theorem exists_linkPlace : ∃ Ω : C(Q.layout.linkPage, P.bare.W), Surjective Ω ∧
    (∀ z : Q.layout.linkPage,
      (∀ k ∉ Q.layout.arcSlots, 1 / 10 ≤ ‖z.1.1 - strandAt Q.word k z.1.2‖) →
        Ω z = drawnPlace Q z.1) ∧
    ∀ z z' : Q.layout.linkPage, Ω z = Ω z' ↔ Q.layout.LinkRel z z' :=
  Q.layout.exists_linkBook Q.link_eq (notMem_arcSlots_iff_link Q) Q.componentSlot_unique
    Q.framing_eq Q.isSurgeryMap

/-- The drawn book without the discs about the link in the manifold. -/
def linkPlace : C(Q.layout.linkPage, P.bare.W) :=
  (exists_linkPlace Q).choose

theorem surjective_linkPlace : Surjective (linkPlace Q) :=
  (exists_linkPlace Q).choose_spec.1

/-- Away from the link it is the drawn book. -/
theorem linkPlace_eq_drawnPlace {z : Q.layout.linkPage}
    (hz : ∀ k ∉ Q.layout.arcSlots, 1 / 10 ≤ ‖z.1.1 - strandAt Q.word k z.1.2‖) :
    linkPlace Q z = drawnPlace Q z.1 :=
  (exists_linkPlace Q).choose_spec.2.1 z hz

theorem linkPlace_eq_iff (z z' : Q.layout.linkPage) :
    linkPlace Q z = linkPlace Q z' ↔ Q.layout.LinkRel z z' :=
  (exists_linkPlace Q).choose_spec.2.2 z z'

/-- **The cut book of a presentation in its manifold.** -/
def bookPlace : C(CutBook Q.word Q.layout.rects, P.bare.W) :=
  Q.layout.cutPlace (linkPlace Q) (linkPlace_eq_iff Q)

theorem bookPlace_cutQuot (y : page Q.slots × Icc (0 : ℝ) 1) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) = linkPlace Q (Q.layout.pushedPoint y) :=
  rfl

theorem bookPlace_injective : Injective (bookPlace Q) :=
  Q.layout.cutPlace_injective (linkPlace Q)

/-- The body of the graph in the straightened book. -/
theorem graphBody_eq_linkPlace :
    graphBody P.graph = linkPlace Q '' (Subtype.val ⁻¹' Q.layout.fullSet) := by
  have h : ∀ z : Q.layout.linkPage, (z : ℂ × ℝ) ∈ Q.layout.fullSet →
      linkPlace Q z = drawnPlace Q z := fun z hz => linkPlace_eq_drawnPlace Q fun k hk =>
    le_trans (by norm_num) ((Q.layout.fullSet_facts hz).1 k hk)
  rw [graphBody_eq Q]
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, Q.layout.fullSet_subset_linkPage hz⟩, hz, h _ hz⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (h z hz).symm⟩

/-- **The range is the complement of the interior of the graph.** -/
theorem range_bookPlace : range (bookPlace Q) = (interior (graphBody P.graph))ᶜ := by
  rw [graphBody_eq_linkPlace Q]
  exact Q.layout.range_cutPlace (linkPlace Q) (surjective_linkPlace Q)

/-- **Away from the strands, in the middle of the turn and at its start off the rectangles, the
cut book is the drawn book.** -/
theorem bookPlace_eq_drawnPlace {y : page Q.slots × Icc (0 : ℝ) 1}
    (ht : (y.2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) ∨
      (y.2 : ℝ) = 0 ∧ ∀ c, (y.1 : ℂ) ∉ Q.layout.openRect c)
    (hfar : ∀ k, 6 / 25 ≤ ‖(turnedPoint Q.word y).1 - strandAt Q.word k y.2‖) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) =
      drawnPlace Q (turnedPoint Q.word y) := by
  have e := Q.layout.coe_pushedPoint_of_far ht fun k _ => hfar k
  rw [bookPlace_cutQuot, linkPlace_eq_drawnPlace]
  · rw [e]
  · intro k _
    rw [e]
    exact le_trans (by norm_num) (hfar k)

/-- **Outside the box about the slots the cut book is the book of the unbraided disc.** -/
theorem bookPlace_of_notMem_box {y : page Q.slots × Icc (0 : ℝ) 1}
    (h : (y.1 : ℂ) ∉ DefectTQFT.SurgeryHQFT.OpenBook.box Q.slots) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) = drawnPlace Q ((y.1 : ℂ), (y.2 : ℝ)) := by
  have e := Q.layout.coe_pushedPoint_of_notMem_box h
  rw [bookPlace_cutQuot, linkPlace_eq_drawnPlace]
  · rw [e]
  · intro k _
    rw [e]
    by_contra hlt
    have h₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans (not_le.1 hlt).le)
    have h₂ := abs_le.1 ((Complex.abs_im_le_norm _).trans (not_le.1 hlt).le)
    have h₃ := strandAt_re_mem Q.word k (y.2 : ℝ)
    have h₄ := abs_le.1 (abs_im_strandAt_le Q.word k (y.2 : ℝ))
    simp only [Complex.sub_re, Complex.sub_im] at h₁ h₂
    exact h ⟨by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩

end FieldTheoryResults.CutExterior

end
