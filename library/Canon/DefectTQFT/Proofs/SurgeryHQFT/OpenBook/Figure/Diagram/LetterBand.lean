/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookBand
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferSlabs

/-!
# The bands of a window of a letter on the screen of a book

On either side of the stages of a window of a letter, up to the outer level, a front picture of
the moved book shows the two legs of that side on the paths of the bend and the other strands
standing still.  So when the moves are chosen within a small enough slack, this band has the rows
and the word of the transfer.

## Main results

* `RibbonGraphB.Diagram.exists_pos_letterBand`: the band.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open TangleB.RibbonCat
open DefectTQFT.BookPicture (Strand)
open DefectTQFT
open DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.BendTransfer (bendPath)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (flipFace toSpace)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (IsLaneExpansion bookFlips bookWord bookSchedule
  bandBottom bandTop transferWord transferWord_braidList letterDirection pageScreen)

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {n : ℕ} {w u v : List (Fin (n - 1) × Bool)}
  {a : Fin (n - 1) × Bool} {j : Fin 9} {k : Fin (bookFlips w).length} {side : Bool}
  {κ : Type*} {p : κ → ℂ} {lev : κ → ℤ} {E : Strand → List (Bool ⊕ κ)}

/-- **A band of a window of a letter on the screen**: on the side `side` from the edge of the
stages to the outer level, the two legs as the moves show them and the others standing still,
with the depth moved by any function of the place on the screen. -/
theorem exists_pos_letterBand [Finite κ] (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (Stages.staticFlips n).length + (9 * u.length + j.1))
    (h : IsLaneExpansion a.1 a.2 j side (letterDirection a.2 j) p lev E) :
    ∃ δ > 0, ∀ {s : Cell.BookShears w} {slack : ℝ} (M : Cell.BookChoices s slack), slack ≤ δ →
      ∀ {A B : Boundary C} {D : Diagram A B} {lo hi : ℝ} {β : Bool ⊕ κ → Branch D}
        (ε : ℝ) (f : ℝ × ℝ → ℝ), ε < 1 / 2 →
      let F := (bookFlips w).length
      let mid : ℝ := (k.1 + 1 / 2) / F
      let shown : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
        ((Coordinates.screen n ε q).1 + f (Coordinates.screen n ε q).2,
          (Coordinates.screen n ε q).2)
      let leg : Bool → Fin 4 := fun c => flipFace (bookFlips w)[k.1].order (side, c)
      (bif side then hi else lo) = timeHeight ε (mid + outward side * (M.edge k * M.range)) →
      (bif side then lo else hi) = timeHeight ε (mid + outward side * (1 / (20 * F))) →
      D.IsCoveredBy lo hi β → (∀ x, (β x).bottom < lo ∧ hi < (β x).top) →
      (∀ c, ∀ y ∈ unitSquare, (D.plaque c y).2.2 ∉ Icc lo hi) →
      (∀ c, ∀ t ∈ Icc (β (.inl c)).start (β (.inl c)).stop,
        (β (.inl c)).height t ∈ Icc lo hi → ∃ q,
          D.strand (β (.inl c)).ribbon t = shown ((M.move k).apply 1 q) ∧
          ((∃ r ∈ Icc (12 / 17 : ℝ) 1, q = Cell.spider
              (Model.centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) (bookFlips w)[k.1]
              (M.straighten k) F k (DualModel.leg (leg c) r)) ∨
            ∃ r, q = toSpace (Cell.legEnd (bookSchedule w) k (leg c)) r ∧
              MoveBall.rate / 12 ≤ outward side * ((F : ℝ) * r - (k.1 + 1 / 2)))) →
      (∀ c, ∀ t ∈ Icc (β (.inr c)).start (β (.inr c)).stop,
        (β (.inr c)).height t ∈ Icc lo hi → ∃ r,
          D.strand (β (.inr c)).ribbon t = shown (toSpace (p c) r)) →
      ∃ (hP : D.IsRowOf lo (β ∘ (flatMap' E (bandBottom a.2 j side)).get))
        (hQ : D.IsRowOf hi (β ∘ (flatMap' E (bandTop a.2 j side)).get)),
        (∀ W L, HasBlockValue hθ D W L (branchFactors β E) hP.row hQ.row
          (braidTo (fun y => listObj signedObj (branchFactors β E y)) (transferWord a.2 j side)
            (transferWord_braidList a.2 j side).1)) ∧
        ∃ x : ℝ × ℝ, lo < x.1 ∧ x.1 < x.2 ∧ x.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
            (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo x.1 x.2 := by
  set O := Cell.place (Cell.quadCorner (bookSchedule w) k) 0
  obtain ⟨δ₀, hδ₀, hband⟩ := exists_pos_transferBand (hθ := hθ) a.1 h
    (Stages.diagonal_turnTime a.2 j) (Stages.bendShare_pos n).le (Stages.bendShare_mul_peak n) O
  refine ⟨δ₀ / 20, by positivity, fun {s slack} M hslack A B D lo hi β ε f hε => ?_⟩
  intro F mid shown leg hinner houter hcov hspan hc hleg hrest
  have hδ : 20 * slack ≤ δ₀ := by linarith
  have hε' : 0 < 1 - 2 * ε := by linarith
  obtain ⟨hin, hout⟩ := M.screenShare_ends hε hδ hinner houter
  set d := M.edge k * M.range
  set e := 1 / (20 * (F : ℝ))
  have hd₁ : 0 ≤ d := by
    obtain ⟨_, hT⟩ := M.staged k
    exact M.range_pos.le.trans hT.range_le_edge
  have hde : d < e := by
    have hH : MoveBall.rate / (12 * (F : ℝ)) ≤ e := by
      have hF : (0 : ℝ) < F := Nat.cast_pos.2 k.pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num [MoveBall.rate]
      linarith
    have hH₀ : 0 < MoveBall.rate / (12 * (F : ℝ)) :=
      div_pos (by norm_num [MoveBall.rate]) (by have := k.pos; positivity)
    have hflat := M.flat k
    nlinarith [M.corner_le, M.range_pos]
  have hlt : lo < hi := by
    have h₁ := timeHeight_lt hε (show mid + d < mid + e by linarith)
    have h₂ := timeHeight_lt hε (show mid + -e < mid + -d by linarith)
    cases side <;>
      simp only [Bool.false_eq_true, ↓reduceIte, cond_false, cond_true, outward, one_mul,
        neg_one_mul] at hinner houter <;> rw [hinner, houter] <;> assumption
  have hfar : ∀ t, timeHeight ε t ∈ Icc lo hi → d ≤ |t - mid| := fun t ht => by
    obtain ⟨ht₁, ht₂⟩ := ht
    cases side <;>
      simp only [Bool.false_eq_true, ↓reduceIte, cond_false, cond_true, outward, one_mul,
        neg_one_mul] at hinner houter
    · rw [hinner] at ht₁
      exact le_trans (le_of_not_gt fun h' => (timeHeight_lt hε
        (show mid + -d < t by linarith)).not_ge ht₁) (neg_le_abs _)
    · rw [hinner] at ht₂
      exact le_trans (le_of_not_gt fun h' => (timeHeight_lt hε
        (show t < mid + d by linarith)).not_ge ht₂) (le_abs_self _)
  refine hband (σ := Cell.screenShare ε F k)
    (q := fun z => Real.bendProfile M.corner (Cell.screenShare ε F k z))
    (S := pageScreen n f) hcov hlt hspan hc (fun c t ht hz => ?_) (fun c t ht hz => ?_) hin hout
  · obtain ⟨q, hq, hcase⟩ := hleg c t ht hz
    have hup : DualModel.isUpper ((bookFlips w)[k.1].order.symm (leg c)) = side := by
      simp only [leg, flipFace]
      cases side <;> cases c <;> simp [lowerFace, upperFace, DualModel.isUpper]
    have hz' : (β (.inl c)).height t = timeHeight ε ((M.move k).apply 1 q).2.2 := by
      rw [Branch.height, hq]
      rfl
    rw [hz'] at hz
    obtain ⟨τ, hτ, hor, hnear, he⟩ :=
      M.exists_bendPath_band hε f hδ _ hup hcase (hfar _ hz)
    rw [Cell.legEnd_letterWindow hW hk _, Cell.windowMean,
      Cell.sum_bookWeight_legEnd hW hk] at he
    rw [hz']
    exact ⟨τ, hτ, hor, hnear, hq.trans he⟩
  · obtain ⟨r, e'⟩ := hrest c t ht hz
    have hz' : (β (.inr c)).height t = timeHeight ε r := by
      rw [Branch.height, e']
      rfl
    rw [e', hz']
    exact Stages.pageScreen_point n f ε _ _

end RibbonGraphB.Diagram

end
