/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferWindows
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockBand

/-!
# The slabs of the transfers of a letter

Between the middle of a spider and the level beside its flip the legs of one side are seen near
the straight segments from the mean of the ends to the ends, one and the same share along both
except next to the ends, and every other strand stands still.  So this band of a window of a
letter has the rows and the word of the transfer, and its double points keep away from both of
its levels.

## Main results

* `RibbonGraphB.Diagram.exists_pos_transferBand`: the band, for paths near enough the segments.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open TangleB.RibbonCat
open DefectTQFT.BookPicture (Strand)
open DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.BendTransfer (PageScreen bendPath bendRow across)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (IsLaneExpansion legName legName_mem
  bendWeight isBack bandBottom bandTop innerRow outerRow perm_innerRow transferWord
  transferWord_braidList Corners.Diagonal)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (peak)

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {n : ℕ} (i : Fin (n - 1)) {b : Bool} {k : Fin 9} {a : Bool}
  {ζ : ℂ} {ε : ℝ} {κ : Type*} {p : κ → ℂ} {lev : κ → ℤ} {E : Strand → List (Bool ⊕ κ)}

/-- **A band of a transfer of a letter**, for paths near enough the segments.  The share along
the legs is `σ` except within `δ` of the ends, where each has its own, and `q` is the share of
the shift of the middle; the middle is at `O`. -/
theorem exists_pos_transferBand [Finite κ] (h : IsLaneExpansion i b k a ζ p lev E)
    (hζ : Corners.Diagonal (isBack b k) ζ) (hε : 0 ≤ ε) (hε' : ε * peak n ≤ 1 / 10) (O : ℂ) :
    ∃ δ > 0, ∀ {A B : Boundary C} {D : Diagram A B} {lo hi : ℝ} {β : Bool ⊕ κ → Branch D}
      {S : PageScreen} (σ q : ℝ → ℝ),
      D.IsCoveredBy lo hi β → lo < hi → (∀ x, (β x).bottom < lo ∧ hi < (β x).top) →
      (∀ c, ∀ y ∈ unitSquare, (D.plaque c y).2.2 ∉ Icc lo hi) →
      (∀ c, ∀ s ∈ Icc (β (.inl c)).start (β (.inl c)).stop,
        (β (.inl c)).height s ∈ Icc lo hi → ∃ τ ∈ Ioc (0 : ℝ) 1,
          (τ = σ ((β (.inl c)).height s) ∨
            1 - δ ≤ τ ∧ 1 - δ ≤ σ ((β (.inl c)).height s)) ∧
          |q ((β (.inl c)).height s) - (1 - τ)| ≤ δ ∧
          D.strand (β (.inl c)).ribbon s =
            S.point (bendPath O (∑ e, bendWeight b k ε e • OpenBook.Stages.legEnd i b k ζ e)
              (OpenBook.Stages.legEnd i b k ζ (a, c)) τ (q ((β (.inl c)).height s)))
              ((β (.inl c)).height s)) →
      (∀ c, ∀ s ∈ Icc (β (.inr c)).start (β (.inr c)).stop,
        (β (.inr c)).height s ∈ Icc lo hi →
          D.strand (β (.inr c)).ribbon s = S.point (p c) ((β (.inr c)).height s)) →
      σ (bif a then hi else lo) ≤ δ → 1 - δ ≤ σ (bif a then lo else hi) →
      ∃ (hP : D.IsRowOf lo (β ∘ (flatMap' E (bandBottom b k a)).get))
        (hQ : D.IsRowOf hi (β ∘ (flatMap' E (bandTop b k a)).get)),
        (∀ W L, HasBlockValue hθ D W L (branchFactors β E) hP.row hQ.row
          (braidTo (fun y => listObj signedObj (branchFactors β E y)) (transferWord b k a)
            (transferWord_braidList b k a).1)) ∧
        ∃ w : ℝ × ℝ, lo < w.1 ∧ w.1 < w.2 ∧ w.2 < hi ∧ ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
            (D.strand r s).2.2 ∈ Icc lo hi → (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  classical
  obtain ⟨δ₀, hδ₀, hband⟩ := h.exists_pos_band i hζ hε hε' O
  refine ⟨min δ₀ (1 / 3), lt_min hδ₀ (by norm_num), ?_⟩
  intro A B D lo hi β S σ q hcov hlt hspan hc hleg hrest hin hout
  set δ := min δ₀ (1 / 3)
  have hδ : δ ≤ δ₀ := min_le_left _ _
  have hδ' : δ ≤ 1 / 3 := min_le_right _ _
  set O' := ∑ e, bendWeight b k ε e • OpenBook.Stages.legEnd i b k ζ e
  have htime : ∀ x, ∀ z ∈ Icc lo hi, ∃ s ∈ Icc (β x).start (β x).stop, (β x).height s = z :=
    fun x z hz => ((β x).crosses_of_mem
      ⟨(hspan x).1.trans_le hz.1, hz.2.trans_lt (hspan x).2⟩).1
  have hz' : ∀ (c : Bool) (z : Icc lo hi), ∃ τ ∈ Ioc (0 : ℝ) 1,
      (τ = σ z.1 ∨ 1 - δ ≤ τ ∧ 1 - δ ≤ σ z.1) ∧ |q z.1 - (1 - τ)| ≤ δ ∧
        ∀ s ∈ Icc (β (.inl c)).start (β (.inl c)).stop, (β (.inl c)).height s = z.1 →
          D.strand (β (.inl c)).ribbon s =
            S.point (bendPath O O' (OpenBook.Stages.legEnd i b k ζ (a, c)) τ (q z.1)) z.1 := by
    rintro c ⟨z, hz⟩
    obtain ⟨s, hs, rfl⟩ := htime (.inl c) z hz
    obtain ⟨τ, hτ, hor, hq, e⟩ := hleg c s hs hz
    exact ⟨τ, hτ, hor, hq, fun s' hs' e' => (β _).injOn hs' hs e' ▸ e⟩
  choose T hT hor hq hpt using hz'
  set path : Bool ⊕ κ → ℝ → ℂ := fun x z => if hz : z ∈ Icc lo hi then
    bendRow O O' (fun c => OpenBook.Stages.legEnd i b k ζ (a, c)) p (fun c => T c ⟨z, hz⟩) (q z) x
    else 0
    with hpath
  have hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s = S.point (path x ((β x).height s)) ((β x).height s) := by
    intro x s hs hz
    simp only [hpath, dif_pos hz]
    rcases x with c | c
    · exact hpt c ⟨_, hz⟩ s hs rfl
    · exact hrest c s hs hz
  have hall : ∀ u : Bool ⊕ κ, u ∈ flatMap' E (outerRow b k a) := by
    rintro (c | c) <;> simp only [flatMap', List.mem_flatMap]
    · exact ⟨_, legName_mem b k a c, by rw [h.leg]; exact List.mem_singleton_self _⟩
    · exact h.covers c
  have hall' : ∀ u : Bool ⊕ κ, u ∈ flatMap' E (innerRow b k a) := fun u => by
    obtain ⟨x, hx, hu⟩ := List.mem_flatMap.1 (hall u)
    exact List.mem_flatMap.2 ⟨x, (perm_innerRow b k a).mem_iff.2 hx, hu⟩
  have hpts : ∀ z : Icc lo hi, _ := fun z => hband (fun c => T c z) (q z.1)
    (fun c => ⟨hT c z, (hq c z).trans hδ⟩)
    (fun c c' => by
      rcases hor c z with e | ⟨e, e'⟩
      · rcases hor c' z with e₁ | ⟨-, e₁⟩
        · exact Or.inl (e.trans e₁.symm)
        · exact Or.inr (by rw [e]; linarith)
      · exact Or.inr (by linarith))
    (fun x => path x z.1) (funext fun x => by simp only [hpath, dif_pos z.2])
  have hlo : lo ∈ Icc lo hi := left_mem_Icc.2 hlt.le
  have hhi : hi ∈ Icc lo hi := right_mem_Icc.2 hlt.le
  have hinner : ∀ z (hz : z ∈ Icc lo hi), σ z ≤ δ → (flatMap' E (innerRow b k a)).Pairwise
      fun x y => across (path x z) < across (path y z) := fun z hz hs =>
    (hpts ⟨z, hz⟩).2.1 fun c => by
      rcases hor c ⟨z, hz⟩ with e | ⟨-, e⟩
      · rw [e]; exact hs.trans hδ
      · exact absurd e (by linarith)
  have houter : ∀ z (hz : z ∈ Icc lo hi), 1 - δ ≤ σ z → (flatMap' E (outerRow b k a)).Pairwise
      fun x y => across (path x z) < across (path y z) := fun z hz hs =>
    (hpts ⟨z, hz⟩).2.2 fun c => by
      rcases hor c ⟨z, hz⟩ with e | ⟨e, -⟩
      · rw [e]; linarith
      · linarith
  obtain ⟨hP, hQ⟩ : D.IsRowOf lo (β ∘ (flatMap' E (bandBottom b k a)).get) ∧
      D.IsRowOf hi (β ∘ (flatMap' E (bandTop b k a)).get) := by
    cases a
    · exact ⟨hcov.isRowOf_blocks E hS hspan hlo hall' (hinner _ hlo hin),
        hcov.isRowOf_blocks E hS hspan hhi hall (houter _ hhi hout)⟩
    · exact ⟨hcov.isRowOf_blocks E hS hspan hlo hall (houter _ hlo hout),
        hcov.isRowOf_blocks E hS hspan hhi hall' (hinner _ hhi hin)⟩
  exact ⟨hP, hQ, fun W L => hasBlockValue_braid_of_page E hS hcov hspan hlt hc
      (transferWord_braidList b k a).1 (h.isLayered_transfer i) hP hQ
      fun z hz x y => (hpts ⟨z, hz⟩).1 x y,
    exists_window_between_rows hlt hP.row hQ.row rfl rfl
      (hcov.deriv_height_ne_zero_of_span hspan)⟩

end RibbonGraphB.Diagram

end
