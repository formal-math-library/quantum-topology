/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookLetter

/-!
# Colourings of the stages of a book with given degrees at the sides

When degrees are given at the sides of the triangles of all stages of a book, those before and
after a flip being the degrees of the edges of one tetrahedron, and labels at the halves of the
slits and at the rim, the free colourings of a stage are the colours with these labels on the
binding, labels of these degrees at every side and one label at every common side.  The step of a
flip carries a free colouring to the free colourings with a label of the degree of the new diagonal
there, as the new diagonal is inside the page.  The sums over runs of free colourings are those
over the runs through any smaller sets that the steps do not leave.

## Main definitions

* `FieldTheoryResults.BookStages.IsFlipDegrees`: degrees of the stages that follow the flips.
* `FieldTheoryResults.BookStages.freeColourings`, `FieldTheoryResults.BookStages.freeStep`: the colourings of a stage
  and the step of a flip.
* `FieldTheoryResults.BookStages.IsBoundLabelled`: colours with given labels on the rim and on the slits.

## Main results

* `FieldTheoryResults.BookStages.sum_freeStep_window`: a flip seen in a window.
* `FieldTheoryResults.BookStages.isBoundLabelled_step`: the steps keep the labels of the binding.
* `FieldTheoryResults.BookStages.sum_stepSum_of_subset`: runs through sets that the steps do not leave.
-/

open Set Function
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open TetraSystem
open StateSum (TetWeights stepSum)

universe w'

noncomputable section

namespace FieldTheoryResults.BookStages

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- **Degrees at the sides of all stages that follow the flips of the book**: those before and
after each flip are those of the edges of its tetrahedron, and the other triangles keep theirs. -/
def IsFlipDegrees {G : Type w'} [Group G] (δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G)
    (T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G) : Prop :=
  ∀ k : Fin (bookFlips w).length,
    BookPage.IsFlipDegree (bookFlips w)[k.val] (δ k) (δ (k.val + 1)) (T k)

variable {G : Type w'} (δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G) {I I₀ : Type*}
  (col : G → Finset I) (st : I → I → I → Finset I₀)

variable (lab : Fin 6 ⊕ (Fin n × Bool) → I)

/-- **Colours with the labels `lab` on the rim and on the slits**: every side of the rim has its
label and every slit that of its half. -/
def IsBoundLabelled (k : ℕ) (σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) : Prop :=
  (∀ i m l, sidePair (bookTable w k i) m = s((Model.rimPair n l).1, (Model.rimPair n l).2) →
      (σ i).1 m = lab (.inl l)) ∧
    ∀ i m l, sidePair (bookTable w k i) m = s(Vertex.leftEnd l, Vertex.rightEnd l) →
      (σ i).1 m = lab (.inr (l, Model.side (fun i => anticlockwise (bookTable w k i)) i l))

open scoped Classical in
/-- **The free colourings of a stage**: at every side a label of its degree run backwards, a state
of these labels, one label at every common side and the given labels on the binding. -/
def freeColourings (k : ℕ) : Finset (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) :=
  (Fintype.piFinset fun i =>
      faceColours (fun m : Fin 3 => col (δ k i (m.succAbove 1) (m.succAbove 0))) st id).filter
    fun σ => SidesShared (bookTable w k) σ ∧ IsBoundLabelled w lab k σ

variable {w δ col st lab}

theorem mem_freeColourings {k : ℕ} {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} :
    σ ∈ freeColourings w δ col st lab k ↔
      (∀ i, (∀ m : Fin 3, (σ i).1 m ∈ col (δ k i (m.succAbove 1) (m.succAbove 0))) ∧
        (σ i).2 ∈ st ((σ i).1 0) ((σ i).1 1) ((σ i).1 2)) ∧
      SidesShared (bookTable w k) σ ∧ IsBoundLabelled w lab k σ := by
  simp [freeColourings, mem_faceColours]

/-- Stages with one table and the same degrees have the same free colourings. -/
theorem freeColourings_congr {k k' : ℕ} (htab : bookTable w k' = bookTable w k)
    (hdeg : δ k' = δ k) : freeColourings w δ col st lab k' = freeColourings w δ col st lab k := by
  unfold freeColourings IsBoundLabelled
  rw [htab, hdeg]

/-- The middles of the rim and of the halves of the slits are different points. -/
theorem boundMiddle_injective : Function.Injective (boundMiddle w) := by
  intro x y e
  replace e := congrArg Subtype.val e
  rw [coe_boundMiddle, coe_boundMiddle] at e
  rcases x with j | ⟨l, b⟩ <;> rcases y with j' | ⟨l', b'⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at e
  · rw [Model.rimMiddle_injective e]
  · exact absurd (norm_rimMiddle j) (e ▸ norm_slot_add_ne l' (Model.norm_slitOffset b'))
  · exact absurd (norm_rimMiddle j') (e ▸ norm_slot_add_ne l (Model.norm_slitOffset b))
  · obtain ⟨rfl, hb⟩ := slot_add_inj (Model.norm_slitOffset b) (Model.norm_slitOffset b') e
    rw [Model.slitOffset_injective hb]

variable (w) {K : Type*} [Field K] (gp gn : TetWeights K I I₀) (dim : I → K)

/-- The step of a flip of the book. -/
def freeStep (k : ℕ) (σ σ' : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) : K :=
  (bookLayering w).stepAt ((bookLayering w).flipWeight gp gn dim) k σ σ'

variable {w gp gn dim}

theorem freeStep_eq (k : Fin (bookFlips w).length) (σ σ' : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) :
    freeStep w gp gn dim k σ σ' = (bookFlips w)[k.val].step gp gn dim σ σ' :=
  (dif_pos k.isLt).trans
    ((bookFlips w)[k.val].transfer_eq_step gp gn dim (bookLayering w) k rfl rfl rfl σ σ')

/-- **A step that is not zero keeps the other triangles and agrees round its tetrahedron.** -/
theorem of_freeStep_ne_zero {k : Fin (bookFlips w).length}
    {σ σ' : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (h : freeStep w gp gn dim k σ σ' ≠ 0) :
    (∀ i, (∀ b, (bookFlips w)[k.val].pair b ≠ i) → σ' i = σ i) ∧
      SidesAgree ((bookFlips w)[k.val].colours σ σ') := by
  rw [freeStep_eq, Flip.step] at h
  by_contra hc
  exact h (if_neg hc)

/-- A side after a flip that is no new diagonal has the label and the middle of one before it. -/
theorem exists_side_before (k : Fin (bookFlips w).length) (i : Fin (4 * (n + 1))) (m : Fin 3) :
    (∃ b, (bookFlips w)[k.val].pair b = i ∧
      s((upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 0),
        (upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 1)) =
      s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) ∨
    ∃ i' m', sidePair (bookTable w k i') m' = sidePair (bookTable w (k + 1) i) m ∧
      (bookSchedule w).tri k i' (edgeMiddle (m'.succAbove 0) (m'.succAbove 1)) =
        (bookSchedule w).tri (k + 1) i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) ∧
      ∀ σ σ' : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀,
        (∀ i, (∀ b, (bookFlips w)[k.val].pair b ≠ i) → σ' i = σ i) →
        SidesAgree ((bookFlips w)[k.val].colours σ σ') → (σ' i).1 m = (σ i').1 m' := by
  set f := (bookFlips w)[k.val]
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  by_cases hi : ∃ b, f.pair b = i
  · obtain ⟨b, rfl⟩ := hi
    set a₀ := (upperFace f.order b).succAbove (m.succAbove 0)
    set a₁ := (upperFace f.order b).succAbove (m.succAbove 1)
    by_cases hd : s(a₀, a₁) = s(f.order 0, f.order 2)
    · exact .inl ⟨b, rfl, hd⟩
    obtain ⟨c, m', h₀, h₁⟩ := f.exists_lower_side (Fin.strictMono_succAbove _
      (Fin.strictMono_succAbove m Fin.zero_lt_one)) hd
    refine .inr ⟨f.pair c, m', ?_, ?_, fun σ σ' _ hag => ?_⟩
    · rw [bookTable_succ, Flip.apply_pair hv.pair_ne, hv.eq_lower]
      exact congrArg₂ (fun p q => s(f.vertex p, f.vertex q)) h₀ h₁
    · have el := ((bookLayering w).tri_lower k c
        (edgeMiddle (m'.succAbove 0) (m'.succAbove 1))).trans
          (congrArg (fun y => (bookLayering w).quad k (proj _ _ y)) (map_edgeMiddle _ _ _))
      have eu := ((bookLayering w).tri_upper k b
        (edgeMiddle (m.succAbove 0) (m.succAbove 1))).trans
          (congrArg (fun y => (bookLayering w).quad k (proj _ _ y)) (map_edgeMiddle _ _ _))
      exact el.trans ((congrArg₂ (fun p q =>
        (bookLayering w).quad k (proj _ _ (edgeMiddle p q))) h₀ h₁).trans eu.symm)
    · have e₁ := hag (upperFace f.order b) m
      have e₂ := hag (lowerFace f.order c) m'
      rw [f.colours_upper] at e₁
      rw [f.colours_lower, h₀, h₁] at e₂
      exact e₁.trans e₂.symm
  · rw [not_exists] at hi
    refine .inr ⟨i, m, ?_, ?_, fun σ σ' hk _ => by rw [hk i hi]⟩
    · rw [bookTable_succ, Flip.apply_of_ne _ _ hi]
    · exact congrArg (· (edgeMiddle (m.succAbove 0) (m.succAbove 1)))
        ((bookLayering w).tri_succ k i hi).1.symm

/-- **The middle of a new diagonal is inside the page.** -/
theorem tri_middle_upperDiag_mem (k : Fin (bookFlips w).length) {b : Bool} {m : Fin 3}
    (hm : s((upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 0),
        (upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 1)) =
      s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) :
    (bookSchedule w).tri (k + 1) ((bookFlips w)[k.val].pair b)
      (edgeMiddle (m.succAbove 0) (m.succAbove 1)) ∈ innerPage n := by
  have e := ((bookLayering w).tri_upper k b (edgeMiddle (m.succAbove 0) (m.succAbove 1))).trans
    (congrArg (fun y => (bookLayering w).quad k (proj _ _ y)) (map_edgeMiddle _ _ _))
  refine Set.mem_of_eq_of_mem e ((bookLayering w).quad_mem k _ ?_)
  rcases Sym2.eq_iff.1 hm with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · exact (congrArg₂ (fun p q => proj ((bookLayering w).order k) ((bookLayering w).ratios k)
      (edgeMiddle p q) ∈ innerSquare) e₀ e₁).mpr ((bookLayering w).proj_diag k).1
  · exact (congrArg₂ (fun p q => proj ((bookLayering w).order k) ((bookLayering w).ratios k)
      (edgeMiddle p q) ∈ innerSquare) e₀ e₁).mpr (edgeMiddle_comm _ _ ▸
        ((bookLayering w).proj_diag k).1)

/-- **The steps keep the labels of the binding.** -/
theorem isBoundLabelled_step {k : Fin (bookFlips w).length}
    {σ σ' : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : IsBoundLabelled w lab k σ)
    (hk : ∀ i, (∀ b, (bookFlips w)[k.val].pair b ≠ i) → σ' i = σ i)
    (hag : SidesAgree ((bookFlips w)[k.val].colours σ σ')) :
    IsBoundLabelled w lab (k.val + 1) σ' := by
  refine ⟨fun i m l e => ?_, fun i m l e => ?_⟩
  · rcases exists_side_before (I := I) (I₀ := I₀) k i m with ⟨b, rfl, hd⟩ | ⟨i', m', hp, -, hv⟩
    · exact absurd (tri_middle_rim w k.isLt _ m e ▸ tri_middle_upperDiag_mem k hd)
        (boundMiddle_notMem w _)
    · rw [hv σ σ' hk hag]
      exact hσ.1 i' m' l (hp.trans e)
  · rcases exists_side_before (I := I) (I₀ := I₀) k i m with ⟨b, rfl, hd⟩ | ⟨i', m', hp, hm, hv⟩
    · exact absurd (tri_middle_slit w k.isLt _ m e ▸ tri_middle_upperDiag_mem k hd)
        (boundMiddle_notMem w _)
    · rw [hv σ σ' hk hag, hσ.2 i' m' l (hp.trans e)]
      refine congrArg lab (boundMiddle_injective (w := w) ?_)
      rw [← tri_middle_slit w k.isLt.le i' m' (hp.trans e), hm, tri_middle_slit w k.isLt i m e]

variable [Group G] {T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G}
  (hδ : IsFlipDegrees w δ T)

include hδ

/-- The degree at a new diagonal in either triangle. -/
theorem degree_upperDiag (k : Fin (bookFlips w).length) {b : Bool} {m : Fin 3}
    (hm : s((upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 0),
        (upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 1)) =
      s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) :
    δ (k.val + 1) ((bookFlips w)[k.val].pair b) (m.succAbove 1) (m.succAbove 0) =
      T k (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
        (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2)) := by
  rw [(hδ k).upper]
  have hlt := Fin.strictMono_succAbove (upperFace (bookFlips w)[k.val].order b)
    (Fin.strictMono_succAbove m Fin.zero_lt_one)
  rcases Sym2.eq_iff.1 hm with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] at hlt ⊢
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · rw [min_eq_right hlt.le, max_eq_left hlt.le]

/-- An old edge of the tetrahedron of a flip has a label of its degree, run backwards. -/
theorem mem_col_edge {k : Fin (bookFlips w).length} {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀}
    (hσ : σ ∈ freeColourings w δ col st lab k) {e : Fin 4 → Fin 4 → I}
    (hlow : ∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
      faceSides e (lowerFace (bookFlips w)[k.val].order b))
    {a b : Fin 4} (hab : a < b)
    (hd : s(a, b) ≠ s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2)) :
    e a b ∈ col (T k b a) := by
  obtain ⟨c, m, h₀, h₁⟩ := (bookFlips w)[k.val].exists_lower_side hab hd
  have h := ((mem_freeColourings.1 hσ).1 ((bookFlips w)[k.val].pair c)).1 m
  rw [hlow, faceSides, (hδ k).lower, h₀, h₁] at h
  exact h

/-- **New colours at a flip of a free colouring are a free colouring of the next stage.** -/
theorem update_mem_freeColourings {k : Fin (bookFlips w).length}
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ freeColourings w δ col st lab k)
    {e : Fin 4 → Fin 4 → I} (hlow : ∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
      faceSides e (lowerFace (bookFlips w)[k.val].order b))
    {j : I} (hj : j ∈ col (T k
      (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
      (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2)))) {i l : I₀}
    (hi : i ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
      ((bookFlips w)[k.val].newLabels e j) (upperFace (bookFlips w)[k.val].order false)))
    (hl : l ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
      ((bookFlips w)[k.val].newLabels e j) (upperFace (bookFlips w)[k.val].order true))) :
    update (update σ ((bookFlips w)[k.val].pair false)
        (faceSides ((bookFlips w)[k.val].newLabels e j)
          (upperFace (bookFlips w)[k.val].order false), i))
      ((bookFlips w)[k.val].pair true)
        (faceSides ((bookFlips w)[k.val].newLabels e j)
          (upperFace (bookFlips w)[k.val].order true), l) ∈
      freeColourings w δ col st lab (k.val + 1) := by
  set f := (bookFlips w)[k.val] with hf
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  obtain ⟨hσ₁, hσ₂, hσ₃⟩ := mem_freeColourings.1 hσ
  set σ' := update (update σ (f.pair false) (faceSides (f.newLabels e j)
    (upperFace f.order false), i)) (f.pair true) (faceSides (f.newLabels e j)
    (upperFace f.order true), l) with hσ'
  have hp : ∀ b, σ' (f.pair b) =
      (faceSides (f.newLabels e j) (upperFace f.order b), bif b then l else i) := by
    intro b
    cases b <;> simp [hσ', hv.pair_ne]
  have hkeep : ∀ c, (∀ b, f.pair b ≠ c) → σ' c = σ c := fun c hc => by
    rw [hσ', update_of_ne (Ne.symm (hc true)), update_of_ne (Ne.symm (hc false))]
  have hag : SidesAgree (f.colours σ σ') := by
    have hs : ∀ x, (f.colours σ σ' x).1 = faceSides (f.newLabels e j) x := fun x => by
      rcases eq_lowerFace_or_eq_upperFace f.order x with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [f.colours_lower, hlow, f.faceSides_newLabels_lower]
      · rw [f.colours_upper, hp]
    exact (pairLabel_of_sides (F := f.colours σ σ') _ fun x m => congrFun (hs x) m).1
  have hdiag : ∀ {b m}, s((upperFace f.order b).succAbove (Fin.succAbove m 0),
      (upperFace f.order b).succAbove (Fin.succAbove m 1)) = s(f.order 0, f.order 2) →
      (σ' (f.pair b)).1 m = j := fun h => by rw [hp]; exact if_pos h
  refine mem_freeColourings.2 ⟨fun c => ⟨fun m => ?_, ?_⟩, fun c c' m m' he hne => ?_,
    isBoundLabelled_step hσ₃ hkeep hag⟩
  · by_cases hc : ∃ b, f.pair b = c
    · obtain ⟨b, rfl⟩ := hc
      by_cases hd : s((upperFace f.order b).succAbove (m.succAbove 0),
          (upperFace f.order b).succAbove (m.succAbove 1)) = s(f.order 0, f.order 2)
      · rw [degree_upperDiag hδ k hd, hdiag hd]
        exact hj
      · have hab := Fin.strictMono_succAbove (upperFace f.order b)
          (Fin.strictMono_succAbove m Fin.zero_lt_one)
        rw [(hδ k).upper, hp]
        show f.newLabels e j _ _ ∈ _
        rw [Flip.newLabels, if_neg hd]
        exact mem_col_edge hδ hσ hlow hab hd
    · rw [not_exists] at hc
      rw [(hδ k).keep c hc, hkeep c hc]
      exact (hσ₁ c).1 m
  · by_cases hc : ∃ b, f.pair b = c
    · obtain ⟨b, rfl⟩ := hc
      rw [hp]
      cases b
      exacts [hi, hl]
    · rw [not_exists] at hc
      rw [hkeep c hc]
      exact (hσ₁ c).2
  · have hend : ∀ {b m}, s((upperFace f.order b).succAbove (Fin.succAbove m 0),
        (upperFace f.order b).succAbove (Fin.succAbove m 1)) = s(f.order 0, f.order 2) →
        sidePair (bookTable w (k + 1) (f.pair b)) m =
          s(f.vertex (f.order 0), f.vertex (f.order 2)) := fun h => by
      rw [bookTable_succ, Flip.apply_pair hv.pair_ne]
      exact congrArg (Sym2.map f.vertex) h
    rcases exists_side_before (I := I) (I₀ := I₀) k c m with
      ⟨b, rfl, hd⟩ | ⟨d, r, hdr, -, hv₁⟩ <;>
      rcases exists_side_before (I := I) (I₀ := I₀) k c' m' with
        ⟨b', rfl, hd'⟩ | ⟨d', r', hdr', -, hv₂⟩
    · rw [hdiag hd, hdiag hd']
    · exact absurd (hdr'.trans (he.symm.trans (hend hd)))
        (sidePair_ne_upperDiag w k d' r' fun x hx => hne x (he.trans (hdr'.symm.trans hx)))
    · exact absurd (hdr.trans (he.trans (hend hd')))
        (sidePair_ne_upperDiag w k d r fun x hx => hne x (hdr.symm.trans hx))
    · rw [hv₁ σ σ' hkeep hag, hv₂ σ σ' hkeep hag]
      exact hσ₂ d d' r r' (hdr.trans (he.trans hdr'.symm)) fun x hx => hne x (hdr.symm.trans hx)

/-- **The step of a flip**: from a free colouring, the sum over a label of the new diagonal and
the states of the two new triangles. -/
theorem sum_freeStep_smul {Q : Type*} [AddCommMonoid Q] [Module K Q]
    (k : Fin (bookFlips w).length) {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀}
    (hσ : σ ∈ freeColourings w δ col st lab k) (e : Fin 4 → Fin 4 → I)
    (hlow : ∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
      faceSides e (lowerFace (bookFlips w)[k.val].order b))
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → Q) :
    ∑ σ' ∈ freeColourings w δ col st lab (k.val + 1), freeStep w gp gn dim k σ σ' • Φ σ' =
      ∑ j ∈ col (T k (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
          (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))), dim j •
        ∑ i ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
            ((bookFlips w)[k.val].newLabels e j) (upperFace (bookFlips w)[k.val].order false)),
        ∑ l ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
            ((bookFlips w)[k.val].newLabels e j) (upperFace (bookFlips w)[k.val].order true)),
          let σ' := update (update σ ((bookFlips w)[k.val].pair false)
              (faceSides ((bookFlips w)[k.val].newLabels e j)
                (upperFace (bookFlips w)[k.val].order false), i))
            ((bookFlips w)[k.val].pair true)
              (faceSides ((bookFlips w)[k.val].newLabels e j)
                (upperFace (bookFlips w)[k.val].order true), l)
          (bookFlips w)[k.val].edgeWeight gp gn ((bookFlips w)[k.val].newLabels e j)
            ((bookFlips w)[k.val].colours (Prod.snd ∘ σ) (Prod.snd ∘ σ')) • Φ σ' := by
  classical
  set f := (bookFlips w)[k.val]
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  simp only [freeStep_eq]
  refine f.sum_step_smul gp gn dim hv.pair_ne _
    (fun z => st (z 0) (z 1) (z 2)) e hlow
    (fun j hj i hi l hl => update_mem_freeColourings hδ hσ hlow hj hi hl)
    (fun σ' hσ' j hside => ?_) Φ
  have h := (mem_freeColourings.1 hσ').1
  obtain ⟨m, hm⟩ := f.exists_upper_diag false
  refine ⟨?_, fun b => (h _).2⟩
  rw [← degree_upperDiag hδ k hm,
    show j = (σ' (f.pair false)).1 m by rw [hside]; exact (if_pos hm).symm]
  exact (h _).1 m

/-- **A flip seen in a window**: the sum over a label of the new diagonal and all states of the
two new triangles, when the tetrahedron weighs nothing off the states. -/
theorem sum_freeStep_window {Q : Type*} [AddCommMonoid Q] [Module K Q] [Fintype I₀]
    (k : Fin (bookFlips w).length) (f : Flip Local 10) (π : Fin 10 → Fin (4 * (n + 1)))
    (hπ : Function.Injective π) (hp : ∀ b, (bookFlips w)[k.val].pair b = π (f.pair b))
    (ho : (bookFlips w)[k.val].order = f.order)
    (hs : (bookFlips w)[k.val].positive = f.positive)
    (hzero : ∀ e s q, s q ∉ st (faceSides e q 0) (faceSides e q 1) (faceSides e q 2) →
      f.edgeWeight gp gn e s = 0)
    (c : Fin 10 → (Fin 3 → I) × I₀) (σ₀ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀)
    (hc : extend π c σ₀ ∈ freeColourings w δ col st lab k) (e : Fin 4 → Fin 4 → I)
    (hlow : ∀ b, (c (f.pair b)).1 = faceSides e (lowerFace f.order b))
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → Q) (Ψ : I → I₀ → I₀ → Q)
    (hΦ : ∀ j i l,
      let c' := update (update c (f.pair false)
          (faceSides (f.newLabels e j) (upperFace f.order false), i))
        (f.pair true) (faceSides (f.newLabels e j) (upperFace f.order true), l)
      extend π c' σ₀ ∈ freeColourings w δ col st lab (k.val + 1) →
        Φ (extend π c' σ₀) = Ψ j i l) :
    ∑ σ' ∈ freeColourings w δ col st lab (k.val + 1),
        freeStep w gp gn dim k (extend π c σ₀) σ' • Φ σ' =
      ∑ j ∈ col (T k (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
          (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))), dim j • ∑ i, ∑ l,
        f.edgeWeight gp gn (f.newLabels e j) (f.colours (Prod.snd ∘ c)
          (update (update (Prod.snd ∘ c) (f.pair false) i) (f.pair true) l)) • Ψ j i l := by
  classical
  have hlow' : ∀ b, (extend π c σ₀ ((bookFlips w)[k.val].pair b)).1 =
      faceSides e (lowerFace (bookFlips w)[k.val].order b) := fun b => by
    rw [hp, hπ.extend_apply, ho]
    exact hlow b
  have hnl : ∀ j, (bookFlips w)[k.val].newLabels e j = f.newLabels e j := fun j => by
    funext a b
    simp only [Flip.newLabels, ho]
  have hup : ∀ v v', update (update (extend π c σ₀) (π (f.pair false)) v) (π (f.pair true)) v' =
      extend π (update (update c (f.pair false) v) (f.pair true) v') σ₀ := fun v v' => by
    funext y
    by_cases hy : ∃ i, π i = y
    · obtain ⟨i, rfl⟩ := hy
      simp only [update_apply, hπ.extend_apply, hπ.eq_iff]
    · rw [not_exists] at hy
      rw [update_of_ne (Ne.symm (hy _)), update_of_ne (Ne.symm (hy _)),
        extend_apply' _ _ _ fun ⟨i, hi⟩ => hy i hi, extend_apply' _ _ _ fun ⟨i, hi⟩ => hy i hi]
  have hne : f.pair false ≠ f.pair true := fun h =>
    ((bookSchedule w).valid k.isLt).pair_ne ((hp false).trans ((congrArg π h).trans (hp true).symm))
  refine (sum_freeStep_smul hδ k hc e hlow' Φ).trans
    (Finset.sum_congr rfl fun j hj => congrArg (dim j • ·) ?_)
  have hterm : ∀ i l,
      let c' := update (update c (f.pair false)
          (faceSides (f.newLabels e j) (upperFace f.order false), i))
        (f.pair true) (faceSides (f.newLabels e j) (upperFace f.order true), l)
      (bookFlips w)[k.val].edgeWeight gp gn (f.newLabels e j)
          ((bookFlips w)[k.val].colours (Prod.snd ∘ extend π c σ₀) (Prod.snd ∘ extend π c' σ₀)) =
        f.edgeWeight gp gn (f.newLabels e j) (f.colours (Prod.snd ∘ c)
          (update (update (Prod.snd ∘ c) (f.pair false) i) (f.pair true) l)) := fun i l => by
    simp only [Flip.edgeWeight, Flip.colours, hs, ho, hp, comp_apply, hπ.extend_apply]
    cases f.positive <;> simp [hne]
  have hst₀ : ∀ i l,
      i ∉ st (faceSides (f.newLabels e j) (upperFace f.order false) 0)
        (faceSides (f.newLabels e j) (upperFace f.order false) 1)
        (faceSides (f.newLabels e j) (upperFace f.order false) 2) ∨
      l ∉ st (faceSides (f.newLabels e j) (upperFace f.order true) 0)
        (faceSides (f.newLabels e j) (upperFace f.order true) 1)
        (faceSides (f.newLabels e j) (upperFace f.order true) 2) →
      f.edgeWeight gp gn (f.newLabels e j) (f.colours (Prod.snd ∘ c)
          (update (update (Prod.snd ∘ c) (f.pair false) i) (f.pair true) l)) = 0 := by
    rintro i l (h | h)
    · refine hzero _ _ (upperFace f.order false) ?_
      rwa [Flip.colours_upper, update_of_ne hne, update_self]
    · refine hzero _ _ (upperFace f.order true) ?_
      rwa [Flip.colours_upper, update_self]
  simp only [hnl, ho, hp, hup]
  refine (Finset.sum_congr rfl fun i hi => ?_).trans
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_)
  · refine (Finset.sum_congr rfl fun l hl => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_)
    · refine (congrArg₂ (fun (u : K) (v : Q) => u • v) (hterm i l) (hΦ j i l ?_))
      have := update_mem_freeColourings hδ hc hlow' hj (i := i) (l := l)
        (by rw [hnl, ho]; exact hi) (by rw [hnl, ho]; exact hl)
      rwa [hp, hp, hnl, ho, hup] at this
    · rw [hst₀ i l (.inr hl), zero_smul]
  · exact Finset.sum_eq_zero fun l _ => by rw [hst₀ i l (.inl hi), zero_smul]

omit hδ in
/-- **Runs through sets that the steps do not leave**: they carry the same values back as the runs
through larger sets. -/
theorem sum_stepSum_of_subset {X R Q : Type*} [CommSemiring R] [AddCommMonoid Q] [Module R Q]
    {B B' : ℕ → Finset X} {step : ℕ → X → X → R} : ∀ {p m : ℕ},
    (∀ q, p ≤ q → q ≤ p + m → B q ⊆ B' q) →
    (∀ q, p ≤ q → q < p + m → ∀ x ∈ B q, ∀ y ∈ B' (q + 1), step q x y ≠ 0 → y ∈ B (q + 1)) →
    ∀ {x : X}, x ∈ B p → ∀ F : X → Q,
      ∑ y ∈ B (p + m), stepSum B step p m x y • F y =
        ∑ y ∈ B' (p + m), stepSum B' step p m x y • F y
  | p, 0, hsub, _, x, hx, F => by
    classical
    simp only [stepSum, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Nat.add_zero]
    rw [if_pos hx, if_pos (hsub p le_rfl le_rfl hx)]
  | p, m + 1, hsub, hne, x, hx, F => by
    simp only [stepSum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (s := B' (p + (m + 1)))]
    simp only [← Finset.smul_sum]
    rw [← sum_stepSum_of_subset (fun q h h' => hsub q h (by omega))
      (fun q h h' => hne q h (by omega)) hx fun z => ∑ y ∈ B' (p + (m + 1)), step (p + m) z y • F y]
    refine Finset.sum_congr rfl fun z hz => congrArg _ (Finset.sum_subset
      (hsub _ (Nat.le_add_right _ _) le_rfl) fun y hy hy' => ?_)
    rw [not_not.1 fun h => hy' (hne (p + m) (Nat.le_add_right _ _) (by omega) z hz y hy h),
      zero_smul]

end FieldTheoryResults.BookStages

end
