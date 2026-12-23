/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FreeColourings

/-!
# Runs through colours allowed side by side

Labels may be allowed side by side at the triangles of the stages of a book: some of the degree of
each side, the same at the two copies of every old side of a flip and all of the degree at its new
diagonal.  The colours with these labels and a state need not agree at common sides, but a step
that is not zero keeps the free colourings among them.  So from such a colouring the runs through
all these colours carry the same values back as those through the free colourings.

## Main definitions

* `FieldTheoryResults.BookStages.IsAllowed`: labels allowed side by side that follow the flips.
* `FieldTheoryResults.BookStages.allowedColours`: the colours at a triangle.

## Main results

* `FieldTheoryResults.BookStages.sum_stepSum_allowed`: the runs.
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

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {G : Type w'} [Group G]
  (δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G)
  (T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G) {I I₀ : Type*} (col : G → Finset I)
  (A : ℕ → Fin (4 * (n + 1)) → Fin 3 → Finset I) (st : I → I → I → Finset I₀)

/-- **Labels allowed side by side that follow the flips.** -/
structure IsAllowed : Prop where
  /-- They have the degree of the side, run backwards. -/
  le : ∀ k ≤ (bookFlips w).length, ∀ i (m : Fin 3),
    A k i m ⊆ col (δ k i (m.succAbove 1) (m.succAbove 0))
  /-- A kept triangle keeps them. -/
  keep : ∀ (k : Fin (bookFlips w).length) i, (∀ b, (bookFlips w)[k.val].pair b ≠ i) →
    A (k.val + 1) i = A k i
  /-- At a flip they go by the edges, and the new diagonal has all of its degree. -/
  edge : ∀ k : Fin (bookFlips w).length, ∃ P : Fin 4 → Fin 4 → Finset I,
    (∀ b (m : Fin 3), A k ((bookFlips w)[k.val].pair b) m =
      P ((lowerFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 0))
        ((lowerFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 1))) ∧
    (∀ b (m : Fin 3), A (k.val + 1) ((bookFlips w)[k.val].pair b) m =
      P ((upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 0))
        ((upperFace (bookFlips w)[k.val].order b).succAbove (m.succAbove 1))) ∧
    P (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
        (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2)) =
      col (T k (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
        (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2)))

/-- The colours allowed at a triangle. -/
def allowedColours (k : ℕ) (i : Fin (4 * (n + 1))) : Finset ((Fin 3 → I) × I₀) :=
  faceColours (A k i) st id

variable {w δ T col A st}

theorem mem_allowedColours {k : ℕ} {i : Fin (4 * (n + 1))} {x : (Fin 3 → I) × I₀} :
    x ∈ allowedColours A st k i ↔ (∀ m, x.1 m ∈ A k i m) ∧ x.2 ∈ st (x.1 0) (x.1 1) (x.1 2) := by
  simp [allowedColours, mem_faceColours]

variable {K : Type*} [Field K] {gp gn : TetWeights K I I₀} {dim : I → K}
  {lab : Fin 6 ⊕ (Fin n × Bool) → I} (hA : IsAllowed w δ T col A)
  {k : Fin (bookFlips w).length} {σ σ' : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀}
  (hσ : σ ∈ freeColourings w δ col st lab k) (hne : freeStep w gp gn dim k σ σ' ≠ 0)

include hA hσ hne

omit [Group G] in
/-- **A step to allowed colours ends at a free colouring.** -/
theorem mem_freeColourings_of_step (hσ' : ∀ i, σ' i ∈ allowedColours A st (k.val + 1) i) :
    σ' ∈ freeColourings w δ col st lab (k.val + 1) := by
  obtain ⟨hkeep, hag⟩ := of_freeStep_ne_zero hne
  obtain ⟨-, hσ₂, hσ₃⟩ := mem_freeColourings.1 hσ
  set f := (bookFlips w)[k.val]
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  refine mem_freeColourings.2 ⟨fun i => ?_, fun c c' m m' he hne' => ?_,
    isBoundLabelled_step hσ₃ hkeep hag⟩
  · obtain ⟨h₁, h₂⟩ := mem_allowedColours.1 (hσ' i)
    exact ⟨fun m => hA.le _ k.isLt i m (h₁ m), h₂⟩
  have hdiag : ∀ {b m}, s((upperFace f.order b).succAbove (Fin.succAbove m 0),
      (upperFace f.order b).succAbove (Fin.succAbove m 1)) = s(f.order 0, f.order 2) →
      (σ' (f.pair b)).1 m = pairLabel (f.colours σ σ') (min (f.order 0) (f.order 2))
        (max (f.order 0) (f.order 2)) := fun {b m} h => by
    have e := hag (upperFace f.order b) m
    rw [f.colours_upper] at e
    have hlt := Fin.strictMono_succAbove (upperFace f.order b)
      (Fin.strictMono_succAbove m Fin.zero_lt_one)
    rw [e]
    rcases Sym2.eq_iff.1 h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] at hlt ⊢
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
  have hend : ∀ {b m}, s((upperFace f.order b).succAbove (Fin.succAbove m 0),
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
      (sidePair_ne_upperDiag w k d' r' fun x hx => hne' x (he.trans (hdr'.symm.trans hx)))
  · exact absurd (hdr.trans (he.trans (hend hd')))
      (sidePair_ne_upperDiag w k d r fun x hx => hne' x (hdr.symm.trans hx))
  · rw [hv₁ σ σ' hkeep hag, hv₂ σ σ' hkeep hag]
    exact hσ₂ d d' r r' (hdr.trans (he.trans hdr'.symm)) fun x hx => hne' x (hdr.symm.trans hx)

omit hσ in
/-- **A step to a free colouring from allowed colours ends at allowed colours.** -/
theorem mem_allowedColours_of_step (hδ : IsFlipDegrees w δ T)
    (ha : ∀ i, σ i ∈ allowedColours A st k i)
    (hσ' : σ' ∈ freeColourings w δ col st lab (k.val + 1)) (i : Fin (4 * (n + 1))) :
    σ' i ∈ allowedColours A st (k.val + 1) i := by
  obtain ⟨hkeep, hag⟩ := of_freeStep_ne_zero hne
  set f := (bookFlips w)[k.val]
  obtain ⟨h₁, h₂⟩ := (mem_freeColourings.1 hσ').1 i
  refine mem_allowedColours.2 ⟨fun m => ?_, h₂⟩
  by_cases hi : ∃ b, f.pair b = i
  · obtain ⟨b, rfl⟩ := hi
    obtain ⟨P, hlo, hup, hdiag⟩ := hA.edge k
    have hlt := Fin.strictMono_succAbove (upperFace f.order b)
      (Fin.strictMono_succAbove m Fin.zero_lt_one)
    rw [hup]
    by_cases hd : s((upperFace f.order b).succAbove (m.succAbove 0),
        (upperFace f.order b).succAbove (m.succAbove 1)) = s(f.order 0, f.order 2)
    · have h := h₁ m
      rw [degree_upperDiag hδ k hd, ← hdiag] at h
      rcases Sym2.eq_iff.1 hd with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁] at hlt ⊢
      · rwa [min_eq_left hlt.le, max_eq_right hlt.le] at h
      · rwa [min_eq_right hlt.le, max_eq_left hlt.le] at h
    · obtain ⟨c, m', e₀, e₁⟩ := f.exists_lower_side hlt hd
      have h := (mem_allowedColours.1 (ha (f.pair c))).1 m'
      rw [hlo, e₀, e₁] at h
      have el := hag (lowerFace f.order c) m'
      have eu := hag (upperFace f.order b) m
      rw [f.colours_lower, e₀, e₁] at el
      rw [f.colours_upper] at eu
      rwa [eu, ← el]
  · rw [not_exists] at hi
    rw [hA.keep k i hi, hkeep i hi]
    exact (mem_allowedColours.1 (ha i)).1 m

omit hσ hne in
/-- **The runs through allowed colours are those through free colourings**, from a free colouring
of allowed colours. -/
theorem sum_stepSum_allowed {Q : Type*} [AddCommMonoid Q] [Module K Q]
    (hδ : IsFlipDegrees w δ T) {x : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀}
    (hx : x ∈ freeColourings w δ col st lab 0) (hx' : ∀ i, x i ∈ allowedColours A st 0 i)
    (F : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → Q) :
    ∑ y ∈ Fintype.piFinset (allowedColours A st (bookFlips w).length),
        stepSum (fun q => Fintype.piFinset (allowedColours A st q)) (freeStep w gp gn dim) 0
          (bookFlips w).length x y • F y =
      ∑ y ∈ freeColourings w δ col st lab (bookFlips w).length,
        stepSum (freeColourings w δ col st lab) (freeStep w gp gn dim) 0 (bookFlips w).length x y •
          F y := by
  classical
  set B : ℕ → Finset (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) := fun q =>
    (freeColourings w δ col st lab q).filter fun σ => ∀ i, σ i ∈ allowedColours A st q i
  have hB : x ∈ B 0 := Finset.mem_filter.2 ⟨hx, hx'⟩
  have h₁ := sum_stepSum_of_subset (B := B) (B' := fun q =>
    Fintype.piFinset (allowedColours A st q)) (step := freeStep w gp gn dim) (p := 0)
    (m := (bookFlips w).length)
    (fun q _ _ σ h => Fintype.mem_piFinset.2 (Finset.mem_filter.1 h).2)
    (fun q _ hq σ h σ' h' hne => by
      rw [Nat.zero_add] at hq
      exact Finset.mem_filter.2 ⟨mem_freeColourings_of_step (k := ⟨q, hq⟩) hA
        (Finset.mem_filter.1 h).1 hne (Fintype.mem_piFinset.1 h'), Fintype.mem_piFinset.1 h'⟩)
    hB F
  have h₂ := sum_stepSum_of_subset (B := B) (B' := freeColourings w δ col st lab)
    (step := freeStep w gp gn dim) (p := 0) (m := (bookFlips w).length)
    (fun q _ _ σ h => (Finset.mem_filter.1 h).1)
    (fun q _ hq σ h σ' h' hne => by
      rw [Nat.zero_add] at hq
      exact Finset.mem_filter.2 ⟨h', fun i => mem_allowedColours_of_step (k := ⟨q, hq⟩) hA
        hne hδ (Finset.mem_filter.1 h).2 h' i⟩)
    hB F
  simp only [Nat.zero_add] at h₁ h₂
  exact h₁.symm.trans h₂

end FieldTheoryResults.BookStages

end
