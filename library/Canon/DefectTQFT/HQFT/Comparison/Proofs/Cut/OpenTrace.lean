/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowKernels

/-!
# Open runs of the flips of a layering

A sum over the colourings of all stages weighted by their two ends is the sum over the ends of the
runs of the steps between them.  A run of disjoint flips has only one middle: every triangle
changes at most once, so the run weighs by the product of the flips on the colours of its ends.

## Main definitions

* `FieldTheoryResults.CutBook.flipsFrom`: the flips of a segment of a layering.
* `FieldTheoryResults.CutBook.disjointStep`: the product of the flips of a segment on the colours of its ends.

## Main results

* `FieldTheoryResults.CutBook.sum_runs_eq_stepSum`: the sum over open runs by their ends.
* `FieldTheoryResults.CutBook.stepSum_disjoint`: a run of disjoint flips.
* `FieldTheoryResults.CutBook.sum_runs_eq_segments`: the runs of disjoint flips, a middle and disjoint flips.
-/

open Function Set
open scoped Classical

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT.SurgeryHQFT.OpenBook
open StateSum (stepSum)

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ) {α : Type*}
  {R : Type*} [CommSemiring R] (F : Fin L.flips → (Fin 4 → α) → R)

/-- **The sum over open runs is a sum over their ends.** -/
theorem sum_runs_eq_stepSum (A : ℕ → Fin L.size → Finset α)
    (Φ : (Fin L.size → α) → (Fin L.size → α) → R) :
    ∑ C ∈ Fintype.piFinset fun k : Fin (L.flips + 1) => Fintype.piFinset (A k),
      Φ (C 0) (C (Fin.last L.flips)) * ∏ k, L.transfer F k (C k.castSucc) (C k.succ) =
    ∑ σ ∈ Fintype.piFinset (A 0), ∑ τ ∈ Fintype.piFinset (A L.flips),
      Φ σ τ * stepSum (fun k => Fintype.piFinset (A k)) (L.stepAt F) 0 L.flips σ τ := by
  set B : ℕ → Finset (Fin L.size → α) := fun k => Fintype.piFinset (A k)
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
    (g := fun C : Fin (L.flips + 1) → Fin L.size → α => (C 0, C (Fin.last L.flips)))
    (t := B 0 ×ˢ B L.flips)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_product] at hx
    rw [StateSum.stepSum_eq_sum B (L.stepAt F) L.flips hx.1 hx.2, Finset.mul_sum]
    refine Finset.sum_congr (Finset.ext fun C => ?_) fun C hC => ?_
    · simp only [Finset.mem_filter, Prod.ext_iff, B]
    · simp only [Finset.mem_filter] at hC
      obtain ⟨-, h₀, h₁⟩ := hC
      rw [h₀, h₁]
      exact congrArg _ (Finset.prod_congr rfl fun k _ => by simp [Layering.stepAt])
  · intro C hC
    rw [Fintype.mem_piFinset] at hC
    exact Finset.mem_product.2 ⟨by simpa [B] using hC 0, by simpa [B] using hC (Fin.last L.flips)⟩

/-- The flips of the segment of `m` flips from `p` on. -/
def flipsFrom (p m : ℕ) : Finset (Fin L.flips) :=
  Finset.univ.filter fun g => p ≤ (g : ℕ) ∧ (g : ℕ) < p + m

/-- The colours away from a segment are kept and its flips weigh on the colours of its two
ends. -/
def disjointStep (p m : ℕ) (σ τ : Fin L.size → α) : R :=
  if ∀ i, (∀ g ∈ flipsFrom L p m, L.Keeps g i) → τ i = σ i then
    ∏ g ∈ flipsFrom L p m, F g (L.flipColours g σ τ)
  else 0

variable {L}

theorem flipColours_congr (g : Fin L.flips) {σ τ σ' τ' : Fin L.size → α}
    (h : ∀ b, σ (L.pair g b) = σ' (L.pair g b) ∧ τ (L.pair g b) = τ' (L.pair g b)) :
    L.flipColours g σ τ = L.flipColours g σ' τ' := funext fun j => by
  rcases eq_lowerFace_or_eq_upperFace (L.order g) j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [L.flipColours_lowerFace, L.flipColours_lowerFace, (h b).1]
  · rw [L.flipColours_upperFace, L.flipColours_upperFace, (h b).2]

/-- **A run of disjoint flips** weighs by the product of its flips on the colours of its ends. -/
theorem stepSum_disjoint (A : ℕ → Fin L.size → Finset α) (p : ℕ) :
    ∀ m, p + m ≤ L.flips →
      (∀ g ∈ flipsFrom L p m, ∀ g' ∈ flipsFrom L p m, ∀ b b', L.pair g b = L.pair g' b' → g = g') →
      (∀ g ∈ flipsFrom L p m, ∀ i, L.Keeps g i → A ((g : ℕ) + 1) i = A g i) →
      ∀ σ ∈ Fintype.piFinset (A p), ∀ τ ∈ Fintype.piFinset (A (p + m)),
        stepSum (fun k => Fintype.piFinset (A k)) (L.stepAt F) p m σ τ =
          disjointStep L F p m σ τ
  | 0, _, _, _, σ, _, τ, _ => by
    have h0 : flipsFrom L p 0 = ∅ := Finset.filter_eq_empty_iff.2 fun g _ => by omega
    simp only [stepSum, disjointStep, h0, Finset.prod_empty, Finset.notMem_empty, false_implies,
      forall_const]
    by_cases h : σ = τ
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (funext h').symm]
  | m + 1, hpm, hdis, hA, σ, hσ, τ, hτ => by
    set l : Fin L.flips := ⟨p + m, by omega⟩
    have hins : flipsFrom L p (m + 1) = insert l (flipsFrom L p m) := by
      ext g
      simp only [flipsFrom, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, l,
        Fin.ext_iff]
      omega
    have hl : l ∉ flipsFrom L p m := by simp [flipsFrom, l]
    have hmem : ∀ g ∈ flipsFrom L p m, g ∈ flipsFrom L p (m + 1) := fun g hg =>
      hins ▸ Finset.mem_insert_of_mem hg
    have hlm : l ∈ flipsFrom L p (m + 1) := hins ▸ Finset.mem_insert_self _ _
    have hkeep : ∀ g ∈ flipsFrom L p m, ∀ b, L.Keeps g (L.pair l b) := fun g hg b c e =>
      hl ((hdis _ (hmem g hg) _ hlm c b e) ▸ hg)
    have hstep : ∀ z, L.stepAt F (p + m) z τ = L.transfer F l z τ := fun z =>
      dif_pos l.isLt
    simp only [stepSum, hstep]
    -- the only middle: not yet changed at the last flip, changed elsewhere
    set z₀ : Fin L.size → α := fun i => if L.Keeps l i then τ i else σ i
    have hconst : ∀ i, (∀ g ∈ flipsFrom L p m, L.Keeps g i) → A (p + m) i = A p i := by
      intro i hi
      suffices key : ∀ j ≤ m, A (p + j) i = A p i from key m le_rfl
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hg : (⟨p + j, by omega⟩ : Fin L.flips) ∈ flipsFrom L p m := by
          simp [flipsFrom]
          omega
        exact (hA _ (hmem _ hg) i (hi _ hg)).trans (ih (by omega))
    have hz₀ : z₀ ∈ Fintype.piFinset (A (p + m)) := Fintype.mem_piFinset.2 fun i => by
      simp only [z₀]
      split_ifs with hi
      · have := Fintype.mem_piFinset.1 hτ i
        rwa [← Nat.add_assoc, show p + m + 1 = (l : ℕ) + 1 from rfl, hA l hlm i hi] at this
      · rw [hconst i fun g hg b e => hi fun c ec => hkeep g hg c b (e.trans ec.symm)]
        exact Fintype.mem_piFinset.1 hσ i
    have hweight : ∀ g ∈ flipsFrom L p m, L.flipColours g σ z₀ = L.flipColours g σ τ := fun g hg =>
      flipColours_congr g fun b => ⟨rfl, if_pos fun c e => hkeep g hg c b e.symm⟩
    rw [Finset.sum_eq_single z₀]
    · rw [stepSum_disjoint A p m (by omega)
          (fun g hg g' hg' => hdis g (hmem g hg) g' (hmem g' hg'))
          (fun g hg => hA g (hmem g hg)) σ hσ z₀ hz₀]
      simp only [disjointStep, Layering.transfer, hins, Finset.prod_insert hl]
      have hlast : ∀ i, L.Keeps l i → τ i = z₀ i := fun i hi => (if_pos hi).symm
      rw [if_pos hlast, flipColours_congr l (σ := z₀) (τ := τ) (σ' := σ) (τ' := τ)
        fun b => ⟨if_neg fun h => h b rfl, rfl⟩, Finset.prod_congr rfl fun g hg => by
          rw [hweight g hg]]
      by_cases hc : ∀ i, (∀ g ∈ flipsFrom L p m, L.Keeps g i) → z₀ i = σ i
      · rw [if_pos hc, if_pos, mul_comm]
        intro i hi
        have hil : L.Keeps l i := hi l (Finset.mem_insert_self _ _)
        have := hc i fun g hg => hi g (Finset.mem_insert_of_mem hg)
        simpa [z₀, hil] using this
      · rw [if_neg hc, zero_mul, if_neg]
        refine fun h => hc fun i hi => ?_
        simp only [z₀]
        split_ifs with hil
        · exact h i fun g hg => (Finset.mem_insert.1 hg).elim (fun e => e ▸ hil) (hi g)
        · rfl
    · intro z hz hne
      by_contra h
      rw [stepSum_disjoint A p m (by omega)
          (fun g hg g' hg' => hdis g (hmem g hg) g' (hmem g' hg'))
          (fun g hg => hA g (hmem g hg)) σ hσ z hz, disjointStep, Layering.transfer] at h
      split_ifs at h with h₁ h₂
      · refine hne (funext fun i => ?_)
        simp only [z₀]
        split_ifs with hi
        · exact (h₂ i hi).symm
        · exact h₁ i fun g hg b e => hi fun c ec => hkeep g hg c b (e.trans ec.symm)
      all_goals simp at h
    · exact fun h => absurd hz₀ h

/-- A run from `p` on is one of the shifted steps from `0` on. -/
theorem stepSum_shift {X : Type*} (B : ℕ → Finset X) (step : ℕ → X → X → R) (p : ℕ) :
    ∀ (n : ℕ) (x y : X), stepSum B step p n x y =
      stepSum (fun j => B (p + j)) (fun j => step (p + j)) 0 n x y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [stepSum, Nat.zero_add]
    exact Finset.sum_congr rfl fun z _ => by rw [stepSum_shift B step p n]

/-- **Disjoint flips, a middle and disjoint flips**: the sum over open runs is a sum over the four
ends of the three segments. -/
theorem sum_runs_eq_segments (A : ℕ → Fin L.size → Finset α) {m n m' : ℕ}
    (hflips : L.flips = m + (n + m'))
    (hdis : ∀ g ∈ flipsFrom L 0 m, ∀ g' ∈ flipsFrom L 0 m, ∀ b b',
      L.pair g b = L.pair g' b' → g = g')
    (hdis' : ∀ g ∈ flipsFrom L (m + n) m', ∀ g' ∈ flipsFrom L (m + n) m', ∀ b b',
      L.pair g b = L.pair g' b' → g = g')
    (hA : ∀ g : Fin L.flips, ∀ i, L.Keeps g i → A ((g : ℕ) + 1) i = A g i)
    (Φ : (Fin L.size → α) → (Fin L.size → α) → R) :
    ∑ C ∈ Fintype.piFinset fun k : Fin (L.flips + 1) => Fintype.piFinset (A k),
      Φ (C 0) (C (Fin.last L.flips)) * ∏ k, L.transfer F k (C k.castSucc) (C k.succ) =
    ∑ σ ∈ Fintype.piFinset (A 0), ∑ τ ∈ Fintype.piFinset (A (m + n + m')),
      Φ σ τ * ∑ x ∈ Fintype.piFinset (A m), ∑ y ∈ Fintype.piFinset (A (m + n)),
        disjointStep L F 0 m σ x *
          stepSum (fun j => Fintype.piFinset (A (m + j))) (fun j => L.stepAt F (m + j)) 0 n x y *
          disjointStep L F (m + n) m' y τ := by
  set B : ℕ → Finset (Fin L.size → α) := fun k => Fintype.piFinset (A k)
  rw [sum_runs_eq_stepSum L F A Φ]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [show L.flips = m + n + m' by omega]
  refine Finset.sum_congr rfl fun τ hτ => congrArg _ ?_
  rw [StateSum.stepSum_add B _ 0 (m + n) m' (by simpa [B] using hτ), Finset.sum_comm (s := B m)]
  simp only [Nat.zero_add]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [StateSum.stepSum_add B _ 0 m n (by simpa [B] using hy), Finset.sum_mul]
  simp only [Nat.zero_add]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [stepSum_disjoint F A 0 m (by omega) hdis (fun g _ => hA g) σ hσ x
      (by simpa [B] using hx),
    stepSum_disjoint F A (m + n) m' (by omega) hdis' (fun g _ => hA g) y hy τ hτ,
    stepSum_shift B _ m n]

end FieldTheoryResults.CutBook

end
