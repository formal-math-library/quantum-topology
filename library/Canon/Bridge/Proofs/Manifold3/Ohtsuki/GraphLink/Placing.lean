import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.GridClosure
import Mathlib.Data.Finset.Sort

/-!
# Three chosen positions moved to the first three

Three increasing positions among `N` are the images of the first three under a permutation that
keeps the order of the others, and an increasing map of the line that carries `1`, `2`, `3` to
them. A permutation is drawn by a word with any given order in depth, and backwards by the inverse
word.

## Main definitions

* `Canon.StrandSystem.spread`: the increasing map of the line.

## Main results

* `Canon.StrandSystem.exists_placing`: the permutation.
* `Canon.BraidWord.exists_frontOrdered`: a word with a given permutation, ordered in depth.
* `Canon.BraidWord.FrontOrdered.invWord`: the inverse word is ordered in depth.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)

namespace Canon

namespace BraidWord

open BraidGroup

variable {n : ℕ}

/-- The inverse word is the inverse braid. -/
theorem ofWord_invWord_eq_inv : ∀ w : BraidWord n,
    BraidGroup.ofWord (BraidWord.invWord w) = (BraidGroup.ofWord w)⁻¹
  | [] => by simp [BraidWord.invWord]
  | (i, b) :: w => by
    rw [BraidWord.invWord, List.map_cons, List.reverse_cons, ofWord_append, ← BraidWord.invWord,
      ofWord_invWord_eq_inv w, ofWord_cons, ofWord_cons, mul_inv_rev]
    cases b <;> simp

/-- The permutation of a letter. -/
theorem toPerm_letter (i : Fin (n - 1)) (b : Bool) :
    toPerm (cond b (σ i) (σ i)⁻¹) = Equiv.swap (left i) (right i) := by
  cases b <;> simp

/-- Every permutation of a braid is drawn by a word ordered in depth by a given ranking. -/
theorem exists_frontOrdered : ∀ (w : BraidWord n) {r : Fin n → ℤ}, Injective r →
    ∃ v : BraidWord n, FrontOrdered v r ∧ toPerm (ofWord v) = toPerm (ofWord w)
  | [], _, _ => ⟨[], trivial, rfl⟩
  | (i, b) :: w, r, hr => by
    obtain ⟨v, hv, he⟩ := exists_frontOrdered w
      (r := r ∘ Equiv.swap (left i) (right i)) (hr.comp (Equiv.injective _))
    refine ⟨(i, decide (r (right i) < r (left i))) :: v, ⟨?_, hv⟩, ?_⟩
    · by_cases h : r (right i) < r (left i)
      · simp [h]
      · simpa [h] using lt_of_le_of_ne (not_lt.1 h) (hr.ne (left_ne_right i))
    · simp only [ofWord_cons, map_mul, toPerm_letter, he]

/-- The inverse word is ordered in depth by the ranking carried along. -/
theorem FrontOrdered.invWord : ∀ {w : BraidWord n} {r : Fin n → ℤ}, FrontOrdered w r →
    FrontOrdered (BraidWord.invWord w) (r ∘ toPerm (ofWord w))
  | [], _, _ => trivial
  | (i, b) :: w, r, hw => by
    rw [BraidWord.invWord, List.map_cons, List.reverse_cons, ← BraidWord.invWord]
    have e : (r ∘ toPerm (ofWord ((i, b) :: w : BraidWord n))) =
        (r ∘ Equiv.swap (left i) (right i)) ∘ toPerm (ofWord w) := by
      simp only [ofWord_cons, map_mul, toPerm_letter, Equiv.Perm.coe_mul, comp_assoc]
    rw [e]
    refine FrontOrdered.append hw.2.invWord ⟨?_, trivial⟩
    have key : ((r ∘ Equiv.swap (left i) (right i)) ∘ toPerm (ofWord w)) ∘
        toPerm (ofWord (BraidWord.invWord w)) = r ∘ Equiv.swap (left i) (right i) := by
      funext x
      simp [ofWord_invWord_eq_inv]
    simp only [key]
    cases b <;> simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hw.1

end BraidWord

namespace StrandSystem

variable {N : ℕ} {t : Fin 3 → Fin N}

/-- Three different positions need at least three strands. -/
theorem three_le_of_injective (ht : Injective t) : 3 ≤ N := by
  simpa using Fintype.card_le_of_injective t ht

/-- A permutation takes the first three positions to three increasing positions and the others,
in their order, to the others. -/
theorem exists_placing (ht : StrictMono t) (hN : 3 ≤ N) : ∃ e : Equiv.Perm (Fin N),
    (∀ q : Fin 3, e (q.castLE hN) = t q) ∧
      (∀ i j : Fin N, 3 ≤ (i : ℕ) → i < j → e i < e j) := by
  classical
  set S : Finset (Fin N) := (Finset.univ.image t)ᶜ with hSdef
  have hS : S.card = N - 3 := by
    rw [hSdef, Finset.card_compl, Finset.card_image_of_injective _ ht.injective]
    simp
  let g : Fin N → Fin N := fun j =>
    if h : (j : ℕ) < 3 then t ⟨j, h⟩ else S.orderEmbOfFin hS ⟨(j : ℕ) - 3, by omega⟩
  have hg : Injective g := by
    intro i j e
    simp only [g] at e
    split_ifs at e with hi hj hj
    · exact Fin.ext (congrArg Fin.val (ht.injective e) :)
    · exact absurd (e.symm ▸ Finset.orderEmbOfFin_mem S hS _ : t _ ∈ S) (by simp [S])
    · exact absurd (e ▸ Finset.orderEmbOfFin_mem S hS _ : t _ ∈ S) (by simp [S])
    · have := congrArg Fin.val ((S.orderEmbOfFin hS).injective e)
      simp at this
      exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), fun q => ?_,
    fun i j hi hij => ?_⟩
  · simp [g, q.isLt]
  · rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]
    simp only [g, dif_neg (not_lt.2 hi), dif_neg (show ¬ (j : ℕ) < 3 by omega)]
    exact (S.orderEmbOfFin hS).strictMono (show (i : ℕ) - 3 < (j : ℕ) - 3 by omega)

/-- An increasing map of the line that carries `1`, `2`, `3` to three positions. -/
def spread (t : Fin 3 → Fin N) (x : ℝ) : ℝ :=
  x + (t 0 : ℕ) + (((t 1 : ℕ) : ℝ) - (t 0 : ℕ) - 1) * smoothTransition (x - 1) +
    (((t 2 : ℕ) : ℝ) - (t 1 : ℕ) - 1) * smoothTransition (x - 2)

/-- The spreading map of the line is smooth. -/
theorem contDiff_spread (t : Fin 3 → Fin N) : ContDiff ℝ ∞ (spread t) := by
  unfold spread
  fun_prop

/-- The map carries the places to the positions. -/
theorem spread_base (t : Fin 3 → Fin N) (q : Fin 3) :
    spread t ((q : ℝ) + 1) = (t q : ℝ) + 1 := by
  obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  all_goals
    norm_num [spread, smoothTransition.one_of_one_le, smoothTransition.zero_of_nonpos]
  all_goals ring

/-- For increasing positions the map is increasing. -/
theorem strictMono_spread (ht : StrictMono t) : StrictMono (spread t) := by
  intro x y hxy
  have h₁ : ((t 0 : ℕ) : ℝ) + 1 ≤ (t 1 : ℕ) := by
    exact_mod_cast ht (show (0 : Fin 3) < 1 by decide)
  have h₂ : ((t 1 : ℕ) : ℝ) + 1 ≤ (t 2 : ℕ) := by
    exact_mod_cast ht (show (1 : Fin 3) < 2 by decide)
  have m₁ := mul_le_mul_of_nonneg_left (smoothTransition.monotone (sub_le_sub_right hxy.le 1))
    (show (0 : ℝ) ≤ ((t 1 : ℕ) : ℝ) - (t 0 : ℕ) - 1 by linarith)
  have m₂ := mul_le_mul_of_nonneg_left (smoothTransition.monotone (sub_le_sub_right hxy.le 2))
    (show (0 : ℝ) ≤ ((t 2 : ℕ) : ℝ) - (t 1 : ℕ) - 1 by linarith)
  simp only [spread]
  linarith

end StrandSystem

end Canon

end
