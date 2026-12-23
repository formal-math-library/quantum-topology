/-
Two bands with the same image, of which one carries a half twist.
-/
import Canon.Lemmas.Brouwer.Convex

/-!
# No band has two ways to end

A path in a square from the left to the right side meets every path from the top to the bottom side.
So an embedded band which begins as another one on the same surface also ends like it, and not in
the opposite direction: a half twist cannot be undone by another parametrisation.

## Main results

* `ComplementaryLemmas.SquareFlip.exists_eq_of_cross`: two such paths meet.
* `ComplementaryLemmas.SquareFlip.false_of_range_subset`: two such bands.
-/

open Set unitInterval

namespace ComplementaryLemmas.SquareFlip

/-- A path from the left to the right side of a square meets a path from the top to the bottom. -/
theorem exists_eq_of_cross {α β : I → I × I} (hα : Continuous α) (hβ : Continuous β)
    (h1 : (α 0).1 = 0) (h2 : (α 1).1 = 1) (h3 : (β 0).2 = 1) (h4 : (β 1).2 = 0) :
    ∃ s t, α s = β t := by
  let p : ℝ → I := projIcc 0 1 zero_le_one
  have hp : Continuous p := continuous_projIcc
  obtain ⟨x, hx, h⟩ := KashaevVolumeConjecture.exists_mem_Icc_forall_sign
    (zero_le_one : (0 : Fin 2 → ℝ) ≤ 1) (G := fun x => ![((α (p (x 0))).1 : ℝ) - (β (p (x 1))).1,
      ((α (p (x 0))).2 : ℝ) - (β (p (x 1))).2]) (by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop)
  have e : ∀ i, (p (x i) : ℝ) = x i := fun i =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hx.1 i, hx.2 i⟩)
  refine ⟨p (x 0), p (x 1), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · obtain ⟨h5, h6⟩ := h 0
    have h5 : x 0 < 1 → 0 ≤ ((α (p (x 0))).1 : ℝ) - (β (p (x 1))).1 := h5
    have h6 : 0 < x 0 → ((α (p (x 0))).1 : ℝ) - (β (p (x 1))).1 ≤ 0 := h6
    rcases eq_or_lt_of_le (hx.1 0) with h7 | h7
    · have h7 : x 0 = 0 := h7.symm
      have h8 : p (x 0) = 0 := Subtype.ext ((e 0).trans h7)
      have h9 := h5 (by rw [h7]; exact zero_lt_one)
      rw [h8, h1] at h9 ⊢
      have h9 : 0 ≤ 0 - ((β (p (x 1))).1 : ℝ) := h9
      show (0 : ℝ) = _
      linarith [(β (p (x 1))).1.2.1]
    rcases eq_or_lt_of_le (hx.2 0) with h8 | h8
    · have h8 : x 0 = 1 := h8
      have h10 : p (x 0) = 1 := Subtype.ext ((e 0).trans h8)
      have h9 := h6 h7
      rw [h10, h2] at h9 ⊢
      have h9 : 1 - ((β (p (x 1))).1 : ℝ) ≤ 0 := h9
      show (1 : ℝ) = _
      linarith [(β (p (x 1))).1.2.2]
    · linarith [h5 h8, h6 h7]
  · obtain ⟨h5, h6⟩ := h 1
    have h5 : x 1 < 1 → 0 ≤ ((α (p (x 0))).2 : ℝ) - (β (p (x 1))).2 := h5
    have h6 : 0 < x 1 → ((α (p (x 0))).2 : ℝ) - (β (p (x 1))).2 ≤ 0 := h6
    rcases eq_or_lt_of_le (hx.1 1) with h7 | h7
    · have h7 : x 1 = 0 := h7.symm
      have h8 : p (x 1) = 0 := Subtype.ext ((e 1).trans h7)
      have h9 := h5 (by rw [h7]; exact zero_lt_one)
      rw [h8, h3] at h9 ⊢
      have h9 : 0 ≤ ((α (p (x 0))).2 : ℝ) - 1 := h9
      show _ = (1 : ℝ)
      linarith [(α (p (x 0))).2.2.2]
    rcases eq_or_lt_of_le (hx.2 1) with h8 | h8
    · have h8 : x 1 = 1 := h8
      have h10 : p (x 1) = 1 := Subtype.ext ((e 1).trans h8)
      have h9 := h6 h7
      rw [h10, h4] at h9 ⊢
      have h9 : ((α (p (x 0))).2 : ℝ) - 0 ≤ 0 := h9
      show _ = (0 : ℝ)
      linarith [(α (p (x 0))).2.2.1]
    · linarith [h5 h8, h6 h7]

/-- **No band has two ways to end.**  An embedded band which lies on another one and begins like it
does not end in the opposite direction. -/
theorem false_of_range_subset {X : Type*} [TopologicalSpace X] {b b' : I × I → X}
    (hb : Continuous b) (hi : Function.Injective b) (hb' : Topology.IsEmbedding b')
    (h : range b ⊆ range b') (h0 : ∀ t, b (0, t) = b' (0, t))
    (h1 : ∀ t, b (1, t) = b' (1, σ t)) : False := by
  choose g hg using fun p => h (mem_range_self p)
  have hgc : Continuous g := hb'.continuous_iff.2 (by rwa [show b' ∘ g = b from funext hg])
  have e0 : ∀ t, g (0, t) = (0, t) := fun t => hb'.injective ((hg _).trans (h0 t))
  have e1 : ∀ t, g (1, t) = (1, σ t) := fun t => hb'.injective ((hg _).trans (h1 t))
  obtain ⟨s, t, hst⟩ := exists_eq_of_cross (α := fun s => g (s, 0)) (β := fun s => g (s, 1))
    (by fun_prop) (by fun_prop) (by rw [e0]) (by rw [e1]) (by rw [e0]) (by rw [e1, symm_one])
  have h2 : b (s, 0) = b (t, 1) := by rw [← hg, ← hg, hst]
  exact zero_ne_one (congrArg Prod.snd (hi h2))

end ComplementaryLemmas.SquareFlip
