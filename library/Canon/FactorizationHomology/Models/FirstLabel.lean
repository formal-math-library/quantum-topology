import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic

/-!
# The first label along a line

Points on the real line carry labels in `Option Bool`, `none` meaning no label.  Their first
label is that of the leftmost labelled point, and `none` if there is no labelled point.  On
`Option Bool` this is a multiplication that keeps the first labelled factor; it is associative
with unit `none` and not commutative.

## Main definitions and results

* `FactorizationHomology.FirstLabel.firstLabel pos x`: the first label.
* `FactorizationHomology.FirstLabel.firstLabel_congr`: it depends only on the order of the
  labelled points.
* `FactorizationHomology.FirstLabel.firstLabel_bind`: associativity, for blocks of points in
  increasing order.
-/

namespace FactorizationHomology

namespace FirstLabel

noncomputable section

open scoped Classical

variable {ι κ : Type*}

/-- The point `p` is the leftmost labelled point. -/
def IsFirst (pos : ι → ℝ) (x : ι → Option Bool) (p : ι) : Prop :=
  x p ≠ none ∧ ∀ q, x q ≠ none → pos p ≤ pos q

/-- Labelled points at the same place have the same label. -/
def IsSeparated (pos : ι → ℝ) (x : ι → Option Bool) : Prop :=
  ∀ p q, x p ≠ none → x q ≠ none → pos p = pos q → x p = x q

/-- The label of the leftmost labelled point, and `none` if there is none. -/
def firstLabel (pos : ι → ℝ) (x : ι → Option Bool) : Option Bool :=
  if h : ∃ p, IsFirst pos x p then x h.choose else none

variable {pos : ι → ℝ} {x : ι → Option Bool}

/-- The first label is that of any leftmost labelled point. -/
theorem firstLabel_eq {p : ι} (h : IsFirst pos x p) (hs : IsSeparated pos x) :
    firstLabel pos x = x p := by
  rw [firstLabel, dif_pos ⟨p, h⟩]
  have h' := Exists.choose_spec (p := IsFirst pos x) ⟨p, h⟩
  exact hs _ _ h'.1 h.1 (le_antisymm (h'.2 p h.1) (h.2 _ h'.1))

/-- Without labels the first label is `none`. -/
theorem firstLabel_eq_none (h : ∀ p, x p = none) : firstLabel pos x = none :=
  dif_neg fun ⟨p, hp⟩ => hp.1 (h p)

/-- Finitely many points of which one is labelled have a leftmost labelled one. -/
theorem exists_isFirst [Finite ι] {p : ι} (hp : x p ≠ none) : ∃ q, IsFirst pos x q := by
  have : Nonempty {q // x q ≠ none} := ⟨⟨p, hp⟩⟩
  obtain ⟨q, hq⟩ := Finite.exists_min fun q : {q // x q ≠ none} => pos q.1
  exact ⟨q.1, q.2, fun r hr => hq ⟨r, hr⟩⟩

/-- If at most one point is labelled, the first label is its label. -/
theorem firstLabel_single {p : ι} (h : ∀ q, q ≠ p → x q = none) : firstLabel pos x = x p := by
  by_cases hp : x p = none
  · rw [hp]
    exact firstLabel_eq_none fun q => if hq : q = p then hq ▸ hp else h q hq
  · have hu : ∀ q, x q ≠ none → q = p := fun q hq => by_contra fun hqp => hq (h q hqp)
    exact firstLabel_eq ⟨hp, fun q hq => by rw [hu q hq]⟩
      fun q r hq hr _ => by rw [hu q hq, hu r hr]

/-- The first label depends only on the order of the labelled points. -/
theorem firstLabel_congr [Finite ι] {pos' : κ → ℝ} {y : κ → Option Bool} (e : ι → κ)
    (hy : ∀ i, y (e i) = x i) (hsurj : ∀ k, y k ≠ none → ∃ i, e i = k)
    (hord : ∀ i i', x i ≠ none → x i' ≠ none → (pos i ≤ pos i' ↔ pos' (e i) ≤ pos' (e i')))
    (hs : IsSeparated pos x) : firstLabel pos' y = firstLabel pos x := by
  by_cases h : ∃ p, x p ≠ none
  · obtain ⟨p, hp⟩ := h
    obtain ⟨q, hq⟩ := exists_isFirst (pos := pos) hp
    have hys : IsSeparated pos' y := fun k k' hk hk' hkk => by
      obtain ⟨i, rfl⟩ := hsurj k hk
      obtain ⟨i', rfl⟩ := hsurj k' hk'
      rw [hy] at hk hk' ⊢
      rw [hy]
      exact hs i i' hk hk' (le_antisymm ((hord i i' hk hk').2 hkk.le)
        ((hord i' i hk' hk).2 hkk.ge))
    rw [firstLabel_eq hq hs, ← hy q]
    refine firstLabel_eq ⟨(hy q).symm ▸ hq.1, fun k hk => ?_⟩ hys
    obtain ⟨i, rfl⟩ := hsurj k hk
    rw [hy] at hk
    exact (hord q i hq.1 hk).1 (hq.2 i hk)
  · simp only [not_exists, not_not] at h
    rw [firstLabel_eq_none h]
    refine firstLabel_eq_none fun k => by_contra fun hk => ?_
    obtain ⟨i, rfl⟩ := hsurj k hk
    exact hk ((hy i).trans (h i))

/-- The labelled points of the block `k`. -/
def blockLabels (b : ι → Option κ) (x : ι → Option Bool) (k : κ) (i : ι) : Option Bool :=
  if b i = some k then x i else none

/-- Associativity: for blocks of labelled points in increasing order, the first label is the first
of the first labels of the blocks. -/
theorem firstLabel_bind [Finite ι] {pos₁ : ι → ℝ} {pos₂ : κ → ℝ} (b : ι → Option κ)
    {y : κ → Option Bool} (hy : ∀ k, y k = firstLabel pos₁ (blockLabels b x k))
    (hb : ∀ i, x i ≠ none → ∃ k, b i = some k)
    (hblock : ∀ i i' k, x i ≠ none → x i' ≠ none → b i = some k → b i' = some k →
      pos i ≤ pos i' → pos₁ i ≤ pos₁ i')
    (hmono : ∀ i i' k k', x i ≠ none → x i' ≠ none → b i = some k → b i' = some k' →
      pos i ≤ pos i' → pos₂ k ≤ pos₂ k')
    (hs₁ : ∀ k, IsSeparated pos₁ (blockLabels b x k)) (hs₂ : IsSeparated pos₂ y)
    (hs : IsSeparated pos x) : firstLabel pos₂ y = firstLabel pos x := by
  by_cases h : ∃ p, x p ≠ none
  · obtain ⟨p, hp⟩ := h
    obtain ⟨q, hq⟩ := exists_isFirst (pos := pos) hp
    obtain ⟨k, hk⟩ := hb q hq.1
    have hyk : y k = x q := by
      rw [hy, firstLabel_eq (p := q) ⟨by rw [blockLabels, if_pos hk]; exact hq.1, fun i hi => ?_⟩
        (hs₁ k), blockLabels, if_pos hk]
      by_cases hik : b i = some k
      · rw [blockLabels, if_pos hik] at hi
        exact hblock q i k hq.1 hi hk hik (hq.2 i hi)
      · exact absurd (if_neg hik) hi
    rw [firstLabel_eq hq hs, ← hyk]
    refine firstLabel_eq ⟨hyk.symm ▸ hq.1, fun k' hk' => ?_⟩ hs₂
    obtain ⟨i, hi⟩ : ∃ i, blockLabels b x k' i ≠ none := by
      by_contra hn
      simp only [not_exists, not_not] at hn
      exact hk' ((hy k').trans (firstLabel_eq_none hn))
    by_cases hik : b i = some k'
    · rw [blockLabels, if_pos hik] at hi
      exact hmono q i k k' hq.1 hi hk hik (hq.2 i hi)
    · exact absurd (if_neg hik) hi
  · simp only [not_exists, not_not] at h
    rw [firstLabel_eq_none h]
    refine firstLabel_eq_none fun k => (hy k).trans (firstLabel_eq_none fun i => ?_)
    rw [blockLabels, h i]
    exact ite_self none

end

end FirstLabel

end FactorizationHomology
