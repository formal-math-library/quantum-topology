/-
Curves sweeping a quadrant outwards.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Curves sweeping a quadrant outwards

A front is a curve along which the first coordinate does not fall and the second does not rise,
each strictly up to the places of a given set, resp. beyond them.  A family of fronts is rising
if both coordinates do not fall with the time and at every place one of them rises strictly, the
first on the given set and the second off it.  Such a family is injective: two of its points
agree only at equal times and places.

## Main definitions

* `DiscEmbedding.CapModel.IsFront`: fronts.
* `DiscEmbedding.CapModel.IsRising`: rising families.

## Main results

* `DiscEmbedding.CapModel.IsFront.ne_of_le_of_lt`: a point behind a front and one ahead differ.
* `DiscEmbedding.CapModel.IsRising.eq_of_eq`: a rising family is injective.
-/

open Set

namespace DiscEmbedding

namespace CapModel

variable {I S : Set ℝ} {Γ : ℝ → ℝ × ℝ}

/-- A front over `I`: it moves right strictly up to the places off `S`, and down strictly from
the places in `S`, an initial part of `I`. -/
structure IsFront (I S : Set ℝ) (Γ : ℝ → ℝ × ℝ) : Prop where
  /-- It does not move left. -/
  fst_le : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → (Γ a).1 ≤ (Γ b).1
  /-- It does not move up. -/
  snd_le : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → (Γ b).2 ≤ (Γ a).2
  /-- Up to a place off the set it moves right. -/
  fst_lt : ∀ a ∈ I, ∀ b ∈ I, a < b → b ∉ S → (Γ a).1 < (Γ b).1
  /-- From a place in the set it moves down. -/
  snd_lt : ∀ a ∈ I, ∀ b ∈ I, a < b → a ∈ S → (Γ b).2 < (Γ a).2
  /-- The set is an initial part. -/
  mem_of_le : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → b ∈ S → a ∈ S

/-- **Behind and ahead differ.** A point behind a front at one place is no point ahead of it,
strictly in the coordinate belonging to the other place. -/
theorem IsFront.ne_of_le_of_lt (h : IsFront I S Γ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    {x y : ℝ × ℝ} (hx1 : x.1 ≤ (Γ a).1) (hx2 : x.2 ≤ (Γ a).2) (hy1 : (Γ b).1 ≤ y.1)
    (hy2 : (Γ b).2 ≤ y.2) (hS : b ∈ S → (Γ b).1 < y.1) (hS' : b ∉ S → (Γ b).2 < y.2) : x ≠ y := by
  rintro rfl
  by_cases hbS : b ∈ S
  · rcases le_or_gt a b with hab | hab
    · linarith [h.fst_le a ha b hb hab, hS hbS]
    · linarith [h.snd_lt b hb a ha hab hbS]
  · rcases lt_or_ge a b with hab | hab
    · linarith [h.fst_lt a ha b hb hab hbS]
    · linarith [h.snd_le b hb a ha hab, hS' hbS]

/-- A rising family of fronts over the times `J`. -/
structure IsRising (J I S : Set ℝ) (Γ : ℝ → ℝ → ℝ × ℝ) : Prop where
  /-- Every time gives a front. -/
  isFront : ∀ u ∈ J, IsFront I S (Γ u)
  /-- The first coordinate does not fall. -/
  fst_le : ∀ u ∈ J, ∀ v ∈ J, u ≤ v → ∀ a ∈ I, (Γ u a).1 ≤ (Γ v a).1
  /-- The second coordinate does not fall. -/
  snd_le : ∀ u ∈ J, ∀ v ∈ J, u ≤ v → ∀ a ∈ I, (Γ u a).2 ≤ (Γ v a).2
  /-- On the set the first coordinate rises. -/
  fst_lt : ∀ u ∈ J, ∀ v ∈ J, u < v → ∀ a ∈ I, a ∈ S → (Γ u a).1 < (Γ v a).1
  /-- Off the set the second coordinate rises. -/
  snd_lt : ∀ u ∈ J, ∀ v ∈ J, u < v → ∀ a ∈ I, a ∉ S → (Γ u a).2 < (Γ v a).2

variable {J : Set ℝ} {F : ℝ → ℝ → ℝ × ℝ}

/-- An earlier point is behind, a later one ahead. -/
theorem IsRising.ne_of_lt (h : IsRising J I S F) {u v a b : ℝ} (hu : u ∈ J) (hv : v ∈ J)
    (huv : u < v) (ha : a ∈ I) (hb : b ∈ I) : F u a ≠ F v b :=
  (h.isFront u hu).ne_of_le_of_lt ha hb le_rfl le_rfl (h.fst_le u hu v hv huv.le b hb)
    (h.snd_le u hu v hv huv.le b hb) (h.fst_lt u hu v hv huv b hb) (h.snd_lt u hu v hv huv b hb)

/-- **A rising family is injective.** -/
theorem IsRising.eq_of_eq (h : IsRising J I S F) {u v a b : ℝ} (hu : u ∈ J) (hv : v ∈ J)
    (ha : a ∈ I) (hb : b ∈ I) (he : F u a = F v b) : u = v ∧ a = b := by
  rcases lt_trichotomy u v with huv | rfl | huv
  · exact absurd he (h.ne_of_lt hu hv huv ha hb)
  · refine ⟨rfl, ?_⟩
    have hF := h.isFront u hu
    have key : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b → F u a ≠ F u b := fun {a b} ha hb hab e => by
      by_cases haS : a ∈ S
      · exact (hF.snd_lt a ha b hb hab haS).ne (congrArg Prod.snd e).symm
      exact (hF.fst_lt a ha b hb hab fun hbS => haS (hF.mem_of_le a ha b hb hab.le hbS)).ne
        (congrArg Prod.fst e)
    rcases lt_trichotomy a b with hab | e | hab
    · exact absurd he (key ha hb hab)
    · exact e
    · exact absurd he.symm (key hb ha hab)
  · exact absurd he.symm (h.ne_of_lt hv hu huv hb ha)

end CapModel

end DiscEmbedding
