/-
The Maslov component of a set of chords from the linking of its pairs.
-/
import Canon.Lemmas.BorderedFloer.ChordIota

/-!
# The Maslov component from pairs of chords

For a set of Reeb chords with different initial points and different final points the Maslov
component is minus the sum of the absolute values of the linkings of its pairs, minus half the
number of chords.

## Main results

* `BorderedFloer.ChordIota.twiceIota_eq_neg_sum_abs_twiceLink`: **the Maslov component**.
-/

namespace BorderedFloer.ChordIota

variable {n : ℕ}

/-- **The Maslov component** of a set of Reeb chords, no two of which begin or end at one point, is
minus the sum over its pairs of the absolute value of their linking, minus half the number of
chords.  Both sides are doubled; each pair stands in the sum once, first the chord that begins
first. -/
theorem twiceIota_eq_neg_sum_abs_twiceLink {ρ : Finset (Fin n × Fin n)} (hρ : ∀ a ∈ ρ, a.1 < a.2)
    (h₁ : Set.InjOn Prod.fst (ρ : Set (Fin n × Fin n)))
    (h₂ : Set.InjOn Prod.snd (ρ : Set (Fin n × Fin n))) :
    twiceIota ρ = -(∑ a ∈ ρ, ∑ b ∈ ρ with a.1 < b.1, |twiceLink {a} {b}|) - ρ.card := by
  let φ (a b : Fin n × Fin n) : ℤ :=
    (if a.1 < b.1 ∧ b.2 < a.2 then 2 else 0) - twiceMultiplicity b a.1
  let ψ (a b : Fin n × Fin n) : ℤ :=
    -(if a.1 < b.1 then |twiceLink {a} {b}| else 0) - if a = b then 1 else 0
  have hφ : twiceIota ρ = ∑ a ∈ ρ, ∑ b ∈ ρ, φ a b := by
    simp only [φ, twiceIota, Finset.sum_sub_distrib, Finset.card_filter, Finset.sum_product,
      Nat.cast_sum, Finset.mul_sum, Nat.cast_ite, mul_ite, Nat.cast_one, mul_one, Nat.cast_zero,
      mul_zero]
  have hψ : -(∑ a ∈ ρ, ∑ b ∈ ρ with a.1 < b.1, |twiceLink {a} {b}|) - (ρ.card : ℤ) =
      ∑ a ∈ ρ, ∑ b ∈ ρ, ψ a b := by
    simp [ψ, Finset.sum_sub_distrib, Finset.sum_filter]
  have key : ∀ a ∈ ρ, ∀ b ∈ ρ, φ a b + φ b a = ψ a b + ψ b a := by
    intro a ha b hb
    have ha' := hρ a ha
    have hb' := hρ b hb
    have h3 : a.1 = b.1 → a = b := h₁ ha hb
    have h4 : a.2 = b.2 → a = b := h₂ ha hb
    obtain ⟨⟨a, _⟩, ⟨a', _⟩⟩ := a
    obtain ⟨⟨b, _⟩, ⟨b', _⟩⟩ := b
    simp only [φ, ψ, twiceLink, twiceMultiplicity, Finset.sum_singleton, Fin.lt_def, Fin.ext_iff,
      Prod.mk.injEq, abs_eq_max_neg] at *
    grind
  have h : ∑ a ∈ ρ, ∑ b ∈ ρ, (φ a b + φ b a) = ∑ a ∈ ρ, ∑ b ∈ ρ, (ψ a b + ψ b a) :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => key a ha b hb
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun a b => φ b a), Finset.sum_comm (f := fun a b => ψ b a)] at h
  rw [hφ, hψ]
  linarith

end BorderedFloer.ChordIota
