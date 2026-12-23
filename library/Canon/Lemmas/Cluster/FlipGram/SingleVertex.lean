/-
The form after a flip at an inner single vertex.
-/
import Canon.Lemmas.Cluster.FlipGram.Shapes

/-!
# The form after a flip at a single inner vertex

The case analyses for the shapes `Kind.east` and `Kind.west`:

* `Cluster.FlipSeed.partsPairing_east`, `Cluster.FlipSeed.partsPairing_west`.
-/

namespace Cluster

namespace FlipSeed

variable {m : ℤ} {p r : ℤ × ℤ}

-- The case analysis over the shapes and lines of two vertices is large.
set_option maxHeartbeats 4000000 in
/-- The form after the flip at an eastern vertex. -/
theorem partsPairing_east (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .east) :
    partsPairing m p r (Kind.east.parts m p) ((Kind.of m r).parts m r) =
      quadForm m (turn p) (turn r) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨τ, y⟩ := r
  simp only [InQuad] at hp hr
  simp only [Kind.of] at hk ⊢
  split_ifs at hk ⊢
  all_goals simp only [Kind.parts, partsPairing, turn, zero_mul, one_mul, mul_zero, mul_one,
    add_zero, sub_zero]
  all_goals simp only [quadForm, OnOneSide, pairing, rowPairing, ind]
  all_goals rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

-- The case analysis over the shapes and lines of two vertices is large.
set_option maxHeartbeats 4000000 in
/-- The form after the flip at a western vertex. -/
theorem partsPairing_west (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .west) :
    partsPairing m p r (Kind.west.parts m p) ((Kind.of m r).parts m r) =
      quadForm m (turn p) (turn r) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨τ, y⟩ := r
  simp only [InQuad] at hp hr
  simp only [Kind.of] at hk ⊢
  split_ifs at hk ⊢
  all_goals simp only [Kind.parts, partsPairing, turn, zero_mul, one_mul, mul_zero, mul_one,
    add_zero, sub_zero]
  all_goals simp only [quadForm, OnOneSide, pairing, rowPairing, ind]
  all_goals rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

end FlipSeed

end Cluster
