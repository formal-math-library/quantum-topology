/-
The form after a flip at an unchanged boundary vertex.
-/
import Canon.Lemmas.Cluster.FlipGram.BoundaryPair

/-!
# The form after a flip at an unchanged boundary vertex

The case analysis for the shape `Kind.fixed`, by the shape of the other vertex:
`Cluster.FlipSeed.partsPairing_fixed`.
-/

namespace Cluster

namespace FlipSeed

variable {m : ℤ} {p r : ℤ × ℤ}

-- The case analysis over the lines of two vertices is large.
set_option maxHeartbeats 2000000 in
/-- The form after the flip at an unchanged boundary vertex and a single vertex to the east. -/
theorem partsPairing_fixed_east (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .fixed)
    (hk' : Kind.of m r = .east) :
    partsPairing m p r (Kind.fixed.parts m p) (Kind.east.parts m r) =
      quadForm m (turn p) (turn r) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨τ, y⟩ := r
  simp only [InQuad] at hp hr
  simp only [Kind.of] at hk hk'
  split_ifs at hk hk'
  all_goals simp only [Kind.parts, partsPairing, turn, zero_mul, one_mul, mul_zero, mul_one,
    add_zero, sub_zero]
  all_goals simp only [quadForm, OnOneSide, pairing, ind]
  all_goals rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

-- The case analysis over the lines of two vertices is large.
set_option maxHeartbeats 2000000 in
/-- The form after the flip at an unchanged boundary vertex and a single vertex to the west. -/
theorem partsPairing_fixed_west (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .fixed)
    (hk' : Kind.of m r = .west) :
    partsPairing m p r (Kind.fixed.parts m p) (Kind.west.parts m r) =
      quadForm m (turn p) (turn r) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨τ, y⟩ := r
  simp only [InQuad] at hp hr
  simp only [Kind.of] at hk hk'
  split_ifs at hk hk'
  all_goals simp only [Kind.parts, partsPairing, turn, zero_mul, one_mul, mul_zero, mul_one,
    add_zero, sub_zero]
  all_goals simp only [quadForm, OnOneSide, pairing, ind]
  all_goals rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

-- The case analysis over the lines of two vertices is large.
set_option maxHeartbeats 2000000 in
/-- The form after the flip at an unchanged boundary vertex and a vertex of the new diagonal. -/
theorem partsPairing_fixed_diagonal (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .fixed)
    (hk' : Kind.of m r = .diagonal) :
    partsPairing m p r (Kind.fixed.parts m p) (Kind.diagonal.parts m r) =
      quadForm m (turn p) (turn r) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨τ, y⟩ := r
  simp only [InQuad] at hp hr
  simp only [Kind.of] at hk hk'
  split_ifs at hk hk'
  all_goals simp only [Kind.parts, partsPairing, turn, zero_mul, one_mul, mul_zero, add_zero]
  all_goals simp only [quadForm, OnOneSide, pairing, rowPairing, ind]
  all_goals rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

/-- The form after the flip at an unchanged boundary vertex. -/
theorem partsPairing_fixed (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .fixed) :
    partsPairing m p r (Kind.fixed.parts m p) ((Kind.of m r).parts m r) =
      quadForm m (turn p) (turn r) := by
  cases hk' : Kind.of m r
  · exact partsPairing_fixed_east hp hr hk hk'
  · exact partsPairing_fixed_west hp hr hk hk'
  · exact partsPairing_fixed_diagonal hp hr hk hk'
  · exact partsPairing_fixed_grown hp hr hk hk'
  · exact partsPairing_fixed_fixed hp hr hk hk'

end FlipSeed

end Cluster
