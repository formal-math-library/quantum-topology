/-
The form after a flip at two vertices on the boundary.
-/
import Canon.Lemmas.Cluster.FlipGram.Shapes

/-!
# The form after a flip at two boundary vertices

The case analyses for a vertex of the shape `Kind.fixed` and another vertex on the boundary:

* `Cluster.FlipSeed.partsPairing_fixed_grown`, `Cluster.FlipSeed.partsPairing_fixed_fixed`.
-/

namespace Cluster

namespace FlipSeed

variable {m : ℤ} {p r : ℤ × ℤ}

-- The case analysis over the lines of two vertices is large.
set_option maxHeartbeats 2000000 in
/-- The form after the flip at an unchanged boundary vertex and a boundary vertex with a
segment. -/
theorem partsPairing_fixed_grown (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .fixed)
    (hk' : Kind.of m r = .grown) :
    partsPairing m p r (Kind.fixed.parts m p) (Kind.grown.parts m r) =
      quadForm m (turn p) (turn r) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨τ, y⟩ := r
  simp only [InQuad] at hp hr
  simp only [Kind.of] at hk hk'
  split_ifs at hk hk'
  all_goals simp only [Kind.parts, partsPairing, turn, zero_mul, one_mul, mul_zero, mul_one,
    add_zero]
  all_goals simp only [quadForm, OnOneSide, pairing, rowPairing, ind]
  all_goals rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

-- The case analysis over the lines of two vertices is large.
set_option maxHeartbeats 2000000 in
/-- The form after the flip at an unchanged boundary vertex and a unchanged boundary vertex. -/
theorem partsPairing_fixed_fixed (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .fixed)
    (hk' : Kind.of m r = .fixed) :
    partsPairing m p r (Kind.fixed.parts m p) (Kind.fixed.parts m r) =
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

end FlipSeed

end Cluster
