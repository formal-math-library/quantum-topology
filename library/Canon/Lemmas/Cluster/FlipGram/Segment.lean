/-
The form after a flip at a vertex with a segment.
-/
import Canon.Lemmas.Cluster.FlipGram.Shapes

/-!
# The form after a flip at a vertex with a segment

The case analyses for the shapes `Kind.diagonal` and `Kind.grown`:

* `Cluster.FlipSeed.partsPairing_diagonal`, `Cluster.FlipSeed.partsPairing_grown`.
-/

namespace Cluster

namespace FlipSeed

variable {m : ℤ} {p r : ℤ × ℤ}

-- The case analysis over the shapes and lines of two vertices is large.
set_option maxHeartbeats 4000000 in
/-- The form after the flip at a vertex of the new diagonal. -/
theorem partsPairing_diagonal (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .diagonal) :
    partsPairing m p r (Kind.diagonal.parts m p) ((Kind.of m r).parts m r) =
      quadForm m (turn p) (turn r) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨τ, y⟩ := r
  simp only [InQuad] at hp hr
  simp only [Kind.of] at hk ⊢
  split_ifs at hk ⊢
  all_goals simp only [Kind.parts, partsPairing, turn, zero_mul, mul_zero, mul_one,
    add_zero, zero_add, sub_zero]
  all_goals simp only [quadForm, OnOneSide, pairing, rowPairing, segmentPairing, ind]
  all_goals rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

-- The case analysis over the shapes and lines of two vertices is large.
set_option maxHeartbeats 4000000 in
/-- The form after the flip at two boundary vertices with segments. -/
theorem partsPairing_grown (hp : InQuad m p) (hr : InQuad m r) (hk : Kind.of m p = .grown)
    (hk' : Kind.of m r = .grown) :
    partsPairing m p r (Kind.grown.parts m p) (Kind.grown.parts m r) =
      quadForm m (turn p) (turn r) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨τ, y⟩ := r
  simp only [InQuad] at hp hr
  simp only [Kind.of] at hk hk'
  have hx : (x < 0 ∧ σ = 2 * x + m) ∨ (0 < x ∧ σ = 2 * x - m) := by
    split_ifs at hk
    omega
  have hy : (y < 0 ∧ τ = 2 * y + m) ∨ (0 < y ∧ τ = 2 * y - m) := by
    split_ifs at hk'
    omega
  simp only [Kind.parts, partsPairing, turn, one_mul]
  simp only [quadForm, OnOneSide, pairing, rowPairing, segmentPairing, ind]
  rcases hx with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases hy with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
  all_goals rcases (by omega : y = x ∨ y = x + 1 ∨ y = x - 1 ∨
    (y ≠ x ∧ y ≠ x + 1 ∧ y ≠ x - 1)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

end FlipSeed

end Cluster
