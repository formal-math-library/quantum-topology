/-
The circles of filled strands of the first piece and the tubed surfaces in it.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Surface
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Tubed
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Filling

/-!
# Filled strands

The strands of the first piece are numbered by `i < num`: strand `i` runs across the annulus
`2 * i + 1`.  Filling strands means killing the circles at both their ends.

## Main definitions

* `CyclicSurgery.Split.filledCircles`: the circles at the ends of some strands.
* `CyclicSurgery.Split.tubedHomOne`: a tubed surface in the first piece.

## Main results

* `CyclicSurgery.Split.filledCircles_modEq`: which ends are congruent.
* `CyclicSurgery.Split.circleKernel_le_of_modEq`: the kernel sees the residues only.
-/

open Set Topology

noncomputable section

namespace CyclicSurgery.Split

/-- The circles at the ends of the strands `i` of the first piece with `i ∈ L`. -/
def filledCircles (L : Finset ℕ) : Set ℕ := {k | ∃ i ∈ L, k = 2 * i + 1 ∨ k = 2 * i + 2}

/-- Ends with different numbers are congruent modulo the period only if they are equal. -/
theorem filledCircles_modEq {n i j p q : ℕ} (hi : i < n) (hj : j < n) (hp : p = 1 ∨ p = 2)
    (hq : q = 1 ∨ q = 2) : 2 * i + p ≡ 2 * j + q [MOD 2 * n] ↔ i = j ∧ p = q := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain ⟨d, hd⟩ := Nat.modEq_iff_dvd.1 h
  push_cast at hd
  have h1 : d < 1 := by
    by_contra hc
    have : 2 * (n : ℤ) * 1 ≤ 2 * n * d := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by omega)
    omega
  have h2 : -1 < d := by
    by_contra hc
    have : 2 * (n : ℤ) * d ≤ 2 * n * (-1) := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by omega)
    omega
  obtain rfl : d = 0 := by omega
  omega

/-- Each circle is, up to the period, an end of a strand of the first piece. -/
theorem exists_filledCircles_modEq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ k' ∈ filledCircles (Finset.range n), k ≡ k' [MOD 2 * n] := by
  have h := Nat.mod_lt k (show 2 * n > 0 by omega)
  rcases Nat.eq_zero_or_pos (k % (2 * n)) with h0 | h0
  · refine ⟨2 * n, ⟨n - 1, Finset.mem_range.2 (by omega), Or.inr (by omega)⟩, ?_⟩
    rw [Nat.ModEq, h0, Nat.mod_self]
  · refine ⟨k % (2 * n), ⟨(k % (2 * n) - 1) / 2, Finset.mem_range.2 (by omega), ?_⟩,
      (Nat.mod_modEq k _).symm⟩
    omega

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- The circle kernel depends only on the residues of the numbers. -/
theorem circleKernel_le_of_modEq {A : Set M} (x : A) {L L' : Set ℕ}
    (h : ∀ k ∈ L, ∃ k' ∈ L', k ≡ k' [MOD 2 * S.num]) :
    S.circleKernel x L ≤ S.circleKernel x L' :=
  Subgroup.normalClosure_mono fun _ ⟨k, hk, f, hf, hg⟩ => by
    obtain ⟨k', hk', hkk'⟩ := h k hk
    exact ⟨k', hk', f, fun u => by rw [hf u, S.circle_eq_of_modEq hkk'], hg⟩

/-- A map of sets of the manifold carries circle kernels along. -/
theorem map_circleKernel_le_of_subset {A B : Set M} (hAB : A ⊆ B) (x : A) (L : Set ℕ) :
    (S.circleKernel x L).map
        (FundamentalGroup.map ⟨Set.inclusion hAB, continuous_inclusion hAB⟩ x) ≤
      S.circleKernel (Set.inclusion hAB x) L := by
  rw [Subgroup.map_le_iff_le_comap]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨k, hk, f, hf, y, c, p, rfl⟩
  refine Subgroup.subset_normalClosure ⟨k, hk,
    (⟨Set.inclusion hAB, continuous_inclusion hAB⟩ : C(A, B)).comp f, fun u => hf u, y,
    c.map (continuous_inclusion hAB), p, ?_⟩
  refine congrArg FundamentalGroup.fromPath ?_
  show Path.Homotopic.Quotient.mk _ = _
  congr 1
  simp [Path.map_trans, Path.map_symm]

/-- The tubed surface of a strand lies in the first piece. -/
theorem tubedAt_subset_pieceOne (i : ℕ) : S.tubedAt (2 * i + 1) ⊆ S.pieceOne :=
  union_subset inter_subset_left (S.annulus_subset_pieceOne (odd_two_mul_add_one i))

/-- The group of the surface tubed along the strand `i` in that of the first piece. -/
def tubedHomOne (x₀ : S.surface) (i : ℕ) :
    FundamentalGroup (S.tubedAt (2 * i + 1)) (S.intoTubed (2 * i + 1) x₀) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) :=
  FundamentalGroup.map
    ⟨Set.inclusion (S.tubedAt_subset_pieceOne i), continuous_inclusion _⟩ _

/-- A tubed surface in the first piece is itself in the manifold. -/
theorem pieceHomOne_comp_tubedHomOne (x₀ : S.surface) (i : ℕ) :
    (S.pieceHomOne x₀).comp (S.tubedHomOne x₀ i) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.tubedAt (2 * i + 1), M))
        (S.intoTubed (2 * i + 1) x₀) := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  rfl

/-- The surface in the first piece goes through each tubed surface. -/
theorem tubedHomOne_comp_intoTubed (x₀ : S.surface) (i : ℕ) :
    (S.tubedHomOne x₀ i).comp (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀) =
      S.surfaceHomOne x₀ := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  rfl

end CyclicSurgery.Split

end
