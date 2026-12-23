/-
The dots of single strands of the two knots are not zero towards their lines.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Bounds
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedCircle
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedMirror
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.LineCounts
import Canon.Lemmas.Knot.SphereCable

/-!
# Single strands

A single strand has a class two below its line, as Lee's generators need two dimensions, so where
the dots of all strands are jointly injective there, the dot of the strand is not zero.

## Main results

* `Lasagna.Theory.IsKhRTwo.exists_dot_ne_zero_doubleTwist`: `J(2, -3)`.
* `Lasagna.Theory.IsKhRTwo.exists_dot_ne_zero_unknot`: the unknot.
-/

open scoped Manifold ContDiff DirectSum
open Metric Module Kirby.ExoticTrace

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {α : Fin 1 → ℤ}

omit [CharZero F] in
/-- A cable of one strand with a non-zero row on which no class is killed by all dots has a dot
that is not zero on that row. -/
theorem exists_dot_ne_zero_of_cableSize_eq_one {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    (hk : cableSize k = 1) {j : ℤ} (hne : A.cableRow T k j ≠ ⊥)
    (hinj : ∀ u ∈ A.cableRow T k j, (∀ a : Strand k, A.strandDot T a x u = 0) → u = 0)
    (a : Strand k) : ∃ v ∈ A.cableRow T k j, A.strandDot T a x v ≠ 0 := by
  have hs : Subsingleton (Strand k) := by
    refine Fintype.card_le_one_iff_subsingleton.1 (le_of_eq ?_)
    simp only [cableSize] at hk
    simp only [Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hv, fun h => hv0 (hinj v hv fun b => ?_)⟩
  rwa [Subsingleton.elim b a]

/-- **The dot of a single strand of `J(2, -3)`** with framing `-1` is not zero towards the line. -/
theorem Theory.IsKhRTwo.exists_dot_ne_zero_doubleTwist (hA : A.IsKhRTwo)
    (hK : Knot.IsDoubleTwist 2 (-3) L) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) (hk : cableSize k.1 = 1)
    (hinj : ∀ u ∈ A.cableRow T k.1 (3 - 1), (∀ a : Strand k.1, A.strandDot T a x u = 0) → u = 0)
    (a : Strand k.1) : ∃ v ∈ A.cableRow T k.1 (3 - 1), A.strandDot T a x v ≠ 0 := by
  refine exists_dot_ne_zero_of_cableSize_eq_one hk (fun h => ?_) hinj a
  obtain ⟨o, ho, hw⟩ := exists_isDiagramOfSphere_kinkedMirror hK 6
  have hw1 : (kinkedMirror 6).1.writhe o = 1 := by rw [hw]; norm_num
  obtain ⟨r, hr, od, hneg, hrow⟩ :=
    hA.exists_cableRow_finrank_of_writhe_one T ho hw1 hT hα k
  obtain rfl : r = 0 := by omega
  have e := (hrow (3 - 1)).2
  rw [h, finrank_bot, show (1 : ℤ) - (3 - 1) = -1 by norm_num] at e
  exact finrank_homology_cable_kinkedMirror_single_ne_zero T ho hT hw1 od hneg e.symm

/-- **The dot of a single strand of the unknot** with framing `-1` is not zero towards the line. -/
theorem Theory.IsKhRTwo.exists_dot_ne_zero_unknot (hA : A.IsKhRTwo)
    (hL : L.IsotopicB Knot.unknot.toSphere) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) (hk : cableSize k.1 = 1)
    (hinj : ∀ u ∈ A.cableRow T k.1 (1 - 1), (∀ a : Strand k.1, A.strandDot T a x u = 0) → u = 0)
    (a : Strand k.1) : ∃ v ∈ A.cableRow T k.1 (1 - 1), A.strandDot T a x v ≠ 0 := by
  refine exists_dot_ne_zero_of_cableSize_eq_one hk (fun h => ?_) hinj a
  obtain ⟨o, ho, hw⟩ := exists_isDiagramOfSphere_kinkCode hL
  obtain ⟨r, hr, od, hneg, hrow⟩ :=
    hA.exists_cableRow_finrank_of_writhe_one T ho hw hT hα k
  obtain rfl : r = 0 := by omega
  have e := (hrow (1 - 1)).2
  rw [h, finrank_bot, show (1 : ℤ) - (1 - 1) = 1 by norm_num] at e
  exact finrank_homology_cable_kinkCode_single_ne_zero T ho hT hw od hneg e.symm

end Lasagna

end
