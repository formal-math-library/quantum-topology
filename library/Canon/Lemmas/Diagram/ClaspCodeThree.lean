/-
The Kauffman state sum of the clasp code with three strands.
-/
import Canon.Lemmas.Diagram.ClaspCode

/-!
# The clasp code with three strands

The Kauffman state sum of a closed curve clasped with three strands, with `m` distant circles, is
`δ ^ (m + 1) λ ^ 3`, where `δ = -A ^ 2 - A ^ (-2)` and `λ = -A ^ 4 - A ^ (-4)`
(`Diagram.PD.bracketAt_clasp_three`).  The `64` states of the code are listed by evaluation, in two
halves according to the smoothing at the first crossing.
-/

namespace Diagram

namespace PD

open LinkPoly

variable {R : Type*} [CommRing R]

set_option maxRecDepth 1000000 in
/-- The states of the clasp code with three strands which take the `B`-smoothing at the first
crossing. -/
theorem stateProfile_clasp_three_true :
    ((Finset.univ : Finset (clasp 3 0).State).val.filter fun s => s ⟨0, by decide⟩ = true).map
        (fun s : (clasp 3 0).State =>
          ((Finset.univ.filter fun c => s c = true).card, (clasp 3 0).numCircles s)) =
      Multiset.replicate 1 (1, 3) + Multiset.replicate 4 (2, 2) + Multiset.replicate 1 (2, 4) +
        Multiset.replicate 4 (3, 1) + Multiset.replicate 6 (3, 3) + Multiset.replicate 8 (4, 2) +
        Multiset.replicate 2 (4, 4) + Multiset.replicate 5 (5, 3) +
        Multiset.replicate 1 (6, 4) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The states of the clasp code with three strands which take the `A`-smoothing at the first
crossing. -/
theorem stateProfile_clasp_three_false :
    ((Finset.univ : Finset (clasp 3 0).State).val.filter fun s => ¬s ⟨0, by decide⟩ = true).map
        (fun s : (clasp 3 0).State =>
          ((Finset.univ.filter fun c => s c = true).card, (clasp 3 0).numCircles s)) =
      Multiset.replicate 1 (0, 4) + Multiset.replicate 5 (1, 3) + Multiset.replicate 8 (2, 2) +
        Multiset.replicate 2 (2, 4) + Multiset.replicate 4 (3, 1) + Multiset.replicate 6 (3, 3) +
        Multiset.replicate 4 (4, 2) + Multiset.replicate 1 (4, 4) +
        Multiset.replicate 1 (5, 3) := by
  decide +kernel

/-- The states of the clasp code with three strands. -/
theorem stateProfile_clasp_three :
    stateProfile (clasp 3 0) =
      Multiset.replicate 1 (0, 4) + Multiset.replicate 6 (1, 3) + Multiset.replicate 12 (2, 2) +
        Multiset.replicate 3 (2, 4) + Multiset.replicate 8 (3, 1) + Multiset.replicate 12 (3, 3) +
        Multiset.replicate 12 (4, 2) + Multiset.replicate 3 (4, 4) + Multiset.replicate 6 (5, 3) +
        Multiset.replicate 1 (6, 4) := by
  unfold stateProfile
  rw [← Multiset.filter_add_not (fun s : (clasp 3 0).State => s ⟨0, by decide⟩ = true)
    (Finset.univ : Finset (clasp 3 0).State).val, Multiset.map_add, stateProfile_clasp_three_true,
    stateProfile_clasp_three_false]
  decide

/-- The Kauffman state sum of the clasp code with three strands: `δ ^ (m + 1) λ ^ 3`. -/
theorem bracketAt_clasp_three (A : Rˣ) (m : ℕ) :
    bracketAt A (clasp 3 m) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (m + 1) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ 3 := by
  have hxy : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h0 : bracketAt A (clasp 3 0) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ 3 := by
    rw [bracketAt_eq_sum_stateProfile, stateProfile_clasp_three, clasp_numCrossings]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul]
    linear_combination ((6) * (A : R) ^ 1 * ((A⁻¹ : Rˣ) : R) ^ 11 +
      (-12) * (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 8 + (8) * (A : R) ^ 3 * ((A⁻¹ : Rˣ) : R) ^ 5 +
      (18) * (A : R) ^ 3 * ((A⁻¹ : Rˣ) : R) ^ 9 + (-28) * (A : R) ^ 4 * ((A⁻¹ : Rˣ) : R) ^ 6 +
      (8) * (A : R) ^ 5 * ((A⁻¹ : Rˣ) : R) ^ 3 + (32) * (A : R) ^ 5 * ((A⁻¹ : Rˣ) : R) ^ 7 +
      (-28) * (A : R) ^ 6 * ((A⁻¹ : Rˣ) : R) ^ 4 + (32) * (A : R) ^ 7 * ((A⁻¹ : Rˣ) : R) ^ 5 +
      (-12) * (A : R) ^ 8 * ((A⁻¹ : Rˣ) : R) ^ 2 + (18) * (A : R) ^ 9 * ((A⁻¹ : Rˣ) : R) ^ 3 +
      (6) * (A : R) ^ 11 * ((A⁻¹ : Rˣ) : R) ^ 1) * hxy
  rw [bracketAt_clasp, h0]
  ring

end PD

end Diagram
