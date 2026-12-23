import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting

/-!
# The exclusion axis by axis

The exclusion says that while the first vector is in the kernel of a block, the vectors of the
block without first coordinate have positive squares.  It is built up one axis at a time.  Up to
an axis it only reads the Hessian on the vectors of that block, and it is open.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.IsExcludedUpTo`: the exclusion up to an axis.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.isExcludedUpTo_add_iff`: what it reads.
* `CobordismGeneral.FramedFunctions.Euclidean.isOpen_setOf_isExcludedUpTo`.
-/

open Set Filter

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n : ℕ}

/-- The exclusion for the first `j` coordinates. -/
def IsExcludedUpTo (H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (j : ℕ) : Prop :=
  ∀ j' ≤ j, 1 ≤ j' → (∀ v ∈ flag (n + 1) j', H (Pi.single 0 1) v = 0) →
    ∀ u ∈ flag (n + 1) j', u 0 = 0 → u ≠ 0 → 0 < H u u

/-- The exclusion at a point is the one for all coordinates. -/
theorem isExcludedAt_iff {l : ℕ} {f : Point (n + 1) l → ℝ} {q : Point (n + 1) l} :
    IsExcludedAt f q ↔
      IsExcludedUpTo (Canon.Bordism.fibreDeriv (Canon.Bordism.fibreDeriv f) q) (n + 1) :=
  Iff.rfl

/-- The first vector lies in the flag. -/
theorem single_mem_flag {j : ℕ} (hj : 1 ≤ j) :
    (Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ flag (n + 1) j :=
  fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by simp [h] at hi; omega) _

variable {H P : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ} {j : ℕ}

/-- Nothing is excluded in the first coordinate. -/
theorem isExcludedUpTo_one : IsExcludedUpTo H 1 := fun j' hj hj1 _ u hu hu0 hne ↦ by
  obtain rfl : j' = 1 := by omega
  exact absurd (funext fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · exact hu0
    · exact hu i (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))) hne

/-- Fewer coordinates. -/
theorem IsExcludedUpTo.mono (h : IsExcludedUpTo H j) {j' : ℕ} (hj : j' ≤ j) :
    IsExcludedUpTo H j' := fun i hi ↦ h i (hi.trans hj)

/-- A form vanishing on the block does not change the exclusion for its coordinates. -/
theorem isExcludedUpTo_add_iff (hP : ∀ v ∈ flag (n + 1) j, P v = 0) :
    IsExcludedUpTo (H + P) j ↔ IsExcludedUpTo H j := by
  refine forall₂_congr fun j' hj' ↦ forall_congr' fun hj1 ↦ ?_
  have he : P (Pi.single 0 1) = 0 := hP _ (single_mem_flag (hj1.trans hj'))
  simp only [add_apply, he, add_zero]
  refine forall_congr' fun _ ↦ forall₂_congr fun u hu ↦ ?_
  rw [hP u (flag_mono hj' hu)]
  simp

/-- The exclusion is open in the Hessian. -/
theorem isOpen_setOf_isExcludedUpTo (j : ℕ) :
    IsOpen {H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ | IsExcludedUpTo H j} := by
  have key' : {H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ | IsExcludedUpTo H j} =
      ⋂ j' ∈ Icc 1 j, {H | (∀ v ∈ flag (n + 1) j', H (Pi.single 0 1) v = 0) →
        ∀ u ∈ flag (n + 1) j', u 0 = 0 → u ≠ 0 → 0 < H u u} := by
    ext H
    simp only [IsExcludedUpTo, mem_ofPred_eq, mem_iInter, mem_Icc]
    exact ⟨fun h j' hj' ↦ h j' hj'.2 hj'.1, fun h j' h1 h2 ↦ h j' ⟨h2, h1⟩⟩
  rw [key']
  refine (Set.finite_Icc 1 j).isOpen_biInter fun j' _ ↦ ?_
  have hcl : IsClosed {H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ |
      ∀ v ∈ flag (n + 1) j', H (Pi.single 0 1) v = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_const
  have hopen : IsOpen {H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ |
      ∀ u : Fin (n + 1) → ℝ, u ≠ 0 → u ∈ flag (n + 1) j' → u 0 = 0 → 0 < H u u} := by
    refine isOpen_setOf_forall_ne_zero
      (p := fun (H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) u ↦
        u ∈ flag (n + 1) j' → u 0 = 0 → 0 < H u u) ?_ fun H u r hr h hu hu0 ↦ ?_
    · simp only [imp_iff_not_or, ofPred_or]
      refine (IsClosed.isOpen_compl (s := {q : ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ]
          ℝ) × (Fin (n + 1) → ℝ) | q.2 ∈ flag (n + 1) j'}) (self := ?_)).union
        ((isOpen_ne_fun (by fun_prop) continuous_const).union
          (isOpen_lt continuous_const (by fun_prop)))
      simp only [mem_flag, ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply k).comp continuous_snd) continuous_const
    · rw [show H (r • u) (r • u) = r ^ 2 * H u u by simp; ring]
      exact mul_pos (pow_two_pos_of_ne_zero hr)
        (h (((flag (n + 1) j').smul_mem_iff hr).1 hu) (by simpa [hr] using hu0))
  have key : {H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ |
      (∀ v ∈ flag (n + 1) j', H (Pi.single 0 1) v = 0) →
        ∀ u ∈ flag (n + 1) j', u 0 = 0 → u ≠ 0 → 0 < H u u} =
      {H | ¬∀ v ∈ flag (n + 1) j', H (Pi.single 0 1) v = 0} ∪
        {H | ∀ u : Fin (n + 1) → ℝ, u ≠ 0 → u ∈ flag (n + 1) j' → u 0 = 0 → 0 < H u u} := by
    ext H
    simp only [mem_union, mem_ofPred_eq, ← imp_iff_not_or]
    exact imp_congr_right fun _ ↦ ⟨fun h u h1 h2 h3 ↦ h u h2 h3 h1, fun h u h2 h3 h1 ↦ h u h1 h2 h3⟩
  rw [key]
  exact hcl.isOpen_compl.union hopen

end CobordismGeneral.FramedFunctions.Euclidean
