/-
The Drinfeld form of an r-form and the kink form of a pivot are mutually inverse up to the pivot.
-/
import Canon.Lemmas.Comodule.RFormTwist

/-!
# The Drinfeld form of an r-form

For an r-form `r` on a Hopf algebra and a matrix of coefficients `c`, the matrix
`U a j = ∑ i, r(c i j, S (c a i))` satisfies `∑ j, U a j • c j l = ∑ j, U j l • S² (c a j)`
(`FDComod.RForm.sum_drinfeld_smul`); so its product with the matrix of the kink form of a pivot
`π` is the matrix of `π` (`FDComod.RForm.sum_drinfeld_mul_kinkForm`). This is the identity behind
the equality of the trace of the ribbon structure with the trace of the pivot.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

namespace FDComod

namespace RForm

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [HopfAlgebra k A] {d : ℕ}
  (r : RForm k A) {c : Fin d → Fin d → A}

/-- The matrix of the Drinfeld form on a matrix of coefficients. -/
noncomputable def drinfeldMatrix (c : Fin d → Fin d → A) (a j : Fin d) : k :=
  ∑ i, r.form (HopfAlgebra.antipode k (c a i)) (c i j)

/-- The Drinfeld form intertwines a matrix of coefficients with its image under the square of the
antipode. -/
theorem sum_drinfeld_smul (hc : IsComatrix (k := k) c) (a l : Fin d) :
    ∑ j, r.drinfeldMatrix c a j • c j l =
      ∑ j, r.drinfeldMatrix c j l •
        HopfAlgebra.antipode k (HopfAlgebra.antipode k (c a j)) := by
  have key : ∀ m j : Fin d, r.drinfeldMatrix c m j • (1 : A) =
      ∑ p, ∑ s, r.drinfeldMatrix c p s • (c s j * HopfAlgebra.antipode k (c m p)) := by
    intro m j
    have h : ∀ i, ∑ p, ∑ s, r.form (HopfAlgebra.antipode k (c m p)) (c s j) •
        (HopfAlgebra.antipode k (c p i) * c i s) = ∑ p, ∑ s,
          r.form (HopfAlgebra.antipode k (c p i)) (c i s) •
            (c s j * HopfAlgebra.antipode k (c m p)) := fun i =>
      r.exchange_comatrix hc hc.transpose_antipode i j i m
    calc r.drinfeldMatrix c m j • (1 : A) = ∑ p, ∑ s,
          r.form (HopfAlgebra.antipode k (c m p)) (c s j) •
            ∑ i, HopfAlgebra.antipode k (c p i) * c i s := by
          simp only [hc.sum_antipode_mul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            if_true, drinfeldMatrix, Finset.sum_smul]
      _ = ∑ i, ∑ p, ∑ s, r.form (HopfAlgebra.antipode k (c p i)) (c i s) •
            (c s j * HopfAlgebra.antipode k (c m p)) := by
          simp only [← h, Finset.smul_sum]
          exact (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          simp only [drinfeldMatrix, Finset.sum_smul]
  have hS : ∀ p, ∑ j, HopfAlgebra.antipode k (c j p) *
      HopfAlgebra.antipode k (HopfAlgebra.antipode k (c a j)) = if a = p then 1 else 0 := by
    intro p
    simp only [← HopfAlgebra.antipode_mul_antidistrib, ← map_sum, hc.sum_antipode_mul]
    split_ifs
    · exact HopfAlgebra.antipode_one
    · exact map_zero _
  symm
  calc ∑ j, r.drinfeldMatrix c j l • HopfAlgebra.antipode k (HopfAlgebra.antipode k (c a j))
      = ∑ j, (r.drinfeldMatrix c j l • (1 : A)) *
          HopfAlgebra.antipode k (HopfAlgebra.antipode k (c a j)) := by
        simp only [smul_mul_assoc, one_mul]
    _ = ∑ p, ∑ s, r.drinfeldMatrix c p s • (c s l * ∑ j, HopfAlgebra.antipode k (c j p) *
          HopfAlgebra.antipode k (HopfAlgebra.antipode k (c a j))) := by
        simp only [key, Finset.sum_mul, smul_mul_assoc, mul_assoc, Finset.mul_sum,
          Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := by
        simp only [hS, mul_ite, mul_one, mul_zero, smul_ite, smul_zero]
        rw [Finset.sum_eq_single a (fun p _ hp => by simp [Ne.symm hp])
          (fun h => absurd (Finset.mem_univ a) h)]
        simp

variable (π : A →ₐ[k] k)
  (hπ : ∀ a, HopfAlgebra.antipode k (HopfAlgebra.antipode k (hitL a π.toLinearMap)) =
    hitR a π.toLinearMap)

include hπ

/-- The matrix of the Drinfeld form times that of the kink form of `π` is that of `π`. -/
theorem sum_drinfeld_mul_kinkForm (hc : IsComatrix (k := k) c) (a l : Fin d) :
    ∑ j, r.drinfeldMatrix c a j * r.kinkForm π (c j l) = π (c a l) := by
  have hT : ∀ j, r.kinkForm π (c j l) = ∑ u, π (c u l) *
      ∑ s, r.form (c j s) (HopfAlgebra.antipode k (HopfAlgebra.antipode k (c s u))) := by
    intro j
    rw [r.kinkForm_comatrix π hc]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := congrArg (r.form (c j s)) (sum_smul_comatrix π hπ hc s l)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    exact h
  have hV : ∀ u, ∑ j, ∑ s, r.drinfeldMatrix c a j *
      r.form (c j s) (HopfAlgebra.antipode k (HopfAlgebra.antipode k (c s u))) =
        if a = u then 1 else 0 := by
    intro u
    have hU : ∀ s, ∑ j, r.drinfeldMatrix c a j *
        r.form (c j s) (HopfAlgebra.antipode k (HopfAlgebra.antipode k (c s u))) =
        ∑ j, r.drinfeldMatrix c j s * r.form (c a j) (c s u) := by
      intro s
      have h := congrArg (fun x => r.form x
        (HopfAlgebra.antipode k (HopfAlgebra.antipode k (c s u)))) (r.sum_drinfeld_smul hc a s)
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
      refine h.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
      exact (r.form_antipode_antipode hc.transpose_antipode hc.transpose_antipode u s j a).trans
        (r.form_antipode_antipode hc hc s u a j)
    calc ∑ j, ∑ s, r.drinfeldMatrix c a j *
        r.form (c j s) (HopfAlgebra.antipode k (HopfAlgebra.antipode k (c s u)))
        = ∑ s, ∑ j, r.drinfeldMatrix c j s * r.form (c a j) (c s u) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => hU s
      _ = ∑ i, r.form (∑ j, c a j * HopfAlgebra.antipode k (c j i)) (c i u) := by
          simp only [map_sum, LinearMap.sum_apply, r.form_mul hc, drinfeldMatrix, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm) ?_
          exact Finset.sum_comm
      _ = _ := by
          simp only [hc.sum_mul_antipode]
          rw [Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi])
            (fun h => absurd (Finset.mem_univ a) h), if_pos rfl, r.form_one, hc.2]
  calc ∑ j, r.drinfeldMatrix c a j * r.kinkForm π (c j l)
      = ∑ u, π (c u l) * ∑ j, ∑ s, r.drinfeldMatrix c a j *
          r.form (c j s) (HopfAlgebra.antipode k (HopfAlgebra.antipode k (c s u))) := by
        simp only [hT, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
    _ = π (c a l) := by
        simp only [hV, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end RForm

end FDComod
