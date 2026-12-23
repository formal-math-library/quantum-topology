/-
The relative sign of square borders.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.BorderMatrices
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# Square borders

A border with as many unknowns as equations, over a map that is bijective without it, has the sign
of a determinant.  Two such borders with the same vectors are compared on solutions of the equations
with parameters, also if the map is not bijective.

## Main results

* `FloerAnalysis.Orientation.relSign_eq_sign_det`: the relative sign over a bijective map.
* `FloerAnalysis.Orientation.relSign_mul_sign_det_of_vectors`: the relative sign of two borders with
  the same vectors.
-/

open SingularInstanton SkeinCount

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- The relative sign of a border with as many unknowns as equations and of the border without
them, for a bijective map. -/
theorem relSign_eq_sign_det {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {N : ℕ}
    {ψ : Fin N → T} {Q : U → Fin N → ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    (h : Border.IsFraming (⟨N, N, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (h0 : (noBorder : Border U T).IsFraming D U0 T0 Q0) {w : Fin N → U} (hw : ∀ j, w j ∈ U0)
    (hwψ : ∀ j, D (w j) = ψ j) :
    relSign D (U0 : Set U) T0 Q0 ⟨N, N, ψ, Q, M⟩ noBorder =
      SignType.sign (M - Matrix.of fun i j => Q (w j) i).det := by
  have hu := h0.isUniquelySolvable_pad (μ := N) (ν := N) N (zero_add N).symm (zero_add N).symm
  have e1 : (noBorder : Border U T).padψ N = 0 := rfl
  have e2 : (noBorder : Border U T).padQ N = 0 := rfl
  have e3 : (noBorder : Border U T).padM N N = 1 := by
    ext i j
    simp [Border.padM, Border.m, Border.n, noBorder, Matrix.one_apply, Fin.ext_iff]
  have f1 : Border.padψ (U := U) ⟨N, N, ψ, Q, M⟩ N = ψ := funext fun i => dif_pos i.2
  have f2 : Border.padQ (T := T) ⟨N, N, ψ, Q, M⟩ N = Q :=
    funext fun u => funext fun i => dif_pos i.2
  have f3 : Border.padM (U := U) (T := T) ⟨N, N, ψ, Q, M⟩ N N = M :=
    Matrix.ext fun i j => (dif_pos i.2).trans (dif_pos j.2)
  have hψ (j) : ψ j ∈ T0 := h.1 j
  have hQ0 : Q 0 = 0 := by
    have h1 := h.2.2.2.1 0 0 U0.zero_mem
    rwa [zero_smul, zero_smul] at h1
  rw [relSign_eq hD h h0 (μ := N) (ν := N) (a := 0) (b := N) rfl rfl (zero_add N).symm
    (zero_add N).symm, f1, f2, f3]
  rw [e1, e2, e3] at hu ⊢
  have s1 (j : Fin N) : Border.solve D (U0 : Set U) (0 : Fin N → T) (0 : U → Fin N → ℝ) 1 (ψ j, 0) =
      (w j, 0) := by
    refine Border.solve_eq (hu.existsUnique _ (hψ j) _) ⟨hw j, ?_⟩
    simp [Border.extend, hwψ]
  have s2 (i : Fin N) : Border.solve D (U0 : Set U) (0 : Fin N → T) (0 : U → Fin N → ℝ) 1
      (0, Pi.single i 1) = (0, Pi.single i 1) := by
    refine Border.solve_eq (hu.existsUnique _ T0.zero_mem _) ⟨U0.zero_mem, ?_⟩
    have hD0 : D 0 = 0 := hD.map_zero
    rw [Border.extend, Matrix.one_mulVec]
    simp [hD0]
  have hm : Border.compMatrix D (U0 : Set U) ψ 0 Q 0 M 1 =
      Matrix.fromBlocks 1 1 (Matrix.of fun i j => Q (w j) i) M := by
    ext l k
    rcases l with l | l <;> rcases k with k | k <;>
      simp [Border.compMatrix, s1, s2, hQ0, Matrix.one_apply, Pi.single_apply]
  rw [hm, Matrix.det_fromBlocks_one₁₁, mul_one]

/-- Two borders with the same vectors and as many unknowns as equations are compared on solutions
of the equations with parameters. -/
theorem relSign_mul_sign_det_of_vectors {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {d : ℕ}
    {ψ : Fin d → T} {Q Q' : U → Fin d → ℝ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (h : Border.IsFraming (⟨d, d, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (h' : Border.IsFraming (⟨d, d, ψ, Q', M'⟩ : Border U T) D U0 T0 Q0) {ν : Fin d → U}
    {A : Matrix (Fin d) (Fin d) ℝ} (hν : ∀ j, ν j ∈ U0 ∧ D (ν j) + ∑ k, A k j • ψ k = 0)
    (h0 : ((Matrix.of fun k j => Q' (ν j) k) + M' * A).det ≠ 0) :
    relSign D (U0 : Set U) T0 Q0 ⟨d, d, ψ, Q, M⟩ ⟨d, d, ψ, Q', M'⟩ *
        (SignType.sign ((Matrix.of fun k j => Q' (ν j) k) + M' * A).det : ℤ) =
      SignType.sign ((Matrix.of fun k j => Q (ν j) k) + M * A).det := by
  have key (Q : U → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
      FurtherTheory.extendedDet (⟨d, d, ψ, Q, M⟩ : Border U T) ν (-A) 1 rfl *
        (Matrix.fromBlocks 0 1 (1 : Matrix (Fin d) (Fin d) ℝ) A).det =
          ((Matrix.of fun k j => Q (ν j) k) + M * A).det := by
    have e : FurtherTheory.extendedDet (⟨d, d, ψ, Q, M⟩ : Border U T) ν (-A) 1 rfl =
        (Matrix.fromBlocks (-A) 1 (Matrix.of fun k j => Q (ν j) k) M).det :=
      Matrix.det_submatrix_equiv_self finSumFinEquiv.symm _
    rw [e, ← Matrix.det_mul, Matrix.fromBlocks_multiply]
    simp
  have hψ (j) : ψ j = ∑ i, (1 : Matrix (Fin d) (Fin d) ℝ) i j • ψ i := by
    simp [Matrix.one_apply]
  rw [← key] at h0
  rw [← key, ← key, sign_mul, sign_mul, SignType.coe_mul, SignType.coe_mul, ← mul_assoc,
    FurtherTheory.relSign_mul_sign_extendedDet hD h h' (fun j => (hν j).1)
      (fun j => (eq_neg_of_add_eq_zero_left (hν j).2).trans (by simp)) hψ hψ rfl rfl
      (left_ne_zero_of_mul h0)]

end FloerAnalysis.Orientation
