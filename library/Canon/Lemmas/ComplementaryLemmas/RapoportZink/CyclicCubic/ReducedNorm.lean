import Canon.Lemmas.ComplementaryLemmas.RapoportZink.CyclicCubic.NormForm
import Canon.Lemmas.ComplementaryLemmas.RapoportZink.CyclicCubic.Quotient
import Canon.Lemmas.ComplementaryLemmas.RapoportZink.CyclicCubic.Reduction
import Canon.Lemmas.ComplementaryLemmas.RapoportZink.CyclicCubic.Split
import Canon.Lemmas.ComplementaryLemmas.RapoportZink.DeterminantForm
import Canon.Lemmas.ComplementaryLemmas.RapoportZink.ReducedNormForm

/-!
# Reduced norm and determinant for a division algebra of degree three

For the maximal order `O_D` of a division algebra of degree `3` over the `2`-adic numbers the
reduced norm is the determinant in a representation over the unramified cubic extension `O[θ]`.
There are quotients of `k ⊗ O_D` of dimension `3` that are stable under `O_D`, but on which the
determinant of `θ` is not its reduced norm.
-/

open Polynomial TensorProduct

noncomputable section

universe u

namespace ComplementaryLemmas.CyclicCubic

variable {O : Type*} [CommRing O]

section Point

variable {A : Type u} [CommRing A] [Algebra O A] (ι : CubicRing O →ₐ[O] A)

/-- The last column of the matrix of an element. -/
def lastColumn : CyclicOrder O →ₗ[O] (Fin 3 → A) where
  toFun x i := CyclicOrder.matrixOf ι x i 2
  map_add' x y := by
    rw [CyclicOrder.matrixOf_add]
    rfl
  map_smul' r x := by
    rw [CyclicOrder.matrixOf_smul]
    rfl

theorem lastColumn_mul (d x : CyclicOrder O) :
    lastColumn ι (d * x) = (CyclicOrder.matrixOf ι d).mulVec (lastColumn ι x) := by
  change (fun i => CyclicOrder.matrixOf ι (d * x) i 2) = _
  rw [CyclicOrder.matrixOf_mul]
  rfl

theorem lastColumn_surjective : Function.Surjective ((lastColumn ι).liftBaseChange A) := by
  intro y
  refine ⟨y 0 ⊗ₜ ⟨0, 0, 1⟩ + y 1 ⊗ₜ CyclicOrder.uniformizer O + y 2 ⊗ₜ 1, ?_⟩
  simp only [map_add, LinearMap.liftBaseChange_tmul]
  funext i
  fin_cases i
  · change y 0 * ι 1 + y 1 * ι 0 + y 2 * ι 0 = y 0
    rw [map_one, map_zero]
    ring
  · change y 0 * ι (rotate 0) + y 1 * ι (rotate 1) + y 2 * ι (rotate 0) = y 1
    rw [map_one, map_one, map_zero, map_zero]
    ring
  · change y 0 * ι (rotate (rotate 0)) + y 1 * ι (rotate (rotate 0)) +
      y 2 * ι (rotate (rotate 1)) = y 2
    rw [map_one, map_one, map_one, map_zero, map_zero, map_zero]
    ring

end Point

variable [IsDomain O] [CharZero O]

omit [CharZero O] in
theorem exists_root_closure :
    ∃ s : AlgebraicClosure (FractionRing O), s ^ 3 + s ^ 2 - 2 * s - 1 = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (cubic (AlgebraicClosure (FractionRing O))) (by
    rw [degree_eq_natDegree monic_cubic.ne_zero, natDegree_cubic]
    norm_num)
  exact ⟨s, by simpa [cubic] using hs⟩

/-- The determinant in the representation over `O[θ]` is the reduced norm. -/
theorem isReducedNormForm {m : ℕ} {b : Fin m → CyclicOrder O} {P : MvPolynomial (Fin m) O}
    (h : P.map (algebraMap O (CubicRing O)) = normForm b) : IsReducedNormForm O 3 b P := by
  have : CharZero (AlgebraicClosure (FractionRing O)) := by
    have := IsFractionRing.charZero_of_isFractionRing O (K := FractionRing O)
    exact charZero_of_injective_algebraMap (algebraMap (FractionRing O) _).injective
  obtain ⟨s, hs⟩ := exists_root_closure (O := O)
  refine ⟨splitEquiv s hs two_ne_zero (by norm_num), ?_⟩
  rw [← (evalAt s hs).comp_algebraMap, ← MvPolynomial.map_map, h]
  have hb (i : Fin m) : splitEquiv s hs two_ne_zero (by norm_num) (1 ⊗ₜ b i) =
      CyclicOrder.matrixOf (evalAt s hs) (b i) :=
    (splitHom_tmul s hs 1 (b i)).trans (one_smul _ _)
  simp only [hb]
  exact map_normForm b _

/-- The reduced norm of the element `θ` is `1`. -/
theorem isReducedNormForm_theta :
    IsReducedNormForm O 3 (fun _ : Fin 1 => CyclicOrder.ofCubic (theta O))
      (MvPolynomial.X 0 ^ 3) := by
  have h : (CyclicOrder.matrixOf (AlgHom.id O _) (CyclicOrder.ofCubic (theta O))).det = 1 := by
    rw [CyclicOrder.matrixOf, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val, CyclicOrder.ofCubic_a, CyclicOrder.ofCubic_b,
      CyclicOrder.ofCubic_c, AlgHom.id_apply, rotate_theta, map_zero, map_sub, map_pow, map_ofNat]
    linear_combination (theta O ^ 4 - theta O ^ 3 - 3 * theta O ^ 2 + 2 * theta O + 1) *
      theta_eq (O := O)
  refine isReducedNormForm ?_
  rw [normForm, Fin.sum_univ_one, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h,
    map_one, mul_one, map_pow, MvPolynomial.map_X, Fintype.card_fin]

section Stable

variable {k : Type u} [Field k] [Algebra O k] (t : k) (ht : t ^ 3 + t ^ 2 - 2 * t - 1 = 0)
  [CharP k 2]

omit [IsDomain O] [CharZero O] in
/-- On the quotient by `stableKernel` the determinant of the element `θ` is not `1`. -/
theorem not_hasDeterminantForm_X_pow : ¬ HasDeterminantForm 3
    (fun _ : Fin 1 => (stableKernel (O := O) t ht).toSubmodule.mapQ
      (stableKernel (O := O) t ht).toSubmodule
        (LinearMap.mulLeft k (1 ⊗ₜ CyclicOrder.ofCubic (theta O)))
          fun x hx => mul_mem_stableKernel t ht (1 ⊗ₜ CyclicOrder.ofCubic (theta O)) x hx)
            (MvPolynomial.X 0 ^ 3) := by
  intro h
  have h1 := ((MatrixQuotient.hasDeterminantForm_iff (quotientMap_mul (O := O) t ht)
    (quotientMap_surjective t ht) (fun _ : Fin 1 => CyclicOrder.ofCubic (theta O))
      _).1 h).det_eq_eval fun _ => 1
  rw [Fin.sum_univ_one, one_smul, actMatrix, Matrix.det_fin_three] at h1
  simp only [Matrix.of_apply, Matrix.cons_val, CyclicOrder.ofCubic_a, CyclicOrder.ofCubic_b,
    evalAt_rotate_rotate_theta, evalAt_theta, map_zero, map_pow, MvPolynomial.eval_X, one_pow,
    mul_zero, zero_mul, sub_zero, add_zero] at h1
  refine one_ne_zero (α := k) ?_
  linear_combination (1 + t + t ^ 2) * h1 + (t + t ^ 2 + t ^ 3 + t ^ 6 + t ^ 8) * ht +
    (1 + t + 2 * t ^ 2 + t ^ 3 - t ^ 5 + t ^ 7 - t ^ 10 - t ^ 11) * two_eq_zero (k := k)

end Stable

end ComplementaryLemmas.CyclicCubic
