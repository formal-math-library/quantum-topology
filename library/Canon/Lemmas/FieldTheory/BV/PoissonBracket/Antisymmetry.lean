/-
The bracket of observables with smooth first derivative is antisymmetric.
-/
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Basic
import Canon.Lemmas.FieldTheory.BV.PermSum

/-!
# Antisymmetry of the bracket

When both observables have smooth first derivatives one term of the bracket is the integral of
the tensor product of the two derivatives against the inverse of the pairing.  That is symmetric,
so exchanging the observables costs the sign of their shifted degrees.

## Main results

* `BVTheory.tensor_degreeTwist`: a twist on a tensor product of functionals.
* `BVTheory.LInfinityTheory.poissonBracket_comm`: the antisymmetry.
* `BVTheory.LInfinityTheory.poissonBracket_eq_zero_of_disjoint`: observables on disjoint sets.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ}

/-- Exchanging two blocks twice gives back the array. -/
theorem reindex_flipPerm_flipPerm (s : Kernel E (k + l)) :
    reindex (flipPerm l k) (castKernel (Nat.add_comm l k)
      (reindex (flipPerm k l) (castKernel (Nat.add_comm k l) s))) = s := by
  funext x α
  rw [← Fin.append_castAdd_natAdd (f := x), ← Fin.append_castAdd_natAdd (f := α),
    reindex_flipPerm_apply, reindex_flipPerm_apply, ← mul_assoc, neg_one_zpow_mul]
  rw [neg_one_zpow_congr (b := 0) (by
    push_cast
    generalize (E.wordDegree _ : ZMod 2) = a
    generalize (E.wordDegree _ : ZMod 2) = b
    revert a b
    decide), zpow_zero, one_mul]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **A twist on a tensor product of functionals** multiplies by the sign of passing both. -/
theorem tensor_degreeTwist {F : Functional E k} {G : Functional E l} {f g : ℤ} (d : ℤ)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hFf : IsOfDegree F f)
    (hG : IsDistribution G) (hGc : IsCompact (distSupport G)) (hGg : IsOfDegree G g)
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    tensor F G (degreeTwist d s) = (-1 : ℝ) ^ (d * (f + g)) * tensor F G s := by
  have hv := isSmoothKernel_apply_tensorSlice hG hGc hs
  rw [tensor_apply, tensor_apply, ← hF.map_smul _ _ ((isAdmissible_iff hFc).2 hv)]
  refine hFf.apply_congr hF hFc (isSmoothKernel_apply_tensorSlice hG hGc (hs.degreeTwist d))
    (hv.const_smul _) fun x α hα => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hG.map_smul _ _ ((isAdmissible_iff hGc).2 (hs.tensorSlice _ _))]
  refine hGg.apply_congr hG hGc ((hs.degreeTwist d).tensorSlice _ _)
    ((hs.tensorSlice _ _).const_smul _) fun y β hβ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, tensorSlice, degreeTwist, wordDegree_append]
  rw [show (-1 : ℝ) ^ (d * (E.wordDegree α + E.wordDegree β)) = (-1 : ℝ) ^ (d * (f + g)) from
    neg_one_zpow_congr (by
      rw [show E.wordDegree α = -f by omega, show E.wordDegree β = -g by omega]
      push_cast
      generalize (d : ZMod 2) = a
      generalize (f : ZMod 2) = b
      generalize (g : ZMod 2) = c
      revert a b c
      decide)]
  ring

variable [MeasurableSpace M] [BorelSpace M]

namespace LInfinityTheory

variable {T : LInfinityTheory n M} {U V : Set M} {p q : ℤ} {A B : Jet T.bundle}

/-- **One term of the bracket as an integral over the point of the pairing.** -/
theorem apply_applyFirst_hamiltonianField (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B)
    (hB2 : HasSmoothFirstDerivative T.density B) {s : Kernel T.bundle (k + l)}
    (hs : IsSmoothKernel s) :
    B (1 + l) (applyFirst (T.hamiltonianField p A k) s) =
      ∫ z, ∑ c', ∑ c, -((-1 : ℝ) ^ (p * T.bundle.degree c) * T.coevaluation z c c') *
        tensor (firstDerivative T.density (B (1 + l)) z c')
          (firstDerivative T.density (A (1 + k)) z c)
          (reindex (flipPerm k l) (castKernel (Nat.add_comm k l) s)) ∂T.density := by
  obtain ⟨C, -, hC, hBC⟩ := hB.hasCompactSupportIn (1 + l)
  obtain ⟨D, -, hD, hAD⟩ := hA.hasCompactSupportIn (1 + k)
  have hdB := isFirstDerivative_firstDerivative hB2 l
  have hdA := isFirstDerivative_firstDerivative hA2 k
  have hX := (isInsertion_hamiltonianField hA hA2 k).isSmoothKernel_applyFirst hs
  rw [hdB.apply_eq_of_isSmoothKernel hC hBC T.isSmoothPositiveDensity (hB.isDistribution _) hX]
  refine integral_congr_ae (.of_forall fun z => Finset.sum_congr rfl fun c' _ => ?_)
  have hW : ∀ c, IsSmoothKernel (fun y γ => firstDerivative T.density (A (1 + k)) z c fun x α =>
      s (Fin.append x y) (Fin.append α γ) : Kernel T.bundle l) := fun c =>
    contMDiff_pi_space.2 fun γ => ((hdA.isDistribution z c).contMDiff_apply_family
      (hdA.isCompact_distSupport hD hAD T.isSmoothPositiveDensity (hA.isDistribution _) z c)
      (m := 0) (fun _ y x α => s (Fin.append x y) (Fin.append α γ))
      (contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hs _).comp (contMDiff_append.comp
        (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  have heq : BVTheory.sliceFirst z c' (applyFirst (T.hamiltonianField p A k) s) =
      ∑ c, (-((-1 : ℝ) ^ (p * T.bundle.degree c) * T.coevaluation z c c')) •
        fun y γ => firstDerivative T.density (A (1 + k)) z c fun x α =>
          s (Fin.append x y) (Fin.append α γ) := by
    funext y γ
    have hy : Fin.append ![z] y ∘ Fin.natAdd 1 = y := funext fun i => Fin.append_right ![z] y i
    have hγ : Fin.append ![c'] γ ∘ Fin.natAdd 1 = γ := funext fun i => Fin.append_right ![c'] γ i
    simp only [BVTheory.sliceFirst, applyFirst_eq, hy, hγ, Fin.append_left, Matrix.cons_val_zero,
      hamiltonianField, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, mul_assoc]
    rfl
  have hBd := hdB.isDistribution z c'
  have hBc := hdB.isCompact_distSupport hC hBC T.isSmoothPositiveDensity (hB.isDistribution _) z c'
  rw [heq, hBd.map_sum hBc _ fun c _ => (hW c).const_smul _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hBd.map_smul _ _ ((isAdmissible_iff hBc).2 (hW c)), tensor_flipPerm]

/-- **One term of the bracket with the observables exchanged.** -/
theorem apply_hamiltonianField_comm (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B)
    (hB2 : HasSmoothFirstDerivative T.density B) {s : Kernel T.bundle (k + l)}
    (hs : IsSmoothKernel s) :
    B (1 + l) (applyFirst (T.hamiltonianField p A k) (degreeTwist (p + 1) s)) =
      -((-1 : ℝ) ^ ((p + 1) * (q + 1)) * A (1 + k) (applyFirst (T.hamiltonianField q B l)
        (degreeTwist (q + 1) (reindex (flipPerm k l) (castKernel (Nat.add_comm k l) s))))) := by
  rw [apply_applyFirst_hamiltonianField hA hA2 hB hB2 (hs.degreeTwist _),
    apply_applyFirst_hamiltonianField hB hB2 hA hA2
      (((hs.castKernel _).reindex _).degreeTwist _),
    ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [T.coevaluation_swap z c c']
  by_cases hc : T.bundle.degree c + T.bundle.degree c' = 1
  swap
  · simp [T.coevaluation_eq_zero z hc]
  obtain ⟨hF, hFc, -, hFd⟩ := (isFirstDerivative_firstDerivative hA2 k).mem_observableTerms
    T.isSmoothPositiveDensity (hA.coeff (1 + k)) z c
  obtain ⟨hG, hGc, -, hGd⟩ := (isFirstDerivative_firstDerivative hB2 l).mem_observableTerms
    T.isSmoothPositiveDensity (hB.coeff (1 + l)) z c'
  simp only [← degreeTwist_castKernel, ← degreeTwist_reindex, reindex_flipPerm_flipPerm]
  rw [tensor_degreeTwist (p + 1) hG hGc.isCompact_distSupport hGd hF hFc.isCompact_distSupport hFd
      ((hs.castKernel _).reindex _),
    tensor_comm hFd hGd hF hFc.isCompact_distSupport hG hGc.isCompact_distSupport hs,
    tensor_degreeTwist (q + 1) hF hFc.isCompact_distSupport hFd hG hGc.isCompact_distSupport hGd
      hs]
  have key : (-1 : ℝ) ^ (p * T.bundle.degree c) *
      (-1 : ℝ) ^ ((p + 1) * (q + T.bundle.degree c' + (p + T.bundle.degree c))) *
        (-1 : ℝ) ^ ((p + T.bundle.degree c) * (q + T.bundle.degree c')) =
      -((-1 : ℝ) ^ ((p + 1) * (q + 1)) * (-1 : ℝ) ^ (q * T.bundle.degree c') *
        (-1 : ℝ) ^ ((q + 1) * (p + T.bundle.degree c + (q + T.bundle.degree c')))) := by
    rw [← neg_one_mul ((-1 : ℝ) ^ ((p + 1) * (q + 1)) * _ * _)]
    nth_rw 4 [← zpow_one (-1 : ℝ)]
    simp only [neg_one_zpow_mul]
    refine neg_one_zpow_congr ?_
    rw [show T.bundle.degree c' = 1 - T.bundle.degree c by omega]
    push_cast
    generalize (p : ZMod 2) = i
    generalize (q : ZMod 2) = j
    generalize (T.bundle.degree c : ZMod 2) = d
    revert i j d
    decide
  linear_combination -(T.coevaluation z c c' * tensor (firstDerivative T.density (A (1 + k)) z c)
    (firstDerivative T.density (B (1 + l)) z c') s) * key

/-- **The bracket is antisymmetric for the shifted degrees.** -/
theorem poissonBracket_comm (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B)
    (hB2 : HasSmoothFirstDerivative T.density B) :
    T.poissonBracket A B = -(((p + 1) * (q + 1)).negOnePow • T.poissonBracket B A) := by
  funext m w
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow ℝ]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [poissonBracket_eq_coderivation hA hA2 hB, poissonBracket_eq_coderivation hB hB2 hA]
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, onSmooth_of_not _ hw]
  rw [coderivation_apply _ _ hw, coderivation_apply _ _ hw, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv ((Equiv.prodComm ℕ ℕ).subtypeEquiv fun r => by
    simp [Finset.mem_antidiagonal, add_comm]) _ _ fun r => ?_
  obtain ⟨⟨k, l⟩, hr⟩ := r
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hr
  show ∑ π ∈ shuffles k l, B (1 + l) (coderivationArray (p + 1) _ rfl π w) =
    -((-1 : ℝ) ^ ((p + 1) * (q + 1)) * ∑ π ∈ shuffles l k,
      A (1 + k) (coderivationArray (q + 1) _ (Nat.add_comm l k) π w))
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv ((finCongr (Nat.add_comm k l)).permCongr.trans
    (Equiv.mulLeft (flipPerm k l))) (fun π => ?_) fun π _ => ?_
  · rw [Equiv.trans_apply, Equiv.coe_mulLeft, flipPerm_mul_mem_shuffles_iff]
  · simp only [Equiv.trans_apply, Equiv.coe_mulLeft, coderivationArray, castKernel_rfl,
      ← degreeTwist_reindex, ← degreeTwist_castKernel]
    rw [apply_hamiltonianField_comm hA hA2 hB hB2 (hw.reindex π), ← reindex_castKernel,
      reindex_reindex]
    rfl

/-- **The bracket of observables with smooth first derivatives on disjoint sets vanishes.** -/
theorem poissonBracket_eq_zero_of_disjoint (hUV : Disjoint U V)
    (hA : IsClassicalObservable U p A) (hA2 : HasSmoothFirstDerivative T.density A)
    (hB : IsClassicalObservable V q B) (hB2 : HasSmoothFirstDerivative T.density B) :
    T.poissonBracket A B = 0 := by
  funext m w
  rw [poissonBracket_eq_coderivation hA hA2 hB]
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, onSmooth_of_not _ hw]
  rw [coderivation_apply _ _ hw]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun π _ => ?_
  rw [coderivationArray, apply_applyFirst_hamiltonianField hA hA2 hB hB2
    (((hw.degreeTwist _).castKernel _).reindex π)]
  obtain ⟨C, hCU, hC, hAC⟩ := hA.hasCompactSupportIn (1 + r.1.1)
  obtain ⟨D, hDV, hD, hBD⟩ := hB.hasCompactSupportIn (1 + r.1.2)
  have hdA := isFirstDerivative_firstDerivative hA2 r.1.1
  have hdB := isFirstDerivative_firstDerivative hB2 r.1.2
  refine integral_eq_zero_of_ae (.of_forall fun z => Finset.sum_eq_zero fun c' _ =>
    Finset.sum_eq_zero fun c _ => ?_)
  by_cases hz : z ∈ C
  · rw [hdB.eq_zero_of_notMem hD hBD T.isSmoothPositiveDensity (hB.isDistribution _)
      (fun h => disjoint_left.1 hUV (hCU hz) (hDV h)) c', tensor_apply]
    simp
  · rw [hdA.eq_zero_of_notMem hC hAC T.isSmoothPositiveDensity (hA.isDistribution _) hz c,
      tensor_apply]
    simp only [Pi.zero_apply]
    rw [show (fun _ _ => (0 : ℝ) : Kernel T.bundle r.1.2) = 0 from rfl,
      (hdB.isDistribution z c').map_zero, mul_zero]

end LInfinityTheory

end BVTheory
