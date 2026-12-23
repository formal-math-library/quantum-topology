/-
The Jacobi identity for the bracket.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Compose
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Derivative

/-!
# The Jacobi identity

The Hamiltonian field of the bracket of two observables with smooth first derivatives is the
commutator of their Hamiltonian fields, by the formula for the first derivative of the bracket.
So the bracket with it is the commutator of the two brackets, on every observable.

## Main results

* `BVTheory.LInfinityTheory.hamiltonianField_poissonBracket`: the field of a bracket.
* `BVTheory.LInfinityTheory.poissonBracket_jacobi`: the Jacobi identity.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ}

/-- A functional of degree `g` on a twisted array. -/
theorem IsOfDegree.apply_degreeTwist {F : Functional E k} {g : ℤ} (hd : IsOfDegree F g) (d : ℤ)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) {s : Kernel E k}
    (hs : IsSmoothKernel s) : F (degreeTwist d s) = (-1 : ℝ) ^ (d * g) * F s := by
  rw [← hF.map_smul _ _ ((isAdmissible_iff hFc).2 hs)]
  refine hd.apply_congr hF hFc (hs.degreeTwist d) (hs.const_smul _) fun x α hα => ?_
  simp only [Pi.smul_apply, smul_eq_mul, degreeTwist]
  rw [show E.wordDegree α = -g by omega, mul_neg, zpow_neg, ← inv_zpow]
  norm_num

variable [MeasurableSpace M] [BorelSpace M]

namespace LInfinityTheory

variable {T : LInfinityTheory n M} {U V W : Set M} {p q r : ℤ} {A B C : Jet T.bundle}
  (hA : IsClassicalObservable U p A) (hA2 : HasSmoothFirstDerivative T.density A)
  (hB : IsClassicalObservable V q B) (hB2 : HasSmoothFirstDerivative T.density B)
include hA hA2 hB hB2

/-- **The bracket with a derivative through the inner field, without twist.** -/
theorem poissonBracket_derivativeJet_apply {m : ℕ} (z : M) (c : Fin T.bundle.size)
    {v : Kernel T.bundle m} (hv : IsSmoothKernel v) :
    T.poissonBracket A (derivativeJet T.density B z c) m v =
      (-1 : ℝ) ^ ((p + 1) * (1 + q + T.bundle.degree c)) * ∑ r : antidiagonal m,
        ∑ π ∈ shuffles r.1.1 r.1.2, firstDerivative T.density (B (1 + (1 + r.1.2))) z c
          (applyFirst (T.hamiltonianField p A r.1.1)
            (reindex π (castKernel (Finset.mem_antidiagonal.mp r.2).symm v))) := by
  have hY := derivativeJet_mem T.isSmoothPositiveDensity hB hB2 z c
  rw [poissonBracket_eq_coderivation hA hA2 hY, coderivation_apply _ _ hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  obtain ⟨hG, hGc, -, hGd⟩ := hY.coeff (1 + r.1.2)
  have hH := isInsertion_hamiltonianField hA hA2 r.1.1
  set u := reindex π (castKernel (Finset.mem_antidiagonal.mp r.2).symm v)
  have hu : IsSmoothKernel u := (hv.castKernel _).reindex π
  have hX := hH.isSmoothKernel_applyFirst hu
  have hXe := hH.isSmoothKernel_applyFirst (hu.degreeTwist (p + 1))
  have e : applyFirst (T.hamiltonianField p A r.1.1) (degreeTwist (p + 1) u) =
      (-1 : ℝ) ^ ((p + 1) * (p + 1)) •
        degreeTwist (p + 1) (applyFirst (T.hamiltonianField p A r.1.1) u) := by
    rw [hH.degreeTwist_applyFirst (p + 1) hu, smul_smul, neg_one_zpow_mul_self, one_smul]
  rw [coderivationArray, ← degreeTwist_castKernel, ← degreeTwist_reindex, e,
    hG.map_smul _ _ ((isAdmissible_iff hGc.isCompact_distSupport).2 (hX.degreeTwist _)),
    hGd.apply_degreeTwist _ hG hGc.isCompact_distSupport hX, ← mul_assoc, neg_one_zpow_mul]
  refine congrArg (· * _) (neg_one_zpow_congr ?_)
  push_cast
  generalize (p : ZMod 2) = i
  generalize (q : ZMod 2) = j
  generalize (T.bundle.degree c : ZMod 2) = d
  revert i j d
  decide

/-- **The Hamiltonian field of a bracket is the commutator of the fields.** -/
theorem hamiltonianField_poissonBracket (m : ℕ) {v : Kernel T.bundle m} (hv : IsSmoothKernel v) :
    T.hamiltonianField (p + q + 1) (T.poissonBracket A B) m v =
      (-1 : ℝ) ^ ((p + 1) * (q + 1)) •
          compositeFamily (T.hamiltonianField q B) (T.hamiltonianField p A) m v -
        compositeFamily (T.hamiltonianField p A) (T.hamiltonianField q B) m v := by
  obtain ⟨hF, ⟨D, -, hD, hFD⟩, -, -⟩ := (poissonBracket_mem hA hA2 hB).coeff (1 + m)
  have hδ := (isFirstDerivative_poissonBracket hA hA2 hB hB2 m).firstDerivative_eq hD hFD
    T.isSmoothPositiveDensity hF
  funext z c'
  simp only [hamiltonianField, hδ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    compositeFamily, Finset.sum_apply,
    poissonBracket_derivativeJet_apply hA hA2 hB hB2 z _ hv,
    poissonBracket_derivativeJet_apply hB hB2 hA hA2 z _ hv, mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [mul_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have k₁ : (-1 : ℝ) ^ ((p + q + 1) * T.bundle.degree c) *
      (-1 : ℝ) ^ ((p + 1) * (1 + q + T.bundle.degree c)) =
      (-1 : ℝ) ^ ((p + 1) * (q + 1)) * (-1 : ℝ) ^ (q * T.bundle.degree c) := by
    simp only [neg_one_zpow_mul]
    refine neg_one_zpow_congr ?_
    push_cast
    generalize (p : ZMod 2) = i
    generalize (q : ZMod 2) = j
    generalize (T.bundle.degree c : ZMod 2) = d
    revert i j d
    decide
  have k₂ : (-1 : ℝ) ^ ((p + q + 1) * T.bundle.degree c) * (-1 : ℝ) ^ ((p + 1) * (q + 1)) *
      (-1 : ℝ) ^ ((q + 1) * (1 + p + T.bundle.degree c)) =
      (-1 : ℝ) ^ (p * T.bundle.degree c) := by
    simp only [neg_one_zpow_mul]
    refine neg_one_zpow_congr ?_
    push_cast
    generalize (p : ZMod 2) = i
    generalize (q : ZMod 2) = j
    generalize (T.bundle.degree c : ZMod 2) = d
    revert i j d
    decide
  linear_combination
    -(T.coevaluation z c c' * firstDerivative T.density (B (1 + (1 + r.1.2))) z c
      (applyFirst (T.hamiltonianField p A r.1.1)
        (reindex π (castKernel (Finset.mem_antidiagonal.mp r.2).symm v)))) * k₁ +
    (T.coevaluation z c c' * firstDerivative T.density (A (1 + (1 + r.1.2))) z c
      (applyFirst (T.hamiltonianField q B r.1.1)
        (reindex π (castKernel (Finset.mem_antidiagonal.mp r.2).symm v)))) * k₂

omit hA hA2 hB hB2 in
/-- **The Jacobi identity.** -/
theorem poissonBracket_jacobi (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B)
    (hB2 : HasSmoothFirstDerivative T.density B) (hC : IsClassicalObservable W r C) :
    T.poissonBracket A (T.poissonBracket B C) = T.poissonBracket (T.poissonBracket A B) C +
      ((p + 1) * (q + 1)).negOnePow • T.poissonBracket B (T.poissonBracket A C) := by
  have hAB := poissonBracket_mem hA hA2 hB
  have hAB2 := hasSmoothFirstDerivative_poissonBracket hA hA2 hB hB2
  have hR : ∀ k, IsInsertion (q + 1 + (p + 1))
      (T.hamiltonianField (p + q + 1) (T.poissonBracket A B) k) := fun k => by
    rw [show q + 1 + (p + 1) = p + q + 1 + 1 by ring]
    exact isInsertion_hamiltonianField hAB hAB2 k
  have hsupp : ∀ {X : Jet T.bundle} {d : ℤ} {S : Set M}, S ⊆ U ∪ V ∪ W →
      IsClassicalObservable S d X → HasSmoothFirstDerivative T.density X → ∀ k,
      ∃ K ⊆ U ∪ V ∪ W, IsCompact K ∧ ∀ z c, distSupport
        (evalFunctional (T.hamiltonianField d X k) z c) ⊆ univ.pi fun _ => insert z K := by
    intro X d S hS hX hX2 k
    obtain ⟨K, hK, h⟩ := exists_compact_hamiltonianField hX hX2 k
    exact ⟨K, hK.trans hS, h⟩
  have hC' : IsClassicalObservable (U ∪ V ∪ W) r C := isClassicalObservable_of_coeff fun j =>
    observableTerms_mono subset_union_right (hC.coeff j)
  have h := coderivation_commutator (isInsertion_hamiltonianField hB hB2)
    (isInsertion_hamiltonianField hA hA2)
    (hsupp (subset_union_right.trans subset_union_left) hB hB2)
    (hsupp (subset_union_left.trans subset_union_left) hA hA2) hR
    (fun m v hv => by
      rw [hamiltonianField_poissonBracket hA hA2 hB hB2 m hv, mul_comm (q + 1)]) hC'
  rw [poissonBracket_eq_coderivation hA hA2 (poissonBracket_mem hB hB2 hC),
    poissonBracket_eq_coderivation hB hB2 hC,
    poissonBracket_eq_coderivation hB hB2 (poissonBracket_mem hA hA2 hC),
    poissonBracket_eq_coderivation hA hA2 hC,
    poissonBracket_eq_coderivation hAB hAB2 hC, show p + q + 1 + 1 = q + 1 + (p + 1) by ring,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow ℝ, ← h, mul_comm (q + 1)]
  abel

end LInfinityTheory

end BVTheory
