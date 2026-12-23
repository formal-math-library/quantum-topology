/-
The derivations at the special scales of the theory of a weighted algebra.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Flat
import Canon.Lemmas.FieldTheory.BV.SlotPermutation
import Canon.Lemmas.FieldTheory.BV.Translation.Generator
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Compatible

/-!
# Derivations at a special scale

The derivations at the scale of radius `r` are proper maps of degree minus one that anticommute, and
their commutators with the differential are the translations up to the bracket with the mean of a
constant.

## Main results

* `BVTheory.WeightedAlgebra.TranslationGhosts.isOddFieldMap_scaleOp`: the degree.
* `BVTheory.WeightedAlgebra.TranslationGhosts.scaleOp_differential`: the commutator with the
  differential.
* `BVTheory.WeightedAlgebra.TranslationGhosts.IsCompatible.scaleOp_scaleOp`: they anticommute.
-/

open scoped Manifold ContDiff Matrix Topology
open FurtherTheory.BVExamples Set

noncomputable section

namespace BVTheory.WeightedAlgebra

/-- The multiplications with an element of degree zero and with another element commute. -/
theorem mulMatrix_comm {n : ℕ} (A : WeightedAlgebra n) {v : Fin A.size → ℝ}
    (hv : ∀ b, v b ≠ 0 → A.degree b = 0) (w : Fin A.size → ℝ) :
    (.of fun a c => ∑ b, v b * A.mul b c a) * (.of fun a c => ∑ b, w b * A.mul b c a) =
      (.of fun a c => ∑ b, w b * A.mul b c a) *
        (.of fun a c => ∑ b, v b * A.mul b c a : Matrix (Fin A.size) (Fin A.size) ℝ) := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul_sum]
  have h (b d) : v b * ∑ e, A.mul d c e * A.mul b e a = v b * ∑ e, A.mul b c e * A.mul d e a := by
    by_cases hb : v b = 0
    · rw [hb, zero_mul, zero_mul]
    · rw [← A.mul_assoc b d c a, ← A.mul_assoc d b c a]
      simp only [A.mul_swap b d, hv b hb, zero_mul, zpow_zero, _root_.one_mul]
  calc _ = ∑ b, ∑ d, w d * (v b * ∑ e, A.mul d c e * A.mul b e a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ = ∑ b, ∑ d, w d * (v b * ∑ e, A.mul b c e * A.mul d e a) := by simp only [h]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Eq.trans ?_ Finset.sum_comm.symm
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring

namespace TranslationGhosts

variable {n : ℕ} {A : WeightedAlgebra (n + 1)} (G : A.TranslationGhosts) (i j : Fin (n + 1))

theorem ghostMatrix_mul_genMatrix :
    G.ghostMatrix i * A.genMatrix j = A.genMatrix j * G.ghostMatrix i :=
  A.mulMatrix_comm (G.degree_ghost i) _

/-- **The derivations and the differential**, as matrices. -/
theorem matrix_genMatrix : G.matrix i * A.genMatrix j + A.genMatrix j * G.matrix i =
    (if j = 0 then G.ghostMatrix i else 0) - if i = j then 1 else 0 := by
  ext a c
  have h := G.matrix_linearConst i j a c
  have h3 : ∑ b, A.parity b * A.mul b c a * -(A.weight b * -G.ghost i b) =
      -∑ b, G.ghost i b * A.mul b c a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : G.ghost i b = 0
    · simp [hb]
    · rw [parity, G.degree_ghost i b hb, G.weight_ghost i b hb]
      ring
  rw [h3, Finset.sum_add_distrib] at h
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sub_apply]
  refine (eq_sub_of_add_eq h).trans ?_
  have h4 : (if i = j ∧ a = c then (1 : ℝ) else 0) =
      (if i = j then (1 : Matrix (Fin A.size) (Fin A.size) ℝ) else 0) a c := by
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have h5 : (if j = 0 then -∑ b, G.ghost i b * A.mul b c a else 0) =
      -(if j = 0 then G.ghostMatrix i else 0) a c := by
    by_cases hj : j = 0 <;> simp [hj, ghostMatrix]
  rw [h4, h5]
  ring

/-- The bracket with minus a constant as a composite. -/
theorem ghostOp_eq : G.ghostOp i =
    (matrixOp (-G.ghostMatrix i) ∘ partialDeriv 0 : FieldOp A.fields) :=
  funext fun _ => funext fun _ => (Matrix.neg_mulVec _ _).symm

/-- The bracket with a constant is a differential operator of degree zero. -/
theorem isFieldOperator_ghostOp : IsFieldOperator 0 (G.ghostOp i) := by
  have hG : IsFieldOperator 0 (matrixOp (-G.ghostMatrix i) : FieldOp A.fields) :=
    isFieldOperator_matrixOp fun a c h => by
      refine neg_eq_zero.2 ((Matrix.of_apply _ _ _).trans (Finset.sum_eq_zero fun b _ => ?_))
      by_contra h0
      have h1 := A.degree_mul b c a (right_ne_zero_of_mul h0)
      have h2 := G.degree_ghost i b (left_ne_zero_of_mul h0)
      omega
  exact G.ghostOp_eq i ▸ hG.comp_op (isFieldOperator_partialDeriv (fun _ => rfl) 0)

/-- The potentials over balls have degree zero. -/
theorem isHomogeneousFieldMap_ballPotential (r : ℝ) :
    IsHomogeneousFieldMap 0 (ballPotential r : FieldOp A.fields) := fun u hu a x h => by
  have h0 := clm_ballPotential (contMDiff_iff_contDiff.1 hu).continuous r
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.size => ℝ) a)
  refine (congrFun h0 x).symm.trans (ballPotential_eq_zero fun y _ => h y a (add_zero _))

/-- **The derivation at a special scale is a proper map of degree minus one.** -/
theorem isOddFieldMap_scaleOp (K : A.Contractions) (r : ℝ) :
    IsOddFieldMap (-1) (G.scaleOp K i r) := by
  have hD := G.isFieldOperator_matrix i
  have hK := K.isFieldOperator_gaugeOp
  have hP : IsProperFieldMap (ballPotential r : FieldOp A.fields) :=
    (isTransposePair_ballPotential (fun _ => rfl) r).left
  have hg := G.isFieldOperator_ghostOp i
  have hPg := hP.comp hg.isProperFieldMap
  exact ⟨hD.isProperFieldMap.add (hK.isProperFieldMap.comp hPg),
    hD.isHomogeneousFieldMap.add (hK.isHomogeneousFieldMap.comp
      ((isHomogeneousFieldMap_ballPotential r).comp hg.isHomogeneousFieldMap hg.isProperFieldMap)
        hPg), by decide⟩

section Commutation

variable {u : Rn (n + 1) → Fin A.size → ℝ} (hu : ContDiff ℝ ∞ u)
include hu

theorem contDiff_matrixOp (M : Matrix (Fin A.size) (Fin A.size) ℝ) :
    ContDiff ℝ ∞ (matrixOp (E := A.fields) M u) :=
  M.mulVecLin.toContinuousLinearMap.contDiff.comp hu

theorem partialDeriv_matrixOp (M : Matrix (Fin A.size) (Fin A.size) ℝ) :
    partialDeriv i (matrixOp (E := A.fields) M u) =
      matrixOp (E := A.fields) M (partialDeriv i u) :=
  partialDeriv_comp M.mulVecLin.toContinuousLinearMap hu i

theorem ballPotential_matrixOp (M : Matrix (Fin A.size) (Fin A.size) ℝ) (r : ℝ) :
    ballPotential r (matrixOp (E := A.fields) M u) =
      matrixOp (E := A.fields) M (ballPotential r u) :=
  clm_ballPotential hu.continuous r M.mulVecLin.toContinuousLinearMap

theorem contDiff_ghostOp : ContDiff ℝ ∞ (G.ghostOp i u) :=
  (contDiff_matrixOp (contDiff_partialDeriv hu 0) (G.ghostMatrix i)).neg

theorem ballPotential_ghostOp (r : ℝ) :
    ballPotential r (G.ghostOp i u) = G.ghostOp i (ballPotential r u) := by
  rw [ghostOp_eq, Function.comp_apply, Function.comp_apply,
    ballPotential_matrixOp (contDiff_partialDeriv hu 0), partialDeriv_ballPotential hu]

theorem matrixOp_ghostOp {M : Matrix (Fin A.size) (Fin A.size) ℝ}
    (hM : M * G.ghostMatrix i = G.ghostMatrix i * M) :
    matrixOp (E := A.fields) M (G.ghostOp i u) = G.ghostOp i (matrixOp (E := A.fields) M u) := by
  funext x
  rw [ghostOp, partialDeriv_matrixOp 0 hu]
  show M *ᵥ -(G.ghostMatrix i *ᵥ partialDeriv 0 u x) = -(G.ghostMatrix i *ᵥ M *ᵥ partialDeriv 0 u x)
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]

/-- Partial derivatives commute with operators of first order with constant coefficients. -/
theorem partialDeriv_firstOrder (L : Fin (n + 1) → (Fin A.size → ℝ) →L[ℝ] Fin A.size → ℝ) :
    partialDeriv i (firstOrder L (.id ℝ _) u) = firstOrder L (.id ℝ _) (partialDeriv i u) := by
  have hL (j) : ContDiff ℝ ∞ fun y => L j (partialDeriv j u y) :=
    (L j).contDiff.comp (contDiff_partialDeriv hu j)
  funext x
  rw [show firstOrder L (.id ℝ _) u = fun y => ∑ j, L j (partialDeriv j u y) from
    funext fun y => firstOrder_apply _ _ hu y, firstOrder_apply _ _ (contDiff_partialDeriv hu i),
    partialDeriv, fderiv_fun_sum fun j _ => (hL j).differentiable (by simp) x, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialDeriv_comm hu]
  exact congrFun (partialDeriv_comp (L j) (contDiff_partialDeriv hu j) i) x

theorem firstOrder_ghostOp {L : Fin (n + 1) → (Fin A.size → ℝ) →L[ℝ] Fin A.size → ℝ}
    (hL : ∀ j v, L j (G.ghostMatrix i *ᵥ v) = G.ghostMatrix i *ᵥ L j v) :
    firstOrder L (.id ℝ _) (G.ghostOp i u) = G.ghostOp i (firstOrder L (.id ℝ _) u) := by
  funext x
  rw [firstOrder_apply _ _ (G.contDiff_ghostOp i hu), ghostOp, partialDeriv_firstOrder 0 hu,
    firstOrder_apply _ _ (contDiff_partialDeriv hu 0), ghostOp_eq, Function.comp_apply]
  simp only [partialDeriv_matrixOp _ (contDiff_partialDeriv hu 0)]
  show ∑ j, L j (-G.ghostMatrix i *ᵥ partialDeriv j (partialDeriv 0 u) x) =
    -(G.ghostMatrix i).mulVecLin (∑ j, L j (partialDeriv j (partialDeriv 0 u) x))
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.neg_mulVec, map_neg, hL]; rfl

/-- The differential and the bracket with a constant commute. -/
theorem differential_ghostOp :
    (A.bracket 1).toFieldOp (G.ghostOp i u) = G.ghostOp i ((A.bracket 1).toFieldOp u) := by
  rw [toFieldOp_bracket]
  refine G.firstOrder_ghostOp i hu fun j v => ?_
  show A.genMatrix j *ᵥ G.ghostMatrix i *ᵥ v = G.ghostMatrix i *ᵥ A.genMatrix j *ᵥ v
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ghostMatrix_mul_genMatrix]

/-- **The derivations and the differential.** -/
theorem matrixOp_differential : matrixOp (E := A.fields) (G.matrix i) ((A.bracket 1).toFieldOp u) +
    (A.bracket 1).toFieldOp (matrixOp (E := A.fields) (G.matrix i) u) =
      -partialDeriv i u - G.ghostOp i u := by
  funext x
  rw [toFieldOp_bracket, Pi.add_apply, firstOrder_apply _ _ (contDiff_matrixOp hu _)]
  simp only [partialDeriv_matrixOp _ hu]
  show (G.matrix i).mulVecLin (firstOrder A.genMul (.id ℝ _) u x) +
    ∑ j, A.genMatrix j *ᵥ G.matrix i *ᵥ partialDeriv j u x =
      -partialDeriv i u x - -(G.ghostMatrix i *ᵥ partialDeriv 0 u x)
  rw [firstOrder_apply _ _ hu, map_sum, ← Finset.sum_add_distrib]
  calc _ = ∑ j, ((if j = 0 then G.ghostMatrix i else 0) - if i = j then 1 else 0) *ᵥ
        partialDeriv j u x := Finset.sum_congr rfl fun j _ => by
          rw [← matrix_genMatrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rfl
    _ = _ := by
        simp only [Matrix.sub_mulVec, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp),
          Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp), if_pos rfl,
          if_pos rfl, Matrix.one_mulVec]
        abel

end Commutation

/-- Only the values within the distance `r` count. -/
theorem scaleOp_apply_eq_zero (K : A.Contractions) {r : ℝ} (hr : 0 ≤ r)
    {u : Rn (n + 1) → Fin A.size → ℝ} (hu : ContDiff ℝ ∞ u) {x : Rn (n + 1)}
    (h0 : ∀ y ∈ Metric.closedBall x r, u =ᶠ[𝓝 y] 0) : G.scaleOp K i r u x = 0 := by
  have hd {v : Rn (n + 1) → Fin A.size → ℝ} {y} (hv : v =ᶠ[𝓝 y] 0) (j : Fin (n + 1)) :
      partialDeriv j v =ᶠ[𝓝 y] 0 := hv.fderiv.mono fun z hz => by
    rw [partialDeriv, hz]
    exact DFunLike.congr_fun (fderiv_const_apply (0 : Fin A.size → ℝ)) _
  have hg {y} (hy : dist x y ≤ |r|) : G.ghostOp i u =ᶠ[𝓝 y] 0 :=
    (hd (h0 y (by rwa [Metric.mem_closedBall, dist_comm, ← abs_of_nonneg hr])) 0).mono
      fun z hz => by rw [ghostOp, hz, Pi.zero_apply, Matrix.mulVec_zero, neg_zero]
  have h1 : G.matrix i *ᵥ u x = 0 := by
    rw [(h0 x (Metric.mem_closedBall_self hr)).eq_of_nhds, Pi.zero_apply, Matrix.mulVec_zero]
  have h2 : K.gaugeOp (ballPotential r (G.ghostOp i u)) x = 0 := by
    rw [K.gaugeOp_apply (contDiff_ballPotential (G.contDiff_ghostOp i hu) r), neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [partialDeriv_ballPotential (G.contDiff_ghostOp i hu),
      ballPotential_eq_zero fun y hy => (hd (hg hy) j).eq_of_nhds, map_zero]
  exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)

/-- The derivations vanish on the constants. -/
theorem scaleOp_ghost (K : A.Contractions) (r : ℝ) :
    G.scaleOp K i r (fun _ a => -G.ghost j a) = 0 := by
  have h1 : matrixOp (E := A.fields) (G.matrix i) (fun _ a => -G.ghost j a) = 0 :=
    funext fun _ => G.matrix_mulVec_ghost i j
  have h2 : G.ghostOp i (fun _ a => -G.ghost j a) = 0 := by
    funext x
    rw [ghostOp, partialDeriv_const, Pi.zero_apply, Matrix.mulVec_zero, neg_zero]
  have h3 : IsProperFieldMap (ballPotential r : FieldOp A.fields) :=
    (isTransposePair_ballPotential (fun _ => rfl) r).left
  show matrixOp (E := A.fields) (G.matrix i) _ + K.gaugeOp (ballPotential r (G.ghostOp i _)) = 0
  rw [h1, h2, h3.map_zero, K.isFieldOperator_gaugeOp.isProperFieldMap.map_zero, add_zero]

/-- **The commutator with the differential** is minus the translation, up to the bracket with the
mean of the constant. -/
theorem scaleOp_differential (K : A.Contractions) (r : ℝ) {u : Rn (n + 1) → Fin A.size → ℝ}
    (hu : ContDiff ℝ ∞ u) :
    G.scaleOp K i r ((A.bracket 1).toFieldOp u) + (A.bracket 1).toFieldOp (G.scaleOp K i r u) =
      -partialDeriv i u - ballMean r (G.ghostOp i u) := by
  have hg := G.contDiff_ghostOp i hu
  have hP := contDiff_ballPotential hg r
  have hB : ContDiff ℝ ∞ (K.gaugeOp (ballPotential r (G.ghostOp i u))) :=
    contMDiff_iff_contDiff.1
      (K.isFieldOperator_gaugeOp.isProperFieldMap.contMDiff_apply hP.contMDiff)
  have h1 : (A.bracket 1).toFieldOp (G.scaleOp K i r u) =
      (A.bracket 1).toFieldOp (matrixOp (E := A.fields) (G.matrix i) u) +
        (A.bracket 1).toFieldOp (K.gaugeOp (ballPotential r (G.ghostOp i u))) := by
    rw [toFieldOp_bracket]
    exact (isDiffOpOfOrder_firstOrder _ _).map_add _ _ (contDiff_matrixOp hu _).contMDiff
      hB.contMDiff
  have h2 : ballPotential r (G.ghostOp i ((A.bracket 1).toFieldOp u)) =
      (A.bracket 1).toFieldOp (ballPotential r (G.ghostOp i u)) := by
    rw [← G.differential_ghostOp i hu, toFieldOp_bracket]
    exact ballPotential_firstOrder hg r _
  have h3 := K.bracket_gaugeOp hP
  rw [laplacian_ballPotential hg r] at h3
  rw [h1]
  show matrixOp (E := A.fields) (G.matrix i) ((A.bracket 1).toFieldOp u) +
    K.gaugeOp (ballPotential r (G.ghostOp i ((A.bracket 1).toFieldOp u))) + _ = _
  rw [h2, add_add_add_comm, G.matrixOp_differential i hu, add_comm (K.gaugeOp _), h3]
  abel

namespace IsCompatible

variable {G} {K : A.Contractions} (h : G.IsCompatible K) {u : Rn (n + 1) → Fin A.size → ℝ}
  (hu : ContDiff ℝ ∞ u) (r : ℝ)
include h hu

theorem matrixOp_gaugeOp : matrixOp (E := A.fields) (G.matrix i) (K.gaugeOp u) =
    -K.gaugeOp (matrixOp (E := A.fields) (G.matrix i) u) := by
  funext x
  rw [Pi.neg_apply, K.gaugeOp_apply (contDiff_matrixOp hu _), neg_neg]
  simp only [partialDeriv_matrixOp _ hu]
  show (G.matrix i).mulVecLin (K.gaugeOp u x) = ∑ j, K.matrix j *ᵥ G.matrix i *ᵥ partialDeriv j u x
  rw [K.gaugeOp_apply hu, map_neg, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => neg_eq_of_add_eq_zero_right ?_
  show G.matrix i *ᵥ K.matrix j *ᵥ partialDeriv j u x + _ = 0
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, h.matrix_anticomm,
    Matrix.zero_mulVec]

theorem gaugeOp_ghostOp : K.gaugeOp (G.ghostOp i u) = G.ghostOp i (K.gaugeOp u) :=
  G.firstOrder_ghostOp i hu fun j v => by
    show -(K.matrix j *ᵥ G.ghostMatrix i *ᵥ v) = G.ghostMatrix i *ᵥ -(K.matrix j *ᵥ v)
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.ghostMatrix_comm]

/-- The derivation anticommutes with the part of the other one that comes from the potential. -/
theorem matrixOp_potential : matrixOp (E := A.fields) (G.matrix i)
    (K.gaugeOp (ballPotential r (G.ghostOp j u))) =
      -K.gaugeOp (ballPotential r (G.ghostOp j (matrixOp (E := A.fields) (G.matrix i) u))) := by
  have hg := G.contDiff_ghostOp j hu
  rw [h.matrixOp_gaugeOp i (contDiff_ballPotential hg r), ← ballPotential_matrixOp hg,
    G.matrixOp_ghostOp j hu (G.ghostMatrix_mul_matrix j i).symm]

/-- The parts that come from the potential have the composite zero. -/
theorem potential_potential : K.gaugeOp (ballPotential r (G.ghostOp i
    (K.gaugeOp (ballPotential r (G.ghostOp j u))))) = 0 := by
  have hg := contDiff_ballPotential (G.contDiff_ghostOp j hu) r
  have hg' := G.contDiff_ghostOp i hg
  have e : ballPotential r (K.gaugeOp (G.ghostOp i (ballPotential r (G.ghostOp j u)))) =
      K.gaugeOp (ballPotential r (G.ghostOp i (ballPotential r (G.ghostOp j u)))) :=
    ballPotential_firstOrder hg' r _
  rw [← h.gaugeOp_ghostOp i hg, e, K.gaugeOp_gaugeOp (contDiff_ballPotential hg' r)]

/-- **The derivations at a special scale anticommute.** -/
theorem scaleOp_scaleOp :
    G.scaleOp K i r (G.scaleOp K j r u) + G.scaleOp K j r (G.scaleOp K i r u) = 0 := by
  have hA (i) := (G.isOddFieldMap_scaleOp i K r).isProperFieldMap
  have hD (i) : ContDiff ℝ ∞ (matrixOp (E := A.fields) (G.matrix i) u) := contDiff_matrixOp hu _
  have hB (i) : ContDiff ℝ ∞ (K.gaugeOp (ballPotential r (G.ghostOp i u))) :=
    contMDiff_iff_contDiff.1 (K.isFieldOperator_gaugeOp.isProperFieldMap.contMDiff_apply
      (contDiff_ballPotential (G.contDiff_ghostOp i hu) r).contMDiff)
  have e (i j) : G.scaleOp K i r (G.scaleOp K j r u) =
      matrixOp (E := A.fields) (G.matrix i) (matrixOp (E := A.fields) (G.matrix j) u) +
        K.gaugeOp (ballPotential r (G.ghostOp i (matrixOp (E := A.fields) (G.matrix j) u))) -
          K.gaugeOp (ballPotential r (G.ghostOp j (matrixOp (E := A.fields) (G.matrix i) u))) := by
    refine ((hA i).map_add _ _ (hD j).contMDiff (hB j).contMDiff).trans ?_
    show matrixOp (E := A.fields) (G.matrix i) (matrixOp (E := A.fields) (G.matrix j) u) +
      K.gaugeOp (ballPotential r (G.ghostOp i (matrixOp (E := A.fields) (G.matrix j) u))) +
        (matrixOp (E := A.fields) (G.matrix i) (K.gaugeOp (ballPotential r (G.ghostOp j u))) +
          K.gaugeOp (ballPotential r (G.ghostOp i
            (K.gaugeOp (ballPotential r (G.ghostOp j u)))))) = _
    rw [h.matrixOp_potential i j hu, h.potential_potential i j hu, add_zero, sub_eq_add_neg]
  have hm : matrixOp (E := A.fields) (G.matrix i) (matrixOp (E := A.fields) (G.matrix j) u) +
      matrixOp (E := A.fields) (G.matrix j) (matrixOp (E := A.fields) (G.matrix i) u) = 0 := by
    funext x
    show G.matrix i *ᵥ G.matrix j *ᵥ u x + G.matrix j *ᵥ G.matrix i *ᵥ u x = 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, matrix_mul_matrix,
      Matrix.zero_mulVec]
  rw [e, e, ← hm]
  abel

end IsCompatible

end TranslationGhosts

end BVTheory.WeightedAlgebra
