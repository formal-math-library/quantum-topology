/-
Lifts of the change between two orthonormal frames to `Spin^c(4)`.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Readings
import Mathlib.Algebra.QuaternionBasis

/-!
# Lifts to `Spin^c(4)`

A lift of the change between two frames to `Spin^c(4)` is determined by the image of one spinor,
and this image may be every spinor of the same length that gives the same complex structure.

## Main results

* `FloerAnalysis.IsSpinCMap.comp`: composites.
* `FloerAnalysis.IsSpinCMap.eq_of_apply_eq`: one image determines the lift.
* `FloerAnalysis.IsQuaternionFrame.exists_isSpinCMap`: lifts with a given image exist.
* `FloerAnalysis.IsQuaternionFrame.continuousOn_isSpinCMap`: they depend continuously on the image.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis

/-- The matrix of the components of four quaternions. -/
private abbrev components (r : Fin 4 → ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun l m => ![(r m).re, (r m).imI, (r m).imJ, (r m).imK] l

private theorem inner_mul_star_mul (r : Fin 4 → ℍ[ℝ]) :
    ⟪r 1 * star (r 0) * r 2, r 3⟫ = (components r).det +
      ⟪r 1, r 0⟫ * ⟪r 2, r 3⟫ + ⟪r 0, r 2⟫ * ⟪r 1, r 3⟫ - ⟪r 1, r 2⟫ * ⟪r 0, r 3⟫ := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Quaternion.inner_def, Fin.succAbove]
  ring

/-- The last vector of a positive orthonormal basis is a product of the others. -/
private theorem mul_star_mul_eq {r : Fin 4 → ℍ[ℝ]} (hr : Orthonormal ℝ r)
    (hd : 0 < (components r).det) : r 1 * star (r 0) * r 2 = r 3 := by
  have hMM : (components r).transpose * components r = 1 := by
    ext l m
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 hr l m, Quaternion.inner_def]
    simp [Fin.sum_univ_succ]
    ring
  have h := congrArg Matrix.det hMM
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  refine (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (by simp [hr.1]) (hr.1 3)).1 ?_
  rw [inner_mul_star_mul, hr.2 (by decide : (1 : Fin 4) ≠ 0), hr.2 (by decide : (0 : Fin 4) ≠ 2),
    hr.2 (by decide : (1 : Fin 4) ≠ 2)]
  nlinarith

private theorem inner_eq (a b : ℍ[ℝ]) :
    ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  simp [Quaternion.inner_def]

private theorem orthonormal_quaternionUnit : Orthonormal ℝ quaternionUnit := by
  rw [orthonormal_iff_ite]
  intro l m
  rw [inner_eq]
  fin_cases l <;> fin_cases m <;> simp [quaternionUnit]

private theorem quaternionUnit_zero : quaternionUnit 0 = 1 := rfl

private theorem star_mul_star_eq_neg {r : Fin 4 → ℍ[ℝ]} (hr : Orthonormal ℝ r) {l : Fin 4}
    (hl : l ≠ 0) : star (r l * star (r 0)) = -(r l * star (r 0)) := by
  rw [Quaternion.star_eq_neg, ← Quaternion.inner_def]
  exact hr.2 hl

private theorem sq_mul_star {r : Fin 4 → ℍ[ℝ]} (hr : Orthonormal ℝ r) {l : Fin 4}
    (hl : l ≠ 0) : r l * star (r 0) * (r l * star (r 0)) = -1 := by
  rw [← neg_neg (r l * star (r 0) * _), ← mul_neg, ← star_mul_star_eq_neg hr hl,
    Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_mul, Quaternion.norm_star,
    hr.1, hr.1]
  simp

/-- A positive orthonormal basis gives imaginary units that multiply as `i`, `j` and `k`. -/
private def imaginaryUnits {r : Fin 4 → ℍ[ℝ]} (hr : Orthonormal ℝ r)
    (hd : 0 < (components r).det) : QuaternionAlgebra.Basis ℍ[ℝ] (-1 : ℝ) 0 (-1) where
  i := r 1 * star (r 0)
  j := r 2 * star (r 0)
  k := r 3 * star (r 0)
  i_mul_i := by
    rw [sq_mul_star hr (by decide)]
    simp
  j_mul_j := by
    rw [sq_mul_star hr (by decide)]
    simp
  i_mul_j := by
    rw [← mul_assoc, mul_star_mul_eq hr hd]
  j_mul_i := by
    have h := star_mul_star_eq_neg hr (l := 3) (by decide)
    rw [← mul_star_mul_eq hr hd, mul_assoc, star_mul, star_mul_star_eq_neg hr (by decide),
      star_mul_star_eq_neg hr (by decide), neg_mul_neg] at h
    rw [h, ← mul_star_mul_eq hr hd]
    simp [mul_assoc]

private theorem mul_star_apply_one (R : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ]) : R 1 * star (R 1) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- A rotation `R` of the quaternions is multiplicative up to the factor `R 1`. -/
private theorem map_mul_eq {R : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ]}
    (hd : 0 < (components (R ∘ quaternionUnit)).det) (a w : ℍ[ℝ]) :
    R (a * w) = R a * star (R 1) * R w := by
  have ho := orthonormal_quaternionUnit.comp_linearIsometry R
  have hl (q : ℍ[ℝ]) : R q * star (R 1) = (imaginaryUnits ho hd).lift q := by
    have hq : q = q.re • quaternionUnit 0 + q.imI • quaternionUnit 1 + q.imJ • quaternionUnit 2 +
        q.imK • quaternionUnit 3 := by
      ext <;> simp [quaternionUnit_zero] <;> simp [quaternionUnit]
    change _ = algebraMap ℝ ℍ[ℝ] q.re + q.imI • (R (quaternionUnit 1) * star (R 1)) +
      q.imJ • (R (quaternionUnit 2) * star (R 1)) + q.imK • (R (quaternionUnit 3) * star (R 1))
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, add_mul, smul_mul_assoc, quaternionUnit_zero, mul_star_apply_one,
      Algebra.algebraMap_eq_smul_one]
  have h : R (a * w) * star (R 1) = R a * star (R 1) * (R w * star (R 1)) :=
    (hl _).trans (((imaginaryUnits ho hd).lift_mul a w).trans (congrArg₂ _ (hl a) (hl w)).symm)
  rw [← mul_assoc] at h
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (mul_star_apply_one R)) h

namespace IsSpinCMap

variable {V : Type*} {A B C : ℍ[ℝ] → V} {P P' Q : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

theorem comp (hP : IsSpinCMap A B P) (hQ : IsSpinCMap B C Q) (hB : Function.Surjective B) :
    IsSpinCMap A C (P.comp Q) := by
  obtain ⟨M, hM, hMP⟩ := hP.exists_minus
  obtain ⟨N, hN, hNQ⟩ := hQ.exists_minus
  refine ⟨fun z q => by simp [hQ.map_mul, hP.map_mul],
    fun q => (hP.norm_apply _).trans (hQ.norm_apply q), M.comp N, fun z q => by simp [hN, hM],
    fun v w h q => ?_⟩
  obtain ⟨u, hu⟩ := hB (C w)
  exact (congrArg M (hNQ u w hu q)).trans (hMP v u (h.trans hu.symm) (Q q))

/-- Complex numbers of length one change a lift to another one. -/
theorem mul_left (hP : IsSpinCMap A B P) {z : ℂ} (hz : ‖z‖ = 1)
    (hQ : ∀ q, Q q = (z : ℍ[ℝ]) * P q) : IsSpinCMap A B Q := by
  obtain ⟨M, hM, hMP⟩ := hP.exists_minus
  have hc (z' : ℂ) (q : ℍ[ℝ]) : (z : ℍ[ℝ]) * (z' * q) = z' * (z * q) := by
    rw [← mul_assoc, ← mul_assoc, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul,
      mul_comm]
  have hn : ‖(z : ℍ[ℝ])‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
      ← Quaternion.normSq_eq_norm_mul_self, ← one_pow 2, ← hz, Complex.sq_norm,
      Complex.normSq_apply]
    simp [Quaternion.normSq_def']
    ring
  refine ⟨fun z' q => by rw [hQ, hQ, hP.map_mul, hc], fun q => by
    rw [hQ, norm_mul, hn, hP.norm_apply, one_mul],
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (z : ℍ[ℝ])).comp M, fun z' q => by simp [hM, hc],
    fun v w h q => ?_⟩
  rw [hQ, mul_assoc, ← hMP v w h]
  rfl

/-- **One image determines the lift.** -/
theorem eq_of_apply_eq (hP : IsSpinCMap A B P) (hP' : IsSpinCMap A B P')
    (hA : Function.Surjective A) (hB : Function.Surjective B) {ψ : ℍ[ℝ]} (h0 : ψ ≠ 0)
    (h : P ψ = P' ψ) : P = P' := by
  obtain ⟨M, -, hM⟩ := hP.exists_minus
  obtain ⟨M', -, hM'⟩ := hP'.exists_minus
  have hMM (q) : M q = M' q := by
    obtain ⟨v, hv⟩ := hA (B (ψ⁻¹ * q))
    rw [← mul_inv_cancel_left₀ h0 q, hM v _ hv, hM' v _ hv, h]
  ext1 q
  obtain ⟨w, hw⟩ := hB (A 1)
  rw [← mul_one (P q), ← mul_one (P' q), ← hM 1 w hw.symm, ← hM' 1 w hw.symm, hMM]

end IsSpinCMap

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {U V W : Set X}
  {A B : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x}

/-- The change between two frames is a rotation, so it is multiplicative up to a factor. -/
private theorem IsQuaternionFrame.exists_change (hA : IsQuaternionFrame g oX U A)
    (hB : IsQuaternionFrame g oX V B) {x : X} (hx : x ∈ U ∩ V) :
    ∃ R : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ], (∀ w, A x (R w) = B x w) ∧
      ∀ a w, R (a * w) = R a * star (R 1) * R w := by
  let b : Basis (Fin 4) ℝ ℍ[ℝ] := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)
  have hbr (q l) : b.repr q l = ![q.re, q.imI, q.imJ, q.imK] l := rfl
  let EA := LinearEquiv.ofBijective (A x : ℍ[ℝ] →ₗ[ℝ] TangentSpace (𝓡∂ 4) x) (hA.bijective hx.1)
  let EB := LinearEquiv.ofBijective (B x : ℍ[ℝ] →ₗ[ℝ] TangentSpace (𝓡∂ 4) x) (hB.bijective hx.2)
  have hR (w) : A x (EA.symm (EB w)) = B x w := EA.apply_symm_apply (EB w)
  have hi (v w) : ⟪EA.symm (EB v), EA.symm (EB w)⟫ = ⟪v, w⟫ := by
    rw [← hA.inner_apply x hx.1, hR, hR, hB.inner_apply x hx.2]
  have hb (l) : b l = quaternionUnit l := by
    rw [Basis.apply_eq_iff]
    ext m
    rw [hbr]
    fin_cases l <;> fin_cases m <;> simp [quaternionUnit]
  have ho := (hA.positive x hx.1 (b.map EA) fun l => congrArg (A x) (hb l)).trans
    (hB.positive x hx.2 (b.map EB) fun l => congrArg (B x) (hb l)).symm
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex] at ho
  refine ⟨(EA.symm.toLinearMap ∘ₗ EB.toLinearMap).isometryOfInner hi, hR, map_mul_eq ?_⟩
  rw [Basis.det_apply] at ho
  refine ho.trans_eq (congrArg Matrix.det ?_)
  ext l m
  simpa [Basis.toMatrix_apply, hb] using hbr _ _

/-- **Lifts with a given image.** A spinor is carried to every spinor of the same length that gives
the same complex structure. -/
theorem IsQuaternionFrame.exists_isSpinCMap (hA : IsQuaternionFrame g oX U A)
    (hB : IsQuaternionFrame g oX V B) {x : X} (hx : x ∈ U ∩ V) {φ ψ : ℍ[ℝ]} (h0 : ψ ≠ 0)
    (hn : ‖φ‖ = ‖ψ‖) {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hφ : ∀ v w, J (A x v) = A x w → φ * w = (Complex.I : ℍ[ℝ]) * (φ * v))
    (hψ : ∀ v w, J (B x v) = B x w → ψ * w = (Complex.I : ℍ[ℝ]) * (ψ * v)) :
    ∃ P, IsSpinCMap (A x) (B x) P ∧ P ψ = φ := by
  obtain ⟨R, hR, hm⟩ := hA.exists_change hB hx
  let M : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := .mul ℝ ℍ[ℝ] φ ∘L R.toContinuousLinearMap ∘L .mul ℝ ℍ[ℝ] ψ⁻¹
  have hM (q) : M q = φ * R (ψ⁻¹ * q) := rfl
  have hMi (q) : M ((Complex.I : ℍ[ℝ]) * q) = (Complex.I : ℍ[ℝ]) * M q := by
    obtain ⟨w, hw⟩ := (hB.bijective hx.2).2 (J (B x (ψ⁻¹ * q)))
    have h1 := hψ _ _ hw.symm
    have h2 := hφ (R (ψ⁻¹ * q)) (R w) (by rw [hR, hR, hw])
    rw [mul_inv_cancel_left₀ h0] at h1
    rw [hM, hM, ← h1, inv_mul_cancel_left₀ h0, h2]
  have hMz (z : ℂ) (q) : M (z * q) = z * M q := by
    have hz (q : ℍ[ℝ]) : z * q = z.re • q + z.im • ((Complex.I : ℍ[ℝ]) * q) := by
      ext <;> simp [sub_eq_add_neg]
    rw [hz, hz, map_add, map_smul, map_smul, hMi]
  refine ⟨(ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star (R 1)) ∘L M, ⟨fun z q => ?_, fun q => ?_,
    M, hMz, fun v w h q => ?_⟩, ?_⟩
  · simp [hMz, mul_assoc]
  · simp [hM, hn, h0]
  · obtain rfl : v = R w := (hA.bijective hx.1).1 (h.trans (hR w).symm)
    simp [hM, ← mul_assoc, hm]
  · simp [hM, h0, mul_assoc, mul_star_apply_one]

/-- The inner products of the vectors of two frames are continuous. -/
private theorem IsQuaternionFrame.continuousOn_inner (hA : IsQuaternionFrame g oX U A)
    (hB : IsQuaternionFrame g oX V B) (v w : ℍ[ℝ]) :
    ContinuousOn (fun x => g.inner x (A x v) (B x w)) (U ∩ V) := by
  have hf {A' : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x} {U' : Set X}
      (h : IsQuaternionFrame g oX U' A') (v : ℍ[ℝ]) :
      ContinuousOn (fun x => (⟨x, A' x v⟩ : TangentBundle (𝓡∂ 4) X)) U' :=
    h.continuousOn.comp (f := fun x => (x, v)) (by fun_prop) fun x hx => ⟨hx, mem_univ v⟩
  have h := g.contMDiff.continuous.continuousOn.clm_bundle_apply₂ (F₃ := ℝ)
    (E₃ := Bundle.Trivial X ℝ) ((hf hA v).mono inter_subset_left)
    ((hf hB w).mono inter_subset_right)
  exact fun x hx => ((FiberBundle.continuousWithinAt_totalSpace _ _).1 (h x hx)).2

/-- **Lifts depend continuously** on a spinor and its image. -/
theorem IsQuaternionFrame.continuousOn_isSpinCMap (hA : IsQuaternionFrame g oX U A)
    (hB : IsQuaternionFrame g oX V B) (hW : W ⊆ U ∩ V) {φ ψ : X → ℍ[ℝ]} (hφ : ContinuousOn φ W)
    (hψ : ContinuousOn ψ W) (h0 : ∀ x ∈ W, ψ x ≠ 0) {P : X → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hP : ∀ x ∈ W, IsSpinCMap (A x) (B x) (P x) ∧ P x (ψ x) = φ x) : ContinuousOn P W := by
  choose! R hR using fun x (hx : x ∈ W) =>
    (hA.exists_change hB (hW hx)).imp fun _ h => h.1
  have hc (w) : ContinuousOn (fun x => R x w) W := by
    have b := stdOrthonormalBasis ℝ ℍ[ℝ]
    refine (continuousOn_finsetSum Finset.univ fun i _ =>
      ((hA.continuousOn_inner hB (b i) w).mono hW).smul (continuousOn_const (c := b i))).congr
      fun x hx => ?_
    rw [← b.sum_repr' (R x w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hA.inner_apply x (hW hx).1, hR x hx]
    rfl
  have hRc : ContinuousOn (fun x => (R x).toContinuousLinearMap) W := continuousOn_clm_apply.2 hc
  have hf (q) : ContinuousOn (fun x => φ x * R x ((ψ x)⁻¹ * q) * star (R x 1)) W :=
    (hφ.mul (hRc.clm_apply ((hψ.inv₀ h0).mul continuousOn_const))).mul (hc 1).star
  refine continuousOn_clm_apply.2 fun q => (hf q).congr fun x hx => ?_
  obtain ⟨⟨-, -, M, -, hM⟩, hψφ⟩ := hP x hx
  have h1 := hM (R x 1) 1 (hR x hx 1) q
  have h2 := hM _ _ (hR x hx ((ψ x)⁻¹ * q)) (ψ x)
  rw [mul_inv_cancel_left₀ (h0 x hx), hψφ] at h2
  rw [mul_one, h2] at h1
  simp only [h1, mul_assoc, mul_star_apply_one, mul_one]

end FloerAnalysis
