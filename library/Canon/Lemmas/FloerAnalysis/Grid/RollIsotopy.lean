/-
A grid picture rolled around the Clifford torus keeps its isotopy class.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.FloerAnalysis.Grid.TorusEmbedding
import Canon.Lemmas.Knot.ConeTrick
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A rolled link is isotopic to the link itself

Read in the stereographic chart, the rolling map `rollMap n` has positive Jacobian determinant
over the open column `(0, n) × (0, n) × ℝ`, which is a copy of the whole space.  So by the cone
trick it carries a link in this column to a link isotopic to the link seen in the sphere.

## Main results

* `FloerAnalysis.Grid.det_fderiv_stereoProj_rollMap_pos`: the determinant in the chart.
* `FloerAnalysis.Grid.exists_link_rollMap_isotopicB`: the rolled link is isotopic to the link.
-/

open scoped Manifold ContDiff Real
open Metric Set Manifold3

namespace FloerAnalysis.Grid

/-- The open column over the fundamental square. -/
def rollBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Ioo (0 : ℝ) n ∧ p 1 ∈ Ioo (0 : ℝ) n}

/-- The column is open. -/
theorem isOpen_rollBox (n : ℕ) : IsOpen (rollBox n) :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1))

/-- The rolled point is never the pole of the stereographic projection. -/
theorem rollVec_three_lt_one (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : rollVec n p 3 < 1 := by
  have hc := cos_cliffordAngle_pos (-(p 2))
  have hs := sin_cliffordAngle_pos (-(p 2))
  have h1 : Real.sin (cliffordAngle (-(p 2))) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (cliffordAngle (-(p 2)))]
  rw [rollVec_three]
  exact (mul_le_of_le_one_right hs.le (Real.sin_le_one _)).trans_lt h1

/-- The wrapping, read in the stereographic chart. -/
noncomputable def rollChart (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Knot.stereoProj (rollVec n p)

/-- The denominator `1 - sin φ sin θ₂` of the stereographic projection. -/
noncomputable def rollDenom (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - Real.sin (cliffordAngle (-(p 2))) * Real.sin ((2 * π / n * p 0))

/-- The denominator is positive. -/
theorem rollDenom_pos (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : 0 < rollDenom n p := by
  have h := rollVec_three_lt_one n p
  rw [rollVec_three] at h
  exact sub_pos.2 h

/-- The coordinates of the rolling map in the stereographic chart. -/
theorem rollChart_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    rollChart n p = !₂[Real.cos (cliffordAngle (-(p 2))) * Real.cos ((2 * π / n * p 1)) /
        rollDenom n p,
      Real.cos (cliffordAngle (-(p 2))) * Real.sin ((2 * π / n * p 1)) / rollDenom n p,
      Real.sin (cliffordAngle (-(p 2))) * Real.cos ((2 * π / n * p 0)) / rollDenom n p] := by
  ext i
  fin_cases i <;> simp [rollChart, Knot.stereoProj, rollVec, rollDenom, inv_mul_eq_div]

/-- The wrapping in the chart is smooth on the box. -/
theorem contDiffOn_rollChart (n : ℕ) : ContDiffOn ℝ ∞ (rollChart n) (rollBox n) := by
  have hne : ∀ p ∈ rollBox n, rollDenom n p ≠ 0 := fun p _ => (rollDenom_pos n p).ne'
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k :=
    fun k => contDiff_euclidean.1 contDiff_id k
  have hA : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 * π / n * p k :=
    fun k => contDiff_const.mul (hp k)
  have hφ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => cliffordAngle (-(p 2)) := by
    unfold cliffordAngle
    exact contDiff_const.sub ((hp 2).neg.arctan.div_const 2)
  have hd : ContDiff ℝ ∞ (rollDenom n) := contDiff_const.sub (hφ.sin.mul (hA 0).sin)
  have e : rollChart n = fun p => !₂[Real.cos (cliffordAngle (-(p 2))) *
      Real.cos ((2 * π / n * p 1)) / rollDenom n p,
      Real.cos (cliffordAngle (-(p 2))) * Real.sin ((2 * π / n * p 1)) / rollDenom n p,
      Real.sin (cliffordAngle (-(p 2))) * Real.cos ((2 * π / n * p 0)) / rollDenom n p] :=
    funext (rollChart_apply n)
  rw [e, contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (hφ.cos.mul (hA 1).cos).contDiffOn.div hd.contDiffOn hne
  · exact (hφ.cos.mul (hA 1).sin).contDiffOn.div hd.contDiffOn hne
  · exact (hφ.sin.mul (hA 0).cos).contDiffOn.div hd.contDiffOn hne

/-- The partial derivatives of the wrapping in the chart, as the rows of a matrix. -/
theorem toMatrix_fderiv_rollChart {n : ℕ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ rollBox n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ (rollChart n) p : _ →ₗ[ℝ] _) =
      let c := Real.cos (cliffordAngle (-(p 2)))
      let s := Real.sin (cliffordAngle (-(p 2)))
      let D := rollDenom n p
      let k := 2 * π / n
      let μ := 1 / (1 + p 2 ^ 2) / 2
      let Ca := Real.cos ((2 * π / n * p 0))
      let Sa := Real.sin ((2 * π / n * p 0))
      let Cb := Real.cos ((2 * π / n * p 1))
      let Sb := Real.sin ((2 * π / n * p 1))
      !![c * Cb * s * Ca * k / D ^ 2, -(c * Sb * k) / D,
          (-(s * Cb) * D + c * Cb * c * Sa) * μ / D ^ 2;
        c * Sb * s * Ca * k / D ^ 2, c * Cb * k / D,
          (-(s * Sb) * D + c * Sb * c * Sa) * μ / D ^ 2;
        (-(s * Sa) * D + s * Ca * s * Ca) * k / D ^ 2, 0,
          (c * Ca * D + s * Ca * c * Sa) * μ / D ^ 2] := by
  have hD : rollDenom n p ≠ 0 := (rollDenom_pos n p).ne'
  have hG : HasFDerivAt (rollChart n) (fderiv ℝ (rollChart n) p) p :=
    (((contDiffOn_rollChart n).contDiffAt ((isOpen_rollBox n).mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
  have hline : ∀ (j : Fin 3) (i : Fin 3),
      HasDerivAt (fun t : ℝ => rollChart n (p + t • EuclideanSpace.single j (1 : ℝ)) i)
        (fderiv ℝ (rollChart n) p (EuclideanSpace.single j (1 : ℝ)) i) 0 := by
    intro j i
    have h1 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add p
    have h0 : p + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = p := by simp
    have h2 := hG.comp_hasDerivAt_of_eq (0 : ℝ) h1 h0.symm
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h2
  have hA : ∀ x : ℝ, HasDerivAt (fun t => 2 * π / n * (x + t)) (2 * π / n) 0 :=
    hasDerivAt_scaled_add n
  have hL := hasDerivAt_cliffordAngle_neg_add (p 2)
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hij := hline j i
  simp only [rollChart_apply, rollDenom] at hij
  refine hij.unique ?_
  fin_cases j <;> fin_cases i
  · have := (((hA (p 0)).sin.const_mul (Real.sin (cliffordAngle (-(p 2))))).const_sub 1).inv
      (by simpa [rollDenom] using hD)
    refine (((this.const_mul (Real.cos (cliffordAngle (-(p 2))) * Real.cos ((2 * π / n * p 1))))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · simp [rollDenom]; ring
  · have := (((hA (p 0)).sin.const_mul (Real.sin (cliffordAngle (-(p 2))))).const_sub 1).inv
      (by simpa [rollDenom] using hD)
    refine (((this.const_mul (Real.cos (cliffordAngle (-(p 2))) * Real.sin ((2 * π / n * p 1))))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · simp [rollDenom]; ring
  · have := ((hA (p 0)).cos.const_mul (Real.sin (cliffordAngle (-(p 2))))).div
      (((hA (p 0)).sin.const_mul (Real.sin (cliffordAngle (-(p 2))))).const_sub 1)
      (by simpa [rollDenom] using hD)
    refine (((this)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp
    · simp [rollDenom]; ring
  · have := ((hA (p 1)).cos.const_mul (Real.cos (cliffordAngle (-(p 2))))).div_const (rollDenom n p)
    refine (((this)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [rollDenom]
    · simp [rollDenom]; ring
  · have := ((hA (p 1)).sin.const_mul (Real.cos (cliffordAngle (-(p 2))))).div_const (rollDenom n p)
    refine (((this)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [rollDenom]
    · simp [rollDenom]; ring
  · convert hasDerivAt_const (0 : ℝ)
      (Real.sin (cliffordAngle (-(p 2))) * Real.cos ((2 * π / n * p 0)) / rollDenom n p) using 1
    · simp [rollDenom]
    · simp
  · have := (hL.cos.mul_const (Real.cos ((2 * π / n * p 1)))).div
      ((hL.sin.mul_const (Real.sin ((2 * π / n * p 0)))).const_sub 1)
      (by simpa [rollDenom] using hD)
    refine (((this)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp
    · simp [rollDenom]; ring
  · have := (hL.cos.mul_const (Real.sin ((2 * π / n * p 1)))).div
      ((hL.sin.mul_const (Real.sin ((2 * π / n * p 0)))).const_sub 1)
      (by simpa [rollDenom] using hD)
    refine (((this)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp
    · simp [rollDenom]; ring
  · have := (hL.sin.mul_const (Real.cos ((2 * π / n * p 0)))).div
      ((hL.sin.mul_const (Real.sin ((2 * π / n * p 0)))).const_sub 1)
      (by simpa [rollDenom] using hD)
    refine (((this)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp
    · simp [rollDenom]; ring

/-- **The wrapping preserves orientation**: in the stereographic chart its Jacobian determinant
is positive on the box. -/
theorem det_fderiv_stereoProj_rollMap_pos {n : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ rollBox n) : 0 < (fderiv ℝ (rollChart n) p).det := by
  have hc := cos_cliffordAngle_pos (-(p 2))
  have hs := sin_cliffordAngle_pos (-(p 2))
  have hμ : (0 : ℝ) < 1 / (1 + p 2 ^ 2) / 2 := by positivity
  have hn : (0 : ℝ) < n := hp.1.1.trans hp.1.2
  have hD : 0 < rollDenom n p := rollDenom_pos n p
  have e := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fderiv ℝ (rollChart n) p : _ →ₗ[ℝ] _)
  rw [toMatrix_fderiv_rollChart hp, Matrix.det_fin_three] at e
  rw [ContinuousLinearMap.det, ← e]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one]
  have goal_eq : ∀ {c s Ca Sa Cb Sb D k μ : ℝ}, D ≠ 0 → D = 1 - s * Sa → s ^ 2 + c ^ 2 = 1 →
      Sa ^ 2 + Ca ^ 2 = 1 → Sb ^ 2 + Cb ^ 2 = 1 →
      c * Cb * s * Ca * k / D ^ 2 * (c * Cb * k / D) *
          ((c * Ca * D + s * Ca * c * Sa) * μ / D ^ 2) -
        c * Cb * s * Ca * k / D ^ 2 * ((-(s * Sb) * D + c * Sb * c * Sa) * μ / D ^ 2) * 0 -
        -(c * Sb * k) / D * (c * Sb * s * Ca * k / D ^ 2) *
          ((c * Ca * D + s * Ca * c * Sa) * μ / D ^ 2) +
        -(c * Sb * k) / D * ((-(s * Sb) * D + c * Sb * c * Sa) * μ / D ^ 2) *
          ((-(s * Sa) * D + s * Ca * s * Ca) * k / D ^ 2) +
        (-(s * Cb) * D + c * Cb * c * Sa) * μ / D ^ 2 * (c * Sb * s * Ca * k / D ^ 2) * 0 -
        (-(s * Cb) * D + c * Cb * c * Sa) * μ / D ^ 2 * (c * Cb * k / D) *
          ((-(s * Sa) * D + s * Ca * s * Ca) * k / D ^ 2) =
      μ * c * s * k ^ 2 / D ^ 3 := by
    intro c s Ca Sa Cb Sb D k μ hD hDdef hsc ha hb
    have h1 : c * Ca * D + s * Ca * c * Sa = c * Ca := by rw [hDdef]; ring
    have h2 : -s * D + c * c * Sa = Sa - s := by rw [hDdef]; linear_combination Sa * hsc
    have h3 : -(s * Sa) * D + s * Ca * s * Ca = s * (s - Sa) := by
      rw [hDdef]; linear_combination s ^ 2 * ha
    have h4 : c ^ 2 * Ca ^ 2 + (s - Sa) ^ 2 = D ^ 2 := by
      rw [hDdef]; linear_combination Ca ^ 2 * hsc + (1 - s ^ 2) * ha
    have eR : -(s * Cb) * D + c * Cb * c * Sa = Cb * (Sa - s) := by
      linear_combination Cb * h2
    have eS : -(s * Sb) * D + c * Sb * c * Sa = Sb * (Sa - s) := by
      linear_combination Sb * h2
    rw [h1, h3, eR, eS]
    field_simp
    linear_combination (μ * c * s * k ^ 2) * (Sb ^ 2 + Cb ^ 2) * h4 +
      (μ * c * s * k ^ 2 * D ^ 2) * hb
  rw [goal_eq hD.ne' rfl (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
    (Real.sin_sq_add_cos_sq _)]
  positivity

/-- An orientation preserving diffeomorphism of space onto the box. -/
noncomputable def boxShrink (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(n : ℝ) / 2 + n / π * Real.arctan (x 0), (n : ℝ) / 2 + n / π * Real.arctan (x 1),
    x 2]

/-- The image of the shrinking map is the box. -/
theorem range_boxShrink {n : ℕ} (hn : 0 < n) : range (boxShrink n) = rollBox n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨x, rfl⟩
    have hb := fun i => Real.arctan_mem_Ioo (x i)
    have hm : ∀ i, -((n : ℝ) / 2) < n / π * Real.arctan (x i) ∧
        n / π * Real.arctan (x i) < (n : ℝ) / 2 := fun i => by
      obtain ⟨h1, h2⟩ := hb i
      constructor
      · calc -((n : ℝ) / 2) = n / π * -(π / 2) := by field_simp
          _ < _ := mul_lt_mul_of_pos_left h1 (by positivity)
      · calc _ < n / π * (π / 2) := mul_lt_mul_of_pos_left h2 (by positivity)
          _ = (n : ℝ) / 2 := by field_simp
    refine ⟨?_, ?_⟩ <;> simp [boxShrink]
    · constructor <;> linarith [(hm 0).1, (hm 0).2]
    · constructor <;> linarith [(hm 1).1, (hm 1).2]
  · obtain ⟨⟨a0, b0⟩, a1, b1⟩ := hp
    have key : ∀ {y r : ℝ}, 0 < r → -(r * (π / 2)) < y → y < r * (π / 2) →
        r * Real.arctan (Real.tan (y / r)) = y := by
      intro y r hr h1 h2
      rw [Real.arctan_tan]
      · field_simp
      · rw [lt_div_iff₀ hr]; linarith
      · rw [div_lt_iff₀ hr]; linarith
    have en : (n : ℝ) / π * (π / 2) = n / 2 := by field_simp
    refine ⟨!₂[Real.tan ((p 0 - n / 2) / (n / π)), Real.tan ((p 1 - n / 2) / (n / π)),
      p 2], ?_⟩
    have k0 := key (y := p 0 - n / 2) (r := (n : ℝ) / π) (by positivity)
      (by linarith) (by linarith)
    have k1 := key (y := p 1 - n / 2) (r := (n : ℝ) / π) (by positivity)
      (by linarith) (by linarith)
    ext i
    fin_cases i <;> simp [boxShrink]
    · linarith
    · linarith

/-- The shrinking map is smooth. -/
theorem contDiff_boxShrink (n : ℕ) : ContDiff ℝ ∞ (boxShrink n) := by
  rw [contDiff_euclidean]
  intro i
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => Real.arctan (x j) :=
    fun j => Real.contDiff_arctan.comp (contDiff_euclidean.1 contDiff_id j)
  fin_cases i <;> simp [boxShrink]
  · exact contDiff_const.add (contDiff_const.mul (hc 0))
  · exact contDiff_const.add (contDiff_const.mul (hc 1))
  · exact contDiff_euclidean.1 contDiff_id 2

/-- The shrinking map is injective. -/
theorem injective_boxShrink {n : ℕ} (hn : 0 < n) : Function.Injective (boxShrink n) := by
  intro x y h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hπ := Real.pi_pos.ne'
  have hc : ∀ i, boxShrink n x i = boxShrink n y i := fun i => by rw [h]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp [boxShrink, hn', hπ] at h0 h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The shrinking map has positive Jacobian determinant. -/
theorem det_fderiv_boxShrink_pos {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (boxShrink n) x).det := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : ∀ i j : Fin 3, fderiv ℝ (boxShrink n) x (EuclideanSpace.single j (1 : ℝ)) i =
      if i = j then ![(n : ℝ) / π * (1 / (1 + x 0 ^ 2)), n / π * (1 / (1 + x 1 ^ 2)), 1] i else 0 := by
    intro i j
    have h1 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add x
    have h0 : x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = x := by simp
    have h2 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ)
        (((contDiff_boxShrink n).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
          (0 : ℝ) h1 h0.symm)
    refine h2.unique ?_
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have h4 := ((hasDerivAt_id (0 : ℝ)).const_add (x i)).arctan
      fin_cases i
      · refine ((h4.const_mul ((n : ℝ) / π)).const_add ((n : ℝ) / 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
        · simp [boxShrink]
        · simp
      · refine ((h4.const_mul ((n : ℝ) / π)).const_add ((n : ℝ) / 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
        · simp [boxShrink]
        · simp
      · refine ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
        · simp [boxShrink]
        · simp
    · rw [if_neg hij]
      convert hasDerivAt_const (0 : ℝ) (boxShrink n x i) using 1
      funext t
      fin_cases i <;> fin_cases j <;> simp_all [boxShrink]
  have e := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fderiv ℝ (boxShrink n) x : _ →ₗ[ℝ] _)
  rw [ContinuousLinearMap.det, ← e]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ (boxShrink n) x : _ →ₗ[ℝ] _) =
      Matrix.diagonal fun i => ![(n : ℝ) / π * (1 / (1 + x 0 ^ 2)), n / π * (1 / (1 + x 1 ^ 2)), 1] i := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, Matrix.diagonal_apply]
    exact hd i j
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_three]
  simp
  positivity

/-- **A wrapped link is the link itself.**  A link inside the box is carried by the wrapping to
a link of the sphere that is isotopic to the link seen in the sphere. -/
theorem exists_link_rollMap_isotopicB {n l : ℕ} (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (hL : ∀ i t, L i t ∈ rollBox n) :
    ∃ L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      (∀ i t, L' i t = rollMap n (L i t)) ∧ L'.IsotopicB L.toSphere := by
  obtain ⟨L₀, hL₀⟩ := Knot.Link.exists_eq_comp_of_forall_mem_range (contDiff_boxShrink n)
    (injective_boxShrink hn) (fun x => (det_fderiv_boxShrink_pos hn x).ne') L
    (fun i t => by rw [range_boxShrink hn]; exact hL i t)
  have hmem : ∀ x, boxShrink n x ∈ rollBox n := fun x => by
    rw [← range_boxShrink hn]; exact ⟨x, rfl⟩
  have hat : ∀ x, ContDiffAt ℝ ∞ (rollChart n) (boxShrink n x) := fun x =>
    (contDiffOn_rollChart n).contDiffAt ((isOpen_rollBox n).mem_nhds (hmem x))
  have hJ : ContDiff ℝ ∞ (rollChart n ∘ boxShrink n) :=
    contDiff_iff_contDiffAt.2 fun x => (hat x).comp x (contDiff_boxShrink n).contDiffAt
  have hback : ∀ p ∈ rollBox n, Knot.stereoInv (rollChart n p) = rollMap n p :=
    fun p hp => Subtype.ext
      (Knot.stereoInv_stereoProj (norm_rollVec n p) (rollVec_three_lt_one n p).ne)
  have hJi : Function.Injective (rollChart n ∘ boxShrink n) := by
    intro x y h
    refine injective_boxShrink hn (injOn_rollMap n (hmem x) (hmem y) ?_)
    have h1 := congrArg Knot.stereoInv h
    simpa only [Function.comp_apply, hback _ (hmem x), hback _ (hmem y)] using h1
  have hJd : ∀ x, 0 < (fderiv ℝ (rollChart n ∘ boxShrink n) x).det := fun x => by
    rw [fderiv_comp x ((hat x).differentiableAt (by simp))
      ((contDiff_boxShrink n).differentiable (by simp) x), ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (det_fderiv_stereoProj_rollMap_pos (hmem x))
      (det_fderiv_boxShrink_pos hn x)
  have hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (rollChart n ∘ boxShrink n) x) := fun x => by
    rw [mfderiv_eq_fderiv]
    exact ((fderiv ℝ _ x).toContinuousLinearEquivOfDetNeZero (hJd x).ne').injective
  let L₁ := L₀.map (rollChart n ∘ boxShrink n) hJ.contMDiff hJi hd
  have h1 : L₁.IsotopicB L₀ :=
    Knot.Link.isotopic_of_injective_of_det_pos hJ hJi hJd L₀ L₁ fun _ _ => rfl
  have h2 : L.IsotopicB L₀ := Knot.Link.isotopic_of_injective_of_det_pos (contDiff_boxShrink n)
    (injective_boxShrink hn) (det_fderiv_boxShrink_pos hn) L₀ L fun i t => (hL₀ i t).symm
  refine ⟨L₁.toSphere, fun i t => ?_, (h1.trans h2.symm).map Knot.stereoInv
    Knot.contMDiff_stereoInv Knot.stereoInv_injective Knot.mfderiv_stereoInv_injective⟩
  show Knot.stereoInv (rollChart n (boxShrink n (L₀ i t))) = rollMap n (L i t)
  rw [hback _ (hmem _), hL₀]

end FloerAnalysis.Grid
