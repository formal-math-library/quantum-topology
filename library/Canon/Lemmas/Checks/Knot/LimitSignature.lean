/-
The signature of a knot as a limit of Levine–Tristram signatures.
-/
import Canon.Knot.LevineTristram
import Canon.Knot.Signature
import Canon.Lemmas.Checks.HermitianSignature
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.AveragedSignature
import Canon.Lemmas.Knot.Signature.Components

/-!
# The signature of a knot as a limiting average

For a Seifert matrix `V` and a unit complex number `ω` let `V_ω` be the hermitian matrix
`(1 - ω)/2 V + (1 - conj ω)/2 Vᵀ`.  Livingston's survey defines the signature at `ω` as the mean of
the two limits of the signatures of `V_ω'` for `ω'` tending to `ω` from its two sides.  At `-1`
this is the signature of a knot: the matrix `V_{-1} = V + Vᵀ` is nonsingular, and the signature of a
continuous family of hermitian matrices does not change near a nonsingular one.

## Main results

* `Checks.LimitSignature.isLimitingAverage_iff`: where `V_ω` is nonsingular.
* `Checks.LimitSignature.isSignature_iff_isLimitingAverage`.
-/

open Filter Topology Matrix Knot
open scoped Manifold ComplexConjugate

noncomputable section

namespace Checks.LimitSignature

variable {r : ℕ}

/-- The hermitian matrix `V_ω = (1 - ω)/2 V + (1 - conj ω)/2 Vᵀ` of a Seifert matrix. -/
def halfForm (ω : ℂ) (V : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℂ :=
  (1 / 2 : ℂ) • levineTristramForm ω V

/-- The matrix `V_ω` is hermitian. -/
theorem isHermitian_halfForm (ω : ℂ) (V : Matrix (Fin r) (Fin r) ℤ) :
    (halfForm ω V).IsHermitian := by
  ext i j
  simp [halfForm, levineTristramForm]
  ring

/-- At `-1` the matrix is `V + Vᵀ`. -/
theorem halfForm_neg_one (V : Matrix (Fin r) (Fin r) ℤ) :
    halfForm (-1) V = ((V + Vᵀ).map (Int.cast : ℤ → ℝ)).map Complex.ofReal := by
  ext i j
  simp [halfForm, levineTristramForm]
  ring

/-- At `-1` the signature is that of `V + Vᵀ`. -/
theorem hermitianSignature_halfForm_neg_one (V : Matrix (Fin r) (Fin r) ℤ) :
    (halfForm (-1) V).hermitianSignature = IsSignature.seifertMatrixSignature V := by
  rw [halfForm_neg_one]
  exact Checks.HermitianSignature.hermitianSignature_map_ofReal
    (Matrix.IsHermitian.ext fun i j => by simp [add_comm])

/-- The integer `s` is the mean of the two limits of the signatures of `V_ω'` for `ω'` tending to
the unit complex number `ω` from its two sides. -/
def IsLimitingAverage (V : Matrix (Fin r) (Fin r) ℤ) (ω : Circle) (s : ℤ) : Prop :=
  ∃ a b : ℤ,
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (halfForm ((ω * Circle.exp t : Circle) : ℂ) V).hermitianSignature = a) ∧
    (∀ᶠ t in 𝓝[<] (0 : ℝ), (halfForm ((ω * Circle.exp t : Circle) : ℂ) V).hermitianSignature = b) ∧
    a + b = 2 * s

/-- Where the matrix `V_ω` is nonsingular, the limiting average is its signature. -/
theorem isLimitingAverage_iff {V : Matrix (Fin r) (Fin r) ℤ} {ω : Circle}
    (hdet : (halfForm (ω : ℂ) V).det ≠ 0) {s : ℤ} :
    IsLimitingAverage V ω s ↔ (halfForm (ω : ℂ) V).hermitianSignature = s := by
  have h0 : ω * Circle.exp 0 = ω := by simp
  have hc : Continuous fun t : ℝ => halfForm ((ω * Circle.exp t : Circle) : ℂ) V := by
    have h1 : Continuous fun t : ℝ => ((ω * Circle.exp t : Circle) : ℂ) := by fun_prop
    refine continuous_matrix fun i j => ?_
    simp only [halfForm, levineTristramForm, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    fun_prop
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), (halfForm ((ω * Circle.exp t : Circle) : ℂ) V).hermitianSignature =
      (halfForm (ω : ℂ) V).hermitianSignature := by
    filter_upwards [IsCassonGordonSignature.eventually_hermitianSignature_eq
      (fun t => isHermitian_halfForm _ V) hc.continuousAt (by rwa [h0])] with t ht
    rwa [h0] at ht
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨t, h1, h2⟩ := (ha.and (h.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨u, h3, h4⟩ := (hb.and (h.filter_mono nhdsWithin_le_nhds)).exists
    omega
  · rintro rfl
    exact ⟨_, _, h.filter_mono nhdsWithin_le_nhds, h.filter_mono nhdsWithin_le_nhds, by ring⟩

/-- Where `V + Vᵀ` is nonsingular, the limiting average at `-1` is its signature. -/
theorem isLimitingAverage_neg_one_iff {V : Matrix (Fin r) (Fin r) ℤ} (hV : (V + Vᵀ).det ≠ 0)
    {s : ℤ} :
    IsLimitingAverage V (-1) s ↔ IsSignature.seifertMatrixSignature V = s := by
  have h0 : ((-1 : Circle) : ℂ) = -1 := by simp
  have e : ((V + Vᵀ).map (Int.cast : ℤ → ℝ)).map Complex.ofReal =
      (V + Vᵀ).map (Int.castRingHom ℂ) := by
    ext i j
    simp
  rw [isLimitingAverage_iff, h0, hermitianSignature_halfForm_neg_one]
  rw [h0, halfForm_neg_one, e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa using hV

/-- **The signature of a knot is the limiting average at `-1`** of the signatures of the hermitian
matrices of any of its Seifert matrices. -/
theorem isSignature_iff_isLimitingAverage (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (s : ℤ) :
    IsSignature K s ↔ ∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ),
      IsSeifertMatrix K V ∧ IsLimitingAverage V (-1) s := by
  constructor
  · rintro ⟨⟨r, V, hV⟩, h⟩
    exact ⟨r, V, hV, (isLimitingAverage_neg_one_iff hV.det_add_transpose_ne_zero).2 (h r V hV)⟩
  · rintro ⟨r, V, hV, h⟩
    refine ⟨⟨r, V, hV⟩, fun r' V' hV' => ?_⟩
    rw [isLimitingAverage_neg_one_iff hV.det_add_transpose_ne_zero] at h
    obtain ⟨D, hD⟩ := K.exists_isDiagramOf
    obtain ⟨P, o, hP⟩ := Diagram.PD.exists_presents D
    have e := hV.signature_mul_two_eq_of_isDiagramOf ⟨D, hP, hD⟩
    have e' := hV'.signature_mul_two_eq_of_isDiagramOf ⟨D, hP, hD⟩
    rw [← h]
    simp only [IsSignature.seifertMatrixSignature]
    omega

end Checks.LimitSignature
