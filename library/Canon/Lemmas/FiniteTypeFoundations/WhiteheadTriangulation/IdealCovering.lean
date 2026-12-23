/-
The four ideal tetrahedra of the Whitehead link cover its complement once.
-/
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Orientation
import Canon.Lemmas.Hyperbolic.IdealCycleVolume
import Canon.Lemmas.Hyperbolic.Whitehead.Volume
import Canon.Lemmas.MeasureTheory.TranslateCount

/-!
# The ideal tetrahedra of the Whitehead link

The translates of the four ideal tetrahedra of the octahedron cover hyperbolic space, and their
volumes add up to that of the complement of the Whitehead link. So they cover almost every point
once.

## Main results

* `FiniteTypeFoundations.Whitehead.place_mem_idealSimplex`
* `FiniteTypeFoundations.Whitehead.ae_sum_ncard_idealSimplex`
-/

noncomputable section

open Matrix Complex Set Topology MeasureTheory
open Hyperbolic hiding translation
open Hyperbolic.Whitehead
open Hyperbolic.IsBorromeanStructure (kleinCoord idealOctahedron)
open scoped MatrixGroups OnePoint

namespace FiniteTypeFoundations.Whitehead

/-- The points of a tetrahedron of the octahedron lie in the ideal simplex on its vertices. -/
theorem place_mem_idealSimplex (t : Fin 4) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    {p : UpperHalfSpace} (h : kleinCoord p = kleinPoint t x) :
    place p ∈ idealSimplex fun i => vertexPoint (octVertex t i) := by
  have hN := normSq_add_sq_pos p
  set D := (normSq p.z + p.t ^ 2 + 1) / 2 with hD
  have hD0 : 0 < D := by positivity
  have e : (fun i => vertexPoint (octVertex t i)) = ![∞, (((1 + I) / 2 : ℂ) : OnePoint ℂ),
      ((![I, I, 0, 1 + I] t : ℂ) : OnePoint ℂ), ((![1 + I, 0, 1, 1] t : ℂ) : OnePoint ℂ)] := by
    funext i
    fin_cases t <;> fin_cases i <;> rfl
  have hs : x 0 + x 1 + x 2 + x 3 = 1 := by
    simpa [Fin.sum_univ_four] using hx.2
  have h0 : D * kleinPoint t x 0 = p.z.re := by
    rw [← h, kleinCoord_zero, hD]
    field_simp
  have h1 : D * kleinPoint t x 1 = p.z.im := by
    rw [← h, kleinCoord_one, hD]
    field_simp
  have h2 : D * (x 0 - x 1) = D - 1 := by
    rw [show x 0 - x 1 = kleinPoint t x 2 by fin_cases t <;> rfl, ← h, kleinCoord_two, hD]
    field_simp
    ring
  have h3 : D * x 0 + D * x 1 + D * x 2 + D * x 3 = D := by
    linear_combination D * hs
  have hx0 := mul_nonneg hD0.le (hx.1 0)
  have hx1 := mul_nonneg hD0.le (hx.1 1)
  have hx2 := mul_nonneg hD0.le (hx.1 2)
  have hx3 := mul_nonneg hD0.le (hx.1 3)
  have hn : normSq p.z + p.t ^ 2 = 2 * D - 1 := by
    rw [hD]
    ring
  have hre : (place p).z.re = (p.z.re - p.z.im + 1) / 2 := by
    rw [place_apply_z]
    simp
    ring
  have him : (place p).z.im = (p.z.re + p.z.im + 1) / 2 := by
    rw [place_apply_z]
    simp
    ring
  rw [e, mem_idealSimplex_infty_iff]
  refine ⟨![2 * (D * x 1), D * x 2, D * x 3], fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> assumption
  · simp [Fin.sum_univ_three]
    linarith
  · apply Complex.ext
    · rw [hre]
      fin_cases t <;> simp [kleinPoint] at h0 h1 ⊢ <;> linarith
    · rw [him]
      fin_cases t <;> simp [kleinPoint] at h0 h1 ⊢ <;> linarith
  · rw [place_apply_t_sq, normSq_apply (place p).z, hre, him]
    rw [normSq_apply] at hn
    clear_value D
    fin_cases t <;> simp [kleinPoint, normSq_apply] at h0 h1 ⊢ <;> nlinarith

/-- The four vertices of a tetrahedron are distinct. -/
theorem injective_vertices (t : Fin 4) : Function.Injective fun i => vertexPoint (octVertex t i) :=
  injective_vertexPoint.comp (injective_octVertex t)

/-- Their cross-ratios are `i, -i, -i, i`. -/
theorem shape_vertices (t : Fin 4) :
    PreBloch.shape _ (injective_vertices t) = ![shapeI, shapeNegI, shapeNegI, shapeI] t := by
  rw [← shape_octData_eq]
  refine Subtype.ext ?_
  show PreBloch.crossRatio _ _ _ _ = PreBloch.crossRatio (octIdealization.point t 0)
    (octIdealization.point t 1) (octIdealization.point t 2) (octIdealization.point t 3)
  simp only [point_octIdealization]

/-- The volume of the complement of the Whitehead link is that of the four ideal tetrahedra. -/
theorem sum_volume_idealSimplex :
    ∑ t : Fin 4, volume (idealSimplex fun i => vertexPoint (octVertex t i)) = model.volume := by
  have hI := blochWignerHom_symbol_I shapeI rfl
  have hJ := blochWignerHom_symbol_neg_I shapeNegI rfl
  have hpos := lt_lobachevsky_pi_div_four
  rw [volume_eq_eight_mul_lobachevsky_of_Γ_eq_group model rfl]
  simp only [volume_idealSimplex _ (injective_vertices _), shape_vertices, Fin.sum_univ_four]
  have e : |2 * lobachevsky (Real.pi / 4)| = 2 * lobachevsky (Real.pi / 4) :=
    abs_of_pos (by linarith)
  simp only [Matrix.cons_val, hI, hJ, abs_neg, e]
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
  · congr 1
    ring
  all_goals linarith

/-- **The ideal tetrahedra cover almost every point once.** -/
theorem ae_sum_ncard_idealSimplex : ∀ᵐ p : UpperHalfSpace, ∑ t : Fin 4, octData.sign t *
    (SignType.sign (octData.idealization.shape t).1.im : ℤ) *
      ({γ : group | γ.1 p ∈ idealSimplex (octData.idealization.point t)}.ncard : ℤ) = 1 := by
  have hpt (t : Fin 4) : octData.idealization.point t = fun i => vertexPoint (octVertex t i) :=
    funext (point_octIdealization t)
  obtain ⟨F, -, -, hF, -⟩ := model.exists_fundamentalDomain MeasurableSet.univ
    fun p => ⟨1, model.Γ.one_mem, trivial⟩
  have := countable_group model
  have := measurableConstSMul_group model
  have := smulInvariantMeasure_group model
  have hvol := volume_eq_of_isFundamentalDomain hF
  refine (hF.ae_sum_ncard_eq_one (hvol ▸ volume_model_lt_top.ne)
    (fun t => (nullMeasurableSet_and_volume_idealSimplex _ (injective_vertices t)).1) (fun p => ?_)
    (sum_volume_idealSimplex.trans hvol).le).mono fun p hp => ?_
  · obtain ⟨γ, hγ, a, e⟩ := exists_mem_group_apply_eq_place p
    refine ⟨octTet (kleinCoord a), ⟨γ, hγ⟩, ?_⟩
    show γ p ∈ _
    rw [e]
    exact place_mem_idealSimplex _ (octBary_mem a.2) (kleinPoint_octBary _).symm
  · have h (t : Fin 4) : octData.sign t *
        (SignType.sign (octData.idealization.shape t).1.im : ℤ) = 1 := by
      rw [sign_octData, shape_octData_eq]
      fin_cases t <;> simp [octSign, shapeI, shapeNegI]
    simp only [h, one_mul, hpt]
    exact_mod_cast hp

end FiniteTypeFoundations.Whitehead

end
