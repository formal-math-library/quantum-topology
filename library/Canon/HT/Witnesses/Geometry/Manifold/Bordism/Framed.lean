import Canon.Geometry.Manifold.Bordism.Framed

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

namespace HT.Witnesses.Geometry.Manifold.Bordism.Framed

/-- The quadratic map `ℝ⁴ → ℝ³` underlying the Hopf map:
`(a, b, c, d) ↦ (a² + b² - c² - d², 2(ac + bd), 2(bc - ad))`. -/
def hopfPoly (x : 𝔼 4) : 𝔼 3 :=
  WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2, 2 * (x 0 * x 2 + x 1 * x 3),
    2 * (x 1 * x 2 - x 0 * x 3)]

theorem contDiff_hopfPoly : ContDiff ℝ ∞ hopfPoly := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : 𝔼 4 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun j => ?_)
  fin_cases j
  · exact (((h 0).pow 2).add ((h 1).pow 2)).sub ((h 2).pow 2) |>.sub ((h 3).pow 2)
  · exact contDiff_const.mul (((h 0).mul (h 2)).add ((h 1).mul (h 3)))
  · exact contDiff_const.mul (((h 1).mul (h 2)).sub ((h 0).mul (h 3)))

theorem hopfPoly_mem_sphere (p : 𝕊 3) : hopfPoly p ∈ Metric.sphere (0 : 𝔼 3) 1 := by
  have h := EuclideanSpace.real_norm_sq_eq p.1
  rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_four] at h
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [hopfPoly, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-(p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + 1)) * h

/-- The Hopf map `η : S³ → S²`, the first target of the `HopfLinkingDatum` obligation row. -/
def hopfMap : 𝕊 3 → 𝕊 2 :=
  Set.codRestrict (fun p : 𝕊 3 => hopfPoly p) _ hopfPoly_mem_sphere

/-- The Hopf map is smooth, `S³` and `S²` with their sphere manifold structures. -/
theorem contMDiff_hopfMap : ContMDiff (𝓡 3) (𝓡 2) ∞ hopfMap :=
  have : Fact (Module.finrank ℝ (𝔼 4) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (𝔼 3) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ContMDiff.codRestrict_sphere (contDiff_hopfPoly.contMDiff.comp contMDiff_coe_sphere) _

end HT.Witnesses.Geometry.Manifold.Bordism.Framed
