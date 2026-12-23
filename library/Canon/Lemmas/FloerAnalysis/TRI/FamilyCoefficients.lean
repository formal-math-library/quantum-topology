/-
Families of endomorphisms of the tangent spaces over a parameter space, through their coefficients.
-/
import Canon.Lemmas.HeegaardFloer.PathCoefficients

/-!
# Coefficients of a family over a parameter space

A family `J a` of fields of endomorphisms of the tangent spaces, for `a` in a subset `D` of a
normed space (the triangle, for instance), that acts smoothly on `D × TX` has in every chart
coefficients that are smooth functions of `a` and of the coordinates.  The coefficients of `J a`
are those of the constant path at `J a`; the converse is
`FloerAnalysis.Scaling.contMDiffOn_of_coefficients_param`.

## Main results

* `FloerAnalysis.contDiffOn_coefficients_family`: a smooth family has smooth coefficients.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {D : Set P}

/-- A family that acts smoothly on the tangent bundle has smooth coefficients in every chart. -/
theorem contDiffOn_coefficients_family [FiniteDimensional ℝ E]
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (D ×ˢ univ)) (x₀ : X) :
    ContDiffOn ℝ ∞ (fun a : P × E => coefficients (fun _ => J a.1) x₀ (0, a.2))
      (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  refine contDiffOn_clm_apply.2 fun v => contMDiffOn_iff_contDiffOn.1 ?_
  set χ := extChartAt 𝓘(ℝ, E) x₀ with hχ
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x₀
  have hsrc : ∀ y ∈ χ.target, χ.symm y ∈ (chartAt E x₀).source := fun y hy => by
    simpa [hχ, extChartAt_source] using χ.map_target hy
  -- the vector with coordinates `v` at the point with coordinates `y`
  have hlift : ContMDiffOn 𝓘(ℝ, P × E) 𝓘(ℝ, E).tangent ∞
      (fun a : P × E => e.toOpenPartialHomeomorph.symm (χ.symm a.2, v)) (D ×ˢ χ.target) :=
    (Bundle.Trivialization.contMDiffOn_symm e).comp
      (((contMDiffOn_extChartAt_symm x₀).comp contDiff_snd.contMDiff.contMDiffOn
        fun _ ha => ha.2).prodMk contMDiffOn_const) fun a ha => e.mem_target.2 (hsrc _ ha.2)
  have hout := (Bundle.Trivialization.contMDiffOn (n := ∞) e).comp
    (hJ.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk hlift) fun a ha => ⟨ha.1, mem_univ _⟩)
    fun a ha => e.mem_source.2 (by
      show (e.toOpenPartialHomeomorph.symm (χ.symm a.2, v)).1 ∈ e.baseSet
      rw [e.proj_symm_apply' (hsrc _ ha.2)]
      exact hsrc _ ha.2)
  refine (contMDiff_snd.comp_contMDiffOn hout).congr fun a ha => ?_
  have hs : e.toOpenPartialHomeomorph.symm (χ.symm a.2, v) =
      (⟨χ.symm a.2, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm a.2 v⟩ : TangentBundle 𝓘(ℝ, E) X) := by
    rw [← e.mk_symm (hsrc _ ha.2) v, ← e.symmL_apply (R := ℝ) (hsrc _ ha.2),
      TangentBundle.symmL_trivializationAt (hsrc _ ha.2), χ.right_inv ha.2,
      modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    rfl
  simp only [Function.comp_apply]
  rw [hs, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hsrc _ ha.2),
    TangentBundle.continuousLinearMapAt_trivializationAt (hsrc _ ha.2)]
  rfl

end FloerAnalysis
