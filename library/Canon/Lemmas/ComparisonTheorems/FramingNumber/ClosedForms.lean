/-
Forms with the periods of a relative class are closed and vanish on the subset.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FundamentalValue
import Canon.Lemmas.Checks.DifferentialCharacter.Curvature

/-!
# Forms with the periods of a relative class

A smooth form whose integrals over the smooth relative cycles of a pair `(M, S)` are the values of a
class in `H^q(M, S; ℤ)` is closed, and its pull-back by a smooth map into `S` is zero.  For `S = ∂M`
it vanishes on the vectors tangent to `∂M`.

## Main results

* `ComparisonTheorems.FramingNumber.eq_zero_of_integral_eq_zero`: a form is determined by its integrals.
* `ComparisonTheorems.FramingNumber.extDeriv_eq_zero_of_periods`: the form is closed.
* `ComparisonTheorems.FramingNumber.pullback_eq_zero_of_periods`,
  `ComparisonTheorems.FramingNumber.apply_eq_zero_of_periods`: it vanishes on the boundary.
-/

open AlgebraicTopology Manifold
open scoped ContDiff Topology

namespace ComparisonTheorems.FramingNumber

/-- A relative class has the value zero on the boundary of a chain up to a chain of the subset. -/
theorem evalChain_eq_zero {R A X : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [TopologicalSpace X] {S : Set X} {n : ℕ} {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1)) (h : HomologousRel S 0 z)
    (c : relativeCohomology R X A S n) : relativeCohomology.evalChain R A z hz c = 0 := by
  rw [← evalChain_eq_of_homologousRel (by rw [map_zero]; exact Submodule.zero_mem _) hz h c]
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact map_zero (Finsupp.linearCombination ℤ (φ : singularCochain X A n))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {q : ℕ}

/-- **A form is determined by its integrals**: a smooth form with integral zero over every smooth
simplex is zero. -/
theorem eq_zero_of_integral_eq_zero {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) (h : ∀ s : SmoothSimplex I M q, s.integral I η = 0) : η = 0 := by
  cases q with
  | zero =>
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h1 : (SmoothSimplex.const I M 0 x).affine I 0 = x := by
      simp [SmoothSimplex.affine, SmoothSimplex.const_apply]
    rw [Subsingleton.elim v ![]]
    exact (form_apply_congr_point η h1.symm ![]).trans
      ((SmoothSimplex.integral_zero_form _ η).symm.trans (h _))
  | succ k =>
    exact Checks.DifferentialCharacter.eq_zero_of_forall_integral hη fun s =>
      ⟨0, by rw [h, Int.cast_zero]⟩

variable {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm I η) {S : Set M}
  {c : relativeCohomology ℤ M ℤ S q}
  (h : ∀ (z : SmoothSimplex I M q →₀ ℤ)
    (hz : singularChainBoundary M q (toSingularChain q z) ∈ singularChainsIn M S (q - 1)),
    chainIntegral I η z = relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz c)

include hη h

/-- **A form with the periods of a relative class is closed.** -/
theorem extDeriv_eq_zero_of_periods : Manifold.extDeriv I η = 0 := by
  refine eq_zero_of_integral_eq_zero hη.extDeriv fun s => ?_
  have h1 := singularChainBoundary_toSingularChain q (Finsupp.single s 1)
  have hz : singularChainBoundary M q (toSingularChain q (chainBoundary q (Finsupp.single s 1))) ∈
      singularChainsIn M S (q - 1) := by
    rw [← h1, singularChainBoundary_singularChainBoundary_succ]
    exact Submodule.zero_mem _
  have h2 := h _ hz
  rw [← chainIntegral_extDeriv hη, chainIntegral_single, Int.cast_one, one_mul,
    evalChain_eq_zero hz ⟨_, 0, Submodule.zero_mem _, h1.trans (by rw [sub_zero, sub_zero])⟩] at h2
  exact h2.trans Int.cast_zero

/-- **A form with the periods of a class relative to `S` vanishes on `S`**: its pull-back by a
smooth map into `S` is zero. -/
theorem pullback_eq_zero_of_periods {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {f : N → M} (hf : ContMDiff J I ∞ f)
    (hS : ∀ y, f y ∈ S) : pullback J I f η = 0 := by
  refine eq_zero_of_integral_eq_zero (hη.pullback hf) fun s => ?_
  have h1 : toSingularChain q (Finsupp.single (s.map hf) 1) ∈ singularChainsIn M S q := by
    rw [toSingularChain_single, mem_singularChainsIn_iff]
    intro σ hσ t
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)]
    exact ((s.map hf).toSingular_apply t).symm ▸ hS _
  have h2 := h (Finsupp.single (s.map hf) 1) (singularChainBoundary_mem_singularChainsIn h1)
  rw [chainIntegral_single, Int.cast_one, one_mul, SmoothSimplex.integral_map,
    evalChain_eq_zero _ ⟨0, _, h1, by simp⟩] at h2
  exact h2.trans Int.cast_zero

omit hη h in
/-- A smooth map into the boundary with given partial derivatives at a point: these are vectors that
lead from the coordinates of the point along the boundary of the model. -/
theorem exists_contMDiff_boundary {x : M} {V : Submodule ℝ E}
    (hV : ∀ w ∈ V, extChartAt I x x + w ∈ frontier (Set.range I)) {v : Fin q → E}
    (hv : ∀ j, v j ∈ V) :
    ∃ f : (Fin q → ℝ) → M, ContMDiff 𝓘(ℝ, Fin q → ℝ) I ∞ f ∧ (∀ t, f t ∈ I.boundary M) ∧ f 0 = x ∧
      ∀ j, mfderiv 𝓘(ℝ, Fin q → ℝ) I f 0 (Pi.single j 1) = v j := by
  set e := extChartAt I x with he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ j, ‖v j‖ < r := by
    refine ⟨r / (∑ j, ‖v j‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let s : (Fin q → ℝ) → E := fun t => e x + ∑ j, (δ * Real.sin (t j / δ)) • v j
  have hs : ContDiff ℝ ∞ s := by
    refine contDiff_const.add (ContDiff.sum fun j _ => ContDiff.smul ?_ contDiff_const)
    exact contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_apply ℝ ℝ j).div_const δ))
  have hsf : ∀ t, s t ∈ frontier (Set.range I) := fun t =>
    hV _ (V.sum_mem fun j _ => V.smul_mem _ (hv j))
  have hst : ∀ t, s t ∈ e.target := fun t => by
    refine hball ⟨?_, I.isClosed_range.frontier_subset (hsf t)⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans_lt (hδr.trans_le' ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hδ.le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)
  have hf : ContMDiff 𝓘(ℝ, Fin q → ℝ) I ∞ (e.symm ∘ s) :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff hs.contMDiff hst
  have hs0 : s 0 = e x := by simp [s]
  have hfx : (e.symm ∘ s) 0 = x := by
    rw [Function.comp_apply, hs0]
    exact extChartAt_to_inv x
  have hes : e ∘ e.symm ∘ s = s := funext fun t => e.right_inv (hst t)
  refine ⟨e.symm ∘ s, hf, fun t => ?_, hfx, fun j => ?_⟩
  · refine (I.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => ?_
    have h1 := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x)
      (extChartAt_source (I := I) x ▸ e.map_target (hst t))).1 hi
    have h2 := interior_mono (extChartAt_target_subset_range (I := I) x) h1
    exact (hsf t).2 (congrFun hes t ▸ h2)
  · have h1 : HasDerivAt (fun t : ℝ => δ * Real.sin (t / δ)) 1 0 := by
      simpa [hδ.ne'] using (((hasDerivAt_id (0 : ℝ)).div_const δ).sin).const_mul δ
    have hd : HasFDerivAt s (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ)
        j).smulRight (v j)) 0 := by
      refine (HasFDerivAt.fun_sum fun j _ => ?_).const_add (e x)
      simpa using (h1.comp_hasFDerivAt (0 : Fin q → ℝ) (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin q => ℝ) j).hasFDerivAt).smul_const (v j)
    have h2 := mfderiv_comp (0 : Fin q → ℝ) (I := 𝓘(ℝ, Fin q → ℝ)) (I' := I) (I'' := 𝓘(ℝ, E))
      (g := e) (f := e.symm ∘ s)
      (hfx.symm ▸ mdifferentiableAt_extChartAt (mem_chart_source H x))
      (hf.mdifferentiableAt (by simp))
    rw [hes, mfderiv_eq_fderiv, hd.fderiv] at h2
    have h3 : ∀ y, y = x → ∀ w : E, (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) e y) w = w := by
      rintro _ rfl w
      rw [he, mfderiv_extChartAt_self]
      rfl
    refine (h3 _ hfx _).symm.trans ((congrArg (fun L : (Fin q → ℝ) →L[ℝ] E => L (Pi.single j 1))
      h2).symm.trans ?_)
    rw [sum_apply, Finset.sum_eq_single j] <;> simp +contextual

omit hη h in
/-- A form with the periods of a class relative to the boundary vanishes on the vectors that lead
along the boundary of the model. -/
theorem apply_eq_zero_of_periods_boundary (hη : IsSmoothForm I η)
    {c : relativeCohomology ℤ M ℤ (I.boundary M) q}
    (h : ∀ (z : SmoothSimplex I M q →₀ ℤ) (hz : singularChainBoundary M q (toSingularChain q z) ∈
      singularChainsIn M (I.boundary M) (q - 1)),
      chainIntegral I η z = relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz c) {x : M}
    {V : Submodule ℝ E} (hV : ∀ w ∈ V, extChartAt I x x + w ∈ frontier (Set.range I))
    {v : Fin q → E} (hv : ∀ j, v j ∈ V) : η x v = 0 := by
  obtain ⟨f, hf, hfS, rfl, hd⟩ := exists_contMDiff_boundary hV hv
  have h1 := congrArg (fun θ : (Fin q → ℝ) [⋀^Fin q]→L[ℝ] ℝ => θ fun j => Pi.single j 1)
    (congrFun (pullback_eq_zero_of_periods hη h hf hfS) 0)
  exact (congrArg (η (f 0)) (funext fun j => (hd j).symm)).trans h1

omit hη h in
/-- **On a manifold with boundary a form with the periods of a class relative to the boundary
vanishes on the vectors tangent to the boundary.** -/
theorem apply_eq_zero_of_periods {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡∂ n) η)
    {c : relativeCohomology ℤ M ℤ ((𝓡∂ n).boundary M) q}
    (h : ∀ (z : SmoothSimplex (𝓡∂ n) M q →₀ ℤ)
      (hz : singularChainBoundary M q (toSingularChain q z) ∈
        singularChainsIn M ((𝓡∂ n).boundary M) (q - 1)),
      chainIntegral (𝓡∂ n) η z = relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz c)
    {x : M} (hx : x ∈ (𝓡∂ n).boundary M) {v : Fin q → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j, v j 0 = 0) : η x v = 0 := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap
  refine apply_eq_zero_of_periods_boundary hη h (V := V) (fun w hw => ?_) hv
  have hx' := (𝓡∂ n).isBoundaryPoint_iff.1 hx
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hx' ⊢
  show (0 : ℝ) = extChartAt (𝓡∂ n) x x 0 + w 0
  rw [← show (0 : ℝ) = extChartAt (𝓡∂ n) x x 0 from hx', show w 0 = 0 from hw, add_zero]

end ComparisonTheorems.FramingNumber
