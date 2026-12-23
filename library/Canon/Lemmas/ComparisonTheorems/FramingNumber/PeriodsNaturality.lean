/-
Values of relative classes on smooth relative cycles: smooth maps, and forms that are not smooth.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# Naturality of the values on smooth relative cycles

If the integrals of a form over the smooth relative cycles of a pair are the values of a relative
class, the same holds for the pull-backs of the form and of the class under a smooth map of pairs.
Smoothness of a form is not decided by its integrals: a form that is zero at the interior points
and on the vectors tangent to the boundary has integral zero over every smooth simplex.

## Main results

* `ComparisonTheorems.FramingNumber.chainIntegral_pullback_eq`: naturality.
* `ComparisonTheorems.FramingNumber.integral_eq_zero_of_boundary`,
  `ComparisonTheorems.FramingNumber.integral_eq_zero_of_forall_notMem_boundary`: forms that are zero at
  the interior points.
-/

open AlgebraicTopology Manifold
open scoped Manifold ContDiff

namespace ComparisonTheorems.FramingNumber

/-- **The values of a class on smooth relative cycles are natural**: if they are the integrals of a
form, the values of the pull-back of the class under a smooth map of pairs are the integrals of the
pull-back of the form. -/
theorem chainIntegral_pullback_eq {E H E' H' M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] {S : Set M} {T : Set N} {q : ℕ} {f : M → N}
    (hf : ContMDiff I J ∞ f) (hS : Set.MapsTo f S T)
    {η : (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ} {c : relativeCohomology ℤ N ℤ T q}
    (h : ∀ (z : SmoothSimplex J N q →₀ ℤ)
      (hz : singularChainBoundary N q (toSingularChain q z) ∈ singularChainsIn N T (q - 1)),
      chainIntegral J η z = relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz c)
    (z : SmoothSimplex I M q →₀ ℤ)
    (hz : singularChainBoundary M q (toSingularChain q z) ∈ singularChainsIn M S (q - 1)) :
    chainIntegral I (pullback I J f η) z = relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz
      (relativeCohomology.map ℤ ℤ q ⟨f, hf.continuous⟩ hS c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have h1 := toSingularChain_pushChain hf q z
  rw [← chainIntegral_pushChain hf, h _ (by
    rw [h1, singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ (fun _ hx => hS hx) hz)]
  refine congrArg _ ((congrArg (Finsupp.linearCombination ℤ φ.1) h1).trans ?_)
  exact (linearCombination_singularCochainMap_eq (R := ℤ) q _ φ.1 _).symm

/-- **A form carried by the boundary has integral zero over every smooth simplex**: where a simplex
meets the boundary, its derivatives are tangent to the boundary. -/
theorem integral_eq_zero_of_boundary {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {q : ℕ}
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ x ∉ (𝓡∂ n).boundary M, η x = 0)
    (h' : ∀ x ∈ (𝓡∂ n).boundary M, ∀ v : Fin q → EuclideanSpace ℝ (Fin n),
      (∀ j, v j 0 = 0) → η x v = 0) (s : SmoothSimplex (𝓡∂ n) M q) :
    s.integral (𝓡∂ n) η = 0 := by
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  by_cases hb : s.affine (𝓡∂ n) x ∈ (𝓡∂ n).boundary M
  · obtain ⟨V, g, hV, hsub, hg, hσ⟩ := s.exists_contMDiffOn_affine
    have hgx := ((hg x (hsub hx)).contMDiffAt (hV.mem_nhds (hsub hx))).mdifferentiableAt (by simp)
    have hd : (show (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderivWithin 𝓘(ℝ, Fin q → ℝ) (𝓡∂ n) (s.affine (𝓡∂ n)) (affineSimplex q) x) =
          mfderiv 𝓘(ℝ, Fin q → ℝ) (𝓡∂ n) g x :=
      (mfderivWithin_congr hσ (hσ x hx)).trans
        (mfderivWithin_eq_mfderiv (AffineSimplex.uniqueMDiffWithinAt hx) hgx)
    exact h' _ hb _ fun j => (congrArg (fun L => L (Pi.single j 1) 0) hd).trans
      (mfderiv_apply_zero_eq_zero hgx BoundarylessManifold.isInteriorPoint (hσ x hx ▸ hb) _)
  · rw [h _ hb]
    rfl

/-- **A form of top degree that is zero at the interior points has integral zero over every smooth
simplex.** -/
theorem integral_eq_zero_of_forall_notMem_boundary {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin n]→L[ℝ] ℝ}
    (h : ∀ x ∉ (𝓡∂ n).boundary M, η x = 0) (s : SmoothSimplex (𝓡∂ n) M n) :
    s.integral (𝓡∂ n) η = 0 := by
  refine integral_eq_zero_of_boundary h (fun x _ v hv => ?_) s
  refine AlternatingMap.map_linearDependent
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from η x).toAlternatingMap v fun hi => ?_
  have h1 : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hv)
  rw [hi.span_eq_top_of_card_eq_finrank (by simp)] at h1
  simpa using h1 (Submodule.mem_top (x := EuclideanSpace.single 0 1))

end ComparisonTheorems.FramingNumber
