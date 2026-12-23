/-
Tests of the forms that represent a class relative to the boundary.
-/
import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.ComparisonTheorems.FramingNumber.IntervalForm
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PeriodsNaturality
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SamePeriods
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.FurtherNotions.FramingNumber.RepresentsClass

/-!
# Tests of the forms that represent a class relative to the boundary

* Such a form is closed and vanishes on the vectors tangent to the boundary (`extDeriv_eq_zero`,
  `apply_eq_zero_of_mem_boundary`).
* On a compact manifold every class is represented by a form, which determines it up to torsion
  (`exists_representsClass`, `exists_zsmul_sub_eq_zero`).  The other forms that represent the class
  are the sums of this one and `dθ`, for the forms `θ` that vanish on the vectors tangent to the
  boundary (`representsClass_iff_exists`).
* Sums, negatives and pull-backs (`add`, `neg`, `pullback`).
* On the unit interval `dt` represents a class with the value one on a path from `0` to `1`, so
  that it does not represent zero, although it is exact (`exists_representsClass_interval`,
  `evalChain_interval`, `not_representsClass_interval`).
* The integral of a form that vanishes near the boundary is the value of its class on the
  fundamental class (`integral_eq_evalChain`).
* On a manifold without boundary these are the forms with an integral class in the sense of
  `Manifold.HasRealImage` (`exists_representsClass_mk_iff`).
-/

namespace ComparisonTheorems.FramingNumber.RepresentsClassTest

open AlgebraicTopology Manifold
open scoped Manifold ContDiff Topology

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {q : ℕ} {η η' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
  {c c' : relativeCohomology ℤ M ℤ (I.boundary M) q}

/-- **The form is closed.** -/
theorem extDeriv_eq_zero (h : RepresentsClass I η c) : Manifold.extDeriv I η = 0 :=
  extDeriv_eq_zero_of_periods h.1 h.2

/-- The sum of two forms represents the sum of their classes. -/
theorem add (h : RepresentsClass I η c) (h' : RepresentsClass I η' c') :
    RepresentsClass I (η + η') (c + c') :=
  ⟨h.1.add h'.1, fun z hz => by
    rw [chainIntegral_add h.1 h'.1, h.2 z hz, h'.2 z hz, map_add, Int.cast_add]⟩

/-- The negative of a form represents the negative of its class. -/
theorem neg (h : RepresentsClass I η c) : RepresentsClass I (-η) (-c) :=
  ⟨h.1.neg, fun z hz => by rw [chainIntegral_neg, h.2 z hz, map_neg, Int.cast_neg]⟩

end General

/-- The pull-back of a form by a smooth map that carries boundary to boundary represents the
pull-back of its class. -/
theorem pullback {E H M E' H' N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {q : ℕ} {η : (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ}
    {c : relativeCohomology ℤ N ℤ (J.boundary N) q} (h : RepresentsClass J η c) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hb : Set.MapsTo f (I.boundary M) (J.boundary N)) :
    RepresentsClass I (Manifold.pullback I J f η)
      (relativeCohomology.map ℤ ℤ q ⟨f, hf.continuous⟩ hb c) :=
  ⟨h.1.pullback hf, chainIntegral_pullback_eq hf hb h.2⟩

section Boundary

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {q : ℕ} {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ}
  {c c' : relativeCohomology ℤ M ℤ ((𝓡∂ n).boundary M) q}

/-- **The form vanishes on the vectors tangent to the boundary.** -/
theorem apply_eq_zero_of_mem_boundary (h : RepresentsClass (𝓡∂ n) η c) {x : M}
    (hx : x ∈ (𝓡∂ n).boundary M) {v : Fin q → EuclideanSpace ℝ (Fin n)} (hv : ∀ j, v j 0 = 0) :
    η x v = 0 :=
  apply_eq_zero_of_periods h.1 h.2 hx hv

variable [T2Space M] [CompactSpace M]

/-- **Every class of a compact manifold is represented by a form.** -/
theorem exists_representsClass (c : relativeCohomology ℤ M ℤ ((𝓡∂ n).boundary M) q) :
    ∃ η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ, RepresentsClass (𝓡∂ n) η c :=
  exists_isSmoothForm_forall_chainIntegral_eq c

/-- **The form determines the class up to torsion.** -/
theorem exists_zsmul_sub_eq_zero (h : RepresentsClass (𝓡∂ n) η c)
    (h' : RepresentsClass (𝓡∂ n) η c') : ∃ k : ℤ, k ≠ 0 ∧ k • (c - c') = 0 :=
  FramingNumber.exists_zsmul_sub_eq_zero h.2 h'.2

/-- **De Rham's theorem**: the forms that represent a class are those of one coset of the exterior
derivatives of the forms that vanish on the vectors tangent to the boundary. -/
theorem representsClass_iff_exists
    {η η' : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {c : relativeCohomology ℤ M ℤ ((𝓡∂ n).boundary M) (q + 1)} (h : RepresentsClass (𝓡∂ n) η c) :
    RepresentsClass (𝓡∂ n) η' c ↔ ∃ θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ n) θ ∧ (∀ x ∈ (𝓡∂ n).boundary M, ∀ v : Fin q → EuclideanSpace ℝ (Fin n),
        (∀ j, v j 0 = 0) → θ x v = 0) ∧ η' = η + Manifold.extDeriv (𝓡∂ n) θ :=
  forall_chainIntegral_eq_iff h.1 h.2

end Boundary

/-- **The value on the fundamental class** of a compact manifold is the integral of the form, if it
vanishes near the boundary. -/
theorem integral_eq_evalChain {m : ℕ} {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) P] [IsManifold (𝓡 m) ∞ P]
    {o : Manifold.Orientation (𝓡 m) P} (W : BordismB.Bounding (𝓡 m) P o)
    [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))]
    [BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))]
    {η : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 m)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    {c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) (m + 1)}
    (h : RepresentsClass ((𝓡∂ 1).prod (𝓡 m)) η c)
    (h0 : ∀ x ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier, ∀ᶠ y in 𝓝 x, η y = 0)
    {z : singularChain W.carrier (m + 1)} (hz : IsFundamentalCycle W.orientation z) :
    Manifold.integral ((𝓡∂ 1).prod (𝓡 m)) W.orientation η =
      relativeCohomology.evalChain ℤ ℤ z hz.2.1 c :=
  FramingNumber.integral_eq_evalChain W h.1 h0 h.2 hz

/-- **The link with `Manifold.HasRealImage`**: on a manifold without boundary a smooth form
represents the class of a cocycle exactly if it has the class of the restriction of the cocycle to
smooth chains. -/
theorem exists_representsClass_mk_iff {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] {k : ℕ}
    (φ : relativeCocycles ℤ M ℤ (I.boundary M) (k + 1)) : ∃ s : smoothCocycles I M k,
      (∀ z, s.1 z = Finsupp.linearCombination ℤ φ.1 (toSingularChain (k + 1) z)) ∧
        ∀ η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ,
          RepresentsClass I η (Submodule.Quotient.mk φ) ↔
            IsSmoothForm I η ∧ HasRealImage (smoothCohomology.mk s) η := by
  refine ⟨⟨Finsupp.linearCombination ℤ φ.1 ∘ₗ toSingularChain (k + 1), ?_⟩, fun _ => rfl,
    fun η => and_congr_right fun _ => ⟨fun h => ⟨_, rfl, fun z hz => h z ?_⟩, ?_⟩⟩
  · refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
    show Finsupp.linearCombination ℤ φ.1 (toSingularChain (k + 1) (chainBoundary (k + 1) w)) = 0
    rw [← singularChainBoundary_toSingularChain, ← linearCombination_singularCoboundary_eq (R := ℤ),
      (mem_relativeCocycles_iff.1 φ.2).2]
    simp
  · rw [singularChainBoundary_toSingularChain, hz, map_zero]
    exact Submodule.zero_mem _
  · rintro ⟨s, hs, h⟩ z hz
    have h0 := eq_zero_of_mem_singularChainsIn_empty
      (ModelWithCorners.Boundaryless.boundary_eq_empty (I := I)) hz
    rw [singularChainBoundary_toSingularChain] at h0
    have hz0 : chainBoundary k z = 0 := toSingularChain_injective k (h0.trans (map_zero _).symm)
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.eq _).1 hs
    have h1 : ψ (chainBoundary k z) =
        s.1 z - Finsupp.linearCombination ℤ φ.1 (toSingularChain (k + 1) z) :=
      LinearMap.congr_fun hψ z
    rw [hz0, map_zero] at h1
    exact (h z hz0).trans (congrArg _ (sub_eq_zero.1 h1.symm))

/-! ### The unit interval -/

/-- On the unit interval the form `dt` represents a class relative to the two ends. -/
theorem exists_representsClass_interval :
    ∃ c, RepresentsClass (𝓡∂ 1) (differential (𝓡∂ 1) ((↑) : unitInterval → ℝ)) c :=
  ⟨integralClass continuous_subtype_val coe_eq_of_mem_boundary,
    (isSmoothForm_functionForm contMDiff_subtypeVal_Icc).extDeriv,
    chainIntegral_differential contMDiff_subtypeVal_Icc coe_eq_of_mem_boundary⟩

/-- The value of this class on a path from `0` to `1` is one. -/
theorem evalChain_interval
    {c : relativeCohomology ℤ unitInterval ℤ ((𝓡∂ 1).boundary unitInterval) 1}
    (h : RepresentsClass (𝓡∂ 1) (differential (𝓡∂ 1) ((↑) : unitInterval → ℝ)) c) :
    relativeCohomology.evalChain ℤ ℤ (toSingularChain 1 (Finsupp.single intervalSimplex 1))
      boundary_intervalSimplex_mem c = 1 := by
  have h1 := h.2 _ boundary_intervalSimplex_mem
  rw [chainIntegral_intervalSimplex] at h1
  exact_mod_cast h1.symm

/-- The exact form `dt` does not represent zero. -/
theorem not_representsClass_interval :
    ¬ RepresentsClass (𝓡∂ 1) (differential (𝓡∂ 1) ((↑) : unitInterval → ℝ)) 0 := fun h => by
  have h1 := evalChain_interval h
  rw [map_zero] at h1
  exact zero_ne_one h1

end ComparisonTheorems.FramingNumber.RepresentsClassTest
