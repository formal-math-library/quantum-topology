/-
Adding a point to an unordered tuple is locally a biholomorphism off the old points.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Adding a point is a local biholomorphism

At a tuple and a point that is none of its points the derivative of `appendPoint` is bijective
and commutes with `i`; a map into `Sym^d(S) × S` whose composite with `appendPoint` is smooth is
then smooth.

## Main results

* `FloerAnalysis.bijective_mfderiv_appendPoint`: the complex derivative is bijective.
* `FloerAnalysis.bijective_mfderiv_appendPoint_real`,
  `FloerAnalysis.mfderiv_appendPoint_real_smul_I`: the real derivative is bijective and commutes
  with `i`.
* `FloerAnalysis.contMDiffAt_of_appendPoint_comp`,
  `FloerAnalysis.contMDiffAt_complex_of_appendPoint_comp`: smoothness and holomorphy descend
  along `appendPoint`.
-/

open Polynomial Topology Set SymmetricProductSpace Filter

open scoped Manifold ContDiff

namespace FloerAnalysis

variable {d : ℕ}

/-- The derivative of the product with a linear factor is bijective where the root of the factor
is no root of the other factor. -/
theorem bijective_fderiv_appendCoefficients {a : (Fin d → ℂ) × ℂ}
    (ha : (monicPolynomial a.1).eval a.2 ≠ 0) :
    Function.Bijective (fderiv ℂ (appendCoefficients d) a) :=
  ⟨injective_fderiv_appendCoefficients ha,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℂ (appendCoefficients d) a).toLinearMap) (by simp)).1
        (injective_fderiv_appendCoefficients ha)⟩

variable {S : Type*} [TopologicalSpace S]

/-- In the coordinates of a chart the polynomial of a tuple does not vanish at a point that is
none of its points. -/
theorem eval_chart_ne_zero {φ : OpenPartialHomeomorph S ℂ} {p : SymmetricProductSpace S d × S}
    (hp : p.2 ∉ points p.1) (h1 : p.1 ∈ (chart φ).source) (h2 : p.2 ∈ φ.source) :
    (monicPolynomial (chart φ p.1)).eval (φ p.2) ≠ 0 := by
  rw [show chart φ p.1 = coefficients φ p.1 from rfl, monicPolynomial_coefficients,
    eval_multiset_prod]
  simp only [Multiset.map_map, ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map, not_exists,
    Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero, not_and]
  exact fun x hx e => hp (φ.injOn h2 (h1 x hx) e ▸ hx)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The product with a linear factor, read between the product model and `ℂ^(d + 1)`, has its
derivative as manifold derivative. -/
theorem hasMFDerivAt_appendCoefficients (a : (Fin d → ℂ) × ℂ) :
    HasMFDerivAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) (appendCoefficients d) a
      (fderiv ℂ (appendCoefficients d) a) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ((contDiff_appendCoefficients (n := ω)).differentiable (by simp) a).hasFDerivAt.hasMFDerivAt

/-- Adding a point that is none of the points of the tuple has a bijective derivative. -/
theorem bijective_mfderiv_appendPoint {p : SymmetricProductSpace S d × S}
    (hp : p.2 ∉ points p.1) :
    Function.Bijective (mfderiv ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
      appendPoint p) := by
  obtain ⟨φ, hφ, h1, h2, h3⟩ := exists_chart_appendPoint p
  have heq : appendPoint =ᶠ[𝓝 p]
      fun q => (chart φ).symm (appendCoefficients d (chart φ q.1, φ q.2)) := by
    filter_upwards [((chart φ).open_source.prod φ.open_source).mem_nhds
      (show p ∈ (chart φ).source ×ˢ φ.source from ⟨h1, h2⟩)] with q hq
    refine ((chart φ).left_inv ?_).symm.trans (congrArg _ (coefficients_appendPoint φ q))
    intro x hx
    rw [points_appendPoint, Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hq.2
    · exact hq.1 x hx
  have htgt : appendCoefficients d (chart φ p.1, φ p.2) ∈ (chart (d := d + 1) φ).target := by
    rw [show appendCoefficients d (chart φ p.1, φ p.2) = chart φ (appendPoint p) from
      (coefficients_appendPoint φ p).symm]
    exact (chart φ).map_source h3
  rw [heq.mfderiv_eq]
  have hd : (chart (d := d) φ).MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) :=
    mdifferentiable_of_mem_atlas (chart_mem_atlas_symmetricProduct hφ)
  have hd' : (chart (d := d + 1) φ).MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ)
      𝓘(ℂ, Fin (d + 1) → ℂ) := mdifferentiable_of_mem_atlas (chart_mem_atlas_symmetricProduct hφ)
  have hs : φ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have hin : MDifferentiableAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
      (Prod.map (chart φ) φ) p :=
    (hd.mdifferentiableAt h1).prodMap (hs.mdifferentiableAt h2)
  have htot := HasMFDerivAt.comp p (hd'.mdifferentiableAt_symm htgt).hasMFDerivAt
    ((hasMFDerivAt_appendCoefficients (chart φ p.1, φ p.2)).comp p hin.hasMFDerivAt)
  rw [HasMFDerivAt.mfderiv (f := fun q : SymmetricProductSpace S d × S =>
      (chart (d := d + 1) φ).symm (appendCoefficients d (chart φ q.1, φ q.2))) htot]
  have hmap : Function.Bijective (mfderiv ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) (Prod.map (chart φ) φ) p) := by
    rw [mfderiv_prodMap (hd.mdifferentiableAt h1) (hs.mdifferentiableAt h2)]
    exact (hd.mfderiv_bijective h1).prodMap (hs.mfderiv_bijective h2)
  exact (hd'.symm.mfderiv_bijective htgt).comp
    ((bijective_fderiv_appendCoefficients (eval_chart_ne_zero hp h1 h2)).comp hmap)

/-- The real derivative of adding a point is the complex one. -/
theorem hasMFDerivAt_appendPoint_real (p : SymmetricProductSpace S d × S) :
    ∃ D : (Fin d → ℂ) × ℂ →L[ℂ] (Fin (d + 1) → ℂ),
      D = mfderiv ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) appendPoint p ∧
      HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) appendPoint p
        (D.restrictScalars ℝ) := by
  have hc := ((contMDiffAt_appendPoint (S := S) (d := d) p).mdifferentiableAt
    (by simp)).hasMFDerivAt
  refine ⟨mfderiv ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) appendPoint p, rfl,
    hc.1, ?_⟩
  have h2 : HasFDerivWithinAt
      (writtenInExtChartAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) p appendPoint)
      (mfderiv ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) appendPoint p :
        (Fin d → ℂ) × ℂ →L[ℂ] (Fin (d + 1) → ℂ))
      (Set.range ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)))
      (extChartAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) p p) := hc.2
  exact h2.restrictScalars ℝ

/-- The real derivative of adding a point that is none of the points of the tuple is bijective. -/
theorem bijective_mfderiv_appendPoint_real {p : SymmetricProductSpace S d × S}
    (hp : p.2 ∉ points p.1) :
    Function.Bijective (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      appendPoint p) := by
  obtain ⟨D, hD, h⟩ := hasMFDerivAt_appendPoint_real p
  rw [h.mfderiv]
  exact (hD ▸ bijective_mfderiv_appendPoint hp : Function.Bijective D)

/-- The real derivative of adding a point commutes with multiplication by `i`. -/
theorem mfderiv_appendPoint_real_smul_I (p : SymmetricProductSpace S d × S) (v : Fin d → ℂ)
    (τ : ℂ) :
    mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) appendPoint p
        ((Complex.I • v, Complex.I * τ) : (Fin d → ℂ) × ℂ) =
      (Complex.I • (show Fin (d + 1) → ℂ from
        mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) appendPoint p
          ((v, τ) : (Fin d → ℂ) × ℂ))) := by
  obtain ⟨D, -, h⟩ := hasMFDerivAt_appendPoint_real p
  rw [h.mfderiv]
  exact D.map_smul Complex.I (v, τ)

/-- Near a pair whose point is none of the points of the tuple, a holomorphic map takes the
coordinates of the longer tuple to those of the pair. -/
theorem exists_localInverse_appendPoint {p : SymmetricProductSpace S d × S}
    (hp : p.2 ∉ points p.1) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      p.1 ∈ (chart φ).source ∧ p.2 ∈ φ.source ∧ appendPoint p ∈ (chart φ).source ∧
      ∃ g : (Fin (d + 1) → ℂ) → (Fin d → ℂ) × ℂ,
        ContDiffAt ℂ ω g (chart φ (appendPoint p)) ∧
        ∀ᶠ q in 𝓝 p, g (chart φ (appendPoint q)) = (chart φ q.1, φ q.2) := by
  obtain ⟨φ, hφ, h1, h2, h3⟩ := exists_chart_appendPoint p
  set a : (Fin d → ℂ) × ℂ := (chart φ p.1, φ p.2) with ha
  set D : ((Fin d → ℂ) × ℂ) →L[ℂ] (Fin (d + 1) → ℂ) := fderiv ℂ (appendCoefficients d) a
  let e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d + 1) → ℂ) :=
    (LinearEquiv.ofBijective D.toLinearMap
      (bijective_fderiv_appendCoefficients (eval_chart_ne_zero hp h1 h2))).toContinuousLinearEquiv
  have hder : HasFDerivAt (appendCoefficients d)
      (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin (d + 1) → ℂ)) a := by
    refine ((contDiff_appendCoefficients (n := ω)).differentiable
      (by simp) a).hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun x => rfl
  have hcd : ContDiffAt ℂ ω (appendCoefficients d) a := contDiff_appendCoefficients.contDiffAt
  refine ⟨φ, hφ, h1, h2, h3, hcd.localInverse hder (by simp), ?_, ?_⟩
  · exact (show chart φ (appendPoint p) = appendCoefficients d a from
      coefficients_appendPoint φ p) ▸ hcd.to_localInverse hder (by simp)
  · have hc : ContinuousAt (fun q : SymmetricProductSpace S d × S => (chart φ q.1, φ q.2)) p :=
      (ContinuousAt.comp (f := Prod.fst) ((chart φ).continuousAt h1) continuousAt_fst).prodMk
        (ContinuousAt.comp (f := Prod.snd) (φ.continuousAt h2) continuousAt_snd)
    filter_upwards [hc.eventually (hcd.hasStrictFDerivAt' hder (by simp)).eventually_left_inverse]
      with q hq
    exact (congrArg _ (coefficients_appendPoint φ q)).trans hq

/-- A continuous map into `Sym^d(S) × S` is smooth at a point when its composite with
`appendPoint` is smooth there and the added point is none of the others. -/
theorem contMDiffAt_of_appendPoint_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → SymmetricProductSpace S d × S} {z : M} (hf : ContinuousAt f z)
    (hp : (f z).2 ∉ points (f z).1)
    (hu : ContMDiffAt I 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (fun y => appendPoint (f y)) z) :
    ContMDiffAt I ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ f z := by
  obtain ⟨φ, hφ, h1, h2, h3, g, hg, hinv⟩ := exists_localInverse_appendPoint hp
  have hd : chart (d := d) φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞
      (SymmetricProductSpace S d) :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ)
  have hd' : chart (d := d + 1) φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
      (SymmetricProductSpace S (d + 1)) :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ)
  have hcomp : ContMDiffAt I 𝓘(ℝ, (Fin d → ℂ) × ℂ) ∞
      (fun y => (chart φ (f y).1, φ (f y).2)) z := by
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => g (chart φ (appendPoint (f y))))
      (((hg.restrict_scalars ℝ).of_le le_top).contMDiffAt.comp z
        (((contMDiffOn_of_mem_maximalAtlas hd').contMDiffAt
          ((chart φ).open_source.mem_nhds h3)).comp z hu)) ?_
    filter_upwards [hf.eventually hinv] with y hy using hy.symm
  rw [contMDiffAt_prod_iff]
  refine ⟨?_, ?_⟩
  · refine (((contMDiffOn_symm_of_mem_maximalAtlas hd).contMDiffAt
      ((chart φ).open_target.mem_nhds ((chart φ).map_source h1))).comp z
        ((contDiff_fst.contMDiff.contMDiffAt).comp z hcomp)).congr_of_eventuallyEq ?_
    filter_upwards [hf.fst.eventually_mem ((chart φ).open_source.mem_nhds h1)] with y hy
    exact ((chart φ).left_inv hy).symm
  · refine (((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source h2))).comp z
        ((contDiff_snd.contMDiff.contMDiffAt).comp z hcomp)).congr_of_eventuallyEq ?_
    filter_upwards [hf.snd.eventually_mem (φ.open_source.mem_nhds h2)] with y hy
    exact (φ.left_inv hy).symm

/-- A continuous map into `Sym^d(S) × S` is holomorphic at a point when its composite with
`appendPoint` is holomorphic there and the added point is none of the others. -/
theorem contMDiffAt_complex_of_appendPoint_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → SymmetricProductSpace S d × S} {z : M} (hf : ContinuousAt f z)
    (hp : (f z).2 ∉ points (f z).1)
    (hu : ContMDiffAt I 𝓘(ℂ, Fin (d + 1) → ℂ) ω (fun y => appendPoint (f y)) z) :
    ContMDiffAt I ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ω f z := by
  obtain ⟨φ, hφ, h1, h2, h3, g, hg, hinv⟩ := exists_localInverse_appendPoint hp
  have hd : chart (d := d) φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω
      (SymmetricProductSpace S d) :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ)
  have hd' : chart (d := d + 1) φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + 1) → ℂ) ω
      (SymmetricProductSpace S (d + 1)) :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ)
  have hcomp : ContMDiffAt I 𝓘(ℂ, (Fin d → ℂ) × ℂ) ω
      (fun y => (chart φ (f y).1, φ (f y).2)) z := by
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => g (chart φ (appendPoint (f y))))
      (hg.contMDiffAt.comp z (((contMDiffOn_of_mem_maximalAtlas hd').contMDiffAt
        ((chart φ).open_source.mem_nhds h3)).comp z hu)) ?_
    filter_upwards [hf.eventually hinv] with y hy using hy.symm
  rw [contMDiffAt_prod_iff]
  refine ⟨?_, ?_⟩
  · refine (((contMDiffOn_symm_of_mem_maximalAtlas hd).contMDiffAt
      ((chart φ).open_target.mem_nhds ((chart φ).map_source h1))).comp z
        ((contDiff_fst.contMDiff.contMDiffAt).comp z hcomp)).congr_of_eventuallyEq ?_
    filter_upwards [hf.fst.eventually_mem ((chart φ).open_source.mem_nhds h1)] with y hy
    exact ((chart φ).left_inv hy).symm
  · refine (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source h2))).comp z
        ((contDiff_snd.contMDiff.contMDiffAt).comp z hcomp)).congr_of_eventuallyEq ?_
    filter_upwards [hf.snd.eventually_mem (φ.open_source.mem_nhds h2)] with y hy
    exact (φ.left_inv hy).symm

end FloerAnalysis
