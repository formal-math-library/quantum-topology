/-
Charts, embeddings and rescalings in the compactness theory of holomorphic strips.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Charts, embeddings and rescalings

Lemmas by which a strip solution is read in a chart and rescaled.  In a chart of the maximal atlas
the coefficients of a family square to `-1` and the solution satisfies the equation; an immersion
is bounded below on compact sets of a chart; a rescaling `scaleMap σ l c` multiplies the `k`-th
derivatives by at most the `k`-th power of its derivative.

## Main definitions

* `FloerAnalysis.scaleMap σ l c`: the map `ζ ↦ (c.1 + σ l ζ.1, c.2 + l ζ.2)` of the plane.

## Main results

* `FloerAnalysis.chartCoeff_sq`, `FloerAnalysis.fderiv_comp_equation`.
* `FloerAnalysis.fderiv_scaleMap_equation`: the equation after rescaling.
* `FloerAnalysis.exists_norm_le_fderiv_embedding`: an immersion is bounded below on compact sets.
* `FloerAnalysis.HasUniformDerivBounds.comp_affine`, `.exists_lipschitz`.
-/

open Set
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

/-! ### Rescalings of the plane -/

/-- The rescaling `ζ ↦ (c.1 + σ l ζ.1, c.2 + l ζ.2)`; for `σ = -1` it reverses the first
coordinate. -/
def scaleMap (σ l : ℝ) (c : ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ := fun ζ =>
  (c.1 + σ * l * ζ.1, c.2 + l * ζ.2)

/-- The linear part of `scaleMap`. -/
def scaleLin (σ l : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((σ * l) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (l • ContinuousLinearMap.snd ℝ ℝ ℝ)

variable {σ l : ℝ} {c ζ : ℝ × ℝ}

theorem scaleLin_apply (x : ℝ × ℝ) : scaleLin σ l x = (σ * l * x.1, l * x.2) := rfl

theorem scaleMap_eq (σ l : ℝ) (c : ℝ × ℝ) : scaleMap σ l c = fun ζ => c + scaleLin σ l ζ := rfl

theorem hasFDerivAt_scaleMap : HasFDerivAt (scaleMap σ l c) (scaleLin σ l) ζ := by
  rw [scaleMap_eq]
  exact (scaleLin σ l).hasFDerivAt.const_add c

theorem contDiff_scaleMap {n : WithTop ℕ∞} : ContDiff ℝ n (scaleMap σ l c) := by
  rw [scaleMap_eq]
  exact contDiff_const.add (scaleLin σ l).contDiff

theorem norm_scaleLin_le (hσ : |σ| = 1) (hl : 0 ≤ l) : ‖scaleLin σ l‖ ≤ l := by
  refine ContinuousLinearMap.opNorm_le_bound _ hl fun x => ?_
  rw [scaleLin_apply, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg hl, ← mul_max_of_nonneg _ _ hl]
  simp [Real.norm_eq_abs]

theorem dist_scaleMap_le (hσ : |σ| = 1) (hl : 0 ≤ l) (ζ ζ' : ℝ × ℝ) :
    dist (scaleMap σ l c ζ) (scaleMap σ l c ζ') ≤ l * dist ζ ζ' := by
  rw [scaleMap_eq, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
  exact ((scaleLin σ l).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_scaleLin_le hσ hl) (norm_nonneg _))

/-- The centre of a rescaling is the image of the origin. -/
theorem scaleMap_zero : scaleMap σ l c 0 = c := by simp [scaleMap]

/-- A rescaling with `l ≠ 0` and `σ² = 1` is undone by a rescaling by `l⁻¹`. -/
theorem scaleMap_inv_scaleMap (hσ : σ * σ = 1) (hl : l ≠ 0) :
    scaleMap σ l⁻¹ (-(σ * c.1) / l, -c.2 / l) (scaleMap σ l c ζ) = ζ := by
  ext
  · simp only [scaleMap]
    field_simp
    linear_combination l * ζ.1 * hσ
  · simp only [scaleMap]
    field_simp
    ring

theorem scaleMap_scaleMap_inv (hσ : σ * σ = 1) (hl : l ≠ 0) :
    scaleMap σ l c (scaleMap σ l⁻¹ (-(σ * c.1) / l, -c.2 / l) ζ) = ζ := by
  ext
  · simp only [scaleMap]
    field_simp
    linear_combination (ζ.1 - c.1) * hσ
  · simp only [scaleMap]
    field_simp
    ring

/-- A solution of `u_s + A u_t = 0`, rescaled, solves `u_s + σ A u_t = 0`. -/
theorem fderiv_scaleMap_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℝ → E} {A : E →L[ℝ] E} (hu : DifferentiableAt ℝ u (scaleMap σ l c ζ))
    (h : fderiv ℝ u (scaleMap σ l c ζ) (1, 0) + A (fderiv ℝ u (scaleMap σ l c ζ) (0, 1)) = 0) :
    fderiv ℝ (u ∘ scaleMap σ l c) ζ (1, 0) +
      (σ • A) (fderiv ℝ (u ∘ scaleMap σ l c) ζ (0, 1)) = 0 := by
  rw [(hu.hasFDerivAt.comp ζ hasFDerivAt_scaleMap).fderiv]
  simp only [ContinuousLinearMap.comp_apply, scaleLin_apply, mul_one, mul_zero]
  have h1 : ((σ * l, (0 : ℝ)) : ℝ × ℝ) = (σ * l) • (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by simp
  have h2 : (((0 : ℝ), l) : ℝ × ℝ) = l • (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ) := by simp
  rw [h1, h2, map_smul, map_smul, map_smul, smul_apply, smul_smul, mul_comm l σ,
    ← smul_add, h, smul_zero]

/-! ### Derivative bounds -/

section Bounds

variable {ι Z Y U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup U] [NormedSpace ℝ U] {s : Set Z} {t : Set Y}

/-- The derivatives of order `j ≥ 1` of an affine map are bounded by the powers of its linear
part. -/
theorem norm_iteratedFDerivWithin_affine_le_pow (L : Z →L[ℝ] Y) (b : Y) (hs : UniqueDiffOn ℝ s)
    {R : ℝ} (hL : ‖L‖ ≤ R) {j : ℕ} (hj : 1 ≤ j) {x : Z} (hx : x ∈ s) :
    ‖iteratedFDerivWithin ℝ j (fun z => b + L z) s x‖ ≤ R ^ j := by
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDerivWithin_fderivWithin hs hx]
  have heq : EqOn (fderivWithin ℝ (fun z => b + L z) s) (fun _ => L) s := fun z hz =>
    (L.hasFDerivAt.const_add b).hasFDerivWithinAt.fderivWithin (hs z hz)
  rw [iteratedFDerivWithin_congr heq hx]
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [norm_iteratedFDerivWithin_zero, zero_add, pow_one]
    exact hL
  · rw [iteratedFDerivWithin_const_of_ne hj0]
    simp only [Pi.zero_apply, norm_zero]
    exact pow_nonneg ((norm_nonneg L).trans hL) _

/-- The derivatives of order `k` of a map after an affine map with linear part at most `R`. -/
theorem norm_iteratedFDerivWithin_comp_affine_le {f : Y → U} {k : ℕ} {C : ℝ}
    (hf : ContDiffOn ℝ ∞ f t) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (L : Z →L[ℝ] Y) (b : Y) (hst : MapsTo (fun z => b + L z) s t) {R : ℝ} (hL : ‖L‖ ≤ R)
    {x : Z} (hx : x ∈ s) (hC : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j f t (b + L x)‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ k (fun z => f (b + L z)) s x‖ ≤ k.factorial * C * R ^ k :=
  norm_iteratedFDerivWithin_comp_le hf (contDiff_const.add L.contDiff).contDiffOn
    (by exact_mod_cast le_top) ht hs hst hx hC
    fun _ hj _ => norm_iteratedFDerivWithin_affine_le_pow L b hs hL hj hx

/-- The bounds are kept by inner affine maps with bounded linear parts and any translations. -/
theorem HasUniformDerivBounds.comp_affine {n : ℕ∞} {f : ι → Y → U}
    (hf : HasUniformDerivBounds n f t) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (L : ι → Z →L[ℝ] Y) (b : ι → Y) {R : ℝ} (hL : ∀ i, ‖L i‖ ≤ R)
    (hst : ∀ i, MapsTo (fun z => b i + L i z) s t) :
    HasUniformDerivBounds n (fun i z => f i (b i + L i z)) s := by
  have hA (i : ι) : ContDiffOn ℝ n (fun z => b i + L i z) s :=
    (contDiff_const.add (L i).contDiff).contDiffOn
  refine ⟨fun i => (hf.1 i).comp (hA i) (hst i), fun k hk => ?_⟩
  obtain ⟨C, -, hC⟩ := hf.exists_forall_le k hk
  exact ⟨k.factorial * C * R ^ k, fun i x hx => norm_iteratedFDerivWithin_comp_le (hf.1 i) (hA i)
    (by exact_mod_cast hk) ht hs (hst i) hx (fun j hj => hC j hj i _ (hst i hx))
    fun _ hj _ => norm_iteratedFDerivWithin_affine_le_pow (L i) (b i) hs (hL i) hj hx⟩

/-- On a convex set the members are Lipschitz with one constant. -/
theorem HasUniformDerivBounds.exists_lipschitz {f : ι → Y → U}
    (hf : HasUniformDerivBounds ⊤ f t) (ht : UniqueDiffOn ℝ t) (hc : Convex ℝ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ t, ∀ y ∈ t, ‖f i x - f i y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_norm_fderivWithin_le le_top ht
  exact ⟨C, hC0, fun i x hx y hy =>
    hc.norm_image_sub_le_of_norm_fderivWithin_le ((hf.1 i).differentiableOn (by simp)) (hC i) hy hx⟩

end Bounds

/-! ### Charts -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {φ : OpenPartialHomeomorph X E}

/-- A chart of the maximal atlas is differentiable with differentiable inverse. -/
theorem mdifferentiable_of_mem_maximalAtlas (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩

/-- The derivative of the inverse chart after that of the chart is the identity. -/
theorem mfderiv_symm_apply_mfderiv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {x : X}
    (hx : x ∈ φ.source) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) = v :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x => L v)
    ((mdifferentiable_of_mem_maximalAtlas hφ).symm_comp_deriv hx)

/-- The derivative of the chart after that of the inverse chart is the identity. -/
theorem mfderiv_apply_mfderiv_symm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {y : E}
    (hy : y ∈ φ.target) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v) = v :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y => L v)
    ((mdifferentiable_of_mem_maximalAtlas hφ).comp_symm_deriv hy)

variable {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The coefficients in a chart of a structure square to `-1`. -/
theorem chartCoeff_sq (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {z : ℝ × ℝ} {y : E}
    (hy : y ∈ φ.target)
    (hJ : ∀ v : TangentSpace 𝓘(ℝ, E) (φ.symm y), J z (φ.symm y) (J z (φ.symm y) v) = -v)
    (v : E) : chartCoeff φ J (z, y) (chartCoeff φ J (z, y) v) = -v := by
  have h1 := mfderiv_symm_apply_mfderiv hφ (φ.map_target hy)
  rw [φ.right_inv hy] at h1
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) (J z (φ.symm y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y)
      (J z (φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v))))) = -v
  erw [h1]
  rw [hJ, map_neg]
  exact congrArg Neg.neg (mfderiv_apply_mfderiv_symm hφ hy v)

/-- The left side of the equation in a chart is the image of that on the manifold under the
derivative of the chart. -/
theorem fderiv_comp_equation_lhs (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {v : ℝ × ℝ → X} {z : ℝ × ℝ} (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z)
    (hz : v z ∈ φ.source) :
    fderiv ℝ (φ ∘ v) z (1, 0) + chartCoeff φ J (z, φ (v z)) (fderiv ℝ (φ ∘ v) z (0, 1)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0) +
        J z (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1))) := by
  have hd := (mdifferentiable_of_mem_maximalAtlas hφ).mdifferentiableAt hz
  have hder : ∀ a : ℝ × ℝ, fderiv ℝ (φ ∘ v) z a =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z a) := by
    intro a
    rw [← mfderiv_eq_fderiv, mfderiv_comp z hd hv]
    rfl
  have key : ∀ x : X, x = v z → ∀ a : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (J z x a) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z) (J z (v z) a) := by
    rintro x rfl a
    rfl
  have h3 : chartCoeff φ J (z, φ (v z)) (fderiv ℝ (φ ∘ v) z (0, 1)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z)
        (J z (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1))) := by
    rw [hder]
    refine (key _ (φ.left_inv hz) _).trans ?_
    exact congrArg (fun a => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z) (J z (v z) a))
      (mfderiv_symm_apply_mfderiv hφ hz _)
  rw [h3, hder]
  exact ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (v z)).map_add _ _).symm

/-- A map that solves the equation on the manifold solves it in a chart. -/
theorem fderiv_comp_equation (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {v : ℝ × ℝ → X} {z : ℝ × ℝ} (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z)
    (hz : v z ∈ φ.source)
    (h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0) +
      J z (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1)) = 0) :
    fderiv ℝ (φ ∘ v) z (1, 0) +
      chartCoeff φ J (z, φ (v z)) (fderiv ℝ (φ ∘ v) z (0, 1)) = 0 :=
  (fderiv_comp_equation_lhs hφ hv hz).trans ((congrArg _ h).trans (map_zero _))

/-- A map that solves the equation in a chart solves it on the manifold. -/
theorem equation_of_fderiv_comp (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {v : ℝ × ℝ → X} {z : ℝ × ℝ} (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z)
    (hz : v z ∈ φ.source)
    (h : fderiv ℝ (φ ∘ v) z (1, 0) +
      chartCoeff φ J (z, φ (v z)) (fderiv ℝ (φ ∘ v) z (0, 1)) = 0) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0) +
      J z (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1)) = 0 := by
  rw [fderiv_comp_equation_lhs hφ hv hz] at h
  exact ((mfderiv_symm_apply_mfderiv hφ hz _).symm.trans
    (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (v z))) h)).trans (map_zero _)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}

/-- A smooth map of the manifold read in a chart is smooth. -/
theorem contDiffOn_comp_symm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) : ContDiffOn ℝ ∞ (e ∘ φ.symm) φ.target :=
  contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))

/-- An immersion, read in a chart, is bounded below on each compact set of the chart. -/
theorem exists_norm_le_fderiv_embedding [FiniteDimensional ℝ E]
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x)) {K : Set E}
    (hK : IsCompact K) (hKφ : K ⊆ φ.target) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ K, ∀ h : E, ‖h‖ ≤ c * ‖fderiv ℝ (e ∘ φ.symm) y h‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set g := e ∘ φ.symm with hg
  set C : Set (E × E) := K ×ˢ Metric.sphere (0 : E) 1
  have hC : IsCompact C := hK.prod (isCompact_sphere 0 1)
  have hcont : ContinuousOn (fun p : E × E => ‖fderiv ℝ g p.1 p.2‖) C := by
    have h1 := ((contDiffOn_comp_symm hφ he).continuousOn_fderiv_of_isOpen φ.open_target
      (by simp)).mono hKφ
    exact ((h1.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd).norm
  have hne : ∀ y ∈ K, ∀ h : E, h ≠ 0 → fderiv ℝ g y h ≠ 0 := by
    intro y hy h hh h0
    have hd := ((mdifferentiable_of_mem_maximalAtlas hφ).mdifferentiableAt_symm (hKφ hy))
    have h2 : fderiv ℝ g y h = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e (φ.symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y h) := by
      rw [hg, ← mfderiv_eq_fderiv, mfderiv_comp y (he.mdifferentiableAt (by simp)) hd]
      rfl
    have h3 := hinj (φ.symm y) ((h2 ▸ h0 :).trans (map_zero _).symm)
    apply hh
    rw [← mfderiv_apply_mfderiv_symm hφ (hKφ hy) h]
    exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y)) h3).trans (map_zero _)
  rcases C.eq_empty_or_nonempty with hC0 | hC0
  · refine ⟨0, le_rfl, fun y hy h => ?_⟩
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · have : (y, ‖h‖⁻¹ • h) ∈ C := ⟨hy, by simp [norm_smul, hh]⟩
      rw [hC0] at this
      exact this.elim
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hC0 hcont
  have hpos : 0 < ‖fderiv ℝ g p.1 p.2‖ :=
    norm_pos_iff.2 (hne _ hp.1 _ (ne_of_mem_of_not_mem hp.2 (by simp)))
  refine ⟨‖fderiv ℝ g p.1 p.2‖⁻¹, by positivity, fun y hy h => ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have h1 : ‖fderiv ℝ g p.1 p.2‖ ≤ ‖fderiv ℝ g y (‖h‖⁻¹ • h)‖ :=
    hmin (a := (y, ‖h‖⁻¹ • h)) ⟨hy, by simp [norm_smul, hh]⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
  have hh' : 0 < ‖h‖ := norm_pos_iff.2 hh
  rw [le_inv_mul_iff₀ hh'] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  exact h1

end FloerAnalysis
