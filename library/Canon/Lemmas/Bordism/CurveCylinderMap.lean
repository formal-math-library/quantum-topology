/-
Maps between cylinders over curves, given by maps of the curves and of the interval.
-/
import Canon.Lemmas.Bordism.CurveCylinder
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Maps between cylinders

A map of curves and a map of `[0, 1]` give a map of the cylinders over the curves, which is a
smooth, closed immersed copy when they are.  The two affine maps of `[0, 1]` to its halves cut a
cylinder into two.

## Main definitions

* `CurveCylinder.map e σ`: the map of cylinders.
* `CurveCylinder.lower`, `CurveCylinder.upper`: the maps of `[0, 1]` to its halves.
-/

open Set Topology Manifold Checks
open scoped ContDiff

noncomputable section

universe u

namespace CurveCylinder

/-! ### The two halves of the interval -/

/-- An affine map of `[0, 1]` to itself is smooth. -/
theorem contMDiff_of_affine {σ : unitInterval → unitInterval} {a b : ℝ}
    (h : ∀ t, (σ t : ℝ) = a * t + b) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ σ := by
  have hc : Subtype.val ∘ σ = (fun s : ℝ => a * s + b) ∘ Subtype.val := funext h
  refine contMDiff_iff_comp_subtypeVal_Icc.2 ⟨continuous_induced_rng.2 ?_, ?_⟩
  · rw [hc]
    fun_prop
  · rw [hc]
    exact ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1))

/-- An affine map of `[0, 1]` to itself that is not constant is an immersion. -/
theorem mfderiv_injective_of_affine {σ : unitInterval → unitInterval} {a b : ℝ} (ha : a ≠ 0)
    (h : ∀ t, (σ t : ℝ) = a * t + b) (t : unitInterval) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) σ t) := by
  have hv : ∀ s, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) s :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero
  have hσ := (contMDiff_of_affine h).mdifferentiable (by simp) t
  have hg : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id (t : ℝ)).const_mul a).add_const b
  have h1 := (hv (σ t)).hasMFDerivAt.comp t hσ.hasMFDerivAt
  have h2 := hg.hasFDerivAt.hasMFDerivAt.comp t (hv t).hasMFDerivAt
  have h3 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq (.of_forall fun s => (h s).symm)) h2
  have hi := ((isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)
    (n := 1)).isImmersion.isImmersionAt t).mfderiv_injective one_ne_zero
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t
  let L' : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (σ t)
  let M : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡∂ 1) (𝓡∂ 1) σ t
  have h4 : ∀ u, L' (M u) = L u * a := fun u => congrArg (fun L => L u) h3
  intro v w hvw
  have h5 : L v = L w :=
    mul_right_cancel₀ ha ((h4 v).symm.trans ((congrArg L' hvw).trans (h4 w)))
  exact hi h5

/-- The affine map of `[0, 1]` to its lower half. -/
def lower (t : unitInterval) : unitInterval :=
  ⟨2⁻¹ * t + 0, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩

/-- The affine map of `[0, 1]` to its upper half. -/
def upper (t : unitInterval) : unitInterval :=
  ⟨2⁻¹ * t + 2⁻¹, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩

/-- The lower half ends at `0`. -/
theorem lower_zero : lower 0 = 0 := Subtype.ext (by simp [lower])

/-- The upper half ends at `1`. -/
theorem upper_one : upper 1 = 1 := Subtype.ext (by norm_num [upper])

/-- The two halves meet. -/
theorem lower_one : lower 1 = upper 0 := Subtype.ext (by simp [lower, upper])

/-- The points of the lower half. -/
theorem mem_range_lower {t : unitInterval} : t ∈ range lower ↔ (t : ℝ) ≤ 2⁻¹ := by
  constructor
  · rintro ⟨s, rfl⟩
    have := s.2.2
    simp only [lower]
    linarith
  · intro h
    exact ⟨⟨2 * t, by have := t.2.1; constructor <;> linarith⟩, Subtype.ext (by simp [lower])⟩

/-- The points of the upper half. -/
theorem mem_range_upper {t : unitInterval} : t ∈ range upper ↔ 2⁻¹ ≤ (t : ℝ) := by
  constructor
  · rintro ⟨s, rfl⟩
    have := s.2.1
    simp only [upper]
    linarith
  · intro h
    exact ⟨⟨2 * t - 1, by have := t.2.2; constructor <;> linarith⟩,
      Subtype.ext (by simp only [upper]; ring)⟩

/-- The map to the lower half is increasing. -/
theorem strictMono_lower : StrictMono lower := fun s t h => by
  have : (s : ℝ) < t := h
  exact Subtype.mk_lt_mk.2 (by linarith)

/-- The map to the upper half is increasing. -/
theorem strictMono_upper : StrictMono upper := fun s t h => by
  have : (s : ℝ) < t := h
  exact Subtype.mk_lt_mk.2 (by linarith)

/-! ### Maps of cylinders -/

variable {W : Type u} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ W] {W' : Type u} [TopologicalSpace W']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) W']
  [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ W']

/-- The map of cylinders given by a map of curves and a map of `[0, 1]`. -/
def map (e : W → W') (σ : unitInterval → unitInterval) (q : Cyl W) : Cyl W' :=
  toCyl W' (Prod.map e σ ((toCyl W).symm q))

/-- The values of `map`. -/
theorem map_toCyl (e : W → W') (σ : unitInterval → unitInterval) (p : W × unitInterval) :
    map e σ (toCyl W p) = toCyl W' (e p.1, σ p.2) :=
  congrArg (fun q => toCyl W' (Prod.map e σ q)) ((toCyl W).symm_apply_apply p)

/-- The points of the image of `map`. -/
theorem toCyl_mem_range_map {e : W → W'} {σ : unitInterval → unitInterval} {x : W'}
    {t : unitInterval} : toCyl W' (x, t) ∈ range (map e σ) ↔ x ∈ range e ∧ t ∈ range σ := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := exists_toCyl_eq q
    have h := (toCyl W').injective ((map_toCyl e σ p).symm.trans hq)
    exact ⟨⟨_, congrArg Prod.fst h⟩, ⟨_, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨y, rfl⟩, ⟨s, rfl⟩⟩
    exact ⟨toCyl W (y, s), map_toCyl e σ (y, s)⟩

/-- The map of cylinders given by smooth maps is smooth. -/
theorem contMDiff_map {e : W → W'} {σ : unitInterval → unitInterval}
    (he : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ e)
    (hσ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ σ) : ContMDiff (𝓠 2) (𝓠 2) ∞ (map e σ) :=
  (toCyl W').contMDiff.comp ((he.prodMap hσ).comp (toCyl W).symm.contMDiff)

/-- The map of cylinders given by closed embeddings is a closed embedding. -/
theorem isClosedEmbedding_map {e : W → W'} {σ : unitInterval → unitInterval}
    (he : IsClosedEmbedding e) (hσ : IsClosedEmbedding σ) : IsClosedEmbedding (map e σ) :=
  (toCyl W').toHomeomorph.isClosedEmbedding.comp
    ((he.prodMap hσ).comp (toCyl W).symm.toHomeomorph.isClosedEmbedding)

/-- The map of cylinders given by immersions is an immersion. -/
theorem mfderiv_map_injective {e : W → W'} {σ : unitInterval → unitInterval}
    (he : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ e)
    (hσ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ σ)
    (he' : ∀ x, Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) e x))
    (hσ' : ∀ t, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) σ t)) (q : Cyl W) :
    Function.Injective (mfderiv (𝓠 2) (𝓠 2) (map e σ) q) := by
  have h1 := he.mdifferentiable (by simp)
  have h2 := hσ.mdifferentiable (by simp)
  have h3 := mfderiv_comp q ((h1.prodMap h2) ((toCyl W).symm q))
    ((toCyl W).symm.mdifferentiable (by simp) q)
  have h4 := mfderiv_comp q ((toCyl W').mdifferentiable (by simp) _)
    (((h1.prodMap h2) ((toCyl W).symm q)).comp q ((toCyl W).symm.mdifferentiable (by simp) q))
  have h5 := mfderiv_prodMap (h1 ((toCyl W).symm q).1) (h2 ((toCyl W).symm q).2)
  have h6 : Function.Injective (mfderiv (((𝓡 0).prod (𝓡∂ 1)).prod (𝓡∂ 1))
      (((𝓡 0).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (Prod.map e σ) ((toCyl W).symm q)) := by
    rw [h5]
    exact (he' _).prodMap (hσ' _)
  change Function.Injective (mfderiv (𝓠 2) (𝓠 2) (toCyl W' ∘ Prod.map e σ ∘ (toCyl W).symm) q)
  rw [h4, h3]
  exact ((toCyl W').mfderivToContinuousLinearEquiv (by simp) _).injective.comp
    (h6.comp ((toCyl W).symm.mfderivToContinuousLinearEquiv (by simp) q).injective)

end CurveCylinder
