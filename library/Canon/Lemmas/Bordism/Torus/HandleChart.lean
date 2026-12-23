import Canon.Lemmas.Bordism.Torus.HandleCoordinates
import Canon.Lemmas.Bordism.Torus.ProductComap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The scaled chart at the pole

The inverse of the chart at the pole, scaled down by a small factor `a`, identifies a ball of
`ℝ^j × (ℝ × ℝ^l)` with an open set of `ℝ × ℝ^j × ℝ^l` and turns `σ · ringFun 1 0` into
`σ/16 + a² Q`, where `Q (θ, x, w) = σ (-|θ|² + x² + |w|²)`.

## Main definitions

* `HigherBord.TorusHandle.poleQuadratic`: the function `Q`.
* `HigherBord.TorusHandle.scaledPoleInv`, `HigherBord.TorusHandle.scaledPoleMap`: the chart.
* `HigherBord.TorusHandle.constantStructure`: a constant structure on a vector space.

## Main results

* `HigherBord.TorusHandle.scaledPoleInv_spec`, `HigherBord.TorusHandle.scaledPoleInv_poleMap`.
-/

open Bundle Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

/-- A finite-dimensional vector space is a submanifold of itself. -/
theorem isSubmanifold_univ_of_finrank {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (h : Module.finrank ℝ V = n) : IsSubmanifold n (univ : Set V) := fun x _ =>
  ⟨0, fun _ => 0, by rw [zero_add, h], contDiff_const,
    fun y => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, mem_univ x, by ext e; simp⟩

namespace TorusHandle

variable {j l : ℕ}

/-- The quadratic function `σ (-|θ|² + x² + |w|²)`. -/
def poleQuadratic (σ : ℝ) (y : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) : ℝ :=
  σ * (-‖y.1‖ ^ 2 + (y.2.1 ^ 2 + ‖y.2.2‖ ^ 2))

theorem contDiff_poleQuadratic (σ : ℝ) : ContDiff ℝ ∞ (poleQuadratic (j := j) (l := l) σ) :=
  contDiff_const.mul ((contDiff_fst.norm_sq ℝ).neg.add
    ((contDiff_snd.fst.pow 2).add (contDiff_snd.snd.norm_sq ℝ)))

theorem poleQuadratic_smul (σ c : ℝ)
    (y : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) :
    poleQuadratic σ (c • y) = c ^ 2 * poleQuadratic σ y := by
  simp only [poleQuadratic, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, smul_eq_mul]
  ring

/-- The quadratic function has no critical points off its zero set. -/
theorem fderiv_poleQuadratic_ne_zero {σ : ℝ}
    {y : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))} (h : poleQuadratic σ y ≠ 0) :
    fderiv ℝ (poleQuadratic σ) y ≠ 0 := by
  intro h0
  have h1 : HasDerivAt (fun t : ℝ => poleQuadratic σ (t • y)) 0 1 := by
    have hy : HasFDerivAt (poleQuadratic (j := j) (l := l) σ) (fderiv ℝ (poleQuadratic σ) y)
        ((1 : ℝ) • y) := by
      rw [one_smul]
      exact ((contDiff_poleQuadratic σ).differentiable (by simp) y).hasFDerivAt
    have := hy.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const y)
    rwa [h0, zero_apply] at this
  have h2 : HasDerivAt (fun t : ℝ => poleQuadratic σ (t • y)) (2 * poleQuadratic σ y) 1 := by
    simp only [poleQuadratic_smul]
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (poleQuadratic σ y))
  exact h (by linarith [h1.unique h2])

/-- The inverse chart at the pole, scaled by `a`. -/
def scaledPoleInv (a : ℝ) (y : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) :
    ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) :=
  poleInv (a • y)

/-- The chart at the pole, scaled by `a⁻¹`. -/
def scaledPoleMap (a : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)) :
    EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) :=
  a⁻¹ • poleMap v

theorem contDiff_scaledPoleInv (a : ℝ) :
    ContDiff ℝ ∞ (scaledPoleInv (j := j) (l := l) a) :=
  contDiff_poleInv.comp (contDiff_id.const_smul a)

theorem contDiff_scaledPoleMap (a : ℝ) :
    ContDiff ℝ ∞ (scaledPoleMap (j := j) (l := l) a) :=
  contDiff_poleMap.const_smul a⁻¹

/-- The part of the space identified with the ball of radius `r` by the scaled chart. -/
def poleRegion (a r : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)) :=
  {v | 1 / 4 < sqRadius v ∧ 1 / 8 < 1 + (sphereMap v).1.1 ∧ ‖scaledPoleMap a v‖ < r}

theorem isOpen_poleRegion (a r : ℝ) : IsOpen (poleRegion (j := j) (l := l) a r) :=
  (isOpen_lt continuous_const contDiff_sqRadius.continuous).inter
    ((isOpen_lt continuous_const
      (continuous_const.add contDiff_sphereMap.fst.fst.continuous)).inter
        (isOpen_lt (contDiff_scaledPoleMap a).continuous.norm continuous_const))

variable {a r σ : ℝ}

/-- The scaled inverse chart on a ball inside the chart. -/
theorem scaledPoleInv_spec (ha : 0 < a) (har : a * r ≤ 1 / 4)
    {y : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))} (hy : ‖y‖ < r) :
    scaledPoleInv a y ∈ poleRegion a r ∧ scaledPoleMap a (scaledPoleInv a y) = y ∧
      σ * ringFun 1 0 (scaledPoleInv a y) = σ / 16 + a ^ 2 * poleQuadratic σ y := by
  have hn : ‖a • y‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hy.le ha.le).trans har
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hn
  obtain ⟨hu, ⟨hx, -⟩, -⟩ := hn
  have hu2 : ‖(a • y).1‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg (a • y).1]
  have hx' : 1 / 4 ≤ 1 + (a • y).2.1 := by linarith
  obtain ⟨hf, hm⟩ := poleInv_spec (y := a • y) (by linarith) hx'
  have hp : ‖(4 : ℝ) • (a • y).1‖ ^ 2 ≤ 15 / 8 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; linarith
  have hmem := capInv_mem (τ := 1) (by norm_num) hp
  have hback : scaledPoleMap a (scaledPoleInv a y) = y := by
    rw [scaledPoleMap, scaledPoleInv, hm, inv_smul_smul₀ ha.ne']
  refine ⟨⟨?_, ?_, by rwa [hback]⟩, hback, ?_⟩
  · rw [scaledPoleInv, poleInv, sqRadius_sphereInv hmem hx']
    linarith
  · rw [scaledPoleInv, poleInv, sphereMap_sphereInv hmem hx']
    simp only [capInv, one_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith
  · rw [scaledPoleInv, hf, ← poleQuadratic_smul]
    simp only [poleQuadratic]
    ring

/-- The scaled chart inverts the scaled inverse chart on the region. -/
theorem scaledPoleInv_poleMap (ha : a ≠ 0)
    {v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)} (hv : v ∈ poleRegion a r) :
    scaledPoleInv a (scaledPoleMap a v) = v := by
  rw [scaledPoleInv, scaledPoleMap, smul_inv_smul₀ ha]
  exact poleInv_poleMap hv.1.le hv.2.1.le

/-- The image of the origin is the pole. -/
theorem scaledPoleInv_zero (a : ℝ) :
    scaledPoleInv (j := j) (l := l) a 0 = (1, 0, 0) := by
  have h := sqrtExt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 ≤ 1 + 0)
  rw [add_zero, Real.sqrt_one, one_div] at h
  simp [scaledPoleInv, poleInv, sphereInv, capInv, h]

end TorusHandle

section Constant

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}
  {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

/-- The constant structure on `V` given by an injective linear map to the tangent space at one
point of a manifold with a structure. -/
def TorusHandle.constantStructure (M : StructuredSubset F E n V') (hV : Module.finrank ℝ V = n)
    (p : M.carrier) (L : V →L[ℝ] V') (hL : Injective L)
    (hmem : ∀ u, L u ∈ tangentSpace M.carrier (p : V')) : StructuredSubset F E n V :=
  M.comap (isSubmanifold_univ_of_finrank hV) (g := fun _ => (p : V')) (L := fun _ => L)
    (fun _ _ => p.2) (fun _ _ _ _ => hmem _) (fun _ _ _ _ h => hL (h.trans (map_zero L).symm))
    continuousOn_const continuousOn_const

end Constant

end HigherBord
