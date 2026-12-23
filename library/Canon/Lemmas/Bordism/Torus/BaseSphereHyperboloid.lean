/-
A structure on the sphere gives one on the hyperboloid.
-/
import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Canon.Lemmas.Bordism.Torus.BaseHyperbolicHalves
import Canon.Lemmas.Bordism.Torus.BaseHyperbolicSheet
import Canon.Lemmas.Bordism.Torus.FrameHomotopy
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Structures on the hyperboloid from the sphere

Surfaces in `ℝ³ \ 0` that are transverse to the rays get a structure from one on the unit sphere
by the radial projection.  The hyperboloid `x² + z² - y² = 1` is such a surface, and outside the
cylinder each of its sheets continues to a graph over the plane of `(x, z)` that is transverse to
the rays as well, with `0` below, respectively above, it.  A half `ε z > 0` is a disc, so its
structure is fixed up to a path by the frame at `(0, 0, ε)`.

## Main definitions

* `HigherBord.Torus.radialStr`: the structure pulled back by the radial projection.
* `HigherBord.Torus.sphereHyperStr`: the structure on the hyperboloid.

## Main results

* `HigherBord.Torus.hasPlaneSheets_sphereHyperStr`: its sheets continue to planes.
* `HigherBord.Torus.isHalf_of_frames`: halves, from a path of frames at their middles.
-/

noncomputable section

open Bundle Set Function Filter HigherCat HigherCat.TwoFold
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace HigherBord.Torus

/-- The derivative of the radial projection `Y ↦ Y / ‖Y‖`. -/
def radialLift (Y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ‖Y‖⁻¹ • (ContinuousLinearMap.id ℝ _ - (‖Y‖⁻¹ ^ 2) • (innerSL ℝ Y).smulRight Y)

/-- The derivative in coordinates. -/
theorem radialLift_apply (Y U : EuclideanSpace ℝ (Fin 3)) :
    radialLift Y U = ‖Y‖⁻¹ • (U - (‖Y‖⁻¹ ^ 2 * ⟪Y, U⟫) • Y) := by
  simp [radialLift, smul_smul]

/-- The derivative takes values in the tangent planes of the sphere. -/
theorem inner_radialLift {Y : EuclideanSpace ℝ (Fin 3)} (hY : Y ≠ 0)
    (U : EuclideanSpace ℝ (Fin 3)) :
    ⟪‖Y‖⁻¹ • Y, radialLift Y U⟫ = 0 := by
  have h : ‖Y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  rw [radialLift_apply, real_inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Only radial vectors go to zero. -/
theorem exists_smul_of_radialLift_eq_zero {Y U : EuclideanSpace ℝ (Fin 3)} (hY : Y ≠ 0)
    (h : radialLift Y U = 0) :
    ∃ c : ℝ, U = c • Y := by
  rw [radialLift_apply, smul_eq_zero] at h
  exact ⟨_, sub_eq_zero.1 (h.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hY)))⟩

/-- The derivative depends continuously on the point away from the origin. -/
theorem continuousAt_radialLift {Y : EuclideanSpace ℝ (Fin 3)} (hY : Y ≠ 0) :
    ContinuousAt radialLift Y := by
  have h : ContinuousAt (fun Z : (EuclideanSpace ℝ (Fin 3)) => ‖Z‖⁻¹) Y :=
    continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hY)
  exact h.smul (continuousAt_const.sub ((h.pow 2).smul
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).continuous₂.comp
      ((innerSL ℝ).continuous.prodMk continuous_id)).continuousAt))

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

section Radial

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The structure pulled back by the radial projection** along a map `G` to `ℝ³ \ 0` with linear
maps `L` that send no non-zero tangent vector to a multiple of `G`. -/
def radialStr (S : StructuredSubset F E n (EuclideanSpace ℝ (Fin 3)))
    (hS : S.carrier = Metric.sphere 0 1) {M : Set V}
    (hM : IsSubmanifold n M) {G : V → EuclideanSpace ℝ (Fin 3)}
    {L : V → V →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hG : Continuous G)
    (hL : Continuous L) (h0 : ∀ v ∈ M, G v ≠ 0)
    (ht : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, ∀ c : ℝ, L v u = c • G v → u = 0) :
    StructuredSubset F E n V :=
  S.comap hM (g := fun v => ‖G v‖⁻¹ • G v) (L := fun v => (radialLift (G v)).comp (L v))
    (fun v hv => hS.symm ▸ mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (𝕜 := ℝ) (h0 v hv)))
    (fun v hv u _ => by
      rw [hS]
      exact (mem_tangentSpace_unitSphere
        (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (h0 v hv)))).2
          (inner_radialLift (h0 v hv) _))
    (fun v hv u hu h => by
      obtain ⟨c, hc⟩ := exists_smul_of_radialLift_eq_zero (h0 v hv) h
      exact ht v hv u hu c hc)
    ((hG.norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.2 (h0 v hv)).smul hG.continuousOn)
    (fun v hv => (((continuousAt_radialLift (h0 v hv)).comp hG.continuousAt).clm_comp
      hL.continuousAt).continuousWithinAt)

end Radial

variable {κ : Type} [Fintype κ] [IsEmpty κ] {a : κ → ℕ}

/-- Coordinates of space as a vector. -/
def solidVec : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm

omit [Fintype κ] in
/-- Points with the same coordinates are equal. -/
theorem eq_zero_of_snd_eq_zero {W : Type} [Zero W] {u : ((i : κ) → Fin (a i + 1) → ℝ) × W}
    (h : u.2 = 0) : u = 0 :=
  Prod.ext (Subsingleton.elim _ _) h

omit [Fintype κ] [IsEmpty κ] in
/-- The hyperboloid avoids the origin. -/
theorem solidVec_ne_zero {v : SolidSpace a} (hv : v ∈ hyperboloid a) : solidVec v.2 ≠ 0 :=
  fun h => by
    have h2 := hv.2
    rw [(solidVec.injective (h.trans (map_zero _).symm) : v.2 = 0)] at h2
    norm_num [hyperForm] at h2

/-- **The structure on the hyperboloid** from one on the sphere. -/
def sphereHyperStr (S : StructuredSubset F E n (EuclideanSpace ℝ (Fin 3)))
    (hS : S.carrier = Metric.sphere 0 1)
    (hn : n = ∑ i, a i + 2) : StructuredSubset F E n (SolidSpace a) :=
  radialStr S hS (isSubmanifold_hyperboloid hn) (G := fun v => solidVec v.2)
    (L := fun _ => (solidVec : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (ContinuousLinearMap.snd ℝ _ _))
    (solidVec.continuous.comp continuous_snd) continuous_const (fun _ hv => solidVec_ne_zero hv)
    fun v hv u hu c h => by
      have h2 : u.2 = c • v.2 := solidVec.injective (h.trans (map_smul solidVec c v.2).symm)
      have ht := ((mem_tangentSpace_hyperboloid hv).1 hu).2
      simp only [h2, Pi.smul_apply, smul_eq_mul] at ht
      have hq : v.2 0 ^ 2 + v.2 2 ^ 2 - v.2 1 ^ 2 = 1 := hv.2
      have hc : c = 0 := by linear_combination ht - c * hq
      exact eq_zero_of_snd_eq_zero (by rw [h2, hc, zero_smul])

section Sheets

/-- The height over the squared radius `r`: `√(r - 1)` for `r ≥ 7/5`, continued so that the graph
is transverse to the rays, and `-1` for `r ≤ 13/10`. -/
def rayHeight (r : ℝ) : ℝ :=
  Real.smoothTransition (10 * (r - 13 / 10)) * (√(liftPos (r - 1)) + 1) - 1

/-- The height is smooth. -/
theorem contDiff_rayHeight : ContDiff ℝ ∞ rayHeight :=
  ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    ((contDiff_sqrt_liftPos.comp (contDiff_id.sub contDiff_const)).add contDiff_const)).sub
      contDiff_const

/-- From `7/5` on the height is `√(r - 1)`. -/
theorem rayHeight_of_ge {r : ℝ} (hr : 7 / 5 ≤ r) : rayHeight r = sheetHeight r := by
  rw [rayHeight, Real.smoothTransition.one_of_one_le (by linarith), sheetHeight_of_ge hr,
    liftPos_of_le (by linarith)]
  ring

/-- The graph of the height is transverse to the rays. -/
theorem two_mul_deriv_rayHeight_ne (r : ℝ) (hr : 0 ≤ r) :
    2 * r * deriv rayHeight r - rayHeight r ≠ 0 := by
  set θ : ℝ → ℝ := fun t => Real.smoothTransition (10 * (t - 13 / 10))
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  set q : ℝ → ℝ := fun t => √(liftPos (t - 1))
  have hq : ContDiff ℝ ∞ q := contDiff_sqrt_liftPos.comp (contDiff_id.sub contDiff_const)
  have h : HasDerivAt rayHeight (deriv θ r * (q r + 1) + θ r * deriv q r) r :=
    (((hθ.differentiable (by simp) r).hasDerivAt.mul
      ((hq.differentiable (by simp) r).hasDerivAt.add_const 1)).sub_const 1)
  rw [h.deriv]
  show 2 * r * (deriv θ r * (q r + 1) + θ r * deriv q r) - (θ r * (q r + 1) - 1) ≠ 0
  have hd : 0 ≤ deriv θ r := (Real.smoothTransition.monotone.comp
    fun _ _ h => by linarith : Monotone θ).deriv_nonneg
  have hq0 : 0 ≤ q r := Real.sqrt_nonneg _
  have hθ1 : θ r ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt r (13 / 10) with hr' | hr'
  · have hθ0 : θ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hd0 : deriv θ r = 0 :=
      IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => hθ0 ▸
        (Real.smoothTransition.nonneg _ : 0 ≤ θ t))
    rw [hθ0, hd0]
    norm_num
  · have he : q =ᶠ[𝓝 r] fun t => √(t - 1) := by
      filter_upwards [eventually_gt_nhds hr'] with t ht
      simp only [q]
      rw [liftPos_of_le (by linarith)]
    have hpos : 0 < √(r - 1) := Real.sqrt_pos.2 (by linarith)
    have hq' : deriv q r = 1 / (2 * √(r - 1)) := by
      rw [he.deriv_eq, (((hasDerivAt_id' r).sub_const 1).sqrt (by linarith)).deriv]
    have hqr : q r = √(r - 1) := he.self_of_nhds
    have hsq : √(r - 1) ^ 2 = r - 1 := Real.sq_sqrt (by linarith)
    intro h0
    rw [hq', hqr] at h0
    field_simp at h0
    have hθ0 : 0 ≤ θ r := Real.smoothTransition.nonneg _
    have e : θ r * √(r - 1) ^ 2 = θ r * (r - 1) := by rw [hsq]
    have hA : 0 ≤ r * deriv θ r * (√(r - 1) * (√(r - 1) + 1)) :=
      mul_nonneg (mul_nonneg hr hd) (by positivity)
    rcases hθ0.eq_or_lt with h | h
    · rw [← h] at h0 e
      nlinarith
    · nlinarith [mul_nonneg hpos.le (sub_nonneg.2 hθ1)]

/-- The graph of sign `ε` over the plane of `(x, z)`, in coordinates of space. -/
def rayMap (ε : ℝ) (w : PlaneSpace a) : Fin 3 → ℝ :=
  ![w.2 0, ε * rayHeight (sumSq w.2), w.2 1]

omit [IsEmpty κ] in
/-- The graph is smooth. -/
theorem contDiff_rayMap (ε : ℝ) : ContDiff ℝ ∞ (rayMap (a := a) ε) := by
  have hw : ∀ j, ContDiff ℝ ∞ fun w : PlaneSpace a => w.2 j := fun j =>
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  refine contDiff_pi.2 fun j => ?_
  fin_cases j
  · exact hw 0
  · exact contDiff_const.mul (contDiff_rayHeight.comp (contDiff_sumSq.comp contDiff_snd))
  · exact hw 1

omit [IsEmpty κ] in
/-- The derivative of the graph. -/
theorem fderiv_rayMap_apply (ε : ℝ) (w x : PlaneSpace a) :
    fderiv ℝ (rayMap ε) w x = ![x.2 0,
      ε * (deriv rayHeight (sumSq w.2) * (2 * (w.2 0 * x.2 0 + w.2 1 * x.2 1))), x.2 1] := by
  have hP : HasFDerivAt (fun w : PlaneSpace a => sumSq w.2)
      ((fderiv ℝ sumSq w.2).comp (ContinuousLinearMap.snd ℝ _ _)) w :=
    (contDiff_sumSq.differentiable (by simp) w.2).hasFDerivAt.comp w hasFDerivAt_snd
  have hY := (((contDiff_rayHeight.differentiable (by simp)) (sumSq w.2)).hasDerivAt
    |>.comp_hasFDerivAt w hP).const_mul ε
  let L : PlaneSpace a →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi
    ![(ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _),
      ε • deriv rayHeight (sumSq w.2) •
        (fderiv ℝ sumSq w.2).comp (ContinuousLinearMap.snd ℝ _ _),
      (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)]
  have h : HasFDerivAt (rayMap (a := a) ε) L w := by
    refine hasFDerivAt_pi'.2 fun j => ?_
    fin_cases j
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (1 + 1)) w.2).comp w hasFDerivAt_snd
    · exact hY
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin (1 + 1)) w.2).comp w hasFDerivAt_snd
  rw [h.fderiv]
  funext j
  fin_cases j <;> simp [L, fderiv_sumSq_two_apply]

omit [Fintype κ] [IsEmpty κ] in
/-- The graph avoids the origin. -/
theorem rayMap_ne_zero {ε : ℝ} (hε : ε ^ 2 = 1) (w : PlaneSpace a) : rayMap ε w ≠ 0 := fun h => by
  have hx : w.2 0 = 0 := congrFun h 0
  have hy : ε * rayHeight (sumSq w.2) = 0 := congrFun h 1
  have hz : w.2 1 = 0 := congrFun h 2
  have hr : sumSq w.2 = 0 := by rw [sumSq_two, hx, hz]; ring
  rw [hr, rayHeight, Real.smoothTransition.zero_of_nonpos (by norm_num)] at hy
  have : ε = 0 := by linarith
  rw [this] at hε
  norm_num at hε

omit [IsEmpty κ] in
/-- No non-zero vector of the plane goes to a radial one. -/
theorem snd_eq_zero_of_fderiv_rayMap {ε : ℝ} (hε : ε ^ 2 = 1) {w x : PlaneSpace a} {c : ℝ}
    (h : fderiv ℝ (rayMap ε) w x = c • rayMap ε w) : x.2 = 0 := by
  rw [fderiv_rayMap_apply] at h
  have hx : x.2 0 = c * w.2 0 := congrFun h 0
  have hy : ε * (deriv rayHeight (sumSq w.2) * (2 * (w.2 0 * x.2 0 + w.2 1 * x.2 1))) =
      c * (ε * rayHeight (sumSq w.2)) := congrFun h 1
  have hz : x.2 1 = c * w.2 1 := congrFun h 2
  have hc : c = 0 := by
    refine (mul_eq_zero.1 (?_ : (2 * sumSq w.2 * deriv rayHeight (sumSq w.2) -
      rayHeight (sumSq w.2)) * c = 0)).resolve_left
        (two_mul_deriv_rayHeight_ne _ (sumSq_nonneg _))
    have hy' : ε ^ 2 * (deriv rayHeight (sumSq w.2) * (2 * (w.2 0 * x.2 0 + w.2 1 * x.2 1)) -
        c * rayHeight (sumSq w.2)) = 0 := by linear_combination ε * hy
    rw [hε, one_mul, hx, hz] at hy'
    have e : w.2 0 * (c * w.2 0) + w.2 1 * (c * w.2 1) = c * sumSq w.2 := by rw [sumSq_two]; ring
    rw [e] at hy'
    linear_combination hy'
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [hx, hc, zero_mul]; rfl
  · rw [hz, hc, zero_mul]; rfl

/-- **The sheets of the structure from the sphere continue to planes.** -/
theorem hasPlaneSheets_sphereHyperStr (S : StructuredSubset F E n (EuclideanSpace ℝ (Fin 3)))
    (hS : S.carrier = Metric.sphere 0 1) (hn : n = ∑ i, a i + 2) :
    HasPlaneSheets (sphereHyperStr (a := a) S hS hn) := fun ε hε => by
  have hM : IsSubmanifold n (sphereProd a ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) := by
    have h := isSubmanifold_sphereProd (W := Fin (1 + 1) → ℝ) a
    rwa [Module.finrank_fin_fun, ← hn] at h
  refine ⟨radialStr S hS hM (G := fun w => solidVec (rayMap ε w))
    (L := fun w => (solidVec : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (fderiv ℝ (rayMap ε) w))
    (solidVec.continuous.comp (contDiff_rayMap ε).continuous)
    (continuous_const.clm_comp ((contDiff_rayMap ε).continuous_fderiv (by simp)))
    (fun w _ h => rayMap_ne_zero hε w (solidVec.injective (h.trans (map_zero _).symm)))
    (fun w _ x _ c h => eq_zero_of_snd_eq_zero (snd_eq_zero_of_fderiv_rayMap hε
      (solidVec.injective (h.trans (map_smul solidVec c _).symm)))),
    rfl, fun w x hr hw hx hv hu => ?_⟩
  have he : (fun w : PlaneSpace a => (sheetMap ε w).2) =ᶠ[𝓝 w] rayMap ε := by
    filter_upwards [(isOpen_lt continuous_const
      (contDiff_sumSq.continuous.comp continuous_snd)).mem_nhds hr] with y hy
    show ![y.2 0, ε * sheetHeight (sumSq y.2), y.2 1] = _
    rw [rayMap, rayHeight_of_ge (r := sumSq y.2) (le_of_lt hy)]
  have hd : fderiv ℝ (rayMap ε) w x = (fderiv ℝ (sheetMap ε) w x).2 := by
    rw [← he.fderiv_eq, ((contDiff_sheetMap ε).differentiable (by simp) w).hasFDerivAt.snd.fderiv]
    rfl
  refine S.total_congr ?_ ?_
  · show ‖solidVec (rayMap ε w)‖⁻¹ • solidVec (rayMap ε w) = _
    rw [← he.self_of_nhds]
  · show radialLift (solidVec (rayMap ε w)) (solidVec (fderiv ℝ (rayMap ε) w x)) = _
    rw [hd, ← he.self_of_nhds]
    rfl

end Sheets

section Halves

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The middle of the half of sign `ε`. -/
def halfMiddle (a : κ → ℕ) (ε : ℝ) : SolidSpace a := (0, ![0, 0, ε])

/-- A vector of the plane as a tangent vector at the middle of a half. -/
def halfVector (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a) (u : PlaneSpace a) : SolidSpace a :=
  (u.1, ![(Φ.symm u).2 0, (Φ.symm u).2 1, 0])

omit [IsEmpty κ] in
/-- Over the origin lies the middle, with the vectors of the plane as tangent vectors. -/
theorem halfSection_zero (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a) (ε : ℝ) :
    halfSection Φ ε 0 = halfMiddle a ε ∧
      ∀ u, fderiv ℝ (halfSection Φ ε) 0 u = halfVector Φ u := by
  have hd0 : halfDepth Φ 0 = 1 := by simp [halfDepth]
  refine ⟨Prod.ext rfl (funext fun j => ?_), fun u => ?_⟩
  · fin_cases j <;> simp [halfSection, halfMiddle, hd0, liftPos_of_le (show (1 / 8 : ℝ) ≤ 1 by
      norm_num)]
  let p : Fin (1 + 1) → PlaneSpace a →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (Φ.symm : PlaneSpace a →L[ℝ] PlaneSpace a))
  have hp : ∀ j, HasFDerivAt (fun z : PlaneSpace a => (Φ.symm z).2 j) (p j) 0 := fun j =>
    (p j).hasFDerivAt
  have hd : HasFDerivAt (halfDepth Φ) (0 : PlaneSpace a →L[ℝ] ℝ) 0 := by
    have := (((hp 1).pow 2).const_add 1).sub ((hp 0).pow 2)
    simp only [map_zero, Prod.snd_zero, Pi.zero_apply] at this
    exact this.congr_fderiv (by ext z <;> simp)
  have h3 : HasFDerivAt (fun z : PlaneSpace a => ε * √(liftPos (halfDepth Φ z)))
      (0 : PlaneSpace a →L[ℝ] ℝ) 0 :=
    ((((contDiff_sqrt_liftPos.differentiable (by simp) _).hasFDerivAt.comp
      (0 : PlaneSpace a) hd)).const_mul ε).congr_fderiv (by simp)
  let L : PlaneSpace a →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi ![p 0, p 1, 0]
  have h : HasFDerivAt (halfSection Φ ε) ((ContinuousLinearMap.fst ℝ _ _).prod L) 0 := by
    refine hasFDerivAt_fst.prodMk (hasFDerivAt_pi'.2 fun j => ?_)
    fin_cases j
    exacts [hp 0, hp 1, h3]
  rw [h.fderiv]
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j <;> simp [L, p, halfVector]

/-- **A half from its middle**: if the frames of `M` at the origin and of `K` at the middle of the
half of sign `ε` are the ends of a path of frames, the half is `M`. -/
theorem isHalf_of_frames {K : StructuredSubset F E n (SolidSpace a)}
    (hK : K.carrier = hyperboloid a) {M : StructuredSubset F E n (PlaneSpace a)}
    (hM : M.carrier = univ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a) {γ : I → X} (hγ : Continuous γ)
    (ℓ : ∀ s, PlaneSpace a ≃ₗ[ℝ] E (γ s))
    (hℓ : Continuous fun q : I × PlaneSpace a => TotalSpace.mk' F (γ q.1) (ℓ q.1 q.2))
    (h0 : ∀ u, M.total ⟨0, StructuredSubset.mem_carrier hM 0⟩
      ⟨u, StructuredSubset.mem_tangentSpace_carrier hM 0 u⟩ = TotalSpace.mk' F (γ 0) (ℓ 0 u))
    (h1 : ∀ u (hv : halfMiddle a ε ∈ K.carrier)
      (hu : halfVector Φ u ∈ tangentSpace K.carrier (halfMiddle a ε)),
        K.total ⟨_, hv⟩ ⟨_, hu⟩ = TotalSpace.mk' F (γ 1) (ℓ 1 u)) :
    IsHalf K M ε Φ := by
  intro p q f hf f' hf' hff' J h h' hbox hbox'
  have hΦ : ∀ z, (Φ z).1 = z.1 := fun _ => Subsingleton.elim _ _
  have huniv : IsSubmanifold n (univ : Set (PlaneSpace a)) := hM ▸ M.isSubmanifold
  let d : PlaneSpace a → ℝ := halfDepth Φ
  have hd : Continuous d := (contDiff_halfDepth Φ).continuous
  let sec : PlaneSpace a → SolidSpace a := halfSection Φ ε
  let pr : SolidSpace a → PlaneSpace a := fun v => Φ (hyperProj a v)
  -- the clamp into the image of the half
  let c : PlaneSpace a → PlaneSpace a := fun z => ((Φ.symm z).1,
    ![max (-√(5 / 6 + (Φ.symm z).2 1 ^ 2)) (min ((Φ.symm z).2 0) √(5 / 6 + (Φ.symm z).2 1 ^ 2)),
      (Φ.symm z).2 1])
  let ψ : PlaneSpace a → PlaneSpace a := fun z => Φ (c z)
  have hψc : Continuous ψ := by
    have hj : ∀ j, Continuous fun z : PlaneSpace a => (Φ.symm z).2 j := fun j =>
      (continuous_apply j).comp (continuous_snd.comp Φ.symm.continuous)
    refine Φ.continuous.comp ((continuous_fst.comp Φ.symm.continuous).prodMk
      (continuous_pi (Fin.forall_fin_two.2 ⟨?_, hj 1⟩)))
    exact ((Real.continuous_sqrt.comp (continuous_const.add ((hj 1).pow 2))).neg).max
      ((hj 0).min (Real.continuous_sqrt.comp (continuous_const.add ((hj 1).pow 2))))
  have hdψ : ∀ z, 1 / 6 ≤ d (ψ z) := fun z => by
    set x := (Φ.symm z).2 0
    set y := (Φ.symm z).2 1
    have hs : (0 : ℝ) ≤ √(5 / 6 + y ^ 2) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 6 + y ^ 2 by positivity)
    have hm : max (-√(5 / 6 + y ^ 2)) (min x √(5 / 6 + y ^ 2)) ^ 2 ≤ 5 / 6 + y ^ 2 :=
      (sq_le_sq' (le_max_left _ _) (max_le (by linarith) (min_le_right _ _))).trans_eq hsq
    show 1 / 6 ≤ 1 + (Φ.symm (Φ (c z))).2 1 ^ 2 - (Φ.symm (Φ (c z))).2 0 ^ 2
    simp only [ContinuousLinearEquiv.symm_apply_apply, c, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hψid : ∀ z, 1 / 6 ≤ d z → ψ z = z := fun z hz => by
    have hz' : (Φ.symm z).2 0 ^ 2 ≤ 5 / 6 + (Φ.symm z).2 1 ^ 2 := by
      simp only [d, halfDepth] at hz
      linarith
    obtain ⟨h₁, h₂⟩ := abs_le.1 (Real.abs_le_sqrt hz')
    refine (congrArg Φ (Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩)) :
      c z = Φ.symm z)).trans (Φ.apply_symm_apply z)
    show max _ (min _ _) = _
    rw [min_eq_left h₂, max_eq_right h₁]
  have hO : IsOpen {z | 1 / 8 < d z} := isOpen_lt continuous_const hd
  have hsM : MapsTo sec (univ ∩ {z | 1 / 8 < d z}) K.carrier := fun z hz =>
    hK.symm ▸ ⟨isEmptyElim, (halfSection_spec Φ hε hz.2.le).1⟩
  let N := K.pullChart huniv (contDiff_halfSection Φ ε)
    (g := pr) (Φ.contDiff.comp (hyperProj a).contDiff) hO hsM
    (fun z _ => hyperProj_halfSection Φ hΦ ε z) hψc
    (fun z _ => ⟨mem_univ _, (by linarith [hdψ z] : 1 / 8 < d (ψ z))⟩)
    (fun z _ => by
      rw [tangentSpace_eq_top_of_mem_nhds Filter.univ_mem,
        tangentSpace_eq_top_of_mem_nhds Filter.univ_mem])
  have hN : N.carrier = univ := rfl
  have hz : Continuous fun v : SolidSpace a => v.2 2 :=
    (continuous_apply 2).comp continuous_snd
  have hff : EqOn (f ∘ sec) f' (univ ∩ {z | 1 / 6 < d z}) := fun z hz => by
    have h6 : 1 / 6 < d z := hz.2
    obtain ⟨e₁, e₂, e₃⟩ := halfSection_spec Φ hε (z := z) (by linarith)
    show f (halfSection Φ ε z) = f' z
    rw [← hff' _ ⟨isEmptyElim, e₁⟩ e₂ (by rw [e₃]; linarith), hyperProj_halfSection Φ hΦ ε z]
  have hNfit : N.Fits f' J := by
    obtain ⟨⟨C, -, hC, hC'⟩, ht⟩ := h'
    refine ⟨⟨C, subset_univ _, hC, fun v _ hv => hC' v (hM.symm ▸ mem_univ v) hv⟩, ?_⟩
    rw [StructuredSubset.Transversal, hN, ← hM]
    exact ht
  have e := K.piZero_mk_cell_pullChart huniv (contDiff_halfSection Φ ε)
    (g := pr) (Φ.contDiff.comp (hyperProj a).contDiff) hO hsM
    (fun z _ => hyperProj_halfSection Φ hΦ ε z) hψc _ _
    (O₁ := {z | 1 / 6 < d z}) (isOpen_lt continuous_const hd)
    (fun z hz => hψid z (le_of_lt hz.2))
    (O₂ := {v | 0 < ε * v.2 2 ∧ 1 / 6 < v.2 2 ^ 2})
    ((isOpen_lt continuous_const (hz.const_mul ε)).inter
      (isOpen_lt (f := fun _ : SolidSpace a => (1 / 6 : ℝ)) (g := fun v => v.2 2 ^ 2)
        continuous_const (hz.pow 2)))
    (fun z hz => by
      have h6 : 1 / 6 < d z := hz.2
      obtain ⟨-, e₂, e₃⟩ := halfSection_spec Φ hε (z := z) (by linarith)
      exact ⟨hsM ⟨mem_univ _, (by linarith : 1 / 8 < d z)⟩, e₂, e₃.symm ▸ h6⟩)
    (fun v hv => ⟨mem_univ _, lt_of_lt_of_eq hv.2.2
      (halfDepth_hyperProj Φ (hK ▸ hv.1 : v ∈ hyperboloid a).2).symm⟩)
    (fun v hv => halfSection_hyperProj Φ hΦ hε (hK ▸ hv.1 : v ∈ hyperboloid a).2 hv.2.1
      (by linarith [show 1 / 6 < v.2 2 ^ 2 from hv.2.2]))
    hf hf' hff (K₁ := {z | 1 / 4 ≤ d z}) (isClosed_le continuous_const hd)
    (fun z (hz : 1 / 4 ≤ d z) => show 1 / 6 < d z by linarith)
    (fun z _ hb => hbox' z (hM.symm ▸ mem_univ z) hb)
    (K₂ := {v | 1 / 2 ≤ ε * v.2 2}) (isClosed_le continuous_const (hz.const_mul ε))
    (fun v (hv : 1 / 2 ≤ ε * v.2 2) => ⟨by linarith, by
      rcases hε with rfl | rfl <;> nlinarith⟩)
    (fun v hv hb => hbox v (hK ▸ hv) hb) h hNfit
  rw [← e]
  refine (M.piZero_mk_cell_eq_of_frames N hM hN hγ ℓ hℓ h0 (fun u => ?_) hf' h' hNfit).symm
  obtain ⟨e₀, e₁⟩ := halfSection_zero Φ ε
  have hd0 : 1 / 6 ≤ d 0 := by norm_num [d, halfDepth]
  have hm : halfMiddle a ε ∈ K.carrier :=
    e₀ ▸ hsM ⟨mem_univ _, (by linarith : 1 / 8 < d 0)⟩
  have hu : halfVector Φ u ∈ tangentSpace K.carrier (halfMiddle a ε) := by
    rw [hK]
    exact (mem_tangentSpace_hyperboloid (hK ▸ hm)).2
      ⟨isEmptyElim, by simp [halfMiddle, halfVector]⟩
  refine Eq.trans ?_ (h1 u hm hu)
  exact K.total_congr (show halfSection Φ ε (ψ 0) = _ by rw [hψid 0 hd0, e₀])
    (show fderiv ℝ (halfSection Φ ε) (ψ 0) u = _ by rw [hψid 0 hd0, e₁])

end Halves

end HigherBord.Torus
