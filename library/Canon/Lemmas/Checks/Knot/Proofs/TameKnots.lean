/-
Tame knots of the 3-sphere are the knots that can be made piecewise linear.
-/
import Canon.Knot.PiecewiseLinear
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.PolygonalApproximation
import Canon.Lemmas.Knot.PolygonTube
import Canon.Lemmas.Knot.StereoIsotopyProper
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.PiecewiseLinear.CubeSphere
import Canon.StandardForms.KnotEncodings.Proofs.Encodings

/-!
# Regular tubular neighbourhoods and piecewise linear knots

A subset of the 3-sphere has a regular tubular neighbourhood exactly when it is ambient isotopic
to a piecewise linear knot.  A tame knot is isotopic to a smooth one, this to a polygon of
Euclidean 3-space, and a small polygon is moved by a radial isotopy to one that lies, seen from the
centre of the sphere, in a facet of the cube.

## Main results

* `Checks.TameKnots.isTame_iff_exists_isPiecewiseLinearKnot`.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.TameKnots

open Knot

/-! ### Central and stereographic projection -/

/-- The contraction of Euclidean 3-space to its unit ball that turns central projection from a
facet of the cube into stereographic projection. -/
def contract (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x

/-- The contraction is smooth. -/
theorem contDiff_contract : ContDiff ℝ ∞ contract :=
  ((contDiff_const.add ((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
    fun x => by positivity)).inv fun x => by positivity).smul contDiff_id

/-- The square of the norm of a contracted point. -/
theorem norm_contract_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖contract x‖ ^ 2 = 1 - 2 / (1 + Real.sqrt (1 + ‖x‖ ^ 2)) := by
  have hs : Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h0 := Real.sqrt_nonneg (1 + ‖x‖ ^ 2)
  rw [contract, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  linear_combination -hs

/-- The contraction has a left inverse. -/
theorem smul_contract (x : EuclideanSpace ℝ (Fin 3)) :
    (2 / (1 - ‖contract x‖ ^ 2)) • contract x = x := by
  have h0 := Real.sqrt_nonneg (1 + ‖x‖ ^ 2)
  rw [norm_contract_sq, contract, smul_smul]
  convert one_smul ℝ x using 2
  field_simp
  ring

/-- The contraction has bijective differentials. -/
theorem bijective_fderiv_contract (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (fderiv ℝ contract x) := by
  have h0 := Real.sqrt_nonneg (1 + ‖x‖ ^ 2)
  have hne : 1 - ‖contract x‖ ^ 2 ≠ 0 := by
    rw [norm_contract_sq]
    have : 0 < 2 / (1 + Real.sqrt (1 + ‖x‖ ^ 2)) := by positivity
    linarith
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => 1 - ‖y‖ ^ 2) (contract x) :=
    (differentiableAt_id.norm_sq ℝ).const_sub 1
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (2 / (1 - ‖y‖ ^ 2)) • y)
      (contract x) :=
    ((h1.fun_inv hne).const_mul 2).fun_smul differentiableAt_id
  have h := fderiv_comp x hd ((contDiff_contract.differentiable (by simp)) x)
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) => (2 / (1 - ‖y‖ ^ 2)) • y) ∘ contract = id from
    funext smul_contract, fderiv_id] at h
  have hinj : Function.Injective (fderiv ℝ contract x) :=
    Function.LeftInverse.injective fun v => (DFunLike.congr_fun h v).symm
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ contract x).toLinearMap) hinj⟩

/-- The contraction preserves the orientation at the centre. -/
theorem det_fderiv_contract_zero : 0 < (fderiv ℝ contract 0).det := by
  have hd : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) => (1 + Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) 0 :=
    (((contDiff_const.add ((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
      fun x => by positivity)).inv fun x => by positivity :
        ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
          (1 + Real.sqrt (1 + ‖x‖ ^ 2))⁻¹).differentiable (by simp)) 0
  have h := (hd.hasFDerivAt.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3)))).fderiv
  have e : fderiv ℝ contract 0 =
      (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    refine h.trans (ContinuousLinearMap.ext fun v => ?_)
    norm_num
  rw [e]
  show 0 < LinearMap.det ((2 : ℝ)⁻¹ • LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
  rw [LinearMap.det_smul, LinearMap.det_id]
  positivity

/-- The facet `y₃ = -1` of the cube, as a copy of Euclidean 3-space. -/
def facet : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 0, x 1, x 2, -1]
  linear :=
    { toFun := fun v => ![v 0, v 1, v 2, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  map_vadd' x v := by ext i; fin_cases i <;> simp

/-- Different points of 3-space are different points of the facet. -/
theorem injective_facet : Function.Injective facet := fun x y h => by
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2

/-- Stereographic projection of a contracted point of the unit ball is central projection of the
point of the facet. -/
theorem cubeProjection_stereoInv_contract {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    cubeProjection (stereoInv (contract x)) = facet x := by
  set s := Real.sqrt (1 + ‖x‖ ^ 2) with hs
  have h1 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hn : ‖contract x‖ ^ 2 = 1 - 2 / (1 + s) := norm_contract_sq x
  have hle : ∀ i, |x i| ≤ 1 := fun i => (PiLp.norm_apply_le x i).trans hx
  have key : ((stereoInv (contract x) : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ) =
      s⁻¹ • facet x := by
    rw [stereoInv_apply, hn]
    ext i
    fin_cases i <;> simp [contract, facet, ← hs] <;> field_simp <;> ring_nf <;> field_simp
  have hm : ‖facet x‖ = 1 := by
    refine (norm_eq_one_iff _).2 ⟨fun i => ?_, 3, by simp [facet]⟩
    fin_cases i <;> simp [facet, hle]
  show cubeNormalize ((stereoInv (contract x) : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ) = _
  rw [cubeNormalize_eq, key, norm_smul, hm, mul_one, Real.norm_of_nonneg (inv_pos.2 h1).le, inv_inv,
    smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

/-! ### Isotopies of polygons -/

/-- A supported family moves every set to an ambient isotopic one. -/
theorem ambientIsotopic_of_isSupportedFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {Θ : ℝ → E → E} (h : Manifold.IsSupportedFamily O Θ) (K : Set E) :
    AmbientIsotopic K (Θ 1 '' K) := by
  obtain ⟨hc, h0, ⟨Θ', hc', hinv⟩, -⟩ := h
  refine AmbientIsotopic.of_family (fun t =>
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      continuous_toFun := hc.continuous.comp (Continuous.prodMk_right _)
      continuous_invFun := hc'.continuous.comp (Continuous.prodMk_right _) }) ?_
      (Homeomorph.ext h0) K
  exact hc.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- A set is ambient isotopic to its images under positive scalings. -/
theorem ambientIsotopic_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (K : Set E) : AmbientIsotopic K ((fun x => c • x) '' K) := by
  have hpos : ∀ t : unitInterval, 1 + (t : ℝ) * (c - 1) ≠ 0 := fun t => by
    nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 hc.le]
  have := AmbientIsotopic.of_family (fun t => Homeomorph.smulOfNeZero _ (hpos t))
    (by
      show Continuous fun p : unitInterval × E => (1 + (p.1 : ℝ) * (c - 1)) • p.2
      fun_prop) (Homeomorph.ext fun x => by simp) K
  simpa using this

/-- The image in the 3-sphere of a polygon of Euclidean 3-space is ambient isotopic to a piecewise
linear knot of the sphere. -/
theorem exists_isPiecewiseLinearKnot {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolygonal P) :
    ∃ Q, IsPiecewiseLinearKnot Q ∧ AmbientIsotopic (stereoInv '' P) Q := by
  obtain ⟨R, hR⟩ := hP.isCompact.isBounded.subset_closedBall 0
  set c : ℝ := (max R 1)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  have hball : ∀ x ∈ P, ‖c • x‖ ≤ 1 := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg hc.le, hcdef, inv_mul_le_one₀ (by positivity)]
    exact (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left _ _)
  obtain ⟨Θ, hΘ, hev⟩ := Manifold.exists_supportedFamily_eqOn_ball (ψ := contract) isOpen_univ
    (subset_univ _) contDiff_contract.contDiffOn
    (fun x _ y _ h => by rw [← smul_contract x, h, smul_contract])
    (fun x _ => bijective_fderiv_contract x) det_fderiv_contract_zero
  have hon : ∀ x ∈ P, Θ 1 (c • x) = contract (c • x) := fun x hx =>
    hev.self_of_nhdsSet _ (mem_closedBall_zero_iff.2 (hball x hx))
  refine ⟨_, ?_, ((ambientIsotopic_smul hc P).trans
    (ambientIsotopic_of_isSupportedFamily hΘ _)).image_stereoInv⟩
  have himg : cubeProjection '' (stereoInv '' (Θ 1 '' ((fun x => c • x) '' P))) =
      facet '' ((c • AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))) '' P) := by
    simp only [image_image]
    refine image_congr fun x hx => ?_
    rw [hon x hx, cubeProjection_stereoInv_contract (hball x hx)]
    rfl
  rw [IsPiecewiseLinearKnot, himg]
  exact (hP.map _ fun x y h => smul_right_injective _ hc.ne' h).map _ injective_facet

/-! ### The comparison -/

/-- **Tame knots are the knots that can be made piecewise linear.**  A subset of the 3-sphere has a
regular tubular neighbourhood if and only if it is ambient isotopic to a piecewise linear knot. -/
theorem isTame_iff_exists_isPiecewiseLinearKnot
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsTame K ↔ ∃ Q, IsPiecewiseLinearKnot Q ∧ AmbientIsotopic Q K := by
  constructor
  · intro hK
    obtain ⟨k, hk⟩ :=
      StandardForms.KnotEncodings.exists_orientationPreservingEquivalent_carrier hK
    obtain ⟨P, hP, hkP⟩ := k.exists_isPolygonal_ambientIsotopic
    obtain ⟨Q, hQ, hPQ⟩ := exists_isPiecewiseLinearKnot hP
    exact ⟨Q, hQ, (((StandardForms.KnotEncodings.ambientIsotopic_of_orientationPreservingEquivalent
      hk).trans hkP).trans hPQ).symm⟩
  · rintro ⟨Q, ⟨n, v, hinj, himg⟩, hQK⟩
    obtain ⟨f, rfl⟩ := hQK.exists_homeomorph
    obtain ⟨ν, hc, hi, hν⟩ := exists_solidTorus_of_closedPolygon_sphere v (polygonPath v)
      (fun _ _ => rfl) hinj fun p hp => by
        obtain ⟨x, -, hx⟩ := himg ▸ mem_image_of_mem (polygonPath v) hp
        rw [← hx]
        exact norm_cubeNormalize_coe x
    refine IsTame.of_isEmbedding ((f.continuous.comp hc).isClosedEmbedding
      (f.injective.comp hi)).isEmbedding ?_
    rw [image_comp, hν, himg]
    exact congrArg (f '' ·) ((image_image _ _ _).trans
      ((image_congr fun x _ => roundNormalize_cubeNormalize_coe x).trans (image_id _)))

end Checks.TameKnots
