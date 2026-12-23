/-
The 3-sphere as the gluing of a ball and the reversed ball.
-/
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# The two halves of the 3-sphere

The cut of the 3-sphere along its equator (`CGP.UnitBall.exists_ballCut`) gives the part on one
side of the equator as a bordism `B'` from the 2-sphere to the empty surface.  This file shows
that the 3-sphere is a gluing of the reversed bordism and `B'` along the 2-sphere: the reflection
of the 3-sphere in the equator embeds the reversed bordism onto the other side.  In
stereographic coordinates the reflection is the inversion `x ↦ x / ‖x‖²`, which carries the point
of the bicollar at the depth `s` to the point at the depth `-s / (1 - s)`; a twist of the collar
by a function which is `t ↦ t / (1 + t)` near `0` makes the embedding agree with the bicollar.

## Main results

* `CGP.UnitBall.poleReflection`, `CGP.UnitBall.ballFlip`: the reflection of `ℝ⁴` in the last
  coordinate and of the 3-sphere in its equator; `CGP.UnitBall.reverses_ballFlip`: it reverses
  the orientation of the 3-sphere.
* `CGP.UnitBall.exists_ballSqueeze`: the profile of the collar twist.
* `CGP.UnitBall.ballFlip_ballβ`: the reflection on the bicollar.
* `CGP.UnitBall.exists_isGluing_ballCut`: the gluing, with the embedding of the reflected part
  written as the reflection of a radial twist `CGP.UnitBall.radialTwist` of space.
* `CGP.UnitBall.exists_isGluing_ball`: the 3-sphere is a gluing of a bordism from the empty
  surface to the 2-sphere and its reverse.
-/

open scoped Manifold ContDiff Topology
open Set BordismB Metric

noncomputable section

namespace CGP.UnitBall

/-- The reflection of `ℝ⁴` in the hyperplane orthogonal to the last basis vector. -/
def poleReflection : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Submodule.span ℝ {(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.reflection

/-- The reflection subtracts twice the last coordinate. -/
theorem poleReflection_apply (v : EuclideanSpace ℝ (Fin 4)) :
    poleReflection v = v - (2 * v 3) • (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) := by
  unfold poleReflection
  rw [Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_singleton_apply]
  simp only [Fin.isValue, EuclideanSpace.inner_single_left, Real.ringHom_apply, one_mul,
    PiLp.norm_single, norm_one, one_pow, div_one, two_nsmul, LinearIsometryEquiv.coe_neg, neg_sub,
    two_mul, add_smul]

/-- The reflection changes the sign of the last coordinate. -/
theorem poleReflection_apply_three (v : EuclideanSpace ℝ (Fin 4)) :
    poleReflection v 3 = -(v 3) := by
  rw [poleReflection_apply]
  simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
    mul_one]
  ring

/-- The reflection keeps the other coordinates. -/
theorem poleReflection_apply_of_ne (v : EuclideanSpace ℝ (Fin 4)) {i : Fin 4} (hi : i ≠ 3) :
    poleReflection v i = v i := by
  rw [poleReflection_apply]
  simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, ne_eq, hi, not_false_eq_true,
    PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, sub_zero]

/-- The reflection is an involution. -/
theorem poleReflection_poleReflection (v : EuclideanSpace ℝ (Fin 4)) :
    poleReflection (poleReflection v) = v :=
  Submodule.reflection_reflection _ v

/-- The determinant of the reflection is negative. -/
theorem det_poleReflection_neg :
    LinearMap.det (poleReflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hv : (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
  have h1 := (Submodule.span ℝ
    {(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact h1.trans_lt (by norm_num)

/-- The reflection of the 3-sphere in its equator, a diffeomorphism of the sphere. -/
def sphereFlip : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  have _hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  ⟨Manifold.sphereEquiv poleReflection,
    (Manifold.contMDiff_sphereEquiv (n := 3) poleReflection).of_le le_top,
    (Manifold.contMDiff_sphereEquiv (n := 3) poleReflection.symm).of_le le_top⟩

/-- The reflection of the 3-sphere in its equator, for the sphere charted over the
half-space. -/
def ballFlip : (BordismB.sphere 2).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    (BordismB.sphere 2).carrier :=
  (s3Diffeo.symm.trans sphereFlip).trans s3Diffeo

/-- The coordinates of the reflected point. -/
theorem ballVal_ballFlip (y : (BordismB.sphere 2).carrier) :
    ballVal (ballFlip y) = poleReflection (ballVal y) := rfl

/-- The reflection of the 3-sphere is an involution. -/
theorem ballFlip_ballFlip (y : (BordismB.sphere 2).carrier) : ballFlip (ballFlip y) = y :=
  ballVal_injective (by rw [ballVal_ballFlip, ballVal_ballFlip, poleReflection_poleReflection])

/-- The reflection of the 3-sphere reverses its orientation. -/
theorem reverses_ballFlip :
    (BordismB.sphere 2).orientation.Reverses (BordismB.sphere 2).orientation ballFlip := by
  have hA := (Manifold.reverses_sphereEquiv_iff 3 poleReflection).2 det_poleReflection_neg
  intro y
  have h1 : (BordismB.sphere 2).orientation.PreservesAt (Manifold.sphereOrientation 3)
      s3Diffeo.symm y :=
    Manifold.ModelChange.preserves_equiv_symm _ _ (Manifold.sphereOrientation 3) y
  have h2 : (Manifold.sphereOrientation 3).PreservesAt (-(Manifold.sphereOrientation 3))
      sphereFlip (s3Diffeo.symm y) := hA _
  have h3 : (-(Manifold.sphereOrientation 3)).PreservesAt (-(BordismB.sphere 2).orientation)
      s3Diffeo (sphereFlip (s3Diffeo.symm y)) :=
    (Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3) _).neg
  have d1 : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) s3Diffeo.symm y :=
    s3Diffeo.symm.contMDiff.mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt (𝓡 3) (𝓡 3) sphereFlip (s3Diffeo.symm y) :=
    sphereFlip.contMDiff.mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) s3Diffeo (sphereFlip (s3Diffeo.symm y)) :=
    s3Diffeo.contMDiff.mdifferentiableAt (by simp)
  have h12 := Manifold.Orientation.PreservesAt.comp (g := sphereFlip) (f := s3Diffeo.symm)
    h2 h1 d2 d1
  exact Manifold.Orientation.PreservesAt.comp (g := s3Diffeo)
    (f := sphereFlip ∘ s3Diffeo.symm) h3 h12 d3
    (MDifferentiableAt.comp y (g := sphereFlip) (f := s3Diffeo.symm) d2 d1)


/-! ### The profile of the collar twist -/

/-- A smooth function of the line with a smooth inverse which preserves `[0, ∞)`, is
`t ↦ t / (1 + t)` on `[0, 1/32]` and is the identity from `1/16` on. -/
theorem exists_ballSqueeze :
    ∃ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ t, 0 ≤ t → 0 ≤ φ t) ∧
      (∀ t, 0 ≤ t → 0 ≤ ψ t) ∧ (∀ t, 1 / 16 ≤ t → φ t = t) ∧ (∀ t, 1 / 16 ≤ t → ψ t = t) ∧
      (∀ t, φ (ψ t) = t) ∧ (∀ t, ψ (φ t) = t) ∧
      (∀ t, 0 ≤ t → t ≤ 1 / 32 → φ t = t / (1 + t)) ∧ ∀ t, 0 < deriv φ t := by
  -- the germ `t / (1 + t)`, smooth with positive derivative on `(-1, ∞)`
  have hf : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 + t)) (Ioi (-1)) :=
    contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun t ht =>
      ne_of_gt (by
        have : (-1 : ℝ) < t := ht
        show (0 : ℝ) < 1 + t
        linarith)
  have hfd : ∀ t ∈ Ioi (-1 : ℝ), 0 < deriv (fun t : ℝ => t / (1 + t)) t := by
    intro t ht
    have ht' : (-1 : ℝ) < t := ht
    have hne : (1 : ℝ) + t ≠ 0 := by linarith
    have h : HasDerivAt (fun t : ℝ => t / (1 + t)) ((1 * (1 + t) - t * (0 + 1)) / (1 + t) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)) hne
    rw [h.deriv]
    have : (1 * (1 + t) - t * (0 + 1)) / (1 + t) ^ 2 = 1 / (1 + t) ^ 2 := by ring
    rw [this]
    positivity
  -- first join: `4 t` far to the left, `t / (1 + t)` from `-1/4` on
  obtain ⟨φ₁, hφ₁, hd₁, hl₁, hr₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -1 / 2) (b := -1 / 4) (by norm_num) (f₀ := fun t : ℝ => 4 * t)
    (f₁ := fun t : ℝ => t / (1 + t)) isOpen_univ isOpen_Ioi (subset_univ _)
    (fun t ht => by
      have : (-1 / 2 : ℝ) ≤ t := ht
      show (-1 : ℝ) < t
      linarith)
    (contDiff_const.mul contDiff_id).contDiffOn hf
    (fun t _ => by
      have h : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) t := (hasDerivAt_id t).const_mul 4
      rw [h.deriv]
      norm_num) hfd
    (fun t ht => by
      have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
      rw [le_div_iff₀ h1]
      nlinarith [ht.1, ht.2])
  -- second join: the first function up to `1/32`, the identity from `1/16` on
  obtain ⟨φ, hφ, hd, hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 32) (b := 1 / 16) (by norm_num) (f₀ := φ₁) (f₁ := fun t : ℝ => t)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) hφ₁.contDiffOn contDiff_id.contDiffOn
    (fun t _ => hd₁ t)
    (fun t _ => by
      have h : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
      rw [h.deriv]
      exact one_pos)
    (fun t ht => by
      have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
      rw [hr₁ t (by linarith)]
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
  have hmono : StrictMono φ := strictMono_of_deriv_pos hd
  have hφ0 : ∀ t, 0 ≤ t → t ≤ 1 / 32 → φ t = t / (1 + t) := fun t ht0 ht => by
    rw [hl t ht, hr₁ t (by linarith)]
  have hzero : φ 0 = 0 := by rw [hφ0 0 le_rfl (by norm_num)]; simp
  have hsurj : Function.Surjective φ := by
    intro v
    have hlo : φ (min (-1 / 2) (v / 4)) ≤ v := by
      rw [hl _ ((min_le_left _ _).trans (by norm_num)), hl₁ _ (min_le_left _ _)]
      linarith [min_le_right (-1 / 2 : ℝ) (v / 4)]
    have hhi : v ≤ φ (max (1 / 16) v) := by
      rw [hr _ (le_max_left _ _)]
      exact le_max_right _ _
    have hle : min (-1 / 2 : ℝ) (v / 4) ≤ max (1 / 16) v :=
      (min_le_left _ _).trans ((by norm_num : (-1 / 2 : ℝ) ≤ 1 / 16).trans (le_max_left _ _))
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc hle hφ.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  let e := MonotoneInterpolation.homeomorph φ hd hsurj
  have heφ : ∀ t, e t = φ t := fun t => rfl
  have hψφ : ∀ t, e.symm (φ t) = t := fun t => e.symm_apply_apply t
  have hφψ : ∀ t, φ (e.symm t) = t := fun t => e.apply_symm_apply t
  refine ⟨φ, e.symm, hφ, MonotoneInterpolation.contDiff_homeomorph_symm hφ hd hsurj,
    fun t ht => hzero ▸ hmono.monotone ht, fun t ht => ?_, fun t ht => hr t ht, fun t ht => ?_,
    hφψ, hψφ, hφ0, hd⟩
  · by_contra hcon
    have h1 : φ (e.symm t) < φ 0 := hmono (not_le.1 hcon)
    rw [hφψ, hzero] at h1
    exact absurd ht (not_le.2 h1)
  · have h1 := hr t ht
    have h2 := hψφ t
    rw [h1] at h2
    exact h2

/-! ### The reflection and the bicollar -/

/-- The reflection of the 3-sphere exchanges the points over `x` and over `x / ‖x‖²`: for a
unit vector `y` and `c > 0` it carries the point over `-(c y)` to the point over
`-(c⁻¹ y)`. -/
theorem poleReflection_stereoInv {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖y‖ = 1) :
    poleReflection (Knot.stereoInv (-(c • y)) : EuclideanSpace ℝ (Fin 4)) =
      (Knot.stereoInv (-(c⁻¹ • y)) : EuclideanSpace ℝ (Fin 4)) := by
  have h1 : ‖-(c • y)‖ ^ 2 = c ^ 2 := by
    rw [norm_neg, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs]
  have h2 : ‖-(c⁻¹ • y)‖ ^ 2 = c⁻¹ ^ 2 := by
    rw [norm_neg, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs]
  have hc2 : (0 : ℝ) < c ^ 2 + 1 := by positivity
  rw [Knot.stereoInv_apply, Knot.stereoInv_apply, h1, h2]
  ext i
  fin_cases i
  · rw [poleReflection_apply_of_ne _ (by decide)]
    simp only [Fin.isValue, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mul_neg, Fin.zero_eta,
      Matrix.cons_val_zero, inv_pow]
    field_simp
    ring
  · rw [poleReflection_apply_of_ne _ (by decide)]
    simp only [Fin.isValue, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mul_neg, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, inv_pow]
    field_simp
    ring
  · rw [poleReflection_apply_of_ne _ (by decide)]
    simp only [Fin.isValue, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mul_neg,
      Fin.reduceFinMk, Matrix.cons_val, inv_pow]
    field_simp
    ring
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, poleReflection_apply_three]
    simp only [Fin.isValue, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mul_neg,
      Matrix.cons_val, inv_pow]
    field_simp
    ring

/-- The reflection of the 3-sphere carries the point of the bicollar at the depth
`t / (1 + t)` to the point at the depth `-t`. -/
theorem ballFlip_ballβ {t : ℝ} (ht : 0 ≤ t) (y : (ClosedOrientedManifold.sphere 2).carrier) :
    ballFlip (ballβ (t / (1 + t), y)) = ballβ (-t, y) := by
  apply ballVal_injective
  rw [ballVal_ballFlip]
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have e1 : polarMap (t / (1 + t), y) = (1 + t)⁻¹ • (y.1 : EuclideanSpace ℝ (Fin 3)) := by
    rw [polarMap]
    congr 1
    field_simp
    ring
  have e2 : polarMap (-t, y) = (1 + t)⁻¹⁻¹ • (y.1 : EuclideanSpace ℝ (Fin 3)) := by
    rw [polarMap, inv_inv]
    congr 1
    ring
  show poleReflection (Knot.stereoInv (-(polarMap (t / (1 + t), y))) :
      EuclideanSpace ℝ (Fin 4)) = (Knot.stereoInv (-(polarMap (-t, y))) : EuclideanSpace ℝ (Fin 4))
  rw [e1, e2]
  exact poleReflection_stereoInv (inv_pos.2 h1t) (norm_coe_sphere y)

/-- The reflection of the 3-sphere exchanges the two sides of the equator. -/
theorem ballg_ballFlip_nonpos_iff (y : (BordismB.sphere 2).carrier) :
    ballg (ballFlip y) ≤ 0 ↔ 0 ≤ ballg y := by
  rw [← not_lt, ballg_pos_iff, ballVal_ballFlip, poleReflection_apply_three, ballg_nonneg_iff]
  constructor
  · intro h
    linarith [not_lt.1 h]
  · intro h
    exact not_lt.2 (by linarith)

/-! ### The two halves of the 3-sphere -/

/-- The radial map of space which moves the point at the depth `u` under the unit sphere to the
depth `φ u`; it is the identity near the centre. -/
def radialTwist (φ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ 1 / 2 then p
  else ((1 - φ (1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) /
    Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) • p

/-- For a function which fixes the depths from `1/16` on, the radial map fixes the points of norm
at most `15/16`. -/
theorem radialTwist_of_le {φ : ℝ → ℝ} (hR : ∀ t, 1 / 16 ≤ t → φ t = t) {p : ℝ × ℝ × ℝ}
    (hp : Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤ 15 / 16) : radialTwist φ p = p := by
  unfold radialTwist
  split_ifs with h
  · rfl
  · rw [hR _ (by linarith), sub_sub_cancel, div_self (by linarith [not_le.1 h]), one_smul]

/-- **The cut 3-sphere as the gluing of the upper part and its reflection.**  The upper part with
the opposite orientation, embedded by the reflection in the equator after a radial twist of
space, and the upper part itself glue to the 3-sphere. -/
theorem exists_isGluing_ballCut
    (D : BicollarCut (BordismB.sphere 2) (ClosedOrientedManifold.sphere 2)) (hβ : D.β = ballβ)
    (hg : D.g = ballg) (ha : D.a = 1 / 8) :
    ∃ (φ : ℝ → ℝ) (j₁ : D.bordism.reverse.carrier → (BordismB.sphere 2).carrier),
      ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, 1 / 16 ≤ t → φ t = t) ∧ φ 0 = 0 ∧
      IsGluing D.bordism.reverse D.bordism (BordismB.sphere 2) j₁ D.incl ∧
      ∀ w, j₁ w = ballFlip (ballLift (radialTwist φ (ballMap D w))) := by
  obtain ⟨φ, ψ, hφ, hψ, h0φ, h0ψ, hRφ, hRψ, hφψ, hψφ, hφ0, hφd⟩ := exists_ballSqueeze
  let τ : D.bordism.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ D.bordism.carrier :=
    Manifold.collarTwistDiffeomorph D.bordism.isLocalDiffeomorph_inCollar
      D.bordism.injective_inCollar hφ hψ h0φ h0ψ hRφ hRψ (fun t _ => hφψ t) (fun t _ => hψφ t)
  have hτo : D.bordism.orientation.Preserves D.bordism.orientation τ :=
    Manifold.Orientation.preserves_collarTwistDiffeomorph D.bordism.orientation
      D.bordism.isLocalDiffeomorph_inCollar D.bordism.injective_inCollar hφ hψ h0φ h0ψ hRφ hRψ
      (fun t _ => hφψ t) (fun t _ => hψφ t)
  have hτ : ∀ q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier,
      τ (D.inCollar q) = D.inCollar (Manifold.halfLineMap φ q.1, q.2) := fun q =>
    Manifold.collarTwist_apply D.injective_inCollar φ q
  have hτs : ∀ q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier,
      τ.symm (D.inCollar q) = D.inCollar (Manifold.halfLineMap ψ q.1, q.2) := fun q =>
    Manifold.collarTwist_apply D.injective_inCollar ψ q
  have hψ0 : ψ 0 = 0 := by
    have h := hψφ 0
    rwa [hφ0 0 le_rfl (by norm_num), zero_div] at h
  refine ⟨φ, fun w => ballFlip (D.incl (τ w)), hφ, hφd, hRφ,
    by rw [hφ0 0 le_rfl (by norm_num), zero_div],
    D.isGluing D.bordism.reverse _ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · exact ballFlip.continuous.comp (D.continuous_incl.comp τ.continuous)
  · exact ballFlip.injective.comp (D.injective_incl.comp τ.injective)
  · ext x
    constructor
    · rintro ⟨w, rfl⟩
      show D.g (ballFlip (D.incl (τ w))) ≤ 0
      rw [hg, ballg_ballFlip_nonpos_iff, ← hg]
      exact D.g_incl_nonneg _
    · intro hx
      have hx' : D.g x ≤ 0 := hx
      rw [hg, ← ballFlip_ballFlip x, ballg_ballFlip_nonpos_iff, ← hg] at hx'
      refine ⟨τ.symm (D.point (ballFlip x) hx'), ?_⟩
      have e : τ (τ.symm (D.point (ballFlip x) hx')) = D.point (ballFlip x) hx' :=
        τ.apply_symm_apply _
      exact (congrArg (fun z => ballFlip (D.incl z)) e).trans
        (by rw [D.incl_point, ballFlip_ballFlip])
  · intro w hw
    have hτw : τ w ∉ D.inCollar '' {q | q.1.1 0 = 0} := by
      rintro ⟨q, hq0, hqe⟩
      have hq0' : Manifold.halfLineCoord q.1 = 0 := hq0
      have hw' : w = D.inCollar (Manifold.halfLineMap ψ q.1, q.2) := by
        rw [← hτs q, hqe]
        exact (τ.symm_apply_apply w).symm
      refine hw ⟨(Manifold.halfLineMap ψ q.1, q.2), ?_, hw'.symm⟩
      show Manifold.halfLineCoord (Manifold.halfLineMk (ψ (Manifold.halfLineCoord q.1))) = 0
      rw [hq0', hψ0, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    have hpos : 0 < D.g (D.incl (τ w)) := D.g_pos_of_notMem hτw
    have l1 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ τ w := τ.isLocalDiffeomorph w
    have l2 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ D.incl (τ w) :=
      D.isLocalDiffeomorphAt_incl hpos
    have l3 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ballFlip (D.incl (τ w)) :=
      ballFlip.isLocalDiffeomorph _
    have l12 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (D.incl ∘ τ) w :=
      IsLocalDiffeomorphAt.comp _ _ l1 l2
    have o1 : (-D.orientation).PreservesAt (-D.orientation) τ w := (hτo w).neg
    have o2 : (-D.orientation).PreservesAt (-(BordismB.sphere 2).orientation) D.incl (τ w) :=
      (D.preservesAt_incl hpos).neg
    have o3 : (-(BordismB.sphere 2).orientation).PreservesAt (BordismB.sphere 2).orientation
        ballFlip (D.incl (τ w)) :=
      Manifold.Orientation.preservesAt_neg_left_iff.2 (reverses_ballFlip _)
    have o12 : (-D.orientation).PreservesAt (-(BordismB.sphere 2).orientation) (D.incl ∘ τ) w :=
      Manifold.Orientation.PreservesAt.comp o2 o1 (l2.mdifferentiableAt (by simp))
        (l1.mdifferentiableAt (by simp))
    have o123 : (-D.orientation).PreservesAt (BordismB.sphere 2).orientation
        (ballFlip ∘ (D.incl ∘ τ)) w :=
      Manifold.Orientation.PreservesAt.comp o3 o12 (l3.mdifferentiableAt (by simp))
        (l12.mdifferentiableAt (by simp))
    exact ⟨IsLocalDiffeomorphAt.comp _ _ l12 l3, o123⟩
  · refine ⟨1 / 32, by norm_num, fun q hq => ?_⟩
    have ht0 : 0 ≤ Manifold.halfLineCoord q.1 := Manifold.halfLineCoord_nonneg q.1
    have ht : Manifold.halfLineCoord q.1 < 1 / 32 := hq
    have hφt : φ (Manifold.halfLineCoord q.1) =
        Manifold.halfLineCoord q.1 / (1 + Manifold.halfLineCoord q.1) := hφ0 _ ht0 ht.le
    have hφle : φ (Manifold.halfLineCoord q.1) ≤ Manifold.halfLineCoord q.1 := by
      rw [hφt, div_le_iff₀ (by linarith)]
      nlinarith
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMap φ q.1) =
        φ (Manifold.halfLineCoord q.1) :=
      Manifold.halfLineCoord_mk_of_nonneg (h0φ _ ht0)
    show ballFlip (D.incl (τ (D.inCollar q))) = D.β (-(q.1.1 0), q.2)
    rw [hτ q, D.incl_inCollar_of_le (p := (Manifold.halfLineMap φ q.1, q.2))
      (by rw [hcoord, ha]; linarith), hβ]
    show ballFlip (ballβ (Manifold.halfLineCoord (Manifold.halfLineMap φ q.1), q.2)) =
      ballβ (-Manifold.halfLineCoord q.1, q.2)
    rw [hcoord, hφt]
    exact ballFlip_ballβ ht0 q.2
  · exact ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩
  · intro w
    refine congrArg ballFlip ((ballLift_ballMap hg (τ w)).symm.trans (congrArg ballLift ?_))
    by_cases hw : w ∈ D.inCollar '' {q | Manifold.halfLineCoord q.1 ≤ 1 / 16}
    · obtain ⟨q, hq, rfl⟩ := hw
      have hu : Manifold.halfLineCoord q.1 ≤ 1 / 16 := hq
      have hu' : q.1.1 0 < 1 / 8 := lt_of_le_of_lt hu (by norm_num)
      have hy := norm_coe_sphere q.2
      have hmono : StrictMono φ := strictMono_of_deriv_pos hφd
      have hle : φ (Manifold.halfLineCoord q.1) ≤ 1 / 16 :=
        (hmono.monotone hu).trans (hRφ _ le_rfl).le
      have hc : (Manifold.halfLineMap φ q.1).1 0 = φ (Manifold.halfLineCoord q.1) :=
        Manifold.halfLineCoord_mk_of_nonneg (h0φ _ (Manifold.halfLineCoord_nonneg q.1))
      rw [hτ q, ballMap_inCollar_radial hβ ha _ (by rw [hc]; linarith) q.2,
        ballMap_inCollar_radial hβ ha q.1 hu' q.2, hc]
      have hn : Real.sqrt (((1 - q.1.1 0) * q.2.1 0) ^ 2 + ((1 - q.1.1 0) * q.2.1 1) ^ 2 +
          ((1 - q.1.1 0) * q.2.1 2) ^ 2) = 1 - q.1.1 0 := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hy
        simp only [Real.norm_eq_abs, sq_abs] at hy
        rw [show ((1 - q.1.1 0) * q.2.1 0) ^ 2 + ((1 - q.1.1 0) * q.2.1 1) ^ 2 +
          ((1 - q.1.1 0) * q.2.1 2) ^ 2 = (1 - q.1.1 0) ^ 2 * (q.2.1 0 ^ 2 + q.2.1 1 ^ 2 +
            q.2.1 2 ^ 2) by ring, hy, mul_one, Real.sqrt_sq (by linarith)]
      unfold radialTwist
      simp only [hn]
      rw [if_neg (by linarith), sub_sub_cancel]
      have hne : (1 : ℝ) - q.1.1 0 ≠ 0 := by linarith
      simp only [Prod.smul_mk, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hne]
      rfl
    · rw [show τ w = w from Manifold.collarTwist_of_notMem_image D.injective_inCollar hRφ hw]
      refine (radialTwist_of_le hRφ ?_).symm
      by_contra hlt
      rw [not_le] at hlt
      have hball := ballMap_mem hg w
      set ρ := Real.sqrt ((ballMap D w).1 ^ 2 + (ballMap D w).2.1 ^ 2 + (ballMap D w).2.2 ^ 2)
        with hρ
      have hρ0 : 0 < ρ := by linarith
      have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.2 hball
      have hsq : ρ ^ 2 = (ballMap D w).1 ^ 2 + (ballMap D w).2.1 ^ 2 + (ballMap D w).2.2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hcu : (Manifold.halfLineMk (1 - ρ)).1 0 = 1 - ρ :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)
      let y : (ClosedOrientedManifold.sphere 2).carrier :=
        ⟨!₂[(ballMap D w).1 / ρ, (ballMap D w).2.1 / ρ, (ballMap D w).2.2 / ρ], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
            Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, div_pow]
          rw [← add_div, ← add_div, ← hsq, div_self (pow_ne_zero 2 hρ0.ne')]⟩
      refine hw ⟨(Manifold.halfLineMk (1 - ρ), y), ?_, injective_ballMap hg ?_⟩
      · show (Manifold.halfLineMk (1 - ρ)).1 0 ≤ 1 / 16
        rw [hcu]
        linarith
      · rw [ballMap_inCollar_radial hβ ha _ (by rw [hcu]; linarith) y, hcu]
        simp [y, mul_div_cancel₀ _ hρ0.ne']

/-- **The 3-sphere is the gluing of a ball and the reversed ball.**  The part of the 3-sphere on
one side of its equator, a bordism `B'` from the 2-sphere to the empty surface, and the same
manifold with the opposite orientation, a bordism from the empty surface to the 2-sphere, glue
along the 2-sphere to the 3-sphere: the second is embedded onto the other side of the equator by
the reflection in the equator, after a twist of its collar; the first lies on the side of
`0 ≤ ballg`. -/
theorem exists_isGluing_ball :
    ∃ (B' : BordismB (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.empty 2))
      (j₁ : B'.reverse.carrier → (BordismB.sphere 2).carrier)
      (j₂ : B'.carrier → (BordismB.sphere 2).carrier),
      IsGluing B'.reverse B' (BordismB.sphere 2) j₁ j₂ ∧ ∀ x ∈ range j₂, 0 ≤ ballg x := by
  obtain ⟨D, hβ, hg, -, ha⟩ := exists_ballCut
  obtain ⟨-, j₁, -, -, -, -, h, -⟩ := exists_isGluing_ballCut D hβ hg ha
  refine ⟨D.bordism, j₁, D.incl, h, ?_⟩
  rintro _ ⟨w, rfl⟩
  rw [← hg]
  exact D.g_incl_nonneg w

end CGP.UnitBall
