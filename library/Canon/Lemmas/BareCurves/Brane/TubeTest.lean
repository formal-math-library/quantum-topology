/-
Lemmas only: tests of loops of frames on the tube near the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Brane.TubeTori
import Canon.Lemmas.BareCurves.FrameSegments
import Canon.Lemmas.BareCurves.PhaseProduct
import Canon.Lemmas.BareCurves.PhaseSpinTest
import Canon.Lemmas.BareCurves.Value.BoundaryPush
import Canon.Lemmas.Homfly.Satellite.TubeExistence
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Tests of loops of frames on the tube near a knot

The two solid tori of the tube near a knot are embedded in the zero section and the shifted conormal
of the knot.  The embedding depends on the scale `s` of the fibres and on the radius `δ` of the
tube.  Up to homotopy the image of a loop of frames does not depend on them, and the frames of the
second torus do not change at all.  So a test of loops of frames can be pulled back, for all `s` and
`δ` at once.

## Main result

* `BareCurves.exists_isTubeTest`: the test on the tube.
-/

open Homfly (Annulus.region shadow)
open KnotContact Manifold Module OpenPartialHomeomorph Set SkeinCount Topology
open OrientedFrameBundle (spaceVec spaceVec_subtypeVal)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private theorem continuous_shadow : Continuous shadow :=
  Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun p : R3 => (p 0, p 1))

/-! ### Turns around the axis -/

/-- The turn around the axis by an angle. -/
private def turn (a : ℝ) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p =>
        !₂[Real.cos a * p 0 - Real.sin a * p 1, Real.sin a * p 0 + Real.cos a * p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp <;> ring }

private theorem turn_apply (a : ℝ) (p : R3) : turn a p =
    !₂[Real.cos a * p 0 - Real.sin a * p 1, Real.sin a * p 0 + Real.cos a * p 1, p 2] :=
  rfl

private theorem turn_turn (a b : ℝ) (p : R3) : turn a (turn b p) = turn (a + b) p := by
  ext i
  fin_cases i <;> simp [turn_apply, Real.cos_add, Real.sin_add] <;> ring

private theorem turn_zero (p : R3) : turn 0 p = p := by
  ext i
  fin_cases i <;> simp [turn_apply]

private theorem det_turn (a : ℝ) : LinearMap.det (turn a).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turn_apply]
  nlinarith [Real.sin_sq_add_cos_sq a]

private theorem continuous_turn {X : Type*} [TopologicalSpace X] {a : X → ℝ} {p : X → R3}
    (ha : Continuous a) (hp : Continuous p) : Continuous fun x => turn (a x) (p x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The radial vector. -/
private abbrev e0 : R3 := EuclideanSpace.single 0 1

/-- The vertical vector. -/
private abbrev e2 : R3 := EuclideanSpace.single 2 1

private theorem turn_e2 (a : ℝ) : turn a e2 = e2 := by
  ext i
  fin_cases i <;> simp [turn_apply]

/-- The points of a half-plane. -/
private theorem turn_eq (a r z : ℝ) : turn a !₂[r, 0, z] = r • turn a e0 + z • e2 := by
  have h : !₂[r, 0, z] = r • e0 + z • e2 := by
    ext i
    fin_cases i <;> simp
  rw [h, map_add, map_smul, map_smul, turn_e2]

private theorem shadow_turn (a r z : ℝ) :
    shadow (turn a !₂[r, 0, z]) = r * Complex.exp (a * Complex.I) := by
  apply Complex.ext
  · simpa [shadow, turn_apply, Complex.exp_ofReal_mul_I_re] using mul_comm _ _
  · simpa [shadow, turn_apply, Complex.exp_ofReal_mul_I_im] using mul_comm _ _

private theorem norm_shadow_turn {a r z : ℝ} (hr : 0 < r) : ‖shadow (turn a !₂[r, 0, z])‖ = r := by
  rw [shadow_turn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.le]

/-- Every point lies on a half-plane. -/
private theorem eq_turn (p : R3) : p = turn (shadow p).arg !₂[‖shadow p‖, 0, p 2] := by
  ext i
  fin_cases i <;> simp [shadow, turn_apply, mul_comm]

/-- The radial and the vertical vector of a half-plane, with the third direction. -/
private def turnBasis (a : ℝ) : Basis (Fin 3) ℝ R3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    ((turn a).toLinearMap.equivOfDetNeZero ((det_turn a).trans_ne one_ne_zero))

private theorem turnBasis_zero (a : ℝ) : turnBasis a 0 = turn a e0 := by
  simp [turnBasis]

private theorem turnBasis_two (a : ℝ) : turnBasis a 2 = e2 := by
  refine Eq.trans ?_ (turn_e2 a)
  simp [turnBasis]

/-! ### Loops of frames -/

/-- The loops of frames of a thickened surface. -/
private abbrev Loop (F : Set ℂ) : Type :=
  C(Circle, OrientedFrameBundle (thickeningOrientation F))

variable {F G : Set ℂ}

/-- The points of a loop of frames. -/
private def point (c : Loop F) (z : Circle) : R3 :=
  (c z).1.1.1

/-- The vectors of a loop of frames. -/
private def vector (c : Loop F) (k : Fin 3) (z : Circle) : R3 :=
  spaceVec Subtype.val (c z) k

private theorem continuous_point (c : Loop F) : Continuous (point c) :=
  continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp c.continuous))

private theorem continuous_vector (c : Loop F) (k : Fin 3) : Continuous (vector c k) :=
  (OrientedFrameBundle.continuous_spaceVec contMDiff_subtype_val k).comp c.continuous

/-- The frames `c` are the images of the frames `d` under the map `f`. -/
private structure IsImage (f : R3 → R3) (d : Loop F) (c : Loop G) : Prop where
  differentiableAt : ∀ z, DifferentiableAt ℝ f (point d z)
  det_pos : ∀ z, 0 < LinearMap.det (fderiv ℝ f (point d z)).toLinearMap
  point_eq : ∀ z, point c z = f (point d z)
  vector_eq : ∀ k z, vector c k z = fderiv ℝ f (point d z) (vector d k z)

private theorem isImage_pushMap {ψ : thickening F → thickening G}
    (hψ : ContMDiff (𝓡 3) (𝓡 3) 1 ψ)
    (ho : (thickeningOrientation F).Preserves (thickeningOrientation G) ψ) (d : Loop F) :
    IsImage (extendMap ψ) d ((OrientedFrameBundle.pushMap ho hψ rfl).comp d) where
  differentiableAt _ := (contDiffAt_extendMap hψ _).differentiableAt one_ne_zero
  det_pos _ := Orientation.det_pos_of_preservesAt_euclidean (preservesAt_extendMap hψ ho _)
  point_eq _ := (extendMap_apply _).symm
  vector_eq k z := (spaceVec_subtypeVal _ k).trans
    ((OrientedFrameBundle.vec_pushMap (hf := ho) (hc := hψ) (h := rfl) (d z) _).trans
      ((fderiv_extendMap hψ _ _).symm.trans (congrArg _ (spaceVec_subtypeVal (d z) k).symm)))

private theorem IsImage.vector_eq_of_id {d : Loop F} {c : Loop G} (h : IsImage id d c)
    (k : Fin 3) (z : Circle) : vector c k z = vector d k z := by
  rw [h.vector_eq, fderiv_id]
  rfl

/-- Only the points and the vectors of the frames matter. -/
private theorem IsImage.of_id {H : Set ℂ} {f : R3 → R3} {d : Loop F} {c : Loop G} {e : Loop H}
    (hc : IsImage f d c) (he : IsImage id d e) : IsImage f e c := by
  have h1 : ∀ z, point e z = point d z := he.point_eq
  obtain ⟨h3, h4, h5, h6⟩ := hc
  exact ⟨by simpa only [h1], by simpa only [h1], by simpa only [h1],
    by simpa only [h1, he.vector_eq_of_id]⟩

/-- The frames of a part of three-space are frames of a larger part. -/
private theorem exists_include (hFG : thickening F ≤ thickening G) :
    ∃ P : C(OrientedFrameBundle (thickeningOrientation F),
      OrientedFrameBundle (thickeningOrientation G)), (∀ d, IsImage id d (P.comp d)) ∧
      ∀ {closes : Loop G → Prop}, IsSpinTest closes → IsSpinTest fun d => closes (P.comp d) := by
  obtain ⟨h1, h2⟩ := preserves_includeSurface hFG
  refine ⟨OrientedFrameBundle.pushMap h2 (h1.of_le (by simp)) rfl, fun d => ?_,
    fun hcl => hcl.comp_pushMap h1 h2⟩
  have h3 : extendMap (includeSurface hFG) = id := funext fun p => by
    by_cases hp : p ∈ thickening F
    · exact extendMap_apply (⟨p, hp⟩ : thickening F)
    · exact Function.extend_apply' _ _ _ fun ⟨m, hm⟩ => hp (hm ▸ m.2)
  exact h3 ▸ isImage_pushMap (h1.of_le (by simp)) h2 d

/-! ### The second ring -/

private theorem exists_hasDerivAt_univUnitBall (x : ℝ) :
    ∃ d > 0, HasDerivAt (fun x : ℝ => (univUnitBall x : ℝ)) d x := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 := Real.sqrt_pos.2 h1
  have h3 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  simp only [← div_sqrt_eq]
  refine ⟨_, ?_, (hasDerivAt_id x).div (h3.sqrt h1.ne') h2.ne'⟩
  refine div_pos (sub_pos.2 ?_) (by positivity)
  rw [id_eq, one_mul, mul_div_mul_left _ _ two_ne_zero, ← mul_div_assoc, div_lt_iff₀ h2,
    Real.mul_self_sqrt h1.le]
  linarith

/-- Over the second ring the radius and the height grow. -/
private theorem exists_fderiv_ring {f : R3 → R3} {θ θ' ρ z κ : ℝ} (hκ : 0 < κ)
    (hρ : ρ ∈ Ioo 1 2) (hf : DifferentiableAt ℝ f (turn θ !₂[ρ, 0, z]))
    (h : ∀ r ∈ Ioo 1 2, ∀ x, f (turn θ !₂[r, 0, x]) =
      turn θ' !₂[1 + Real.sigmoid (κ * (2 * r - 3)), 0, κ * univUnitBall x]) :
    ∃ α > (0 : ℝ), ∃ γ > (0 : ℝ),
      fderiv ℝ f (turn θ !₂[ρ, 0, z]) (turn θ e0) = α • turn θ' e0 ∧
      fderiv ℝ f (turn θ !₂[ρ, 0, z]) e2 = γ • e2 := by
  simp only [turn_eq] at h hf ⊢
  have h1 (v : R3) : HasDerivAt (fun t : ℝ => f (ρ • turn θ e0 + z • e2 + t • v)) _ 0 :=
    hf.hasFDerivAt.hasLineDerivAt v
  obtain ⟨d, hd, h2⟩ := exists_hasDerivAt_univUnitBall z
  refine ⟨Real.sigmoid (κ * (2 * ρ - 3)) * (1 - Real.sigmoid (κ * (2 * ρ - 3))) * (κ * 2),
    mul_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))) (mul_pos hκ two_pos),
    κ * d, mul_pos hκ hd, (h1 _).unique ?_, (h1 _).unique ?_⟩
  · have h5 : HasDerivAt (fun t : ℝ => κ * (2 * (ρ + t) - 3)) (κ * 2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add ρ).const_mul 2).sub_const 3).const_mul κ
    have h6 := (((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) h5).const_add 1).smul_const (turn θ' e0)
    rw [add_zero] at h6
    refine (h6.add_const ((κ * univUnitBall z) • e2)).congr_of_eventuallyEq ?_
    have h7 : ∀ᶠ t : ℝ in 𝓝 0, ρ + t ∈ Ioo 1 2 :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (by simpa using hρ))
    filter_upwards [h7] with t ht
    rw [add_right_comm, ← add_smul, h _ ht]
    rfl
  · have h5 := ((HasDerivAt.comp_const_add z 0 (by rwa [add_zero])).const_mul κ).smul_const e2
    refine (h5.const_add ((1 + Real.sigmoid (κ * (2 * ρ - 3))) • turn θ' e0)).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    simp only [add_assoc, ← add_smul]
    exact h _ hρ _

/-- Over the second ring the frames do not change, up to homotopy. -/
private theorem homotopic_ring {c c' : Loop phaseRegion} {f : R3 → R3} {φ κ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) (hκ : ∀ t, 0 < κ t)
    (h : ∀ θ, ∀ r ∈ Ioo 1 2, ∀ x, f (turn θ !₂[r, 0, x]) =
      turn (φ θ) !₂[1 + Real.sigmoid (κ θ * (2 * r - 3)), 0, κ θ * univUnitBall x])
    (hc : ∀ z, ‖shadow (point c z)‖ ∈ Ioo 1 2) (hf : IsImage f c c') : c.Homotopic c' := by
  obtain ⟨θ, hθ⟩ : ∃ θ : Circle → ℝ, θ = fun z => (shadow (point c z)).arg := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Circle → ℝ, l = fun z => φ (θ z) - θ z := ⟨_, rfl⟩
  have hlc : Continuous l := by
    have h1 : Function.Periodic (fun t => φ t - t) (2 * Real.pi) := fun t => by
      simp only [hφ', add_sub_add_right_eq_sub]
    rw [hl, hθ]
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h2 : shadow (point c z) ≠ 0 := norm_pos_iff.1 (one_pos.trans (hc z).1)
    exact (Homfly.contDiffAt_periodic_arg (hφ.sub contDiff_id) h1 h2).continuousAt.comp
      (f := fun z => shadow (point c z)) (continuous_shadow.comp (continuous_point c)).continuousAt
  have hl' (z) : -l z + φ (θ z) = θ z := by
    rw [hl]
    ring
  have hm (z) : point c z = turn (θ z) !₂[‖shadow (point c z)‖, 0, point c z 2] := by
    rw [hθ]
    exact eq_turn _
  let P (x y : Circle → R3) (q : unitInterval × Circle) : R3 :=
    turn (q.1 * l q.2) ((1 - (q.1 : ℝ)) • x q.2 + (q.1 : ℝ) • turn (-l q.2) (y q.2))
  have hP {x y : Circle → R3} (hx : Continuous x) (hy : Continuous y) : Continuous (P x y) := by
    have h1 : Continuous fun q : unitInterval × Circle => turn (-l q.2) (y q.2) :=
      continuous_turn (hlc.neg.comp continuous_snd) (hy.comp continuous_snd)
    exact continuous_turn (by fun_prop) (by fun_prop)
  have hP0 (x y : Circle → R3) (z) : P x y (0, z) = x z := by simp [P, turn_zero]
  have hP1 (x y : Circle → R3) (z) : P x y (1, z) = y z := by simp [P, turn_zero, turn_turn]
  refine OrientedFrameBundle.homotopic_of_linearIndependent (p := P (point c) (point c'))
    (v := fun k => P (vector c k) (vector c' k)) (hP (continuous_point c) (continuous_point c'))
    (fun ⟨t, z⟩ => ?_) (fun k => hP (continuous_vector c k) (continuous_vector c' k))
    (fun ⟨t, z⟩ => ?_) (fun z => ⟨hP0 _ _ z, fun k => hP0 _ _ z⟩)
    (fun z => ⟨hP1 _ _ z, fun k => hP1 _ _ z⟩)
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sigmoid (κ (θ z) * (2 * ‖shadow (point c z)‖ - 3)) := ⟨_, rfl⟩
    have h1 := h (θ z) _ (hc z) (point c z 2)
    rw [← hm, ← hf.point_eq z, ← hσ] at h1
    have h2 : P (point c) (point c') (t, z) = turn (t * l z + θ z)
        !₂[(1 - t) * ‖shadow (point c z)‖ + t * (1 + σ), 0,
          (1 - t) * point c z 2 + t * (κ (θ z) * univUnitBall (point c z 2))] := by
      have h3 : turn (-l z) (point c' z) =
          turn (θ z) !₂[1 + σ, 0, κ (θ z) * univUnitBall (point c z 2)] := by
        rw [h1, turn_turn, hl']
      refine (congrArg (fun x => turn (t * l z) x) (congrArg₂ (fun x y => (1 - (t : ℝ)) • x +
        (t : ℝ) • y) (hm z) h3)).trans ?_
      rw [← map_smul, ← map_smul, ← map_add, turn_turn]
      congr 1
      ext i
      fin_cases i <;> simp
    have h4 : 1 + σ ∈ Ioo 1 2 := by
      rw [hσ]
      exact ⟨by linarith [Real.sigmoid_pos (κ (θ z) * (2 * ‖shadow (point c z)‖ - 3))],
        by linarith [Real.sigmoid_lt_one (κ (θ z) * (2 * ‖shadow (point c z)‖ - 3))]⟩
    have h5 := convex_Ioo (1 : ℝ) 2 (hc z) h4 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    rw [smul_eq_mul, smul_eq_mul] at h5
    refine mem_thickening_phaseRegion.2 (.inr ?_)
    rw [h2, norm_shadow_turn (one_pos.trans h5.1)]
    exact h5
  · obtain ⟨α, hα, γ, hγ, h2, h3⟩ := exists_fderiv_ring (hκ (θ z)) (hc z) (z := point c z 2)
      (by rw [← hm]; exact hf.differentiableAt z) (h (θ z))
    rw [← hm] at h2 h3
    let B := (turn (-l z)).toLinearMap ∘ₗ (fderiv ℝ f (point c z)).toLinearMap
    let L := (turn (t * l z)).toLinearMap ∘ₗ ((1 - (t : ℝ)) • LinearMap.id + (t : ℝ) • B)
    have hL : LinearMap.det L ≠ 0 := by
      rw [LinearMap.det_comp, det_turn, one_mul]
      refine LinearMap.det_segment_ne_zero (turnBasis (θ z)) (by simp) ?_ (i := 0) (j := 2) (k := 1)
        (by decide) (by decide) (by decide) hα hγ ?_ ?_ t.2
      · rw [LinearMap.det_comp, det_turn, one_mul]
        exact hf.det_pos z
      · rw [turnBasis_zero]
        refine (congrArg (turn (-l z)) h2).trans ?_
        rw [map_smul, turn_turn, hl']
        rfl
      · rw [turnBasis_two]
        refine (congrArg (turn (-l z)) h3).trans ?_
        rw [map_smul, turn_e2]
        rfl
    have h4 : (fun k => P (vector c k) (vector c' k) (t, z)) = L ∘ fun k => vector c k z :=
      funext fun k => congrArg (fun x => turn (t * l z) ((1 - (t : ℝ)) • vector c k z +
        (t : ℝ) • turn (-l z) x)) (hf.vector_eq k z)
    rw [h4]
    exact (OrientedFrameBundle.linearIndependent_spaceVec (c z)).map' L
      (LinearMap.ker_eq_bot_of_injective (L.equivOfDetNeZero hL).injective)

/-! ### The first ring -/

/-- Over the first ring the radius `δ` is a factor of the differential, along the half-planes. -/
private theorem fderiv_disc {q q' : R3 → R3} {θ ρ z δ δ' : ℝ} {X : R3} {Y : ℝ → ℝ → R3}
    (hδ : 0 < δ) (hρ : ρ ∈ Ioo (1 / 4) (1 / 2)) (hq : DifferentiableAt ℝ q (turn θ !₂[ρ, 0, z]))
    (hq' : DifferentiableAt ℝ q' (turn θ !₂[ρ, 0, z]))
    (h : ∀ r ∈ Ioo (1 / 4) (1 / 2), ∀ x, q (turn θ !₂[r, 0, x]) = X + δ • Y r x ∧
      q' (turn θ !₂[r, 0, x]) = X + δ' • Y r x) (a b : ℝ) :
    fderiv ℝ q' (turn θ !₂[ρ, 0, z]) (turn θ !₂[a, 0, b]) =
      (δ' / δ) • fderiv ℝ q (turn θ !₂[ρ, 0, z]) (turn θ !₂[a, 0, b]) := by
  have h1 {q : R3 → R3} (hq : DifferentiableAt ℝ q (turn θ !₂[ρ, 0, z])) :
      HasDerivAt (fun t : ℝ => q (turn θ !₂[ρ, 0, z] + t • turn θ !₂[a, 0, b])) _ 0 :=
    hq.hasFDerivAt.hasLineDerivAt _
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ρ + t * a ∈ Ioo (1 / 4) (1 / 2) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simpa using hρ))
  refine (h1 hq').unique ((((h1 hq).sub_const X).const_smul (δ' / δ)).const_add X
    |>.congr_of_eventuallyEq ?_)
  filter_upwards [h2] with t ht
  have h3 : turn θ !₂[ρ, 0, z] + t • turn θ !₂[a, 0, b] = turn θ !₂[ρ + t * a, 0, z + t * b] := by
    rw [← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  simp only [h3, h _ ht, Pi.smul_apply, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hδ.ne']

/-- The differentials of the coordinates of the disc. -/
private theorem det_fderiv_discPoint {q : R3} (hq : ‖shadow q‖ < 1 / 2) :
    0 < LinearMap.det (fderiv ℝ discPoint q).toLinearMap ∧
    ∀ v, fderiv ℝ discInverse (discPoint q) (fderiv ℝ discPoint q v) = v := by
  have h0 : IsOpen {w : ℂ | ‖w‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
  refine ⟨Orientation.det_pos_of_preservesAt_euclidean (isEmbeddingFamily_discPoint.preservesAt 0 q
    (h0.interior_eq.ge hq)), fun v => ?_⟩
  have h1 := ((contDiff_discInverse.differentiable (by simp) _).hasFDerivAt.comp q
    ((contDiffAt_discPoint hq).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := id) ?_
  · exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id q)) v
  · filter_upwards [(h0.preimage continuous_shadow).mem_nhds hq] with p hp
    exact (discInverse_discPoint hp).symm

/-- The frames of the disc as frames of three-space. -/
private theorem continuous_discPoint {c : Loop phaseRegion}
    (hc : ∀ z, ‖shadow (point c z)‖ < 1 / 2) :
    Continuous (fun z => discPoint (point c z)) ∧
      ∀ k, Continuous fun z => fderiv ℝ discPoint (point c z) (vector c k z) :=
  ⟨continuous_iff_continuousAt.2 fun z => (contDiffAt_discPoint (hc z)).continuousAt.comp
    (continuous_point c).continuousAt, fun k => continuous_iff_continuousAt.2 fun z =>
      (((contDiffAt_discPoint (hc z)).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (continuous_point c).continuousAt).clm_apply (continuous_vector c k).continuousAt⟩

/-- Over the first ring the radius of the tube does not matter, up to homotopy. -/
private theorem homotopic_disc {f f' : R3 → R3} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    {X : ℝ → R3} {Y : ℝ → ℝ → ℝ → R3} (h : ∀ θ, ∀ r ∈ Ioo (1 / 4) (1 / 2), ∀ x,
      f (turn θ !₂[r, 0, x]) = discInverse (X θ + δ • Y θ r x) ∧
      f' (turn θ !₂[r, 0, x]) = discInverse (X θ + δ' • Y θ r x)) {d : Loop F}
    (hd : ∀ z, ‖shadow (point d z)‖ ∈ Ioo (1 / 4) (1 / 2)) {c c' : Loop phaseRegion}
    (hf : IsImage f d c) (hf' : IsImage f' d c') : c.Homotopic c' := by
  have hm (z) := eq_turn (point d z)
  have hs (z) : ‖shadow (point c z)‖ < 1 / 2 ∧ ‖shadow (point c' z)‖ < 1 / 2 := by
    have h1 := h (shadow (point d z)).arg _ (hd z) (point d z 2)
    rw [← hm, ← hf.point_eq, ← hf'.point_eq] at h1
    rw [h1.1, h1.2]
    exact ⟨norm_shadow_discInverse_lt _, norm_shadow_discInverse_lt _⟩
  have hd' {f : R3 → R3} {c : Loop phaseRegion} (hf : IsImage f d c) {z}
      (hs : ‖shadow (point c z)‖ < 1 / 2) : HasFDerivAt (discPoint ∘ f)
        ((fderiv ℝ discPoint (point c z)).comp (fderiv ℝ f (point d z))) (point d z) := by
    rw [hf.point_eq] at hs ⊢
    exact ((contDiffAt_discPoint hs).differentiableAt (by simp)).hasFDerivAt.comp _
      (hf.differentiableAt z).hasFDerivAt
  let P (x y : Circle → R3) (q : unitInterval × Circle) : R3 :=
    (1 - (q.1 : ℝ)) • x q.2 + (q.1 : ℝ) • y q.2
  have hP {x y : Circle → R3} (hx : Continuous x) (hy : Continuous y) : Continuous (P x y) := by
    fun_prop
  have hP0 (x y : Circle → R3) (z) : P x y (0, z) = x z := by simp [P]
  have hP1 (x y : Circle → R3) (z) : P x y (1, z) = y z := by simp [P]
  obtain ⟨hx, hv⟩ := continuous_discPoint fun z => (hs z).1
  obtain ⟨hx', hv'⟩ := continuous_discPoint fun z => (hs z).2
  let p := P (fun z => discPoint (point c z)) fun z => discPoint (point c' z)
  refine OrientedFrameBundle.homotopic_of_linearIndependent (p := fun q => discInverse (p q))
    (v := fun k q => fderiv ℝ discInverse (p q)
      (P (fun z => fderiv ℝ discPoint (point c z) (vector c k z))
        (fun z => fderiv ℝ discPoint (point c' z) (vector c' k z)) q))
    (contDiff_discInverse.continuous.comp (hP hx hx'))
    (fun q => mem_thickening_phaseRegion.2 (.inl (norm_shadow_discInverse_lt _)))
    (fun k => ((contDiff_discInverse.continuous_fderiv (by simp)).comp (hP hx hx')).clm_apply
      (hP (hv k) (hv' k))) (fun ⟨t, z⟩ => ?_) (fun z => ?_) (fun z => ?_)
  · have h1 := hd' hf (hs z).1
    have h2 := hd' hf' (hs z).2
    let A := (fderiv ℝ discPoint (point c z)).toLinearMap ∘ₗ (fderiv ℝ f (point d z)).toLinearMap
    let A' := (fderiv ℝ discPoint (point c' z)).toLinearMap ∘ₗ
      (fderiv ℝ f' (point d z)).toLinearMap
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (shadow (point d z)).arg := ⟨_, rfl⟩
    have hm' := hm z
    rw [← hθ] at hm'
    have h3 (a b : ℝ) : A' (turn θ !₂[a, 0, b]) = (δ' / δ) • A (turn θ !₂[a, 0, b]) := by
      have h3 := fderiv_disc (q := discPoint ∘ f) (q' := discPoint ∘ f') (δ' := δ') hδ (hd z)
        (by rw [← hm']; exact h1.differentiableAt) (by rw [← hm']; exact h2.differentiableAt)
        (X := X θ) (Y := Y θ) (fun r hr x => by simp [h _ r hr x, discPoint_discInverse]) a b
      rwa [← hm', h1.fderiv, h2.fderiv] at h3
    let L := (fderiv ℝ discInverse (p (t, z))).toLinearMap ∘ₗ ((1 - (t : ℝ)) • A + (t : ℝ) • A')
    have hL : LinearMap.det L ≠ 0 := by
      rw [LinearMap.det_comp]
      refine mul_ne_zero (Orientation.det_pos_of_preservesAt_euclidean
        (isEmbeddingFamily_discInverse.preservesAt 0 _ (by simp [Homfly.thickening]))).ne' ?_
      refine LinearMap.det_segment_ne_zero (turnBasis θ) ?_ ?_ (i := 0) (j := 2) (k := 1)
        (by decide) (by decide) (by decide) (div_pos hδ' hδ) (div_pos hδ' hδ) ?_ ?_ t.2
      · rw [LinearMap.det_comp]
        exact mul_pos (det_fderiv_discPoint (hs z).1).1 (hf.det_pos z)
      · rw [LinearMap.det_comp]
        exact mul_pos (det_fderiv_discPoint (hs z).2).1 (hf'.det_pos z)
      · simpa [turnBasis_zero, turn_eq] using h3 1 0
      · simpa [turnBasis_two, turn_eq] using h3 0 1
    simp only [hf.vector_eq, hf'.vector_eq]
    exact (OrientedFrameBundle.linearIndependent_spaceVec (d z)).map' L
      (LinearMap.ker_eq_bot_of_injective (L.equivOfDetNeZero hL).injective)
  · simp only [p, hP0]
    exact ⟨discInverse_discPoint (hs z).1, fun k => (det_fderiv_discPoint (hs z).1).2 _⟩
  · simp only [p, hP1]
    exact ⟨discInverse_discPoint (hs z).2, fun k => (det_fderiv_discPoint (hs z).2).2 _⟩

/-! ### The tube -/

/-- The points of the two thickened rings. -/
theorem mem_thickening_tubeRegion {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thickening tubeRegion ↔ ‖shadow p‖ ∈ Ioo (1 / 4) (1 / 2) ∨ ‖shadow p‖ ∈ Ioo 1 2 := by
  change shadow p ∈ interior tubeRegion ↔ _
  rw [isOpen_tubeRegion.interior_eq]
  exact Iff.rfl

/-- A loop of frames lies over one of the two rings. -/
private theorem forall_norm_shadow (c : Loop tubeRegion) :
    (∀ z, ‖shadow (point c z)‖ ∈ Ioo (1 / 4) (1 / 2)) ∨ ∀ z, ‖shadow (point c z)‖ ∈ Ioo 1 2 := by
  have h1 (z) := mem_thickening_tubeRegion.1 (c z).1.1.2
  by_contra! h2
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := h2
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge
    (continuous_norm.comp (continuous_shadow.comp (continuous_point c))) (c := 3 / 4)
    ⟨z', (((h1 z').resolve_right hz').2.trans (by norm_num)).le⟩
    ⟨z, (lt_trans (by norm_num) ((h1 z).resolve_left hz).1).le⟩
  have h3 : ‖shadow (c x).1.1.1‖ = 3 / 4 := hx
  have h4 := h1 x
  rw [h3] at h4
  rcases h4 with h4 | h4 <;> [linarith [h4.2]; linarith [h4.1]]

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β : ℝ}

section Formulas

variable (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β) {s δ : ℝ}
  {ψ : thickening tubeRegion → thickening phaseRegion}
  (hψ : ∀ m, phaseBrane K b g N N' (ψ m) = tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ (tubeBrane m))
include h hφ hψ

/-- The first torus. -/
private theorem extendMap_disc {θ r : ℝ} (hr : r ∈ Ioo (1 / 4) (1 / 2)) (x : ℝ) :
    extendMap ψ (turn θ !₂[r, 0, x]) = discInverse (K 0 (φ (-θ)) +
      δ • ((univUnitBall x : ℝ) • N (φ (-θ)) + (8 * r - 3) • N' (φ (-θ)))) := by
  let m : thickening tubeRegion := ⟨turn θ !₂[r, 0, x], mem_thickening_tubeRegion.2
    (.inl (by rwa [norm_shadow_turn (by linarith [hr.1])]))⟩
  refine (extendMap_apply m).trans ((eq_discInverse_of_tubeMap h hφ (injective_phaseBrane h)
    (fun m => (hψ m).symm) (shadow_turn θ r x) hr).trans ?_)
  simp [m, turn_apply, mul_smul, add_assoc]

/-- The second torus. -/
private theorem extendMap_ring (hs : 0 < s) {θ r : ℝ} (hr : r ∈ Ioo 1 2) (x : ℝ) :
    extendMap ψ (turn θ !₂[r, 0, x]) = turn (φ θ) !₂[1 + Real.sigmoid (δ / (s * g (φ θ)) *
      (2 * r - 3)), 0, δ / (s * g (φ θ)) * univUnitBall x] := by
  let m : thickening tubeRegion := ⟨turn θ !₂[r, 0, x], mem_thickening_tubeRegion.2
    (.inr (by rwa [norm_shadow_turn (by linarith [hr.1])]))⟩
  refine (extendMap_apply m).trans ((eq_torusPoint_of_tubeMap h hφ hs (injective_phaseBrane h)
    (fun m => (hψ m).symm) (shadow_turn θ r x) hr).trans ?_)
  ext i
  fin_cases i <;> simp [m, torusPoint, Braid.ClosedBraid.cyl, turn_apply, div_mul_eq_mul_div,
    mul_comm]

end Formulas

/-- **Tests on the tube.** Tests of loops of frames can be pulled back to the tube, for all scales
and radii at once, and over the second ring nothing changes. -/
theorem exists_isTubeTest (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    {closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop}
    (hcl : IsSpinTest closes) :
    ∃ closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop,
      IsSpinTest closes' ∧ IsTubeTest K N N' b g φ K₁ β closes closes' ∧
      ∀ (c : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)))
        (c₁ : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)))
        (c₂ : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion))),
        (∀ z, ((c₁ z).1.1 : EuclideanSpace ℝ (Fin 3)) = (c z).1.1 ∧
          ((c₂ z).1.1 : EuclideanSpace ℝ (Fin 3)) = (c z).1.1 ∧ ∀ k,
            (c₁ z).vec k = (c z).vec k ∧ (c₂ z).vec k = (c z).vec k) →
          (closes' c₂ ↔ closes c₁) := by
  have hH {c c' : Loop phaseRegion} (H : c.Homotopic c') : closes c ↔ closes c' :=
    ⟨hcl.of_homotopic _ _ H, hcl.of_homotopic _ _ H.symm⟩
  obtain ⟨P, hP, hP'⟩ := exists_include (F := tubeRegion) (G := phaseRegion) fun _ hp =>
    mem_thickening_phaseRegion.2 ((mem_thickening_tubeRegion.1 hp).imp_left And.right)
  have hring {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
      {ψ : thickening tubeRegion → thickening phaseRegion} (hψ : ContMDiff (𝓡 3) (𝓡 3) 1 ψ)
      (ho : (thickeningOrientation tubeRegion).Preserves (thickeningOrientation phaseRegion) ψ)
      (hψ' : ∀ m, phaseBrane K b g N N' (ψ m) =
        tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ (tubeBrane m)) {c : Loop tubeRegion}
      (hc : ∀ z, ‖shadow (point c z)‖ ∈ Ioo 1 2) :
      closes ((OrientedFrameBundle.pushMap ho hψ rfl).comp c) ↔ closes (P.comp c) :=
    (hH (homotopic_ring hφ.contDiff hφ.add_period
      (fun t => div_pos hδ (mul_pos hs (h.shift_pos (φ t)).2))
      (fun θ r hr x => extendMap_ring h hφ hψ' hs hr x)
      (fun z => by rw [(hP c).point_eq]; exact hc z) ((isImage_pushMap hψ ho c).of_id (hP c)))).symm
  have hann (c : Loop Annulus.region) (c₁ : Loop phaseRegion) (c₂ : Loop tubeRegion)
      (hc : ∀ z, ((c₁ z).1.1 : R3) = (c z).1.1 ∧ ((c₂ z).1.1 : R3) = (c z).1.1 ∧ ∀ k,
        (c₁ z).vec k = (c z).vec k ∧ (c₂ z).vec k = (c z).vec k) :
      P.comp c₂ = c₁ ∧ ∀ z, ‖shadow (point c₂ z)‖ ∈ Ioo 1 2 := by
    refine ⟨ContinuousMap.ext fun z => OrientedFrameBundle.eq_of_forall_vec_eq _ _
      (Subtype.ext (((hP c₂).point_eq z).trans ((hc z).2.1.trans (hc z).1.symm))) fun i => ?_,
      fun z => (congrArg (fun p => ‖shadow p‖) (hc z).2.1).symm ▸
        Homfly.Annulus.mem_interior_region.1 (c z).1.1.2⟩
    exact (spaceVec_subtypeVal (P (c₂ z)) _).symm.trans
      (((hP c₂).vector_eq_of_id (finCongr finrank_euclideanSpace_fin i) z).trans
        ((spaceVec_subtypeVal (c₂ z) _).trans (((hc z).2.2 i).2.trans ((hc z).2.2 i).1.symm)))
  by_cases hx : ∃ s > 0, ∃ δ > 0, ∃ (ψ : thickening tubeRegion → thickening phaseRegion)
    (_ : ContMDiff (𝓡 3) (𝓡 3) 1 ψ)
    (_ : (thickeningOrientation tubeRegion).Preserves (thickeningOrientation phaseRegion) ψ),
    ∀ m, phaseBrane K b g N N' (ψ m) = tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ (tubeBrane m)
  · obtain ⟨s₀, hs₀, δ₀, hδ₀, ψ₀, hψ₀, ho₀, h₀⟩ := hx
    refine ⟨_, hcl.comp_pushMap hψ₀ ho₀ le_rfl, fun s hs δ hδ ψ hψ ho hψ' c => ?_,
      fun c c₁ c₂ hc => ?_⟩
    · rcases forall_norm_shadow c with hc | hc
      · exact hH (homotopic_disc hδ₀ hδ (fun θ r hr x =>
          ⟨extendMap_disc h hφ h₀ hr x, extendMap_disc h hφ hψ' hr x⟩) hc
            (isImage_pushMap hψ₀ ho₀ c) (isImage_pushMap hψ ho c))
      · exact (hring hs₀ hδ₀ hψ₀ ho₀ h₀ hc).trans (hring hs hδ hψ ho hψ' hc).symm
    · obtain ⟨h1, h2⟩ := hann c c₁ c₂ hc
      exact h1 ▸ hring hs₀ hδ₀ hψ₀ ho₀ h₀ h2
  · refine ⟨_, hP' hcl, fun s hs δ hδ ψ hψ ho hψ' => (hx ⟨s, hs, δ, hδ, ψ, hψ, ho, hψ'⟩).elim,
      fun c c₁ c₂ hc => ?_⟩
    rw [(hann c c₁ c₂ hc).1]

end BareCurves
