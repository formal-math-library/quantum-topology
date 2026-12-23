/-
The differential of a full twist on loops of frames over the meridian of the great circle.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.TorusDiagonal
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.FrameRotationMap
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Manifold.GeneralisedSpinStructure.Sanity
import Canon.Manifold.Models.SphereFramesThree

/-!
# A full twist on the frames over a meridian

Surgery with framing `1` on the great circle `w = 0` of the sphere of `ℂ²` gives back the sphere,
the exterior being included by the twist `(z, w) ↦ (z (w/|w|)⁻¹, w)`.  The meridian of the great
circle is homotopic, off the circle, to the dual circle `z = 0`, which the twist fixes; over that
circle its differential turns the normal plane once.  So on every loop of frames over the meridian
the spin structure of the sphere changes its value by `-1`.

## Main results

* `Kirby.SurgeryMeridianWitness.exists_lift`: loops of frames over an open set lift to it.
* `Kirby.SurgeryMeridianWitness.apply_twist_image`: the sign of a loop over the meridian is
  changed by the twist.
* `Kirby.SurgeryMeridianWitness.isSurgeryExterior_twist`,
  `Kirby.SurgeryMeridianWitness.exists_zeroFramedExterior`: the exteriors for framings `1`, `0`.
-/

noncomputable section

namespace Kirby.SurgeryMeridianWitness

open scoped Manifold ContDiff Quaternion
open Metric Module Manifold Manifold.ClosedBall Manifold.ClosedBall.PositiveFrames Knot.SphereTube
  Manifold3.UnknotSurgery

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A loop of frames over an open set is the image of a loop of frames of that set. -/
theorem exists_lift (U : TopologicalSpace.Opens M) (γ : C(Circle, OrientedFrameBundle o))
    (h : ∀ z, (γ z).1.1 ∈ U) :
    ∃ δ : C(Circle, OrientedFrameBundle (o.restrictOpens U)),
      (∀ z, ((δ z).1.1 : M) = (γ z).1.1) ∧
        OrientedFrameBundle.IsImageLoop (Subtype.val : U → M) δ γ := by
  classical
  let r : M → U := fun x => if hx : x ∈ U then ⟨x, hx⟩ else ⟨(γ 1).1.1, h 1⟩
  have hr : ∀ y : U, r y = y := fun y => dif_pos y.2
  have hc : ContMDiffOn I I 1 r U := fun x hx =>
    (Manifold.contMDiffAt_of_eq_on_opens (contMDiff_id (n := 1)) hr ⟨x, hx⟩).contMDiffWithinAt
  have key : ∀ (z : Circle) (k : Fin (finrank ℝ E)),
      tangentMap I I r ((γ z).1.2 k) =
        ⟨⟨(γ z).1.1, h z⟩, (OrientedFrameBundle.vec (γ z) k : E)⟩ := by
    intro z k
    rw [← OrientedFrameBundle.totalSpaceMk_vec (γ z) k]
    have hx := h z
    have hd : MDifferentiableAt I I r (γ z).1.1 :=
      ((hc _ hx).contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt one_ne_zero
    have hv : MDifferentiableAt I I (Subtype.val : U → M) ⟨(γ z).1.1, hx⟩ :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have hcomp : mfderiv I I (r ∘ (Subtype.val : U → M)) ⟨(γ z).1.1, hx⟩ =
        ContinuousLinearMap.id ℝ E := by
      rw [show r ∘ (Subtype.val : U → M) = id from funext hr]
      exact mfderiv_id
    rw [mfderiv_comp (I' := I) (⟨(γ z).1.1, hx⟩ : U) hd hv, mfderiv_opens_subtype_val] at hcomp
    refine Bundle.TotalSpace.ext (hr ⟨_, hx⟩) (heq_of_eq ?_)
    exact DFunLike.congr_fun hcomp (OrientedFrameBundle.vec (γ z) k)
  have hmem : ∀ z, IsOrientedFrame (o.restrictOpens U)
      ((⟨(γ z).1.1, h z⟩ : U), fun k => tangentMap I I r ((γ z).1.2 k)) := by
    intro z
    obtain ⟨b, hb, hv⟩ := (γ z).2
    refine ⟨b, ?_, fun k => (key z k).trans ?_⟩
    · rw [Manifold.Orientation.restrictOpens_toFun]
      exact hb
    · refine congrArg (Bundle.TotalSpace.mk _) ?_
      change ((γ z).1.2 k).2 = b k
      rw [hv k]
  have hcont : ∀ k, Continuous fun z => tangentMap I I r ((γ z).1.2 k) := by
    intro k
    have h1 := hc.continuousOn_tangentMapWithin le_rfl U.isOpen.uniqueMDiffOn
    have h2 : ∀ z, ((γ z).1.2 k).1 ∈ U := fun z => by
      rw [← OrientedFrameBundle.totalSpaceMk_vec (γ z) k]
      exact h z
    refine (h1.comp_continuous ((continuous_apply k).comp
      (continuous_snd.comp (continuous_subtype_val.comp γ.continuous))) h2).congr fun z => ?_
    exact tangentMapWithin_eq_tangentMap (U.isOpen.uniqueMDiffOn _ (h2 z))
      (((hc _ (h2 z)).contMDiffAt (U.isOpen.mem_nhds (h2 z))).mdifferentiableAt one_ne_zero)
  refine ⟨⟨fun z => ⟨((⟨(γ z).1.1, h z⟩ : U), fun k => tangentMap I I r ((γ z).1.2 k)), hmem z⟩,
    ((continuous_fst.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk h).prodMk
      (continuous_pi hcont) |>.subtype_mk _⟩, fun z => rfl, fun z => ⟨rfl, fun k => ?_⟩⟩
  change (γ z).1.2 k = tangentMap I I Subtype.val (tangentMap I I r ((γ z).1.2 k))
  rw [key z k]
  conv_lhs => rw [← OrientedFrameBundle.totalSpaceMk_vec (γ z) k]
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  change _ = mfderiv I I (Subtype.val : U → M) ⟨(γ z).1.1, h z⟩ _
  rw [mfderiv_opens_subtype_val]
  rfl

/-- The image of a loop of frames of an open set under a map that extends to the manifold. -/
theorem isImageLoop_restrict {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    {o' : Manifold.Orientation I' N} {U : TopologicalSpace.Opens M} {g : M → N}
    (hg : ∀ x ∈ U, MDifferentiableAt I I' g x)
    {δ : C(Circle, OrientedFrameBundle (o.restrictOpens U))}
    {γ : C(Circle, OrientedFrameBundle o)} {γ' : C(Circle, OrientedFrameBundle o')}
    (h : OrientedFrameBundle.IsImageLoop (Subtype.val : U → M) δ γ)
    (h' : OrientedFrameBundle.IsImageLoop g γ γ') :
    OrientedFrameBundle.IsImageLoop (g ∘ (Subtype.val : U → M)) δ γ' := fun z =>
  ⟨(h' z).1.trans (congrArg g (h z).1), fun k => by
    rw [(h' z).2 k, (h z).2 k, tangentMap_comp_at (I' := I) _ (hg _ (by
        rw [← OrientedFrameBundle.totalSpaceMk_vec (δ z) k]
        exact (δ z).1.1.2))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)]⟩

/-- On loops of frames over freely homotopic curves two spin structures differ by one sign. -/
theorem mul_eq_mul_of_homotopic [ConnectedSpace M] {q : OrientedFrameBundle o}
    (σ τ : SpinStructureB o q) {e e' : C(Circle, OrientedFrameBundle o)}
    {a a' : FundamentalGroup (OrientedFrameBundle o) q}
    (ha : FundamentalGroup.RepresentsLoop a e) (ha' : FundamentalGroup.RepresentsLoop a' e')
    (h : (OrientedFrameBundle.proj.comp e).Homotopic (OrientedFrameBundle.proj.comp e')) :
    σ.1 a * τ.1 a = σ.1 a' * τ.1 a' := by
  obtain ⟨α, rfl⟩ := SpinStructureB.exists_twist_eq σ τ
  have hα := FundamentalGroup.RepresentsLoop.map_eq α
    ((ha.map OrientedFrameBundle.proj).of_homotopic h) (ha'.map OrientedFrameBundle.proj)
  change σ.1 a * (σ.1 a * α _) = σ.1 a' * (σ.1 a' * α _)
  rw [← mul_assoc, ← mul_assoc, Int.units_mul_self, Int.units_mul_self, hα]

end Lift

/-- The complement of the great circle, as an open set of the 3-sphere. -/
abbrev offCircle : TopologicalSpace.Opens S3 := greatCircle.complement

instance : ConnectedSpace offCircle := connectedSpace_complement

attribute [local instance] connectedSpace_sphere

/-- Off the great circle the twist of the exterior agrees with the twist map. -/
theorem fullTwistSphere_comp_val :
    fullTwistSphere (-1) ∘ (Subtype.val : offCircle → S3) = twistMap 1 := by
  funext y
  have h := fullTwistSphere_eq_twistMap (-1) y
  rwa [neg_neg] at h

/-- The point `(0, w)` of the dual circle. -/
def dualPoint (w : Circle) : S3 :=
  ⟨ofCoords 0 w, by
    have h : ‖ofCoords 0 (w : ℂ)‖ ^ 2 = 1 := by
      rw [norm_sq_eq, zCoord_ofCoords, wCoord_ofCoords, Circle.norm_coe]
      simp
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (ofCoords 0 (w : ℂ))]⟩

/-- The dual circle as a loop off the great circle. -/
def dualCircle : C(Circle, offCircle) where
  toFun w := ⟨dualPoint w, (mem_complement_greatCircle _).2 (by
    rw [show ((dualPoint w : S3) : EuclideanSpace ℝ (Fin 4)) = ofCoords 0 w from rfl,
      wCoord_ofCoords]
    exact Circle.coe_ne_zero w)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)

/-- The quaternion with given coordinates. -/
def qmk (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩

/-- The product of two quaternions in coordinates. -/
theorem qmk_mul (a b c d a' b' c' d' : ℝ) :
    qmk a b c d * qmk a' b' c' d' =
      qmk (a * a' - b * b' - c * c' - d * d') (a * b' + b * a' + c * d' - d * c')
        (a * c' - b * d' + c * a' + d * b') (a * d' + b * c' - c * b' + d * a') :=
  Quaternion.ext _ _ (Quaternion.re_mul _ _) (Quaternion.imI_mul _ _) (Quaternion.imJ_mul _ _)
    (Quaternion.imK_mul _ _)

/-- Minus one in coordinates. -/
theorem qmk_neg_one : qmk (-1) 0 0 0 = -1 :=
  Quaternion.ext _ _ (by simp [qmk]) (by simp [qmk]) (by simp [qmk])
    (by simp [qmk])

/-- The pair `(i, j)` of quaternions. -/
def unitPair : Quaternion.ImPairs :=
  ⟨(qmk 0 1 0 0, qmk 0 0 1 0), by
    refine ⟨?_, ?_, ?_⟩
    · change qmk 0 1 0 0 * qmk 0 1 0 0 = -1
      rw [qmk_mul, ← qmk_neg_one]; congr 1 <;> norm_num
    · change qmk 0 0 1 0 * qmk 0 0 1 0 = -1
      rw [qmk_mul, ← qmk_neg_one]; congr 1 <;> norm_num
    · change qmk 0 1 0 0 * qmk 0 0 1 0 = -(qmk 0 0 1 0 * qmk 0 1 0 0)
      rw [qmk_mul, qmk_mul]
      refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
        simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
          Quaternion.imK_neg] <;> simp [qmk]⟩

/-- The frames of the sphere over the dual circle: the tangent and the two normal vectors. -/
def dualFrames : C(Circle, OrientedFrameBundle (sphereOrientation 3)) :=
  ⟨fun w => (ClosedBall.sphereFrameHomeomorph 3).symm
      (ClosedBall.SphereFrames.ofPair (unitPair, dualPoint w)),
    (ClosedBall.sphereFrameHomeomorph 3).symm.continuous.comp
      (ClosedBall.SphereFrames.ofPair.continuous.comp (continuous_const.prodMk
        (continuous_subtype_val.comp dualCircle.continuous)))⟩

/-- The index of the tangent vector, and those of the normal vectors. -/
def idx (k : Fin 3) : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
  finCongr finrank_euclideanSpace_fin.symm k

/-- The indices are distinct. -/
theorem idx_ne : idx 2 ≠ idx 1 := fun h => by
  have := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).injective h
  exact absurd this (by decide)

/-- The derivative of the inclusion of the sphere on a vector of a frame. -/
theorem coe_vec_dualFrames (w : Circle) (k : Fin 3) :
    mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (dualFrames w).1.1
      (OrientedFrameBundle.vec (dualFrames w) (idx k)) =
        ![ofCoords 0 ((w : ℂ) * Complex.I), ofCoords (-(starRingEnd ℂ) (w : ℂ)) 0,
          ofCoords (-(Complex.I * (starRingEnd ℂ) (w : ℂ))) 0] k := by
  rw [idx, ← ClosedBall.boundaryVectors_succ, ← ClosedBall.coe_sphereFrameHomeomorph]
  change ((ClosedBall.sphereFrameHomeomorph 3) ((ClosedBall.sphereFrameHomeomorph 3).symm _) :
    Fin 4 → EuclideanSpace ℝ (Fin 4)) k.succ = _
  rw [Homeomorph.apply_symm_apply]
  have hq : toQuat (ofCoords 0 (w : ℂ)) = qmk 0 0 (w : ℂ).re (w : ℂ).im :=
    Quaternion.ext _ _ rfl rfl rfl rfl
  fin_cases k
  · change Quaternion.linearIsometryEquivTuple
      (qmk 0 1 0 0 * toQuat (ofCoords 0 (w : ℂ))) = _
    rw [hq, qmk_mul]
    ext i
    fin_cases i <;> simp [ofCoords, qmk] <;> rfl
  · change Quaternion.linearIsometryEquivTuple
      (qmk 0 0 1 0 * toQuat (ofCoords 0 (w : ℂ))) = _
    rw [hq, qmk_mul]
    ext i
    fin_cases i <;> simp [ofCoords, qmk] <;> rfl
  · change Quaternion.linearIsometryEquivTuple
      (qmk 0 1 0 0 * qmk 0 0 1 0 * toQuat (ofCoords 0 (w : ℂ))) = _
    rw [hq, qmk_mul, qmk_mul]
    ext i
    fin_cases i <;> simp [ofCoords, qmk] <;> rfl

/-- The twist on a line through a point of the dual circle in a normal direction. -/
theorem twistFun_line_normal (w : Circle) (v : ℂ) (t : ℝ) :
    twistFun 1 (ofCoords 0 w + t • ofCoords v 0) =
      ofCoords 0 w + t • ofCoords (v * (starRingEnd ℂ) (w : ℂ)) 0 := by
  have hz : zCoord (ofCoords 0 w + t • ofCoords v 0) = t * v := by
    apply Complex.ext <;> simp [zCoord, ofCoords]
  have hw : wCoord (ofCoords 0 w + t • ofCoords v 0) = w := by
    apply Complex.ext <;> simp [wCoord, ofCoords]
  have hp : phase (w : ℂ) ^ (-(1 : ℤ)) = (starRingEnd ℂ) (w : ℂ) := by
    rw [zpow_neg_one, phase, Circle.norm_coe, Complex.ofReal_one, div_one, ← Circle.coe_inv,
      Circle.coe_inv_eq_conj]
  rw [twistFun, hz, hw, hp]
  ext i
  fin_cases i <;> simp [ofCoords, Complex.mul_re, Complex.mul_im] <;> ring

/-- The twist fixes a line through a point of the dual circle along it. -/
theorem twistFun_line_tangent (w : Circle) (t : ℝ) :
    twistFun 1 (ofCoords 0 w + t • ofCoords 0 ((w : ℂ) * Complex.I)) =
      ofCoords 0 w + t • ofCoords 0 ((w : ℂ) * Complex.I) := by
  have hz : zCoord (ofCoords 0 w + t • ofCoords 0 ((w : ℂ) * Complex.I)) = 0 := by
    apply Complex.ext <;> simp [zCoord, ofCoords]
  rw [twistFun, hz, zero_mul]
  conv_rhs => rw [← ofCoords_zCoord_wCoord (ofCoords 0 (w : ℂ) + t • ofCoords 0 ((w : ℂ) *
    Complex.I)), hz]

/-- The differential of the twist on a tangent vector read in `ℝ⁴`, from its values on the
line. -/
theorem mvfderiv_twist_of_line {x : S3} (hx : x ∈ offCircle)
    (v : TangentSpace (𝓡 3) x) (u u' : EuclideanSpace ℝ (Fin 4))
    (hu : mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) x v = u)
    (hl : ∀ t : ℝ, twistFun 1 ((x : EuclideanSpace ℝ (Fin 4)) + t • u) =
      twistFun 1 (x : EuclideanSpace ℝ (Fin 4)) + t • u') :
    mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (fullTwistSphere (-1) x)
      (mfderiv (𝓡 3) (𝓡 3) (fullTwistSphere (-1)) x v) = u' := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hw : wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := (mem_complement_greatCircle x).1 hx
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 4) | wCoord y ≠ 0} :=
    isOpen_ne.preimage contDiff_wCoord.continuous
  have hdF : DifferentiableAt ℝ (twistFun 1) (x : EuclideanSpace ℝ (Fin 4)) :=
    ((contDiffOn_twistFun 1).contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)
  have hval : ∀ y : S3, MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) y := fun y =>
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt (𝓡 3) (𝓡 3) (fullTwistSphere (-1)) x :=
    (contMDiffAt_fullTwistSphere (-1) hx).mdifferentiableAt (by simp)
  have hev : (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) ∘ fullTwistSphere (-1) =ᶠ[nhds x]
      twistFun 1 ∘ (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) := by
    filter_upwards [offCircle.isOpen.mem_nhds hx] with y hy
    exact congrArg Subtype.val (congrFun fullTwistSphere_comp_val ⟨y, hy⟩)
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) ∘ fullTwistSphere (-1)) x v =
      fderiv ℝ (twistFun 1) (x : EuclideanSpace ℝ (Fin 4)) u := by
    rw [hev.mfderiv_eq, mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x
      hdF.mdifferentiableAt (hval x), mfderiv_eq_fderiv]
    exact congrArg (fderiv ℝ (twistFun 1) (x : EuclideanSpace ℝ (Fin 4))) hu
  rw [mfderiv_comp (I' := 𝓡 3) x (hval _) hg] at h1
  refine h1.trans ?_
  rw [← hdF.lineDeriv_eq_fderiv, lineDeriv]
  simp only [hl]
  simp [deriv_smul_const]
  rfl

/-- Over the dual circle the twist turns the normal plane of the frames once. -/
theorem isImageLoop_twist_dualFrames :
    OrientedFrameBundle.IsImageLoop (fullTwistSphere (-1)) dualFrames
      ((OrientedFrameBundle.rotationMap (idx 2) (idx 1) idx_ne).comp
        ((ContinuousMap.id Circle).prodMk dualFrames)) := by
  intro w
  have hx : (dualFrames w).1.1 = dualPoint w := rfl
  have hfix : fullTwistSphere (-1) (dualPoint w) = dualPoint w := by
    refine Subtype.ext ?_
    have h := congrArg Subtype.val (congrFun fullTwistSphere_comp_val (dualCircle w))
    refine h.trans ?_
    change twistFun 1 (ofCoords 0 w) = ofCoords 0 w
    simp [twistFun, zCoord_ofCoords, wCoord_ofCoords]
  refine ⟨(hx.trans hfix.symm).trans (congrArg _ hx.symm), fun i => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = idx k :=
    ⟨finCongr finrank_euclideanSpace_fin i, Fin.ext (by simp [idx])⟩
  change (OrientedFrameBundle.rotationMap (idx 2) (idx 1) idx_ne (w, dualFrames w)).1.2 (idx k) = _
  rw [OrientedFrameBundle.rotationMap_snd, ← OrientedFrameBundle.totalSpaceMk_vec (dualFrames w)]
  refine totalSpace_mk_congr (E := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3)
    (a := (dualFrames w).1.1) (b := fullTwistSphere (-1) (dualFrames w).1.1) hfix.symm ?_
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine injective_mvfderiv_subtypeVal_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
    (fullTwistSphere (-1) (dualFrames w).1.1) ?_
  change mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (fullTwistSphere (-1) _)
      (OrientedFrameBundle.rotatedVec (dualFrames w) (idx 2) (idx 1) w (idx k)) =
    mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (fullTwistSphere (-1) _)
      (mfderiv (𝓡 3) (𝓡 3) (fullTwistSphere (-1)) _ _)
  have hmem : (dualFrames w).1.1 ∈ offCircle := (dualCircle w).2
  have hval := coe_vec_dualFrames w
  have hl : ∀ v : ℂ, ∀ t : ℝ, twistFun 1 (ofCoords 0 w + t • ofCoords v 0) =
      twistFun 1 (ofCoords 0 w) + t • ofCoords (v * (starRingEnd ℂ) (w : ℂ)) 0 := fun v t => by
    rw [twistFun_line_normal]
    congr 1
    simp [twistFun, zCoord_ofCoords, wCoord_ofCoords]
  have hfix' : fullTwistSphere (-1) (dualFrames w).1.1 = (dualFrames w).1.1 := hfix
  have hu0 : mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (dualFrames w).1.1
      (OrientedFrameBundle.vec (dualFrames w) (idx 0)) = ofCoords 0 ((w : ℂ) * Complex.I) := hval 0
  have hu1 : mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (dualFrames w).1.1
      (OrientedFrameBundle.vec (dualFrames w) (idx 1)) =
        ofCoords (-(starRingEnd ℂ) (w : ℂ)) 0 := hval 1
  have hu2 : mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (dualFrames w).1.1
      (OrientedFrameBundle.vec (dualFrames w) (idx 2)) =
        ofCoords (-(Complex.I * (starRingEnd ℂ) (w : ℂ))) 0 := hval 2
  have ht : ∀ t : ℝ, twistFun 1 (ofCoords 0 w + t • ofCoords 0 ((w : ℂ) * Complex.I)) =
      twistFun 1 (ofCoords 0 w) + t • ofCoords 0 ((w : ℂ) * Complex.I) := fun t => by
    rw [twistFun_line_tangent]
    congr 1
    simp [twistFun, zCoord_ofCoords, wCoord_ofCoords]
  have h10 : idx 0 ≠ idx 2 := fun h => absurd ((finCongr _).injective h) (by decide)
  have h01 : idx 0 ≠ idx 1 := fun h => absurd ((finCongr _).injective h) (by decide)
  fin_cases k
  · have h := mvfderiv_twist_of_line hmem _ _ _ hu0 ht
    refine Eq.trans ?_ h.symm
    rw [hfix']
    change mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (dualFrames w).1.1
      (OrientedFrameBundle.rotatedVec (dualFrames w) (idx 2) (idx 1) w (idx 0)) = _
    rw [OrientedFrameBundle.rotatedVec, if_neg h10, if_neg h01, hu0]
  · have h := mvfderiv_twist_of_line hmem _ _ _ hu1 (hl _)
    refine Eq.trans ?_ h.symm
    rw [hfix']
    change mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (dualFrames w).1.1
      (OrientedFrameBundle.rotatedVec (dualFrames w) (idx 2) (idx 1) w (idx 1)) = _
    rw [OrientedFrameBundle.rotatedVec, if_neg idx_ne.symm, if_pos rfl, map_add, map_smul,
      map_smul, hu1, hu2]
    ext i
    fin_cases i <;> simp [ofCoords, Complex.mul_re, Complex.mul_im]
    ring
  · have h := mvfderiv_twist_of_line hmem _ _ _ hu2 (hl _)
    refine Eq.trans ?_ h.symm
    rw [hfix']
    change mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (dualFrames w).1.1
      (OrientedFrameBundle.rotatedVec (dualFrames w) (idx 2) (idx 1) w (idx 2)) = _
    rw [OrientedFrameBundle.rotatedVec, if_pos rfl, map_add, map_smul, map_smul, hu1, hu2]
    ext i
    fin_cases i <;> simp [ofCoords, Complex.mul_re, Complex.mul_im]

/-- The value of a spin class on the dual frames turned by the twist. -/
theorem apply_rotated_dualFrames {p₀ : OrientedFrameBundle (sphereOrientation 3)}
    (σ : SpinStructureB (sphereOrientation 3) p₀)
    {u u' : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀}
    (hu : FundamentalGroup.RepresentsLoop u dualFrames)
    (hu' : FundamentalGroup.RepresentsLoop u'
      ((OrientedFrameBundle.rotationMap (idx 2) (idx 1) idx_ne).comp
        ((ContinuousMap.id Circle).prodMk dualFrames))) :
    σ.1 u' = - σ.1 u := by
  have : PathConnectedSpace (OrientedFrameBundle (sphereOrientation 3)) :=
    ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  let T : C(Circle × Circle, OrientedFrameBundle (sphereOrientation 3)) :=
    (OrientedFrameBundle.rotationMap (idx 2) (idx 1) idx_ne).comp
      ⟨fun y => (y.2, dualFrames y.1), by fun_prop⟩
  obtain ⟨v, hv⟩ := FundamentalGroup.exists_representsLoop p₀
    (OrientedFrameBundle.rotationLoop (dualFrames 1) (idx 2) (idx 1) idx_ne)
  have h1 : T.comp ⟨fun z : Circle => (z, (1 : Circle)), by fun_prop⟩ = dualFrames :=
    ContinuousMap.ext fun z => OrientedFrameBundle.rotationMap_one (idx 2) (idx 1) idx_ne _
  have h2 : T.comp ⟨fun z : Circle => ((1 : Circle), z), by fun_prop⟩ =
      OrientedFrameBundle.rotationLoop (dualFrames 1) (idx 2) (idx 1) idx_ne := rfl
  rw [FundamentalGroup.RepresentsLoop.map_torus_diagonal σ.1 T (h1 ▸ hu) (h2 ▸ hv) hu',
    σ.2 _ _ _ _ v hv, mul_neg, mul_one]

/-- The point `(1, 2z)/√5` moved towards the dual circle: `(1 - s, 2z)`, normalised. -/
theorem exists_homotopy_dualCircle (μ : C(Circle, offCircle))
    (hμ : ∀ z, ((μ z : S3) : EuclideanSpace ℝ (Fin 4)) =
      (√5)⁻¹ • ofCoords 1 (2 * (z : ℂ))) : μ.Homotopic dualCircle := by
  have hpos : ∀ (s : unitInterval) (z : Circle),
      0 < ‖ofCoords ((1 - (s : ℝ) : ℝ) : ℂ) (2 * (z : ℂ))‖ := by
    intro s z
    refine norm_pos_iff.2 fun h => ?_
    have h' := congrArg wCoord h
    rw [wCoord_ofCoords, show wCoord (0 : EuclideanSpace ℝ (Fin 4)) = 0 from
      Complex.ext rfl rfl] at h'
    exact Circle.coe_ne_zero z ((mul_eq_zero.1 h').resolve_left two_ne_zero)
  let F : unitInterval × Circle → EuclideanSpace ℝ (Fin 4) := fun y =>
    ‖ofCoords ((1 - (y.1 : ℝ) : ℝ) : ℂ) (2 * (y.2 : ℂ))‖⁻¹ •
      ofCoords ((1 - (y.1 : ℝ) : ℝ) : ℂ) (2 * (y.2 : ℂ))
  have hm : ∀ y, F y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos y.1 y.2).ne']
  have hU : ∀ y, (⟨F y, hm y⟩ : S3) ∈ offCircle := fun y => by
    refine (mem_complement_greatCircle _).2 fun h => ?_
    have h' : ‖ofCoords ((1 - (y.1 : ℝ) : ℝ) : ℂ) (2 * (y.2 : ℂ))‖⁻¹ • (2 * (y.2 : ℂ)) = 0 := by
      refine Eq.trans ?_ h
      apply Complex.ext <;> simp [F, wCoord, ofCoords]
    rcases smul_eq_zero.1 h' with h1 | h1
    · exact (hpos y.1 y.2).ne' (inv_eq_zero.1 h1)
    · exact Circle.coe_ne_zero _ ((mul_eq_zero.1 h1).resolve_left two_ne_zero)
  have hoc : Continuous fun y : unitInterval × Circle =>
      ofCoords ((1 - (y.1 : ℝ) : ℝ) : ℂ) (2 * (y.2 : ℂ)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  refine ⟨{ toFun := fun y => ⟨⟨F y, hm y⟩, hU y⟩
            continuous_toFun := ((hoc.norm.inv₀ fun y => (hpos y.1 y.2).ne').smul hoc).subtype_mk _
              |>.subtype_mk _
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · apply Subtype.ext; apply Subtype.ext
    refine Eq.trans ?_ (hμ z).symm
    change F (0, z) = _
    have h5 : ‖ofCoords (1 : ℂ) (2 * (z : ℂ))‖ = √5 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq, zCoord_ofCoords, wCoord_ofCoords]
      norm_num [Circle.norm_coe]
    simp [F, h5]
  · apply Subtype.ext; apply Subtype.ext
    change F (1, z) = ofCoords 0 z
    have h2 : ‖ofCoords (0 : ℂ) (2 * (z : ℂ))‖ = 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq, zCoord_ofCoords, wCoord_ofCoords]
      norm_num [Circle.norm_coe]
    simp only [F, Set.Icc.coe_one, sub_self, Complex.ofReal_zero, h2]
    ext i
    fin_cases i <;> simp [ofCoords]

/-- Two loops of frames with the same image vectors are equal. -/
theorem eq_of_isImageLoop {f : offCircle → S3}
    {e : C(Circle, OrientedFrameBundle ((sphereOrientation 3).restrictOpens offCircle))}
    {d d' : C(Circle, OrientedFrameBundle (sphereOrientation 3))}
    (h : OrientedFrameBundle.IsImageLoop f e d) (h' : OrientedFrameBundle.IsImageLoop f e d') :
    d = d' :=
  ContinuousMap.ext fun z => Subtype.ext (Prod.ext ((h z).1.trans (h' z).1.symm)
    (funext fun k => ((h z).2 k).trans ((h' z).2 k).symm))

/-- The pull-backs by the inclusion and by the twist, read on a loop off the great circle. -/
theorem apply_pullback {p₀ : OrientedFrameBundle (sphereOrientation 3)}
    (σ : GeneralisedSpinStructure (sphereOrientation 3) p₀ (-1 : ℤˣ))
    {q : OrientedFrameBundle ((sphereOrientation 3).restrictOpens offCircle)}
    {ξ η : GeneralisedSpinStructure ((sphereOrientation 3).restrictOpens offCircle) q (-1 : ℤˣ)}
    (hξ : GeneralisedSpinStructure.IsPullback ξ (Subtype.val : offCircle → S3) σ)
    (hη : GeneralisedSpinStructure.IsPullback η (twistMap 1) σ)
    {e : C(Circle, OrientedFrameBundle ((sphereOrientation 3).restrictOpens offCircle))}
    {f f' : C(Circle, OrientedFrameBundle (sphereOrientation 3))}
    (he : OrientedFrameBundle.IsImageLoop (Subtype.val : offCircle → S3) e f)
    (hf : OrientedFrameBundle.IsImageLoop (fullTwistSphere (-1)) f f')
    {a : FundamentalGroup (OrientedFrameBundle ((sphereOrientation 3).restrictOpens offCircle)) q}
    {b b' : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀}
    (ha : FundamentalGroup.RepresentsLoop a e) (hb : FundamentalGroup.RepresentsLoop b f)
    (hb' : FundamentalGroup.RepresentsLoop b' f') : ξ.1 a = σ.1 b ∧ η.1 a = σ.1 b' := by
  obtain ⟨f₁, hi, hv⟩ := hξ e
  obtain ⟨f₂, hi', hv'⟩ := hη e
  have hc := isImageLoop_restrict (I' := 𝓡 3)
    (fun x hx => (contMDiffAt_fullTwistSphere (-1) hx).mdifferentiableAt (by simp)) he hf
  rw [fullTwistSphere_comp_val] at hc
  rw [eq_of_isImageLoop hi he] at hv
  rw [eq_of_isImageLoop hi' hc] at hv'
  exact ⟨hv a b ha hb, hv' a b' ha hb'⟩

/-- The meridian of the tube of framing `1` is `z ↦ (1, 2z)/√5`. -/
theorem coe_positiveMeridian (z : Circle) :
    (((tube 1).positiveMeridian 0 z : S3) : EuclideanSpace ℝ (Fin 4)) =
      (√5)⁻¹ • ofCoords 1 (2 * (z : ℂ)) := by
  simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk,
    if_pos (Knot.SphereTube.preservesOrientation_tube 1 0)]
  change tubeFun 1 (0, 2 * (z : ℂ)) = _
  ext i
  fin_cases i <;>
    simp [tubeFun, rho, Knot.SphereTube.twist, ofCoords, Circle.norm_coe] <;> norm_num

set_option maxHeartbeats 400000 in
/-- **The twist changes the sign on every loop of frames over the meridian.** -/
theorem apply_twist_image {p₀ : OrientedFrameBundle (sphereOrientation 3)}
    (σ : SpinStructureB (sphereOrientation 3) p₀)
    (γ γ' : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
    (hγ : ∀ z, (γ z).1.1 = (tube 1).positiveMeridian 0 z)
    (hγ' : OrientedFrameBundle.IsImageLoop (fullTwistSphere (-1)) γ γ')
    {u u' : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) p₀}
    (hu : FundamentalGroup.RepresentsLoop u γ) (hu' : FundamentalGroup.RepresentsLoop u' γ') :
    σ.1 u' = - σ.1 u := by
  have hmem : ∀ z, (γ z).1.1 ∈ offCircle := fun z => (mem_complement_greatCircle _).2 fun h => by
    rw [hγ z, coe_positiveMeridian z] at h
    have h' : (√5 : ℝ)⁻¹ • (2 * (z : ℂ)) = 0 := by
      refine Eq.trans ?_ h
      generalize (√5 : ℝ)⁻¹ = c
      apply Complex.ext <;> simp [wCoord, ofCoords]
    rcases smul_eq_zero.1 h' with h1 | h1
    · exact absurd (inv_eq_zero.1 h1) (Real.sqrt_ne_zero'.2 (by norm_num))
    · exact Circle.coe_ne_zero _ ((mul_eq_zero.1 h1).resolve_left two_ne_zero)
  have hdual : ∀ z, (dualFrames z).1.1 ∈ offCircle := fun z => (dualCircle z).2
  obtain ⟨δ, hδb, hδ⟩ := exists_lift offCircle γ hmem
  obtain ⟨δ₀, hδ₀b, hδ₀⟩ := exists_lift offCircle dualFrames hdual
  let oU := (sphereOrientation 3).restrictOpens offCircle
  have : PathConnectedSpace (OrientedFrameBundle (sphereOrientation 3)) :=
    ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  have : PathConnectedSpace (OrientedFrameBundle oU) := ⟨⟨δ 1⟩, OrientedFrameBundle.joined⟩
  obtain ⟨ξ, hξ⟩ := GeneralisedSpinStructure.exists_isPullback (p₀ := δ 1)
    (contMDiff_subtype_val (n := 1))
    ((sphereOrientation 3).restrictOpens_preserves offCircle) σ
  obtain ⟨η, hη⟩ := GeneralisedSpinStructure.exists_isPullback (p₀ := δ 1)
    ((contMDiff_twistMap 1).of_le (by simp)) (twistMap_preserves 1 (sphereOrientation 3)) σ
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop (δ 1) δ
  obtain ⟨a₀, ha₀⟩ := FundamentalGroup.exists_representsLoop (δ 1) δ₀
  obtain ⟨b₀, hb₀⟩ := FundamentalGroup.exists_representsLoop p₀ dualFrames
  obtain ⟨b₀', hb₀'⟩ := FundamentalGroup.exists_representsLoop p₀
    ((OrientedFrameBundle.rotationMap (idx 2) (idx 1) idx_ne).comp
      ((ContinuousMap.id Circle).prodMk dualFrames))
  obtain ⟨h1, h2⟩ := apply_pullback σ hξ hη hδ hγ' ha hu hu'
  obtain ⟨h3, h4⟩ := apply_pullback σ hξ hη hδ₀ isImageLoop_twist_dualFrames ha₀ hb₀ hb₀'
  have hp₀ : OrientedFrameBundle.proj.comp δ₀ = dualCircle :=
    ContinuousMap.ext fun z => Subtype.ext (hδ₀b z)
  have hhom : (OrientedFrameBundle.proj.comp δ).Homotopic (OrientedFrameBundle.proj.comp δ₀) := by
    rw [hp₀]
    refine exists_homotopy_dualCircle _ fun z => ?_
    change (((δ z).1.1 : S3) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hδb z, hγ z, coe_positiveMeridian z]
  have h5 := mul_eq_mul_of_homotopic ξ η ha ha₀ hhom
  rw [h1, h2, h3, h4, apply_rotated_dualFrames σ hb₀ hb₀', mul_neg, Int.units_mul_self] at h5
  rcases Int.units_eq_one_or (σ.1 u) with e | e <;> rw [e] at h5 ⊢ <;> simpa using h5

/-- A loop of frames over the meridian has an image under the differential of the twist. -/
theorem exists_imageLoop_twist (γ : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
    (h : ∀ z, (γ z).1.1 ∈ offCircle) :
    ∃ γ' : C(Circle, OrientedFrameBundle (sphereOrientation 3)),
      OrientedFrameBundle.IsImageLoop (fullTwistSphere (-1)) γ γ' := by
  obtain ⟨δ, -, hδ⟩ := exists_lift offCircle γ h
  let F := OrientedFrameBundle.pushMap (twistMap_preserves 1 (sphereOrientation 3))
    ((contMDiff_twistMap 1).of_le (by simp)) rfl
  refine ⟨F.comp δ, fun z => ⟨?_, fun k => ?_⟩⟩
  · change twistMap 1 (δ z).1.1 = _
    rw [← fullTwistSphere_comp_val, (hδ z).1]
    rfl
  · change tangentMap (𝓡 3) (𝓡 3) (twistMap 1) ((δ z).1.2 k) = _
    rw [← fullTwistSphere_comp_val, (hδ z).2 k]
    refine tangentMap_comp_at (I' := 𝓡 3) _ ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    exact (contMDiffAt_fullTwistSphere (-1) ((δ z).1.2 k).1.2).mdifferentiableAt (by simp)

/-- The exterior of the great circle with framing `1`, included in the sphere by the twist. -/
theorem isSurgeryExterior_twist :
    IsSurgeryExterior ⟨greatCircle, fun _ => 1⟩ (tube 1) S3 (sphereOrientation 3)
      (fullTwistSphere (-1)) := by
  obtain ⟨e, he⟩ := Trace.exists_homeomorph_boundary_tube_fullTwistSphere (ε := 1) (Or.inl rfl)
  refine ⟨fun i => ?_, ⟨e, he⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Fin.fin_one_eq_zero i, sphereLinkingNumber_corePair_tube 1]
  · exact (contMDiffAt_fullTwistSphere (-1)
      (mem_complement_of_notMem_closedTube 1 hx)).contMDiffWithinAt
  · exact preservesAt_fullTwistSphere (-1) _ (mem_complement_of_notMem_closedTube 1 hx)

/-- An exterior of the great circle with framing `0` in `S¹ × S²`, whose first coordinate on the
meridian is the parameter of the meridian. -/
theorem exists_zeroFramedExterior
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (g : S3 → Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsSurgeryExterior ⟨greatCircle, fun _ => 0⟩ (tube 0)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o' g ∧
      ∀ z, (g ((tube 0).positiveMeridian 0 z)).1 = z := by
  classical
  obtain ⟨e, he⟩ := Trace.exists_homeomorph_boundary_tube (tube 0)
    Surgery.Unknot.isDehnSurgeryVia_tube_zero
  let g : S3 → Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    if h : x ∈ offCircle then Surgery.Unknot.complChart ⟨x, h⟩ else Surgery.Unknot.complChart (dualCircle 1)
  have hg : ∀ y : offCircle, g y = Surgery.Unknot.complChart y := fun y => dif_pos y.2
  have hsm : ∀ x, x ∉ (tube 0).closedTube → ContMDiffAt (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ g x :=
    fun x hx => Manifold.contMDiffAt_of_eq_on_opens Surgery.Unknot.contMDiff_complChart hg
      ⟨x, mem_complement_of_notMem_closedTube 0 hx⟩
  obtain ⟨o', ho'⟩ : ∃ o', ((sphereOrientation 3).restrictOpens offCircle).Preserves o'
      Surgery.Unknot.complChart :=
    (Surgery.Unknot.complChart_preserves_or_neg (sphereOrientation 3) o).elim (fun h => ⟨o, h⟩) fun h => ⟨-o, h⟩
  refine ⟨o', g, ⟨fun i => ?_, ⟨e, fun x hx => ?_⟩, fun x hx => (hsm x hx).contMDiffWithinAt,
    fun x hx => ?_⟩, fun z => ?_⟩
  · rw [Fin.fin_one_eq_zero i, sphereLinkingNumber_corePair_tube 0]
  · rw [show g x = Surgery.Unknot.extGlue ⟨x, hx⟩ from
      hg ⟨x, mem_complement_of_mem_exterior_tube 0 hx⟩]
    exact he ⟨x, hx⟩
  · exact Manifold.Orientation.preservesAt_of_eq_on_opens
      ((sphereOrientation 3).restrictOpens_preserves _) ho'
      (Surgery.Unknot.contMDiff_complChart.of_le (by simp)) hg
      ⟨x, mem_complement_of_notMem_closedTube 0 hx⟩
  · have hm : ((tube 0).positiveMeridian 0 z) = tube 0 0 (0, 2 * (z : ℂ)) :=
      if_pos (preservesOrientation_tube 0 0)
    have hz : ∀ j : Fin 4, j = 2 ∨ j = 3 → tubeFun 0 (0, 2 * (z : ℂ)) j =
        2 * (√5)⁻¹ * if j = 2 then (z : ℂ).re else (z : ℂ).im := by
      rintro j (rfl | rfl) <;>
        simp [tubeFun, rho, Knot.SphereTube.twist, Circle.norm_coe] <;> ring_nf
    have hrad : Surgery.Unknot.rad (tubeFun 0 (0, 2 * (z : ℂ))) = 2 * (√5)⁻¹ := by
      have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Complex.sq_norm (z : ℂ)
        rw [Circle.norm_coe, Complex.normSq_apply] at this
        linarith
      rw [Surgery.Unknot.rad, hz 2 (Or.inl rfl), hz 3 (Or.inr rfl), if_pos rfl,
        if_neg (by decide)]
      rw [show (2 * (√5)⁻¹ * (z : ℂ).re) ^ 2 + (2 * (√5)⁻¹ * (z : ℂ).im) ^ 2 =
        (2 * (√5)⁻¹) ^ 2 by linear_combination (2 * (√5)⁻¹) ^ 2 * h1,
        Real.sqrt_sq (by positivity)]
    have hc : tube 0 0 (0, 2 * (z : ℂ)) ∈ offCircle := mem_complement_of_notMem_closedTube 0 <| by
      rw [← hm]
      intro hmem
      obtain ⟨j, ⟨t, v⟩, ⟨-, hv⟩, he⟩ := Set.mem_iUnion.1 hmem
      rw [hm] at he
      rw [mem_closedBall_zero_iff, ((tube 0).injective he).2.1, norm_mul, Circle.norm_coe] at hv
      norm_num at hv
    rw [hm, hg ⟨_, hc⟩]
    apply Circle.ext
    apply Complex.ext
    · change tubeFun 0 (0, 2 * (z : ℂ)) 2 / Surgery.Unknot.rad (tubeFun 0 (0, 2 * (z : ℂ))) = _
      rw [hrad, hz 2 (Or.inl rfl), if_pos rfl, mul_div_cancel_left₀ _ (by positivity)]
    · change tubeFun 0 (0, 2 * (z : ℂ)) 3 / Surgery.Unknot.rad (tubeFun 0 (0, 2 * (z : ℂ))) = _
      rw [hrad, hz 3 (Or.inr rfl), if_neg (by decide), mul_div_cancel_left₀ _ (by positivity)]

end Kirby.SurgeryMeridianWitness

end
