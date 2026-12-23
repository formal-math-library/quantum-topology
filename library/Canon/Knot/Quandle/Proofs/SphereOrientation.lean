/-
Orientations of homeomorphisms of the 3-sphere and their effect on solid tori.
-/
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Knot.HomeomorphEquivalence
import Canon.Knot.OrientedAmbient
import Canon.Knot.Quandle.Proofs.SphereAlgebra
import Canon.Knot.SolidTorusOrientation
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OrientedSphereHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Mathlib.Analysis.Quaternion

/-!
# Homeomorphisms of the 3-sphere and orientation

* `Knot.homeomorphPreserves_of_isotopicB_refl`: a homeomorphism of the 3-sphere isotopic to the
  identity preserves orientation.  Following the isotopy with the translations of the group of
  unit quaternions makes it fix a point, and in a chart at that point it is then a deformation to
  the identity through injective maps.
* `Knot.homeomorphPreserves_neg_sphereFlip`: the reflection in a coordinate reverses orientation.
* `Knot.isotopicB_refl_of_homeomorphPreserves`: an orientation-preserving one is isotopic to the
  identity.
* `Knot.PreservesOrientation.homeomorph_comp`, `Knot.PreservesOrientation.homeomorph_comp_neg`:
  an orientation-preserving solid torus followed by a homeomorphism that preserves orientation, or
  by one that reverses it after reversing the circle factor, is orientation preserving.
* `Knot.OrientedAmbientIsotopic.homeomorphEquivalent`: ambient isotopic oriented knots of the
  sphere are equivalent.
-/

noncomputable section

open Metric Topology Filter Set
open scoped Manifold unitInterval Quaternion

/-- Euclidean space of dimension four. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `E4`. -/
private abbrev S3 : Set E4 := sphere (0 : E4) 1

private theorem fact_finrank : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

namespace Knot

open Manifold (sphereOrientation)

/-! ### Translations by unit quaternions -/

/-- A point of the 3-sphere as a unit quaternion. -/
private def unitQuat (p : S3) : ℍ[ℝ] := Quaternion.linearIsometryEquivTuple.symm (p : E4)

private theorem continuous_unitQuat : Continuous unitQuat :=
  Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val

private theorem norm_unitQuat (p : S3) : ‖unitQuat p‖ = 1 := by
  rw [unitQuat, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]

private theorem mul_star_unitQuat (p : S3) : unitQuat p * star (unitQuat p) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_unitQuat, mul_one]
  rfl

private theorem star_mul_unitQuat (p : S3) : star (unitQuat p) * unitQuat p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_unitQuat, mul_one]
  rfl

/-- Left multiplication by a quaternion, as a linear map of `ℝ⁴`. -/
private def leftMulLin : ℍ[ℝ] →ₗ[ℝ] E4 →L[ℝ] E4 where
  toFun q := LinearMap.toContinuousLinearMap
    (Quaternion.linearIsometryEquivTuple.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft ℝ q ∘ₗ
      Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.toLinearMap)
  map_add' q q' := ContinuousLinearMap.ext fun _ =>
    (congrArg Quaternion.linearIsometryEquivTuple (add_mul q q' _)).trans (map_add _ _ _)
  map_smul' c q := ContinuousLinearMap.ext fun _ =>
    (congrArg Quaternion.linearIsometryEquivTuple (smul_mul_assoc c q _)).trans (map_smul _ _ _)

private theorem leftMulLin_apply (q : ℍ[ℝ]) (v : E4) :
    leftMulLin q v =
      Quaternion.linearIsometryEquivTuple (q * Quaternion.linearIsometryEquivTuple.symm v) :=
  rfl

private theorem leftMulLin_mul (q r : ℍ[ℝ]) (v : E4) :
    leftMulLin q (leftMulLin r v) = leftMulLin (q * r) v := by
  simp only [leftMulLin_apply, LinearIsometryEquiv.symm_apply_apply, mul_assoc]

private theorem leftMulLin_one (v : E4) : leftMulLin 1 v = v := by
  rw [leftMulLin_apply, one_mul, LinearIsometryEquiv.apply_symm_apply]

private theorem quotient_mul_quotient (a b : S3) :
    unitQuat a * star (unitQuat b) * (unitQuat b * star (unitQuat a)) = 1 := by
  rw [mul_assoc, ← mul_assoc (star (unitQuat b)), star_mul_unitQuat, one_mul, mul_star_unitQuat]

/-- The rotation of `ℝ⁴` given by the left multiplication with the quotient `a b⁻¹` of two unit
quaternions. -/
private def quotientRotation (a b : S3) : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (leftMulLin (unitQuat a * star (unitQuat b)) : E4 →ₗ[ℝ] E4)
    (leftMulLin (unitQuat b * star (unitQuat a)) : E4 →ₗ[ℝ] E4)
    (LinearMap.ext fun v => (leftMulLin_mul _ _ v).trans (by
      rw [quotient_mul_quotient, leftMulLin_one]; rfl))
    (LinearMap.ext fun v => (leftMulLin_mul _ _ v).trans (by
      rw [quotient_mul_quotient, leftMulLin_one]; rfl))
  norm_map' v := by
    show ‖leftMulLin (unitQuat a * star (unitQuat b)) v‖ = ‖v‖
    rw [leftMulLin_apply, LinearIsometryEquiv.norm_map, norm_mul, norm_mul, norm_star,
      norm_unitQuat, norm_unitQuat, LinearIsometryEquiv.norm_map, one_mul, one_mul]

private theorem quotientRotation_apply (a b : S3) (v : E4) :
    quotientRotation a b v = leftMulLin (unitQuat a * star (unitQuat b)) v := rfl

private theorem quotientRotation_self (a b : S3) : quotientRotation a b b = a := by
  rw [quotientRotation_apply, leftMulLin_apply]
  show Quaternion.linearIsometryEquivTuple (_ * unitQuat b) = _
  rw [mul_assoc, star_mul_unitQuat, mul_one]
  exact LinearIsometryEquiv.apply_symm_apply _ _

private theorem quotientRotation_refl (a : S3) (v : E4) : quotientRotation a a v = v := by
  rw [quotientRotation_apply, mul_star_unitQuat, leftMulLin_one]

private theorem quotientRotation_apply_apply (a b : S3) (v : E4) :
    quotientRotation a b (quotientRotation b a v) = v := by
  rw [quotientRotation_apply, quotientRotation_apply, leftMulLin_mul, quotient_mul_quotient,
    leftMulLin_one]

private theorem preconnectedSpace_sphere : PreconnectedSpace S3 :=
  isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)

private theorem det_quotientRotation_pos (a b : S3) :
    0 < LinearMap.det ((quotientRotation a b).toLinearEquiv : E4 →ₗ[ℝ] E4) := by
  have hc : Continuous fun p : S3 => (leftMulLin (unitQuat p * star (unitQuat b))).det :=
    ContinuousLinearMap.continuous_det.comp (leftMulLin.continuous_of_finiteDimensional.comp
      (continuous_unitQuat.mul continuous_const))
  have h0 : ∀ p : S3, (leftMulLin (unitQuat p * star (unitQuat b))).det ≠ 0 := fun p =>
    (quotientRotation p b).toLinearEquiv.isUnit_det'.ne_zero
  have hb : (leftMulLin (unitQuat b * star (unitQuat b))).det = 1 := by
    rw [mul_star_unitQuat, ContinuousLinearMap.det,
      show (leftMulLin 1 : E4 →ₗ[ℝ] E4) = LinearMap.id from LinearMap.ext leftMulLin_one,
      LinearMap.det_id]
  have := preconnectedSpace_sphere
  by_contra ha
  obtain ⟨p, hp⟩ := (isPreconnected_range hc).Icc_subset (mem_range_self a) (mem_range_self b)
    ⟨not_lt.1 ha, hb.symm ▸ zero_le_one⟩
  exact h0 p hp

/-! ### Isotopies -/

/-- A homeomorphism of the sphere that ends a family of homeomorphisms fixing a point, started
at the identity, preserves orientation. -/
private theorem homeomorphPreserves_of_fixing_family {k : S3 ≃ₜ S3} {K : I × S3 → S3}
    (hK : Continuous K) (hinj : ∀ t, Function.Injective fun y => K (t, y))
    (h0 : ∀ y, K (0, y) = y) (h1 : ∀ y, K (1, y) = k y) {x : S3} (hx : ∀ t, K (t, x) = x) :
    (sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) k := by
  refine (Manifold.Orientation.homeomorphPreserves_toOther_iff _ _ k).1 ?_
  have := preconnectedSpace_sphere
  refine Canon.isTopologicallyOrientationPreserving_of_at k.continuous k.injective (x := x) ?_
  have hkx : k x = x := by rw [← h1, hx]
  set φ := extChartAt (𝓡 3) x with hφ
  set p := φ x with hp
  have hsymm : φ.symm p = x := φ.left_inv (mem_extChartAt_source x)
  -- a ball of the chart which the family keeps in the chart
  have hev : ∀ᶠ v in 𝓝 p, ∀ t : I, K (t, φ.symm v) ∈ φ.source := by
    have : ∀ᶠ v in 𝓝 p, ∀ t ∈ (univ : Set I), K (t, φ.symm v) ∈ φ.source := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 3) × I => K (z.2, φ.symm z.1))
          (p, t) :=
        hK.continuousAt.comp (continuousAt_snd.prodMk
          (ContinuousAt.comp (g := φ.symm) (x := (p, t))
            (continuousAt_extChartAt_symm x) continuousAt_fst))
      refine hc.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds ?_)
      simp only [hsymm, hx]
      exact mem_extChartAt_source x
    exact this.mono fun v hv t => hv t (mem_univ t)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hev.and ((isOpen_extChartAt_target x).eventually_mem (mem_extChartAt_target x)))
  let τ : ℝ → I := fun t => projIcc 0 1 zero_le_one (1 - t)
  have hL : Canon.PreservesOrientation
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))).toLinearEquiv.toLinearMap
      ((sphereOrientation 3).toOther.orient x) ((sphereOrientation 3).toOther.orient (k x)) := by
    rw [hkx]
    exact (Canon.preservesOrientation_self_iff_det_pos _ _).2 (by
      rw [show (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))).toLinearEquiv.toLinearMap =
        LinearMap.id from rfl, LinearMap.det_id]
      norm_num)
  refine ⟨ContinuousLinearEquiv.refl ℝ _, hL, ?_⟩
  rw [hkx]
  apply Bridge.otherPreservingAt_of_preservingAt
  have hat : ∀ v ∈ ball p ε, ∀ t : I, K (t, φ.symm v) ∈ φ.source := fun v hv =>
    (hball (mem_ball.1 hv)).1
  refine isOrientationPreservingAt_of_homotopy ?_ hε
    (fun t v => φ (K (τ t, φ.symm v)) - p) ?_ (fun v _ => ?_) (fun v hv => ?_)
    fun t _ v hv h => ?_
  · show ContinuousAt (fun v => φ (k (φ.symm v))) p
    exact (continuousAt_extChartAt x).comp_of_eq (f := k ∘ φ.symm)
      (k.continuous.continuousAt.comp (continuousAt_extChartAt_symm x))
      (by show k (φ.symm p) = x; rw [hsymm, hkx])
  · refine ContinuousOn.sub ?_ continuousOn_const
    refine (continuousOn_extChartAt x).comp (hK.comp_continuousOn ?_)
      fun z hz => hat z.2 hz.2.1 _
    exact (show Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 3) => τ z.1 from
      continuous_projIcc.comp (continuous_const.sub continuous_fst)).continuousOn.prodMk
      ((continuousOn_extChartAt_symm x).comp continuousOn_snd fun z hz =>
        (hball (mem_ball.1 hz.2.1)).2)
  · simp [τ, h1, hkx, hφ, hp]
  · rw [show τ 1 = 0 by simp [τ], h0, φ.right_inv (hball (mem_ball.1 hv.1)).2]
  · have h2 : φ (K (τ t, φ.symm v)) = φ x := sub_eq_zero.1 h
    have h3 : K (τ t, φ.symm v) = K (τ t, x) := by
      rw [hx]; exact φ.injOn (hat v hv.1 _) (mem_extChartAt_source x) h2
    have h4 := congrArg φ (hinj _ h3)
    rw [φ.right_inv (hball (mem_ball.1 hv.1)).2] at h4
    exact hv.2 h4

/-- A linear isometry of positive determinant preserves the orientation of the sphere. -/
private theorem homeomorphPreserves_of_det_pos (A : E4 ≃ₗᵢ[ℝ] E4)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : E4 →ₗ[ℝ] E4)) (r : S3 ≃ₜ S3)
    (hr : ∀ x, (r x : E4) = A (x : E4)) :
    (sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) r := by
  have e : (r : S3 → S3) = Manifold.sphereEquiv A :=
    funext fun x => Subtype.ext ((hr x).trans (Manifold.coe_sphereEquiv A x).symm)
  refine Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt (fun x _ => ?_)
    fun x _ => ?_
  · rw [e]
    exact ((Manifold.contMDiff_sphereEquiv (n := 3) A) x).mdifferentiableAt (by simp)
  · rw [e]
    exact (Manifold.preserves_sphereEquiv_iff 3 A).2 hA x

/-- A homeomorphism of the 3-sphere isotopic to the identity preserves orientation. -/
theorem homeomorphPreserves_of_isotopicB_refl {g : S3 ≃ₜ S3}
    (hg : (Homeomorph.refl S3).IsotopicB g) :
    (sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) g := by
  obtain ⟨h, hh, h0, h1⟩ := Canon.exists_family_of_isotopicB hg
  let x : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let K : I × S3 → S3 := fun z => ⟨quotientRotation x (h z.1 x) (h z.1 z.2 : E4), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
  have hK : Continuous K := by
    refine Continuous.subtype_mk ?_ _
    simp only [quotientRotation_apply, leftMulLin_apply]
    have ha : Continuous fun z : I × S3 => unitQuat (h z.1 x) :=
      continuous_unitQuat.comp (hh.comp (continuous_fst.prodMk continuous_const))
    exact Quaternion.linearIsometryEquivTuple.continuous.comp
      ((continuous_const.mul ha.star).mul (continuous_unitQuat.comp hh))
  have hKx : ∀ t, K (t, x) = x := fun t => Subtype.ext (quotientRotation_self x (h t x))
  have hinj : ∀ t, Function.Injective fun y => K (t, y) := fun t y z e =>
    (h t).injective (Subtype.ext ((quotientRotation x (h t x)).injective (congrArg Subtype.val e)))
  let R : S3 ≃ₜ S3 :=
    { toFun := fun y => ⟨quotientRotation (g x) x (y : E4), by simp⟩
      invFun := fun y => ⟨quotientRotation x (g x) (y : E4), by simp⟩
      left_inv := fun y => Subtype.ext (quotientRotation_apply_apply x (g x) y)
      right_inv := fun y => Subtype.ext (quotientRotation_apply_apply (g x) x y)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hK0 : ∀ y, K (0, y) = y := fun y => Subtype.ext (by
    change quotientRotation x (h 0 x) (h 0 y : E4) = y
    rw [h0, h0, Homeomorph.refl_apply, id_eq, quotientRotation_refl]; rfl)
  have hK1 : ∀ y, K (1, y) = (g.trans R.symm) y := fun y => Subtype.ext (by
    change quotientRotation x (h 1 x) (h 1 y : E4) = quotientRotation x (g x) (g y : E4)
    rw [h1, h1])
  have hk := homeomorphPreserves_of_fixing_family hK hinj hK0 hK1 hKx
  have e : g = (g.trans R.symm).trans R := Homeomorph.ext fun y => (R.apply_symm_apply _).symm
  rw [e]
  exact homeomorphPreserves_comp hk
    (homeomorphPreserves_of_det_pos _ (det_quotientRotation_pos (g x) x) R fun _ => rfl)

/-- The reflection of the sphere in a coordinate reverses orientation. -/
theorem homeomorphPreserves_neg_sphereFlip :
    (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) Canon.sphereFlip := by
  have e : (Canon.sphereFlip : S3 → S3) =
      Manifold.sphereEquiv (SphereDegree.coordReflection 2) := by
    funext x
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Manifold.coe_sphereEquiv, SphereDegree.coordReflection_apply]
    fin_cases i <;> simp [Canon.sphereFlip, Canon.SphereThree.mk']
  refine Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt (fun x _ => ?_)
    fun x _ => ?_
  · rw [e]
    exact ((Manifold.contMDiff_sphereEquiv (n := 3) _) x).mdifferentiableAt (by simp)
  · rw [e]
    exact (Manifold.reverses_sphereEquiv_iff 3 _).2
      (by rw [SphereDegree.det_coordReflection]; norm_num) x

private theorem trans_sphereFlip_trans_sphereFlip (g : S3 ≃ₜ S3) :
    (g.trans Canon.sphereFlip).trans Canon.sphereFlip = g :=
  Homeomorph.ext fun x => Canon.sphereFlip.left_inv (g x)

/-- An orientation-preserving homeomorphism of the 3-sphere is isotopic to the identity. -/
theorem isotopicB_refl_of_homeomorphPreserves {g : S3 ≃ₜ S3}
    (hg : (sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) g) :
    (Homeomorph.refl S3).IsotopicB g := by
  rcases Canon.areIsotopic_refl_or_trans_sphereFlip g with h | h
  · exact h.isotopicB
  · exfalso
    have := homeomorphPreserves_comp (homeomorphPreserves_of_isotopicB_refl h.isotopicB)
      homeomorphPreserves_neg_sphereFlip
    rw [trans_sphereFlip_trans_sphereFlip] at this
    have : Nonempty S3 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact not_homeomorphPreserves_and_neg hg ‹_›

/-- Ambient isotopic oriented knots of the 3-sphere are equivalent. -/
theorem OrientedAmbientIsotopic.homeomorphEquivalent {k k' : Circle → S3}
    (h : OrientedAmbientIsotopic k k') : HomeomorphEquivalent k k' := by
  obtain ⟨g, θ, hg, hθ, hgk⟩ := h
  exact ⟨g, homeomorphPreserves_of_isotopicB_refl hg, θ, hθ, hgk⟩

/-! ### Solid tori -/

/-- Following a solid torus by the end of an isotopy keeps it orientation preserving. -/
private theorem preservesOrientation_comp_of_isotopicB {k : S3 ≃ₜ S3}
    (hk : (Homeomorph.refl S3).IsotopicB k) {ν : Circle × closedBall (0 : ℂ) 1 → S3}
    (hν : PreservesOrientation ν) : PreservesOrientation (k ∘ ν) := by
  obtain ⟨h, hh, h0, h1⟩ := Canon.exists_family_of_isotopicB hk
  let f : ↥(univ : Set S3) → ↥(univ : Set S3) := fun p => ⟨k (p : S3), trivial⟩
  have hf : Sphere.IsOrientationPreserving f :=
    Sphere.isOrientationPreserving_of_isotopy isOpen_univ (h := fun z => h z.2 z.1)
      (hh.comp continuous_swap) (fun t => (h t).injective) h0 fun p => (h1 p).symm
  have hG : ∀ (q : S3) (s : ℝ), 0 < s →
      Sphere.coneExtension f (s • (q : E4)) = s • (k q : E4) := fun q s hs =>
    Sphere.coneExtension_smul f ⟨q, trivial⟩ hs
  intro u h0' hu
  set q := ν (Circle.exp (u 1), discPoint ⟨u 2, u 3⟩)
  -- the radial extension has local degree one at every point off the origin
  have hGat : IsOrientationPreservingAt (Sphere.coneExtension f) (u 0 • (q : E4)) := by
    have h2 := ((Sphere.isOrientationPreserving_iff_forall_coneExtension isOpen_univ).1 hf
      ⟨q, trivial⟩).conj (ContinuousLinearEquiv.smulLeft (Units.mk0 (u 0) h0'.ne'))
    refine h2.congr ?_
    filter_upwards [isOpen_ne.mem_nhds (show u 0 • (q : E4) ≠ 0 from
        smul_ne_zero h0'.ne' (ne_zero_of_mem_unit_sphere q))] with y hy
    have hn : ‖y‖⁻¹ • y ∈ S3 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
    have hy' : y = ‖y‖ • ((⟨_, hn⟩ : S3) : E4) := Sphere.eq_norm_smul_of_eq hy rfl
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    show (u 0) • Sphere.coneExtension f ((u 0)⁻¹ • y) = _
    rw [hy', smul_smul, hG _ _ (by positivity), hG _ _ hpos, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ h0'.ne', one_mul]
  refine (IsOrientationPreservingAt.comp (g := fun v : E4 =>
      v 0 • (ν (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩) : E4)) hGat (hν u h0' hu)).congr ?_
  filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun v : E4 => v 0)).mem_nhds
    h0'] with v hv
  exact hG _ _ hv

/-- An orientation-preserving solid torus followed by an orientation-preserving homeomorphism of
the sphere preserves orientation. -/
theorem PreservesOrientation.homeomorph_comp {g : S3 ≃ₜ S3}
    (hg : (sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) g)
    {ν : Circle × closedBall (0 : ℂ) 1 → S3} (hν : PreservesOrientation ν) :
    PreservesOrientation (g ∘ ν) :=
  preservesOrientation_comp_of_isotopicB (isotopicB_refl_of_homeomorphPreserves hg) hν

/-- An orientation-preserving solid torus with the circle factor reversed, followed by an
orientation-reversing homeomorphism of the sphere, preserves orientation. -/
theorem PreservesOrientation.homeomorph_comp_neg {g : S3 ≃ₜ S3}
    (hg : (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) g)
    {ν : Circle × closedBall (0 : ℂ) 1 → S3} (hν : PreservesOrientation ν) :
    PreservesOrientation fun p => g (ν (p.1⁻¹, p.2)) := by
  have hk : (sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3)
      (g.trans Canon.sphereFlip) := by
    have := homeomorphPreserves_comp hg
      (homeomorphPreserves_reversed homeomorphPreserves_neg_sphereFlip)
    rwa [Manifold.Orientation.neg_neg] at this
  intro u h0 hu
  let R : E4 ≃ₗᵢ[ℝ] E4 := SphereDegree.coordReflection 2
  let D : E4 ≃ₗᵢ[ℝ] E4 := SphereDegree.coordReflection 1
  set F : E4 → E4 := fun v =>
    v 0 • ((g.trans Canon.sphereFlip) (ν (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩)) : E4)
  have hD : ∀ v, (D v) 0 = v 0 ∧ (D v) 1 = -v 1 ∧ (D v) 2 = v 2 ∧ (D v) 3 = v 3 := fun v => by
    simp [D, SphereDegree.coordReflection_apply]
  have hF : IsOrientationPreservingAt F (D u) :=
    hν.homeomorph_comp hk (D u) (by rw [(hD u).1]; exact h0)
      (by rw [(hD u).2.2.1, (hD u).2.2.2]; exact hu)
  have hRD : IsOrientationPreservingAt (R.toContinuousLinearEquiv ∘ D) u := by
    refine ContinuousLinearMap.isOrientationPreservingAt_of_det_pos
      ((R.toContinuousLinearEquiv : E4 →L[ℝ] E4).comp (D.toContinuousLinearEquiv : E4 →L[ℝ] E4))
      ?_ u
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    show 0 < LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) *
      LinearMap.det (D.toLinearEquiv : E4 →ₗ[ℝ] E4)
    rw [SphereDegree.det_coordReflection, SphereDegree.det_coordReflection]
    norm_num
  refine ((hF.conj R.toContinuousLinearEquiv).comp (g := R.toContinuousLinearEquiv ∘ D) hRD).congr
    (Eventually.of_forall fun v => ?_)
  obtain ⟨d0, d1, d2, d3⟩ := hD v
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, F, d0, d1, d2, d3,
    map_smul, Circle.exp_neg]
  congr 1
  refine PiLp.ext fun i => ?_
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, SphereDegree.coordReflection_apply]
  fin_cases i <;> simp [Canon.sphereFlip, Canon.SphereThree.mk']

end Knot

end
