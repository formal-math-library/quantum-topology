/-
The sphere times the disc, and the sphere times the pair of pants, as bordisms.
-/
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut

/-!
# `S² × D²` and the sphere times the pair of pants

Let `Y` be a closed 3-manifold identified with `S² × S¹`.  Then `S² × D²` is a bordism from the
empty manifold to `Y`: it is cut out of `D³ × S¹`, which contains it in the polar coordinates of
the two factors.  Two smaller copies of it, over the discs of radius `1 / 4` about `(∓1 / 2, 0)`,
are cut out of it in turn, and what is left is the sphere times the pair of pants.

## Main definitions and results

* `BordismB.fibreScale c r`: the map `(s, v) ↦ (s, c + r v)` of `S² × ℝ²`.
* `BordismB.sphereBand e`: the polar coordinates `(t, y) ↦ (s, t θ)` of `S² × ℝ²`, `e y = (s, θ)`.
* `BordismB.exists_sphereDisc`: `S² × D²` as a bordism from the empty manifold.
* `BordismB.IsDomain.exists_cut_pants`: domains are cut along the legs of the pair of pants.
* `BordismB.exists_spherePants`: the sphere times the pair of pants as a bordism.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open SphereDiscModel Manifold.CircleSurgery

/-- The product of the sphere and the plane. -/
private abbrev SpherePlane : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)

/-- The map `(s, v) ↦ (s, c + r v)` of `S² × ℝ²`. -/
def fibreScale (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  Prod.map id fun v => c + r • v

/-- An increasing affine map of the line is a local diffeomorphism which preserves orientation. -/
theorem lineAffine_spec {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => b + a * t) t ∧
      Manifold.lineOrientation.PreservesAt Manifold.lineOrientation (fun t : ℝ => b + a * t) t := by
  have hd : HasDerivAt (fun t : ℝ => b + a * t) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_add b
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun t =>
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt) ?_,
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd ha _⟩
  rw [Manifold.mfderiv_eq_smul_id_of_hasDerivAt hd]
  exact (LinearEquiv.smulOfNeZero ℝ ℝ a ha.ne').bijective

section FibreScale

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- Scaling the fibres by a positive number is injective. -/
theorem injective_fibreScale (hr : 0 < r) : Injective (fibreScale c r) :=
  injective_id.prodMap ((add_right_injective c).comp (smul_right_injective _ hr.ne'))

/-- Scaling the plane by a positive number is a local diffeomorphism which preserves orientation. -/
theorem planeScale_spec (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun v : EuclideanSpace ℝ (Fin 2) => c + r • v) v ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        (fun v : EuclideanSpace ℝ (Fin 2) => c + r • v) v := by
  have hf : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2) => c + r • v) v =
      r • ContinuousLinearMap.id ℝ _ :=
    (((hasFDerivAt_id v).const_smul r).const_add c).fderiv
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
        ((contDiff_const.add (contDiff_id.const_smul r)).contMDiff).contMDiffAt) ?_,
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_⟩
  · rw [mfderiv_eq_fderiv, hf]
    exact (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) r hr.ne').bijective
  · rw [hf]
    show 0 < LinearMap.det (r • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity

/-- Scaling the fibres by a positive number is a local diffeomorphism which preserves
orientation. -/
theorem fibreScale_spec (hr : 0 < r) (q : SpherePlane) :
    IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ (fibreScale c r) q ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
        (fibreScale c r) q := by
  obtain ⟨hd, ho⟩ := planeScale_spec (c := c) hr q.2
  exact ⟨IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1) hd,
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _) ho
      mdifferentiableAt_id (hd.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The level of the boundary of the scaled `S² × D²`. -/
theorem tubeLevel_fibreScale (hr : 0 < r) (x : SpherePlane) :
    tubeLevel (fibreScale c r) (fun q => ‖q.2‖) x = min (r⁻¹ * ‖x.2 - c‖ - 1) 1 := by
  have hx : fibreScale c r (x.1, r⁻¹ • (x.2 - c)) = x := Prod.ext rfl (by
    show c + r • r⁻¹ • (x.2 - c) = x.2
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel])
  rw [← hx, tubeLevel_apply (injective_fibreScale hr), hx]
  simp only [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]

end FibreScale

variable {Y : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- The polar coordinates `(t, y) ↦ (s, t θ)` of `S² × ℝ²`, where `e y = (s, θ)`. -/
def sphereBand (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (p : ℝ × Y.carrier) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  ((e p.2).1, p.1 • Complex.orthonormalBasisOneI.repr ((e p.2).2 : ℂ))

/-- The radius in polar coordinates. -/
theorem norm_sphereBand_snd {p : ℝ × Y.carrier} (hp : 0 ≤ p.1) : ‖(sphereBand e p).2‖ = p.1 := by
  show ‖p.1 • circleVector (e p.2).2‖ = p.1
  rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hp]

/-- Polar coordinates are injective for positive radii. -/
theorem injOn_sphereBand : InjOn (sphereBand e) {p | 0 < p.1} := fun p hp q hq h => by
  have h1 : p.1 = q.1 := by
    rw [← norm_sphereBand_snd (e := e) (le_of_lt hp), h, norm_sphereBand_snd (le_of_lt hq)]
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
  dsimp only [sphereBand] at h2 h3
  rw [h1] at h3
  have h4 := smul_right_injective (EuclideanSpace ℝ (Fin 2)) (ne_of_gt hq) h3
  exact Prod.ext h1 (e.injective (Prod.ext h2
    (Circle.ext (Complex.orthonormalBasisOneI.repr.injective h4))))

/-- Polar coordinates cover the complement of the core. -/
theorem exists_sphereBand_eq {q : SpherePlane} (hq : q.2 ≠ 0) :
    ∃ y, sphereBand e (‖q.2‖, y) = q := by
  obtain ⟨y, hy⟩ := exists_torusCollar_eq (exchangeInv_fst_ne hq)
  rw [norm_exchangeInv_fst] at hy
  have h := (congrArg exchange hy).trans (exchange_exchangeInv hq)
  have hn := norm_pos_iff.2 hq
  rw [show exchange (torusCollar (‖q.2‖ - 1, y)) = collar (‖q.2‖ - 1, y) from rfl,
    collar_eq (by show -1 < ‖q.2‖ - 1; linarith), add_sub_cancel] at h
  refine ⟨e.symm (SphereCircle.prod y), ?_⟩
  rw [sphereBand, e.apply_symm_apply]
  exact h

/-- Polar coordinates are a local diffeomorphism which preserves orientation, for positive
radii. -/
theorem sphereBand_spec
    (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {p : ℝ × Y.carrier} (hp : 0 < p.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 2).prod (𝓡 2)) ∞ (sphereBand e) p ∧
      (Manifold.lineOrientation.prod Y.orientation).PreservesAt
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
        (sphereBand e) p := by
  set f := e.trans SphereCircle.prod.symm
  have hf : Y.orientation.PreservesAt SphereCircle.manifold.orientation f p.2 :=
    Manifold.Orientation.PreservesAt.comp (f := ⇑e) (g := ⇑SphereCircle.prod.symm)
      (SphereCircle.preserves_prod.diffeomorph_symm _) (he p.2)
      (SphereCircle.prod.symm.contMDiff.mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp))
  have hs := lineAffine_spec one_pos (-1) p.1
  have hB : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (fun t : ℝ => -1 + 1 * t) f) p :=
    IsLocalDiffeomorphAt.prodMap hs.1 (f.isLocalDiffeomorph p.2)
  have hlt : -1 < (Prod.map (fun t : ℝ => -1 + 1 * t) f p).1 := by
    show -1 < -1 + 1 * p.1
    linarith
  have hne : (torusCollar (Prod.map (fun t : ℝ => -1 + 1 * t) f p)).1 ≠ 0 := fun h => by
    have := Manifold.norm_radial (p := ((Prod.map (fun t : ℝ => -1 + 1 * t) f p).1,
      (SphereCircle.prod (Prod.map (fun t : ℝ => -1 + 1 * t) f p).2).1)) hlt
    rw [show Manifold.radial _ = 0 from h, norm_zero] at this
    dsimp only at this
    linarith
  have hev : collar ∘ Prod.map (fun t : ℝ => -1 + 1 * t) f =ᶠ[𝓝 p] sphereBand e := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    have hq' : 0 < q.1 := hq
    rw [comp_apply, collar_eq (by show -1 < -1 + 1 * q.1; linarith)]
    simp [sphereBand, f, circleVector]
  have hd := IsLocalDiffeomorphAt.comp _ _ hB (IsLocalDiffeomorphAt.comp _ _
    (isLocalDiffeomorphAt_torusCollar hlt) (isLocalDiffeomorphAt_exchange hne))
  refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd hev, ?_⟩
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev
  exact Manifold.Orientation.PreservesAt.comp (g := collar)
    (Manifold.Orientation.PreservesAt.comp (Manifold.preservesAt_meridianSwap hne)
      (preservesAt_torusCollar hlt) ((contMDiffAt_exchange hne).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_torusCollar hlt).contMDiffAt.mdifferentiableAt (by simp)))
    (Manifold.Orientation.PreservesAt.prodMap hs.2 hf
      (hs.1.contMDiffAt.mdifferentiableAt (by simp)) (f.contMDiff.mdifferentiableAt (by simp)))
    ((IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_torusCollar hlt)
      (isLocalDiffeomorphAt_exchange hne)).contMDiffAt.mdifferentiableAt (by simp))
    (hB.contMDiffAt.mdifferentiableAt (by simp))

/-- The same when the radius is an increasing affine function of the parameter. -/
theorem sphereBand_affine_spec
    (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {a b : ℝ} (ha : 0 < a) {p : ℝ × Y.carrier} (hp : 0 < b + a * p.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 2).prod (𝓡 2)) ∞
        (sphereBand e ∘ Prod.map (fun t : ℝ => b + a * t) id) p ∧
      (Manifold.lineOrientation.prod Y.orientation).PreservesAt
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
        (sphereBand e ∘ Prod.map (fun t : ℝ => b + a * t) id) p := by
  obtain ⟨hd, ho⟩ := lineAffine_spec ha b p.1
  have hm : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (fun t : ℝ => b + a * t) id) p :=
    IsLocalDiffeomorphAt.prodMap hd ((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph p.2)
  obtain ⟨h1, h2⟩ := sphereBand_spec he (p := Prod.map (fun t : ℝ => b + a * t) id p) hp
  exact ⟨IsLocalDiffeomorphAt.comp _ _ hm h1, Manifold.Orientation.PreservesAt.comp h2
    (Manifold.Orientation.PreservesAt.prodMap ho (Manifold.Orientation.preservesAt_id _ _)
      (hd.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
    (h1.contMDiffAt.mdifferentiableAt (by simp)) (hm.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The radial collar of the boundary of `S² × D²`. -/
theorem isRadialCollar_sphereBand
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    IsRadialCollar (L := Y) ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      (fun q : SpherePlane => ‖q.2‖) (sphereBand e ∘ Prod.map (fun t : ℝ => 1 + 1 * t) id) := by
  have hlt : ∀ {p : ℝ × Y.carrier}, |p.1| < 1 / 2 → 0 < 1 + 1 * p.1 := fun hp => by
    linarith [(abs_lt.1 hp).1]
  refine ⟨continuous_norm.comp continuous_snd, isRadialCollar_discCollar.compact,
    fun p hp => (sphereBand_affine_spec he one_pos (hlt hp)).1, fun p hp q hq h => ?_,
    fun p hp => (sphereBand_affine_spec he one_pos (hlt hp)).2,
    fun p hp => (norm_sphereBand_snd (hlt hp).le).trans (by simp), fun q hq => ?_⟩
  · have h1 := injOn_sphereBand (hlt hp) (hlt hq) h
    exact Prod.ext (by simpa using congrArg Prod.fst h1) (congrArg Prod.snd h1 :)
  · have h0 : q.2 ≠ 0 := fun h => by
      rw [h, norm_zero] at hq
      norm_num at hq
    obtain ⟨y, hy⟩ := exists_sphereBand_eq (e := e) h0
    exact ⟨(‖q.2‖ - 1, y), hq, by simpa using hy⟩

/-- **`S² × D²` is a bordism.**  For every manifold identified with `S² × S¹` there are a bordism
to it from the empty manifold and a map which realises that bordism as the domain `S² × D²` of
`S² × ℝ²`, carrying the outgoing end to the boundary. -/
theorem exists_sphereDisc
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 3) Y)
      (ι : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) W ι ∧
        range ι = univ ×ˢ closedBall 0 1 ∧
        ∀ y, ι (W.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) := by
  obtain ⟨A, ιA, hAi, hAs, hAu, hAo, hAr, hAe⟩ := exists_thickenedCircle
  have hA : IsDomain ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) A ιA :=
    ⟨hAi, hAs, hAu, hAo⟩
  have hc : ‖discCentre‖ = 1 / 2 := by simp [discCentre]
  have hcol := isRadialCollar_sphereBand he
  set β : ℝ × Y.carrier → SpherePlane := sphereBand e ∘ Prod.map (fun t : ℝ => 1 + 1 * t) id
  -- the embedding of `S² × (open disc of radius 2)` into `D³ × S¹`
  let S := fibreScale discCentre (1 / 8)
  let F : SpherePlane → EuclideanSpace ℝ (Fin 3) × Circle := exchangeInv ∘ S
  let U : Set SpherePlane := {q | ‖q.2‖ < 2}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hS : ∀ q ∈ U, 0 < ‖(S q).2‖ ∧ ‖(S q).2‖ < 1 := fun q (hq : ‖q.2‖ < 2) => by
    have h1 : ‖(1 / 8 : ℝ) • q.2‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have h2 := norm_add_le discCentre ((1 / 8 : ℝ) • q.2)
    have h3 := norm_sub_norm_le discCentre (-((1 / 8 : ℝ) • q.2))
    rw [norm_neg, sub_neg_eq_add] at h3
    show 0 < ‖discCentre + _‖ ∧ ‖discCentre + _‖ < 1
    constructor <;> linarith
  have hS0 : ∀ q ∈ U, (S q).2 ≠ 0 := fun q hq => norm_pos_iff.1 (hS q hq).1
  have hFi : InjOn F U := fun p hp q hq h =>
    injective_fibreScale (c := discCentre) (r := 1 / 8) (by norm_num) (by
      have := congrArg exchange h
      rwa [show exchange (F p) = S p from exchange_exchangeInv (hS0 p hp),
        show exchange (F q) = S q from exchange_exchangeInv (hS0 q hq)] at this)
  have hF : ∀ q ∈ U, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ F q ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
        ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) F q := fun q hq => by
    obtain ⟨h1, h2⟩ := fibreScale_spec (c := discCentre) (r := 1 / 8) (by norm_num) q
    obtain ⟨h3, h4⟩ := exchangeInv_spec (hS0 q hq)
    exact ⟨IsLocalDiffeomorphAt.comp _ _ h1 h3, Manifold.Orientation.PreservesAt.comp h4 h2
      (h3.contMDiffAt.mdifferentiableAt (by simp)) (h1.contMDiffAt.mdifferentiableAt (by simp))⟩
  have hFr : ∀ q ∈ U, range ιA ∈ 𝓝 (F q) := fun q hq => by
    rw [hAr]
    refine mem_of_superset ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨?_, mem_univ _⟩)
      (prod_mono ball_subset_closedBall subset_rfl)
    rw [mem_ball_zero_iff, show F q = exchangeInv (S q) from rfl, norm_exchangeInv_fst]
    exact (hS q hq).2
  -- the level
  let w : EuclideanSpace ℝ (Fin 3) × Circle → EuclideanSpace ℝ (Fin 2) := fun p =>
    (8 : ℝ) • (‖p.1‖ • circleVector p.2 - discCentre)
  have hv : Continuous fun θ : Circle => circleVector θ := contMDiff_circleVector.continuous
  have hw : Continuous w := by fun_prop
  have hwF : ∀ q ∈ U, w (F q) = q.2 := fun q hq => by
    have h1 : ‖(F q).1‖ • circleVector (F q).2 = discCentre + (1 / 8 : ℝ) • q.2 :=
      congrArg Prod.snd (exchange_exchangeInv (hS0 q hq))
    show (8 : ℝ) • (‖(F q).1‖ • circleVector (F q).2 - discCentre) = q.2
    rw [h1, add_sub_cancel_left, smul_smul]
    norm_num
  have hFw : ∀ p, ‖w p‖ < 2 → ∃ q ∈ U, q.2 = w p ∧ F q = p := fun p hp => by
    let q : SpherePlane := ((exchange p).1, w p)
    have hq : q ∈ U := hp
    have h1 : S q = exchange p := by
      refine Prod.ext rfl ?_
      show discCentre + (1 / 8 : ℝ) • ((8 : ℝ) • (‖p.1‖ • circleVector p.2 - discCentre)) = _
      rw [smul_smul]
      norm_num
      rfl
    have h2 : p.1 ≠ 0 := fun h => hS0 q hq (by
      rw [h1]
      simp [exchange, h])
    refine ⟨q, hq, rfl, injOn_exchange (exchangeInv_fst_ne (hS0 q hq)) h2 ?_⟩
    rw [← h1]
    exact exchange_exchangeInv (hS0 q hq)
  have hβU : ∀ p : ℝ × Y.carrier, |p.1| < 1 / 2 → β p ∈ U := fun p hp => show ‖(β p).2‖ < 2 by
    rw [hcol.eq p hp]
    linarith [(abs_lt.1 hp).2]
  obtain ⟨W, -, ι₁, -, -, hW, -, hr, -, hout, -, -, -⟩ :=
    hA.exists_cut_level (L := Y) (F ∘ β) (fun p => ‖w p‖ - 1)
      (δ := 1 / 2) (by norm_num) (hw.norm.sub continuous_const).continuousOn
      (fun p hp => IsLocalDiffeomorphAt.comp _ _ (hcol.smooth p hp) (hF _ (hβU p hp)).1)
      (fun p hp q hq h => hcol.injOn hp hq (hFi (hβU p hp) (hβU q hq) h))
      (fun p hp => Manifold.Orientation.PreservesAt.comp (hF _ (hβU p hp)).2 (hcol.preserves p hp)
        ((hF _ (hβU p hp)).1.contMDiffAt.mdifferentiableAt (by simp))
        ((hcol.smooth p hp).contMDiffAt.mdifferentiableAt (by simp)))
      (fun p hp => hFr _ (hβU p hp))
      (fun p hp => by
        show ‖w (F (β p))‖ - 1 = p.1
        rw [hwF _ (hβU p hp), hcol.eq p hp, add_sub_cancel_left])
      (fun x _ hx => by
        obtain ⟨q, hq, hqw, rfl⟩ := hFw x (by linarith [(abs_lt.1 hx).2])
        rw [← hqw] at hx
        obtain ⟨p, hp, rfl⟩ := hcol.cover q hx
        exact ⟨p, hp, rfl⟩)
      (fun x => isEmptyElim x)
      (fun y => by
        have h1 : ‖(ιA (A.outEnd y)).1‖ = 1 := by
          rw [hAe]
          exact norm_eq_of_mem_sphere _
        have h2 := norm_sub_norm_le (‖(ιA (A.outEnd y)).1‖ • circleVector (ιA (A.outEnd y)).2)
          discCentre
        rw [norm_smul, norm_circleVector, h1, norm_one, hc] at h2
        show 1 / 2 < ‖(8 : ℝ) • (‖(ιA (A.outEnd y)).1‖ • _ - discCentre)‖ - 1
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]
        linarith)
  have : Nonempty SpherePlane := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  have hrF : range ι₁ = F '' (univ ×ˢ closedBall 0 1) := by
    rw [hr]
    ext p
    constructor
    · rintro ⟨-, (hp : ‖w p‖ - 1 ≤ 0)⟩
      obtain ⟨q, -, hqw, rfl⟩ := hFw p (by linarith)
      exact ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 (by rw [hqw]; linarith)⟩, rfl⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hq
      have hqU : q ∈ U := show ‖q.2‖ < 2 by linarith
      refine ⟨mem_of_mem_nhds (hFr q hqU), ?_⟩
      show ‖w (F q)‖ - 1 ≤ 0
      rw [hwF q hqU]
      linarith
  have hBU : univ ×ˢ closedBall 0 1 ⊆ U := fun q hq =>
    show ‖q.2‖ < 2 by linarith [mem_closedBall_zero_iff.1 hq.2]
  refine ⟨W, invFunOn F U ∘ ι₁, hW.pull hU hFi hF (hrF ▸ image_mono hBU), ?_, fun y => ?_⟩
  · rw [range_comp, hrF, hFi.leftInvOn_invFunOn.image_image' hBU]
  · rw [comp_apply, hout]
    refine (hFi.leftInvOn_invFunOn (hβU (0, y) (by norm_num))).trans ?_
    simp [β, sphereBand]

/-- The centres of the two holes of the pair of pants. -/
private abbrev hole (a : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 a

/-- The two centres are at distance one. -/
private theorem one_le_norm_sub_hole_add (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ ‖x - hole (-(1 / 2))‖ + ‖x - hole (1 / 2)‖ := by
  have h := norm_sub_le (x - hole (-(1 / 2))) (x - hole (1 / 2))
  have h12 : hole (1 / 2) - hole (-(1 / 2)) = hole 1 := by
    ext i
    fin_cases i <;> norm_num [hole]
  rwa [sub_sub_sub_cancel_left, h12, PiLp.norm_single 2 (fun _ : Fin 2 => ℝ), norm_one] at h

/-- **A domain is cut along the legs of the pair of pants.**  The part inside the two discs of
radius `1 / 4` about `(∓1 / 2, 0)` and the part outside are again domains, of which the first comes
first. -/
theorem IsDomain.exists_cut_pants
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {M N : ClosedOrientedManifold 3} {U : BordismB M N}
    {ι : U.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hU : IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) U ι)
    (hr : ∀ (a : ℝ) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      |a| = 1 / 2 → 1 / 8 < ‖q.2 - EuclideanSpace.single 0 a‖ →
        ‖q.2 - EuclideanSpace.single 0 a‖ < 3 / 8 → range ι ∈ 𝓝 q)
    (hin : ∀ x, ‖(ι (U.inEnd x)).2 - EuclideanSpace.single 0 (-(1 / 2))‖ < 1 / 8 ∨
      ‖(ι (U.inEnd x)).2 - EuclideanSpace.single 0 (1 / 2)‖ < 1 / 8)
    (hout : ∀ y, ‖(ι (U.outEnd y)).2‖ = 1) :
    ∃ (V : BordismB M (Y.sum Y)) (P : BordismB (Y.sum Y) N)
      (κ : V.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (η : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      (Hom.mk V).comp (Hom.mk P) = Hom.mk U ∧
        IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) V κ ∧
        IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) P η ∧
        range κ = range ι ∩ univ ×ˢ (closedBall (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
          closedBall (EuclideanSpace.single 0 (1 / 2)) (1 / 4)) ∧
        range η = range ι \ univ ×ˢ (ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
          ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4)) ∧
        (∀ y, κ (V.outEnd y) = η (P.inEnd y)) ∧
        (∀ y, η (P.inEnd (Sum.inl y)) = ((e y).1, EuclideanSpace.single 0 (-(1 / 2)) +
          (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
        (∀ y, η (P.inEnd (Sum.inr y)) = ((e y).1, EuclideanSpace.single 0 (1 / 2) +
          (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
        (∀ x, κ (V.inEnd x) = ι (U.inEnd x)) ∧ ∀ y, η (P.outEnd y) = ι (U.outEnd y) := by
  have hcol := isRadialCollar_sphereBand he
  set β : ℝ × Y.carrier → SpherePlane := sphereBand e ∘ Prod.map (fun t : ℝ => 1 + 1 * t) id with hβ
  have ha₁ : |(-(1 / 2) : ℝ)| = 1 / 2 := by rw [abs_neg, abs_of_pos (by norm_num)]
  have ha₂ : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have hlev : ∀ a, IsTubeLevel ((Manifold.sphereOrientation 2).prod
      (Manifold.Orientation.euclidean 2)) (fibreScale (hole a) (1 / 4) ∘ β)
      (tubeLevel (fibreScale (hole a) (1 / 4)) fun q => ‖q.2‖) := fun a =>
    isTubeLevel_tubeLevel hcol (fun q => (fibreScale_spec (by norm_num) q).1)
      (injective_fibreScale (by norm_num))
      (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun q =>
        (fibreScale_spec (by norm_num) q).2)
  have hval : ∀ a x, tubeLevel (fibreScale (hole a) (1 / 4)) (fun q => ‖q.2‖) x =
      min (4 * ‖x.2 - hole a‖ - 1) 1 := fun a x => by
    rw [tubeLevel_fibreScale (by norm_num)]
    norm_num
  have hg := (hlev (-(1 / 2))).add (hlev (1 / 2)) fun x => by
    rw [hval, hval]
    rcases le_total (1 / 2) ‖x.2 - hole (-(1 / 2))‖ with h | h
    · exact Or.inl (min_eq_right (by linarith))
    · exact Or.inr (min_eq_right (by linarith [one_le_norm_sub_hole_add x.2]))
  have hband : ∀ a, |a| = 1 / 2 → ∀ t (y : Y.carrier), |t| < 1 / 2 →
      range ι ∈ 𝓝 (fibreScale (hole a) (1 / 4) (β (t, y))) := fun a ha t y ht => by
    have h1 : ‖(fibreScale (hole a) (1 / 4) (β (t, y))).2 - hole a‖ = (1 + t) / 4 := by
      have h2 := hcol.eq (t, y) ht
      dsimp only at h2
      show ‖hole a + (1 / 4 : ℝ) • (β (t, y)).2 - hole a‖ = _
      rw [add_sub_cancel_left, norm_smul, h2, Real.norm_of_nonneg (by norm_num)]
      ring
    exact hr a _ ha (by rw [h1]; linarith [(abs_lt.1 ht).1]) (by rw [h1]; linarith [(abs_lt.1 ht).2])
  obtain ⟨V, P, κ, η, hVP, hV, hP, hVr, hPr, hVo, hPi, hVi, hPo⟩ := hU.exists_cut_tubeLevel hg
    (by
      rintro ⟨t, y | y⟩ ht
      · exact hband _ ha₁ t y ht
      · exact hband _ ha₂ t y ht)
    (fun x => by
      have h1 := min_le_right (4 * ‖(ι (U.inEnd x)).2 - hole (-(1 / 2))‖ - 1) 1
      have h2 := min_le_right (4 * ‖(ι (U.inEnd x)).2 - hole (1 / 2)‖ - 1) 1
      have h3 := min_le_left (4 * ‖(ι (U.inEnd x)).2 - hole (-(1 / 2))‖ - 1) 1
      have h4 := min_le_left (4 * ‖(ι (U.inEnd x)).2 - hole (1 / 2)‖ - 1) 1
      rw [hval, hval]
      rcases hin x with h | h <;> linarith)
    (fun y => by
      have h2 : ∀ a, |a| = 1 / 2 → 1 / 2 ≤ ‖(ι (U.outEnd y)).2 - hole a‖ := fun a ha => by
        have := norm_sub_norm_le (ι (U.outEnd y)).2 (hole a)
        rw [hout, PiLp.norm_single 2 (fun _ : Fin 2 => ℝ), Real.norm_eq_abs, ha] at this
        linarith
      rw [hval, hval, min_eq_right (by linarith [h2 _ ha₁]), min_eq_right (by linarith [h2 _ ha₂])]
      norm_num)
  have hend : ∀ a y, fibreScale (hole a) (1 / 4) (β (0, y)) =
      ((e y).1, hole a + (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) :=
    fun a y => by simp [hβ, fibreScale, sphereBand]
  refine ⟨V, P, κ, η, hVP, hV, hP, hVr.trans ?_, hPr.trans ?_,
    fun y => (hVo y).trans (hPi y).symm, fun y => (hPi _).trans (hend _ y),
    fun y => (hPi _).trans (hend _ y), hVi, hPo⟩
  · ext x
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_ofPred_eq, hval, mem_union,
      mem_closedBall, dist_eq_norm]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hn
      obtain ⟨h1, h2⟩ := not_or.1 hn
      rw [not_le] at h1 h2
      rcases le_total (1 / 2) ‖x.2 - hole (-(1 / 2))‖ with h' | h'
      · rw [min_eq_right (by linarith : (1 : ℝ) ≤ 4 * ‖x.2 - hole (-(1 / 2))‖ - 1)] at h
        have := lt_min (by linarith : (0 : ℝ) < 4 * ‖x.2 - hole (1 / 2)‖ - 1) zero_lt_one
        linarith
      · rw [min_eq_right (by linarith [one_le_norm_sub_hole_add x.2] :
          (1 : ℝ) ≤ 4 * ‖x.2 - hole (1 / 2)‖ - 1)] at h
        have := lt_min (by linarith : (0 : ℝ) < 4 * ‖x.2 - hole (-(1 / 2))‖ - 1) zero_lt_one
        linarith
    · have h1 := min_le_right (4 * ‖x.2 - hole (-(1 / 2))‖ - 1) 1
      have h2 := min_le_right (4 * ‖x.2 - hole (1 / 2)‖ - 1) 1
      have h3 := min_le_left (4 * ‖x.2 - hole (-(1 / 2))‖ - 1) 1
      have h4 := min_le_left (4 * ‖x.2 - hole (1 / 2)‖ - 1) 1
      rcases h with h | h <;> linarith
  · ext x
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_ofPred_eq, hval, Set.mem_sdiff,
      mem_union, mem_ball, dist_eq_norm, not_or, not_lt]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := min_le_left (4 * ‖x.2 - hole (-(1 / 2))‖ - 1) 1
      have h2 := min_le_right (4 * ‖x.2 - hole (-(1 / 2))‖ - 1) 1
      have h3 := min_le_left (4 * ‖x.2 - hole (1 / 2)‖ - 1) 1
      have h4 := min_le_right (4 * ‖x.2 - hole (1 / 2)‖ - 1) 1
      exact ⟨by linarith, by linarith⟩
    · rcases le_total (1 / 2) ‖x.2 - hole (-(1 / 2))‖ with h' | h'
      · rw [min_eq_right (by linarith : (1 : ℝ) ≤ 4 * ‖x.2 - hole (-(1 / 2))‖ - 1)]
        have := le_min (by linarith [h.2] : (0 : ℝ) ≤ 4 * ‖x.2 - hole (1 / 2)‖ - 1) zero_le_one
        linarith
      · rw [min_eq_right (by linarith [one_le_norm_sub_hole_add x.2] :
          (1 : ℝ) ≤ 4 * ‖x.2 - hole (1 / 2)‖ - 1)]
        have := le_min (by linarith [h.1] : (0 : ℝ) ≤ 4 * ‖x.2 - hole (-(1 / 2))‖ - 1) zero_le_one
        linarith

/-- **The sphere times the pair of pants is a bordism.**  For every manifold identified with
`S² × S¹` there are a bordism to it from two copies of it and a map which realises that bordism as
the sphere times the disc minus two discs in `S² × ℝ²`, carrying the three ends to the three
boundary components. -/
theorem exists_spherePants
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    ∃ (P : BordismB (Y.sum Y) Y)
      (ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) P ι ∧
        range ι = univ ×ˢ (closedBall 0 1 \
          (ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
            ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4))) ∧
        (∀ y, ι (P.inEnd (Sum.inl y)) = ((e y).1, EuclideanSpace.single 0 (-(1 / 2)) +
          (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
        (∀ y, ι (P.inEnd (Sum.inr y)) = ((e y).1, EuclideanSpace.single 0 (1 / 2) +
          (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
        ∀ y, ι (P.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) := by
  obtain ⟨W, ι, hW, hr, hout⟩ := exists_sphereDisc he
  obtain ⟨-, P, -, η, -, -, hP, -, hPr, -, hPl, hPl', -, hPo⟩ := hW.exists_cut_pants he
    (fun a q ha _ hq => by
      rw [hr]
      refine mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, ?_⟩)
        (prod_mono subset_rfl ball_subset_closedBall)
      have h := norm_add_le (q.2 - hole a) (hole a)
      rw [sub_add_cancel, PiLp.norm_single 2 (fun _ : Fin 2 => ℝ), Real.norm_eq_abs, ha] at h
      rw [mem_ball_zero_iff]
      linarith)
    (fun x => isEmptyElim x) (fun y => by rw [hout]; exact norm_circleVector _)
  refine ⟨P, η, hP, ?_, hPl, hPl', fun y => (hPo y).trans (hout y)⟩
  rw [hPr, hr]
  ext x
  simp

end BordismB
