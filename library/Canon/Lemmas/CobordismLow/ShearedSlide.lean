import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.Shear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Slides in height behind a curve

Let `U` be, beyond a curve `t = c s` of the plane of heights and times, a framed surface `A`
moved in time by `c`, with the frame slid with a coefficient `μ`, and let `U'` be such a surface
for `A'` and `μ'` which agrees with `U` before the curve. If a diffeomorphism of the plane that
keeps the time carries `A` rigidly to `A'`, then `U` and `U'` are equivalent.

## Main results

* `CobordismLow.FramedSurface.isEquivalent_of_shearedSlide`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- The linear map adding `κ` times the height component of a vector to its time component, as a
`timeLinear`. -/
def tilt (κ : ℝ) : SurfaceSpace →L[ℝ] SurfaceSpace := timeLinear κ 1

/-- `tilt κ` changes the time component alone. -/
theorem tilt_apply (κ : ℝ) (v : SurfaceSpace) :
    tilt κ v = (v.1, (v.2.1 + κ * v.1, v.2.2)) := by
  simp [tilt, timeLinear_apply, add_comm]

/-- Tilts compose by adding their coefficients. -/
theorem tilt_tilt (κ κ' : ℝ) (v : SurfaceSpace) : tilt κ (tilt κ' v) = tilt (κ + κ') v := by
  simp [tilt_apply]
  ring

/-- The tilt by zero is the identity. -/
theorem tilt_zero (v : SurfaceSpace) : tilt 0 v = v := by simp [tilt_apply]

/-- A tilt is injective. -/
theorem tilt_injective (κ : ℝ) : Function.Injective (tilt κ) :=
  Function.LeftInverse.injective (g := tilt (-κ)) fun v ↦ by simp [tilt_tilt, tilt_zero]

/-- A tilt depends affinely on its coefficient. -/
theorem tilt_affine (r κ κ' : ℝ) (v : SurfaceSpace) :
    tilt ((1 - r) * κ + r * κ') v = (1 - r) • tilt κ v + r • tilt κ' v := by
  simp only [tilt_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_smul]
  ext <;> simp <;> ring

/-- The linear map multiplying the height component by `α` and adding `β` times the time
component to it: the differential of a slide in height. -/
def squash (α β : ℝ) : SurfaceSpace →L[ℝ] SurfaceSpace :=
  ContinuousLinearMap.id ℝ SurfaceSpace +
    ((α - 1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient) +
      β • (ContinuousLinearMap.fst ℝ ℝ Ambient).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).smulRight (1, ((0 : ℝ), (0 : Ambient)))

/-- `squash α β` changes the height component alone. -/
theorem squash_apply (α β : ℝ) (v : SurfaceSpace) :
    squash α β v = (α * v.1 + β * v.2.1, v.2) := by
  ext
  · simp [squash]
    ring
  all_goals simp [squash]

/-- The identity is the trivial squash. -/
theorem squash_one_zero (v : SurfaceSpace) : squash 1 0 v = v := by simp [squash_apply]

/-- A squash that keeps the order of heights is injective. -/
theorem squash_injective {α : ℝ} (hα : α ≠ 0) (β : ℝ) : Function.Injective (squash α β) := by
  intro v w h
  simp only [squash_apply, Prod.ext_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext (mul_left_cancel₀ hα ?_) (Prod.ext h2 h3)
  rw [h2] at h1
  linarith

/-- A squash depends affinely on its coefficients. -/
theorem squash_affine (r α β : ℝ) (v : SurfaceSpace) :
    squash (r + (1 - r) * α) ((1 - r) * β) v = (1 - r) • squash α β v + r • v := by
  refine Prod.ext ?_ ?_
  · simp [squash_apply]
    ring
  · simp only [squash_apply, Prod.snd_add, Prod.smul_snd]
    rw [← add_smul, sub_add_cancel, one_smul]

/-- A tilted vector is smooth in the coefficient and the vector together. -/
theorem contDiff_tilt : ContDiff ℝ ∞ fun z : ℝ × SurfaceSpace ↦ tilt z.1 z.2 := by
  simp only [tilt_apply]
  exact contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.add
    (contDiff_fst.mul contDiff_snd.fst)).prodMk contDiff_snd.snd.snd)

/-- A squashed vector is smooth in the coefficients and the vector together. -/
theorem contDiff_squash : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × SurfaceSpace ↦ squash z.1.1 z.1.2 z.2 := by
  simp only [squash_apply]
  exact ((contDiff_fst.fst.mul contDiff_snd.fst).add
    (contDiff_fst.snd.mul contDiff_snd.snd.fst)).prodMk contDiff_snd.snd

/-- The differential of `unshear c` is a tilt. -/
theorem hasFDerivAt_unshear {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (q : SurfaceSpace) :
    HasFDerivAt (unshear c) (tilt (-deriv c q.1)) q := by
  have hcq := ((hc.differentiable (by simp) q.1).hasDerivAt).comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × Ambient))
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    (((hasFDerivAt_fst.comp q hasFDerivAt_snd).sub hcq).prodMk
      (hasFDerivAt_snd.comp q hasFDerivAt_snd))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [tilt_apply, sub_eq_add_neg]

/-- `unshear c` is smooth for smooth `c`. -/
theorem contDiff_unshear {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (unshear c) :=
  contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).sub (hc.comp contDiff_fst)).prodMk
    (contDiff_snd.comp contDiff_snd))

/-- Sliding by `c` and back. -/
theorem unshear_neg_unshear (c : ℝ → ℝ) (q : SurfaceSpace) :
    unshear (fun s ↦ -c s) (unshear c q) = q := by
  simp [unshear]

/-- Sliding back by `c` and forth. -/
theorem unshear_unshear_neg (c : ℝ → ℝ) (q : SurfaceSpace) :
    unshear c (unshear (fun s ↦ -c s) q) = q := by
  simp [unshear]

/-- The frame slid by a profile, written with tilts. -/
theorem shearFrame_eq_tilt (A : FramedSurface) (c μ : ℝ → ℝ) (q : SurfaceSpace) (i : Fin 2) :
    A.shearFrame c μ q i = tilt (μ (q.2.1 - c q.1) * deriv c q.1) (A.frame (unshear c q) i) :=
  shearFrame_eq_timeLinear A c μ q i

/-- A plane map that keeps the time, applied to heights and times. -/
def heightMap (θ : ℝ × ℝ → ℝ × ℝ) (q : SurfaceSpace) : SurfaceSpace := ((θ (q.1, q.2.1)).1, q.2)

/-- A map of heights and times is smooth if the plane map is. -/
theorem contDiff_heightMap {θ : ℝ × ℝ → ℝ × ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (heightMap θ) :=
  (contDiff_fst.comp (hθ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))).prodMk
    contDiff_snd

/-- The differential of a map of heights and times is a squash. -/
theorem hasFDerivAt_heightMap {θ : ℝ × ℝ → ℝ × ℝ} (hθ : ContDiff ℝ ∞ θ) (q : SurfaceSpace) :
    HasFDerivAt (heightMap θ) (squash (fderiv ℝ θ (q.1, q.2.1) (1, 0)).1
      (fderiv ℝ θ (q.1, q.2.1) (0, 1)).1) q := by
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    (hasFDerivAt_fst.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
  have h := (hasFDerivAt_fst.comp q
    ((hθ.differentiable (by simp) (q.1, q.2.1)).hasFDerivAt.comp q hx)).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hlin : (v.1, v.2.1) = v.1 • ((1, 0) : ℝ × ℝ) + v.2.1 • (0, 1) := by simp
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hlin, map_add, map_smul, map_smul, squash_apply]
  simp [mul_comm]

/-- A map of heights and times and that of the inverse plane map are mutually inverse. -/
theorem heightMap_leftInverse {θ θ' : ℝ × ℝ → ℝ × ℝ} (h : Function.LeftInverse θ' θ)
    (hsnd : ∀ x, (θ x).2 = x.2) : Function.LeftInverse (heightMap θ') (heightMap θ) := fun q ↦ by
  have : ((θ (q.1, q.2.1)).1, q.2.1) = θ (q.1, q.2.1) := Prod.ext rfl (hsnd (q.1, q.2.1)).symm
  simp [heightMap, this, h (q.1, q.2.1)]

end FramedSurface

/-- A smooth map that carries a set into another near a point carries the tangent vectors there
to tangent vectors. -/
theorem mem_span_tangentConeAt_of_eventually_mapsTo {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {f' : V →L[ℝ] W}
    {p : V} {S : Set V} {T : Set W} (hf : HasFDerivAt f f' p) (h : ∀ᶠ q in 𝓝[S] p, f q ∈ T)
    {v : V} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    f' v ∈ Submodule.span ℝ (tangentConeAt ℝ T (f p)) := by
  obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  have hcone : tangentConeAt ℝ S p = tangentConeAt ℝ (O ∩ S) p :=
    tangentConeAt_eq_of_eventually (mem_of_superset hO fun q hq ↦ ⟨fun hS ↦ ⟨hq, hS⟩, And.right⟩)
  rw [hcone] at hv
  exact mapsTo_span_tangentConeAt hf.hasFDerivWithinAt hO' hv

namespace FramedSurface

/-- The map of surfaces that a slide `θ` of the plane gives behind the curve `t = c s`: slide back
by `c`, apply `θ`, slide forth by `c`. -/
def slideMap (θ : ℝ × ℝ → ℝ × ℝ) (c : ℝ → ℝ) (p : SurfaceSpace) : SurfaceSpace :=
  unshear (fun s ↦ -c s) (heightMap θ (unshear c p))

/-- The coefficient `(1 - r + r * μ) * c'` of a tilt on the way from the differential of the
sliding to the straightened one. -/
def tiltCoeff (c μ : ℝ → ℝ) (r : ℝ) (p : SurfaceSpace) : ℝ :=
  ((1 - r) + r * μ (p.2.1 - c p.1)) * deriv c p.1

/-- The linear map at `p` at stage `r` of the isotopy of framings belonging to a slide: at stage
`0` the differential of `slideMap θ c`, at stage `1` the change between straightened frames. -/
def slideFrame (θ : ℝ × ℝ → ℝ × ℝ) (c μ μ' : ℝ → ℝ) (r : ℝ) (p : SurfaceSpace) :
    SurfaceSpace →L[ℝ] SurfaceSpace :=
  (tilt (tiltCoeff c μ' r (slideMap θ c p))).comp
    ((squash (r + (1 - r) * (fderiv ℝ θ (p.1, p.2.1 - c p.1) (1, 0)).1)
      ((1 - r) * (fderiv ℝ θ (p.1, p.2.1 - c p.1) (0, 1)).1)).comp
        (tilt (-tiltCoeff c μ r p)))

/-- `slideFrame`, unfolded at a vector. -/
theorem slideFrame_apply (θ : ℝ × ℝ → ℝ × ℝ) (c μ μ' : ℝ → ℝ) (r : ℝ) (p v : SurfaceSpace) :
    slideFrame θ c μ μ' r p v = tilt (tiltCoeff c μ' r (slideMap θ c p))
      (squash (r + (1 - r) * (fderiv ℝ θ (p.1, p.2.1 - c p.1) (1, 0)).1)
        ((1 - r) * (fderiv ℝ θ (p.1, p.2.1 - c p.1) (0, 1)).1)
          (tilt (-tiltCoeff c μ r p) v)) :=
  rfl

variable {θ θ' : ℝ × ℝ → ℝ × ℝ} {c μ μ' : ℝ → ℝ}

/-- A slide map keeps the time counted from the curve. -/
theorem time_slideMap (θ : ℝ × ℝ → ℝ × ℝ) (c : ℝ → ℝ) (p : SurfaceSpace) :
    (slideMap θ c p).2.1 - c (slideMap θ c p).1 = p.2.1 - c p.1 := by
  simp [slideMap, unshear, heightMap]

/-- Sliding back a slide map gives the map of heights and times. -/
theorem unshear_slideMap (θ : ℝ × ℝ → ℝ × ℝ) (c : ℝ → ℝ) (p : SurfaceSpace) :
    unshear c (slideMap θ c p) = heightMap θ (unshear c p) :=
  unshear_unshear_neg c _

/-- Slide maps of inverse slides are inverse. -/
theorem slideMap_leftInverse (h : Function.LeftInverse θ' θ) (hsnd : ∀ x, (θ x).2 = x.2)
    (c : ℝ → ℝ) : Function.LeftInverse (slideMap θ' c) (slideMap θ c) := fun p ↦ by
  rw [slideMap, unshear_slideMap, heightMap_leftInverse h hsnd, unshear_neg_unshear]

/-- A slide map is smooth. -/
theorem contDiff_slideMap (hθ : ContDiff ℝ ∞ θ) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (slideMap θ c) :=
  (contDiff_unshear hc.neg).comp ((contDiff_heightMap hθ).comp (contDiff_unshear hc))

/-- The differential of a slide map is stage `0` of the isotopy. -/
theorem hasFDerivAt_slideMap (hθ : ContDiff ℝ ∞ θ) (hc : ContDiff ℝ ∞ c) (p : SurfaceSpace) :
    HasFDerivAt (slideMap θ c) (slideFrame θ c μ μ' 0 p) p := by
  have h := (hasFDerivAt_unshear hc.neg (heightMap θ (unshear c p))).comp p
    ((hasFDerivAt_heightMap hθ (unshear c p)).comp p (hasFDerivAt_unshear hc p))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hd : deriv (fun s ↦ -c s) (heightMap θ (unshear c p)).1 =
      -deriv c (slideMap θ c p).1 := deriv.neg
  simp only [slideFrame_apply, tiltCoeff, ContinuousLinearMap.comp_apply, hd, neg_neg]
  simp [unshear]

/-- Where the slide is the identity, so is the slide map, and stage `r` of the isotopy is a
tilt. -/
theorem slideMap_eq_self (p : SurfaceSpace)
    (h : ∀ᶠ x in 𝓝 (p.1, p.2.1 - c p.1), θ x = x) :
    slideMap θ c p = p ∧ ∀ μ μ' r v, slideFrame θ c μ μ' r p v =
      tilt (tiltCoeff c μ' r p - tiltCoeff c μ r p) v := by
  have hD : fderiv ℝ θ (p.1, p.2.1 - c p.1) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ((hasFDerivAt_id _).congr_of_eventuallyEq h).fderiv
  have hfix : slideMap θ c p = p := by
    simp [slideMap, unshear, heightMap, h.self_of_nhds]
  refine ⟨hfix, fun μ μ' r v ↦ ?_⟩
  rw [slideFrame_apply, hfix, hD]
  simp only [ContinuousLinearMap.coe_id', id_eq]
  rw [show r + (1 - r) * (1 : ℝ) = 1 by ring, mul_zero, squash_one_zero, tilt_tilt,
    sub_eq_add_neg]

/-- The stages between `0` and `1` are injective. -/
theorem slideFrame_injective (μ μ' : ℝ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (p : SurfaceSpace)
    (hα : 0 < (fderiv ℝ θ (p.1, p.2.1 - c p.1) (1, 0)).1) :
    Function.Injective (slideFrame θ c μ μ' r p) := by
  refine (tilt_injective _).comp ((squash_injective ?_ _).comp (tilt_injective _))
  rcases hr0.lt_or_eq with h | h
  · have := mul_nonneg (sub_nonneg.2 hr1) hα.le
    linarith
  · subst h
    linarith

/-- The derivative of a smooth function of the height and its slid time is smooth. -/
theorem contDiff_tiltCoeff (hc : ContDiff ℝ ∞ c) (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ fun z : ℝ × SurfaceSpace ↦ tiltCoeff c μ z.1 z.2 :=
  ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hμ.comp
    (contDiff_snd.snd.fst.sub (hc.comp contDiff_snd.fst))))).mul
      ((contDiff_infty_iff_deriv.1 hc).2.comp contDiff_snd.fst)

/-- The stages of the isotopy are smooth in stage, point and vector together. -/
theorem contDiff_slideFrame (hθ : ContDiff ℝ ∞ θ) (hc : ContDiff ℝ ∞ c) (hμ : ContDiff ℝ ∞ μ)
    (hμ' : ContDiff ℝ ∞ μ') :
    ContDiff ℝ ∞ fun z : (ℝ × SurfaceSpace) × SurfaceSpace ↦
      slideFrame θ c μ μ' z.1.1 z.1.2 z.2 := by
  have hD : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun z : (ℝ × SurfaceSpace) × SurfaceSpace ↦
      (fderiv ℝ θ (z.1.2.1, z.1.2.2.1 - c z.1.2.1) v).1 := fun v ↦
    contDiff_fst.comp (((hθ.fderiv_right (by simp)).comp (contDiff_fst.snd.fst.prodMk
      (contDiff_fst.snd.snd.fst.sub (hc.comp contDiff_fst.snd.fst)))).clm_apply contDiff_const)
  have h₁ : ContDiff ℝ ∞ fun z : (ℝ × SurfaceSpace) × SurfaceSpace ↦
      -tiltCoeff c μ z.1.1 z.1.2 := ((contDiff_tiltCoeff hc hμ).comp contDiff_fst).neg
  have h₃ : ContDiff ℝ ∞ fun z : (ℝ × SurfaceSpace) × SurfaceSpace ↦
      tiltCoeff c μ' z.1.1 (slideMap θ c z.1.2) :=
    (contDiff_tiltCoeff hc hμ').comp
      (contDiff_fst.fst.prodMk ((contDiff_slideMap hθ hc).comp contDiff_fst.snd))
  have hr : ContDiff ℝ ∞ fun z : (ℝ × SurfaceSpace) × SurfaceSpace ↦ z.1.1 := contDiff_fst.fst
  have h₂ : ContDiff ℝ ∞ fun z : (ℝ × SurfaceSpace) × SurfaceSpace ↦
      ((z.1.1 + (1 - z.1.1) * (fderiv ℝ θ (z.1.2.1, z.1.2.2.1 - c z.1.2.1) (1, 0)).1,
        (1 - z.1.1) * (fderiv ℝ θ (z.1.2.1, z.1.2.2.1 - c z.1.2.1) (0, 1)).1) : ℝ × ℝ) :=
    (hr.add ((contDiff_const.sub hr).mul (hD (1, 0)))).prodMk
      ((contDiff_const.sub hr).mul (hD (0, 1)))
  have h₄ := contDiff_tilt.comp (h₁.prodMk (contDiff_snd (𝕜 := ℝ) (E := ℝ × SurfaceSpace)
    (F := SurfaceSpace)))
  have h₅ := contDiff_tilt.comp (h₃.prodMk (contDiff_squash.comp (h₂.prodMk h₄)))
  simpa only [slideFrame_apply, Function.comp_def] using h₅

/-- Beyond the curve, the stages of the isotopy carry tangent vectors of the first surface to
tangent vectors of the second. -/
theorem slideFrame_mem_span {U U' A A' : FramedSurface} {η : ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : ContDiff ℝ ∞ c)
    (hA : ∀ q, -η < q.2.1 → ((heightMap θ q ∈ A'.carrier ↔ q ∈ A.carrier) ∧
      A'.frame (heightMap θ q) = A.frame q))
    (hU : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ U.carrier ↔ unshear c q ∈ A.carrier) ∧ U.frame q = A.shearFrame c μ q)
    (hU' : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ U'.carrier ↔ unshear c q ∈ A'.carrier) ∧ U'.frame q = A'.shearFrame c μ' q)
    {p : SurfaceSpace} (hp : p ∈ U.carrier) (hpη : -η < p.2.1 - c p.1) (r : ℝ) (i : Fin 2) :
    slideFrame θ c μ μ' r p (U.frame p i) ∈
      Submodule.span ℝ (tangentConeAt ℝ U'.carrier (slideMap θ c p)) := by
  set x := unshear c p with hx
  set q := slideMap θ c p with hq
  have hpR : p ∈ rightOfCurve fun s ↦ c s - η := show c p.1 - η < p.2.1 by linarith
  have hqR : q ∈ rightOfCurve fun s ↦ c s - η :=
    show c q.1 - η < q.2.1 by linarith [time_slideMap θ c p]
  have hxr : -η < x.2.1 := hpη
  have hxA : x ∈ A.carrier := (hU p hpR).1.1 hp
  have hxA' : heightMap θ x ∈ A'.carrier := (hA x hxr).1.2 hxA
  have hqU : q ∈ U'.carrier := (hU' q hqR).1.2 (by rwa [hq, unshear_slideMap])
  set TA := Submodule.span ℝ (tangentConeAt ℝ A.carrier x)
  set TA' := Submodule.span ℝ (tangentConeAt ℝ A'.carrier (heightMap θ x))
  set TU' := Submodule.span ℝ (tangentConeAt ℝ U'.carrier q)
  have hspan : TA' = Submodule.span ℝ (range (A.frame x)) := by
    rw [← (hA x hxr).2]
    exact ((A'.isTangentFrame _ hxA').span_eq A'.isSubmanifold).symm
  have hTA : TA = Submodule.span ℝ (range (A.frame x)) :=
    ((A.isTangentFrame x hxA).span_eq A.isSubmanifold).symm
  -- the three differentials
  have hd₁ : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ U.carrier p),
      tilt (-deriv c p.1) v ∈ TA := fun v hv ↦
    mem_span_tangentConeAt_of_eventually_mapsTo (hasFDerivAt_unshear hc p) (by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_rightOfCurve
        (hc.continuous.sub continuous_const)).mem_nhds hpR), self_mem_nhdsWithin] with z hz hzU
      exact (hU z hz).1.1 hzU) hv
  have hd₂ : ∀ v ∈ TA, squash (fderiv ℝ θ (x.1, x.2.1) (1, 0)).1
      (fderiv ℝ θ (x.1, x.2.1) (0, 1)).1 v ∈ TA' := fun v hv ↦
    mem_span_tangentConeAt_of_eventually_mapsTo (hasFDerivAt_heightMap hθ x) (by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_rightOfCurve
        (c := fun _ ↦ -η) continuous_const).mem_nhds hxr), self_mem_nhdsWithin] with z hz hzA
      exact (hA z hz).1.2 hzA) hv
  have hd₃ : ∀ v ∈ TA', tilt (deriv c q.1) v ∈ TU' := by
    intro v hv
    have h := mem_span_tangentConeAt_of_eventually_mapsTo (T := U'.carrier)
      (hasFDerivAt_unshear hc.neg (heightMap θ x)) (by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_rightOfCurve
        (c := fun _ ↦ -η) continuous_const).mem_nhds
          (show -η < (heightMap θ x).2.1 from hxr)), self_mem_nhdsWithin] with z hz hzA
      refine (hU' _ ?_).1.2 (by rwa [unshear_unshear_neg])
      simp only [rightOfCurve, unshear, mem_ofPred_eq] at hz ⊢
      linarith) hv
    have hd : deriv (fun s ↦ -c s) (heightMap θ x).1 = -deriv c q.1 := deriv.neg
    rw [hd, neg_neg] at h
    exact h
  have hfA : A.frame x i ∈ TA := (A.isTangentFrame x hxA).2.2 i
  have hUp : U.frame p i = tilt (μ x.2.1 * deriv c p.1) (A.frame x i) := by
    rw [(hU p hpR).2, shearFrame_eq_tilt]
    rfl
  have hy₁ : tilt (-tiltCoeff c μ r p) (U.frame p i) ∈ TA := by
    have e : -tiltCoeff c μ r p + μ x.2.1 * deriv c p.1 =
        (1 - r) * (-deriv c p.1 + μ x.2.1 * deriv c p.1) + r * 0 := by
      simp only [tiltCoeff, hx, unshear]
      ring
    rw [hUp, tilt_tilt, e, tilt_affine, ← tilt_tilt, ← hUp, tilt_zero]
    exact TA.add_mem (TA.smul_mem _ (hd₁ _ ((U.isTangentFrame p hp).2.2 i))) (TA.smul_mem _ hfA)
  rw [slideFrame_apply]
  set y := tilt (-tiltCoeff c μ r p) (U.frame p i)
  have hy₂ : squash (r + (1 - r) * (fderiv ℝ θ (p.1, p.2.1 - c p.1) (1, 0)).1)
      ((1 - r) * (fderiv ℝ θ (p.1, p.2.1 - c p.1) (0, 1)).1) y ∈ TA' := by
    rw [squash_affine]
    exact TA'.add_mem (TA'.smul_mem _ (hd₂ _ hy₁)) (TA'.smul_mem _ (hspan ▸ hTA ▸ hy₁))
  have hlast : ∀ w ∈ TA', tilt (μ' x.2.1 * deriv c q.1) w ∈ TU' := by
    intro w hw
    rw [hspan] at hw
    refine (Submodule.map_span_le (tilt (μ' x.2.1 * deriv c q.1) :
      SurfaceSpace →ₗ[ℝ] SurfaceSpace) _ _).2 ?_ ⟨w, hw, rfl⟩
    rintro _ ⟨j, rfl⟩
    have h := (U'.isTangentFrame q hqU).2.2 j
    rw [(hU' q hqR).2, shearFrame_eq_tilt, hq, unshear_slideMap, time_slideMap,
      (hA x hxr).2] at h
    exact h
  have e : tiltCoeff c μ' r q = (1 - r) * deriv c q.1 + r * (μ' x.2.1 * deriv c q.1) := by
    simp only [tiltCoeff, hq, time_slideMap, hx, unshear]
    ring
  rw [e, tilt_affine]
  exact TU'.add_mem (TU'.smul_mem _ (hd₃ _ hy₂)) (TU'.smul_mem _ (hlast _ hy₂))

/-- Let `U` and `U'` be, beyond the curve `t = c s - η`, the surfaces `A` and `A'` slid by `c`,
with straightening coefficients `μ` and `μ'` which vanish before the time `η`, and let `U` and
`U'` agree before the curve `t = c s + η` and outside a compact part of the plane. If a
diffeomorphism of the plane that keeps the time, fixes the times before `η` and the outside of a
compact set and increases in the height carries `A` rigidly to `A'` after the time `-η`, then `U`
and `U'` are equivalent. -/
theorem isEquivalent_of_shearedSlide {U U' A A' : FramedSurface} {η : ℝ}
    {K K₀ : Set (ℝ × ℝ)} (hη : 0 < η) (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ContDiff ℝ ∞ θ.symm) (hsnd : ∀ x, (θ x).2 = x.2)
    (hpos : ∀ x, 0 < (fderiv ℝ θ.symm x (1, 0)).1) (hfix : ∀ x, x.2 < η → θ x = x)
    (hK : IsCompact K) (hKfix : ∀ x ∉ K, θ x = x)
    (hA : ∀ q, -η < q.2.1 → ((heightMap θ q ∈ A'.carrier ↔ q ∈ A.carrier) ∧
      A'.frame (heightMap θ q) = A.frame q))
    (hc : ContDiff ℝ ∞ c) (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ r < η, μ r = 0)
    (hμ' : ContDiff ℝ ∞ μ') (hμ'0 : ∀ r < η, μ' r = 0)
    (hleft : AgreeOn (leftOfCurve fun s ↦ c s + η) U U')
    (hU : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ U.carrier ↔ unshear c q ∈ A.carrier) ∧ U.frame q = A.shearFrame c μ q)
    (hU' : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ U'.carrier ↔ unshear c q ∈ A'.carrier) ∧ U'.frame q = A'.shearFrame c μ' q)
    (hK₀ : IsCompact K₀) (hout : AgreeOn (heightTime ⁻¹' K₀ᶜ) U U') :
    IsEquivalent U U' := by
  set f := slideMap θ c
  set g := slideMap θ.symm c
  have hsnd' : ∀ x, (θ.symm x).2 = x.2 := fun x ↦ by
    conv_rhs => rw [← θ.apply_symm_apply x, hsnd]
  have hgf : ∀ p, g (f p) = p := slideMap_leftInverse θ.symm_apply_apply hsnd c
  have hfg : ∀ q, f (g q) = q := slideMap_leftInverse θ.apply_symm_apply hsnd' c
  have hr : ∀ p, (f p).2.1 - c (f p).1 = p.2.1 - c p.1 := time_slideMap θ c
  have hright : ∀ {q : SurfaceSpace}, -η < q.2.1 - c q.1 →
      q ∈ rightOfCurve fun s ↦ c s - η := fun {q} hq ↦ show c q.1 - η < q.2.1 by linarith
  have hnear : ∀ q : SurfaceSpace, q.2.1 - c q.1 < η →
      q ∈ leftOfCurve fun s ↦ c s + η := fun q hq ↦ show q.2.1 < c q.1 + η by linarith
  -- before the curve nothing moves
  have hbefore : ∀ p : SurfaceSpace, p.2.1 - c p.1 < η →
      f p = p ∧ ∀ r v, slideFrame θ c μ μ' r p v = v := by
    intro p hp
    obtain ⟨h1, h2⟩ := slideMap_eq_self (θ := θ) p (mem_of_superset
      ((isOpen_lt continuous_snd continuous_const).mem_nhds hp) fun x hx ↦ hfix x hx)
    refine ⟨h1, fun r v ↦ ?_⟩
    rw [h2, tiltCoeff, tiltCoeff, hμ0 _ hp, hμ'0 _ hp, sub_self, tilt_zero]
  have hmem : ∀ p, f p ∈ U'.carrier ↔ p ∈ U.carrier := by
    intro p
    rcases lt_or_ge (p.2.1 - c p.1) η with h | h
    · rw [(hbefore p h).1]
      exact (hleft p (hnear p h)).1.symm
    · rw [(hU' _ (hright (by linarith [hr p]))).1, (hU p (hright (by linarith))).1,
        unshear_slideMap]
      exact (hA _ (show -η < p.2.1 - c p.1 by linarith)).1
  have hgU : MapsTo g U'.carrier U.carrier := fun q hq ↦ by rwa [← hmem, hfg]
  set sp : ℝ × ℝ → ℝ × ℝ := fun x ↦ (x.1, x.2 + c x.1) with hsp
  have hspc : Continuous sp := continuous_fst.prodMk
    (continuous_snd.add (hc.continuous.comp continuous_fst))
  have houtside : ∀ p : SurfaceSpace, heightTime p ∉ K₀ ∪ sp '' K →
      ∀ᶠ x in 𝓝 (p.1, p.2.1 - c p.1), θ x = x := by
    intro p hp
    refine mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds fun hx ↦ hp (Or.inr
      ⟨_, hx, ?_⟩)) fun x hx ↦ hKfix x hx
    simp [hsp, heightTime]
  set ρ : ℝ → ℝ := fun τ ↦ max 0 (min 1 τ) with hρ
  have hρ0 : ρ 0 = 0 := by simp [hρ]
  have hρ1 : ρ 1 = 1 := by simp [hρ]
  set H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace :=
    fun τ q i ↦ slideFrame θ c μ μ' (ρ τ) (g q) (U.frame (g q) i) with hH
  have hgd : ContDiff ℝ ∞ g := contDiff_slideMap hθ' hc
  have hsmooth := contDiff_slideFrame hθ hc hμ hμ'
  have hv : ∀ i, ContDiffOn ℝ ∞ (fun q ↦ U.frame (g q) i) U'.carrier := fun i ↦
    (contDiffOn_pi.1 U.contDiffOn_frame i).comp hgd.contDiffOn hgU
  refine ⟨K₀ ∪ sp '' K, hK₀.union (hK.image hspc), f, g,
    ⟨fun p hp ↦ (hmem p).2 hp, hgU, fun p _ ↦ hgf p, fun q _ ↦ hfg q⟩,
    ⟨(contDiff_slideMap hθ hc).contDiffOn, hgd.contDiffOn⟩,
    ⟨fun p _ hp ↦ (slideMap_eq_self p (houtside p hp)).1, fun p _ hp ↦ ?_⟩, H,
    ⟨?_, fun τ ↦ ?_, fun τ q hq ↦ ?_, fun τ q hq hqK ↦ ?_⟩, fun q hq ↦ funext fun i ↦ ?_,
    fun q hq ↦ funext fun i ↦ ?_⟩
  · conv_lhs => rw [← (slideMap_eq_self p (houtside p hp)).1]
    exact hgf p
  · refine continuousOn_pi.2 fun i ↦ ?_
    have hF : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ ((ρ x.1, g x.2), U.frame (g x.2) i))
        (univ ×ˢ U'.carrier) :=
      (((continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst).prodMk
        (hgd.continuous.comp continuous_snd)).continuousOn.prodMk
          ((hv i).continuousOn.comp continuousOn_snd fun z hz ↦ hz.2)
    have hcont := hsmooth.continuous.comp_continuousOn hF
    simpa only [hH, Function.comp_def] using hcont
  · refine contDiffOn_pi.2 fun i ↦ ?_
    have hF : ContDiffOn ℝ ∞ (fun q ↦ ((ρ τ, g q), U.frame (g q) i)) U'.carrier :=
      (contDiffOn_const.prodMk hgd.contDiffOn).prodMk (hv i)
    simpa only [hH, Function.comp_def] using hsmooth.comp_contDiffOn hF
  · have hp := hgU hq
    set p := g q with hpdef
    refine ⟨hq, ?_, fun i ↦ ?_⟩
    · simp only [hH, ← hpdef]
      exact (U.isTangentFrame p hp).2.1.map'
        (slideFrame θ c μ μ' (ρ τ) p : SurfaceSpace →ₗ[ℝ] SurfaceSpace)
        (LinearMap.ker_eq_bot.2 (slideFrame_injective μ μ' (le_max_left _ _)
          (max_le zero_le_one (min_le_left _ _)) p
          (slope_pos_of_symm hθ hθ' hsnd hpos _)))
    · have hfp : f p = q := hfg q
      simp only [hH, ← hpdef]
      rcases lt_or_ge (p.2.1 - c p.1) η with h | h
      · obtain ⟨h1, h2⟩ := hbefore p h
        rw [h2, ← hfp, h1, (hleft p (hnear p h)).2]
        exact (U'.isTangentFrame p ((hleft p (hnear p h)).1.1 hp)).2.2 i
      · rw [← hfp]
        exact slideFrame_mem_span hθ hc hA hU hU' hp (by linarith) _ i
  · have hev := houtside q hqK
    obtain ⟨hf₁, hP⟩ := slideMap_eq_self (θ := θ) q hev
    have hg₁ : g q = q := by
      conv_lhs => rw [← hf₁]
      exact hgf q
    funext i
    have ho := hout q fun h ↦ hqK (Or.inl h)
    simp only [hH, hg₁]
    rcases lt_or_ge (q.2.1 - c q.1) η with h | h
    · rw [(hbefore q h).2, ho.2]
    · have hqR := hright (show -η < q.2.1 - c q.1 by linarith)
      have hAq : A'.frame (unshear c q) = A.frame (unshear c q) := by
        have hθq : heightMap θ (unshear c q) = unshear c q := by
          rw [← unshear_slideMap, hf₁]
        have := (hA (unshear c q) (show -η < q.2.1 - c q.1 by linarith)).2
        rwa [hθq] at this
      set k := (μ' (q.2.1 - c q.1) - μ (q.2.1 - c q.1)) * deriv c q.1 with hk
      have hk' : tilt k (U.frame q i) = U'.frame q i := by
        rw [(hU q hqR).2, (hU' q hqR).2, shearFrame_eq_tilt, shearFrame_eq_tilt, hAq, tilt_tilt, hk]
        ring_nf
      rw [hP, show tiltCoeff c μ' (ρ τ) q - tiltCoeff c μ (ρ τ) q = (1 - ρ τ) * 0 + ρ τ * k by
        simp only [tiltCoeff, hk]; ring, tilt_affine, tilt_zero, hk', ho.2, ← add_smul,
        sub_add_cancel, one_smul]
  · simp only [hH, pushFrame, hρ0]
    rw [fderivWithin_apply_of_mem_span (hasFDerivAt_slideMap hθ hc (g q)).hasFDerivWithinAt
      ((U.isTangentFrame _ (hgU hq)).2.2 i)]
  · simp only [hH, hρ1]
    rcases lt_or_ge (q.2.1 - c q.1) η with h | h
    · obtain ⟨h1, h2⟩ := hbefore q h
      have hg₁ : g q = q := by
        conv_lhs => rw [← h1]
        exact hgf q
      rw [hg₁, h2, (hleft q (hnear q h)).2]
    · set p := g q with hpdef
      have hfp : f p = q := hfg q
      have hrp : q.2.1 - c q.1 = p.2.1 - c p.1 := by rw [← hr p, hfp]
      have hx : unshear c q = heightMap θ (unshear c p) := by
        rw [← hfp]; exact unshear_slideMap θ c p
      have hAf : A'.frame (unshear c q) = A.frame (unshear c p) := by
        rw [hx]
        exact (hA (unshear c p) (show -η < p.2.1 - c p.1 by linarith)).2
      rw [(hU p (hright (by linarith))).2, (hU' q (hright (by linarith))).2, shearFrame_eq_tilt,
        shearFrame_eq_tilt, hAf, slideFrame_apply, show slideMap θ c p = q from hfp]
      simp [tiltCoeff, hrp, tilt_tilt, tilt_zero, squash_one_zero]

end FramedSurface

end CobordismLow
