import Canon.Lemmas.CobordismLow.FrameHomotopy
import Canon.Lemmas.CobordismLow.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Moving framed surfaces in time

A change of time `(s, t) ↦ (s, φ (s, t))` moves a surface in `ℝ × (ℝ × ℓ²)`; its differential has
the form `(a, (b, w)) ↦ (a, (g * a + m * b, w))` with `m > 0`. A time image of a framed surface is
the moved surface with the framing moved by a linear map of that form, which need not be the
differential: this allows framings that stay constant on sheets.

## Main results

* `CobordismLow.FramedSurface.exists_isTimeImage`: time images exist where the time axis is
  tangent or the linear map is the differential.
* `CobordismLow.FramedSurface.IsTimeImage.isEquivalent`: a time image along a compactly supported
  change of time is an equivalent surface.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The linear map `(a, (b, w)) ↦ (a, (g * a + m * b, w))`, the shape of the differential of a
change of time. -/
def timeLinear (g m : ℝ) : SurfaceSpace →L[ℝ] SurfaceSpace :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
    ((g • ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient) +
        m • (ContinuousLinearMap.fst ℝ ℝ Ambient).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).prod
      ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))

/-- The unit vector in the direction of time. -/
def timeVec : SurfaceSpace := (0, (1, 0))

/-- The value of `timeLinear g m`. -/
theorem timeLinear_apply (g m : ℝ) (v : SurfaceSpace) :
    timeLinear g m v = (v.1, (g * v.1 + m * v.2.1, v.2.2)) :=
  rfl

/-- `timeLinear 0 1` is the identity. -/
theorem timeLinear_zero_one (v : SurfaceSpace) : timeLinear 0 1 v = v := by
  simp [timeLinear_apply]

/-- Composites of maps of this shape again have this shape. -/
theorem timeLinear_timeLinear (g m g' m' : ℝ) (v : SurfaceSpace) :
    timeLinear g m (timeLinear g' m' v) = timeLinear (g + m * g') (m * m') v := by
  simp only [timeLinear_apply]
  ring_nf

/-- A map of this shape with nonzero time coefficient is injective. -/
theorem injective_timeLinear (g : ℝ) {m : ℝ} (hm : m ≠ 0) : Function.Injective (timeLinear g m) :=
  Function.LeftInverse.injective (g := timeLinear (-g / m) m⁻¹) fun v ↦ by
    rw [timeLinear_timeLinear, inv_mul_cancel₀ hm,
      show -g / m + m⁻¹ * g = 0 by ring, timeLinear_zero_one]

/-- Two maps of this shape differ by a multiple of the vector of time. -/
theorem timeLinear_eq_add_smul (g m g' m' : ℝ) (v : SurfaceSpace) :
    timeLinear g' m' v =
      timeLinear g m v + ((g' - g) * v.1 + (m' - m) * v.2.1) • timeVec := by
  simp only [timeLinear_apply, timeVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
    mul_one, add_zero, smul_zero]
  ring_nf

/-- A submodule preserved by a map of this shape is preserved by the interpolation between the
identity and that map. -/
theorem timeLinear_interp_mem {P : Submodule ℝ SurfaceSpace} {g m : ℝ} {v : SurfaceSpace}
    (hv : v ∈ P) (h : timeLinear g m v ∈ P) (r : ℝ) :
    timeLinear (r * g) (1 - r + r * m) v ∈ P := by
  have key : timeLinear (r * g) (1 - r + r * m) v = (1 - r) • v + r • timeLinear g m v := by
    simp only [timeLinear_apply, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul]
    refine ⟨by ring, by ring, ?_⟩
    module
  exact key ▸ P.add_mem (P.smul_mem _ hv) (P.smul_mem _ h)

/-- A submodule preserved by an invertible map of this shape is preserved by the inverse. -/
theorem timeLinear_inv_mem {P : Submodule ℝ SurfaceSpace} {g m : ℝ} (hm : m ≠ 0)
    {v : SurfaceSpace} (hv : v ∈ P) (h : timeLinear g m v ∈ P) :
    timeLinear (-g / m) m⁻¹ v ∈ P := by
  have key : timeLinear (-g / m) m⁻¹ v = (1 + m⁻¹) • v - m⁻¹ • timeLinear g m v := by
    simp only [timeLinear_apply, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    refine ⟨by ring, by field_simp; ring, ?_⟩
    module
  exact key ▸ P.sub_mem (P.smul_mem _ hv) (P.smul_mem _ h)

/-- A map of this shape depends smoothly on its coefficients and its argument. -/
theorem contDiffOn_timeLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {g m : E → ℝ} {v : E → SurfaceSpace} (hg : ContDiffOn ℝ ∞ g s)
    (hm : ContDiffOn ℝ ∞ m s) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun z ↦ CobordismLow.timeLinear (g z) (m z) (v z)) s :=
  (contDiff_fst.comp_contDiffOn hv).prodMk
    (((hg.mul (contDiff_fst.comp_contDiffOn hv)).add
      (hm.mul ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hv))).prodMk
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hv))

/-- The height and the time depend smoothly on the point. -/
theorem contDiff_heightTime : ContDiff ℝ ∞ heightTime :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)

/-- The map `(s, t, u) ↦ (s, φ (s, t), u)`. -/
def timeMap (φ : ℝ × ℝ → ℝ) (q : SurfaceSpace) : SurfaceSpace := (q.1, (φ (heightTime q), q.2.2))

/-- A map in time keeps the height and changes the time by `φ`. -/
theorem heightTime_timeMap (φ : ℝ × ℝ → ℝ) (q : SurfaceSpace) :
    heightTime (timeMap φ q) = (q.1, φ (heightTime q)) :=
  rfl

/-- A map in time fixes the points whose time it fixes. -/
theorem timeMap_eq_self {φ : ℝ × ℝ → ℝ} {q : SurfaceSpace} (h : φ (heightTime q) = q.2.1) :
    timeMap φ q = q := by
  simp [timeMap, h]

/-- The map in time given by a smooth function is smooth. -/
theorem contDiff_timeMap {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (timeMap φ) :=
  contDiff_fst.prodMk ((hφ.comp contDiff_heightTime).prodMk (contDiff_snd.comp contDiff_snd))

/-- The differential of a map in time. -/
theorem hasFDerivAt_timeMap {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : SurfaceSpace) :
    HasFDerivAt (timeMap φ)
      (timeLinear (fderiv ℝ φ (heightTime p) (1, 0)) (fderiv ℝ φ (heightTime p) (0, 1))) p := by
  have hht : HasFDerivAt heightTime ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
      ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))
      p := hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp p hasFDerivAt_snd)
  have hmid := (hφ.differentiable (by simp) (heightTime p)).hasFDerivAt.comp p hht
  refine (hasFDerivAt_fst.prodMk
    (hmid.prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [timeLinear_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have : ((v.1, v.2.1) : ℝ × ℝ) = v.1 • ((1, 0) : ℝ × ℝ) + v.2.1 • ((0, 1) : ℝ × ℝ) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm _ v.1,
    mul_comm _ v.2.1]

/-- A change of time: smooth functions `φ`, `ψ` of the height and the time that are inverse to
each other at each height, with `φ` increasing in time. -/
structure IsTimeChange (φ ψ : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  contDiff_inv : ContDiff ℝ ∞ ψ
  apply_inv : ∀ x : ℝ × ℝ, φ (x.1, ψ x) = x.2
  inv_apply : ∀ x : ℝ × ℝ, ψ (x.1, φ x) = x.2
  pos : ∀ x, 0 < fderiv ℝ φ x (0, 1)

namespace IsTimeChange

variable {φ ψ : ℝ × ℝ → ℝ}

/-- The map of a change of time undoes the map of its inverse. -/
theorem timeMap_apply_inv (h : IsTimeChange φ ψ) (q : SurfaceSpace) :
    timeMap φ (timeMap ψ q) = q := by
  obtain ⟨s, t, u⟩ := q
  simp [timeMap, heightTime, h.apply_inv (s, t)]

/-- The map of the inverse undoes the map of a change of time. -/
theorem timeMap_inv_apply (h : IsTimeChange φ ψ) (q : SurfaceSpace) :
    timeMap ψ (timeMap φ q) = q := by
  obtain ⟨s, t, u⟩ := q
  simp [timeMap, heightTime, h.inv_apply (s, t)]

/-- The differentials of a change of time and of its inverse are inverse to each other. -/
theorem timeLinear_fderiv_inv (h : IsTimeChange φ ψ) (x : ℝ × ℝ) (v : SurfaceSpace) :
    timeLinear (fderiv ℝ ψ (x.1, φ x) (1, 0)) (fderiv ℝ ψ (x.1, φ x) (0, 1))
      (timeLinear (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) v) = v := by
  set p : SurfaceSpace := (x.1, (x.2, 0))
  have h₁ := (hasFDerivAt_timeMap h.contDiff_inv (timeMap φ p)).comp p
    (hasFDerivAt_timeMap h.contDiff p)
  have h₂ : HasFDerivAt (timeMap ψ ∘ timeMap φ) (ContinuousLinearMap.id ℝ SurfaceSpace) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall h.timeMap_inv_apply)
  exact DFunLike.congr_fun (h₁.unique h₂) v

/-- The inverse of a change of time increases in time. -/
theorem pos_inv (h : IsTimeChange φ ψ) (x : ℝ × ℝ) : 0 < fderiv ℝ ψ x (0, 1) := by
  have := congrArg (fun v : SurfaceSpace ↦ v.2.1)
    (h.timeLinear_fderiv_inv (x.1, ψ x) timeVec)
  simp only [h.apply_inv x, timeLinear_apply, timeVec, mul_zero, mul_one, zero_add,
    Prod.mk.eta] at this
  nlinarith [h.pos (x.1, ψ x)]

/-- The inverse of a change of time is a change of time. -/
theorem symm (h : IsTimeChange φ ψ) : IsTimeChange ψ φ :=
  ⟨h.contDiff_inv, h.contDiff, h.inv_apply, h.apply_inv, h.pos_inv⟩

/-- A diffeomorphism of the plane that keeps the height and whose inverse increases in time
gives a change of time. -/
theorem of_homeomorph (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ContDiff ℝ ∞ θ.symm) (hfst : ∀ x, (θ x).1 = x.1)
    (hpos : ∀ x, 0 < (fderiv ℝ θ.symm x (0, 1)).2) :
    IsTimeChange (fun x ↦ (θ x).2) fun x ↦ (θ.symm x).2 := by
  have hfst' : ∀ x, (θ.symm x).1 = x.1 := fun x ↦ by
    conv_rhs => rw [← θ.apply_symm_apply x, hfst]
  refine IsTimeChange.symm ⟨hθ'.snd, hθ.snd, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [show ((x.1, (θ x).2) : ℝ × ℝ) = θ x from Prod.ext (hfst x).symm rfl]
  · simp [show ((x.1, (θ.symm x).2) : ℝ × ℝ) = θ.symm x from Prod.ext (hfst' x).symm rfl]
  · rw [((hθ'.differentiable (by simp) x).hasFDerivAt.snd).fderiv]
    exact hpos x

end IsTimeChange

namespace FramedSurface

/-- `S'` is the time image of `S` along `φ` with coefficients `γ`, `μ`: its points are the moved
points of `S`, and its frame is the frame of `S` moved by `timeLinear`. -/
def IsTimeImage (φ γ μ : ℝ × ℝ → ℝ) (S S' : FramedSurface) : Prop :=
  ∀ p, (timeMap φ p ∈ S'.carrier ↔ p ∈ S.carrier) ∧ ∀ i, S'.frame (timeMap φ p) i =
    timeLinear (γ (heightTime p)) (μ (heightTime p)) (S.frame p i)

variable {φ ψ γ μ : ℝ × ℝ → ℝ} {S S' T T' : FramedSurface} {K : Set (ℝ × ℝ)}

/-- Time images exist where the time axis is tangent or the linear map is the differential. -/
theorem exists_isTimeImage (S : FramedSurface) (h : IsTimeChange φ ψ) (hγ : ContDiff ℝ ∞ γ)
    (hμ : ContDiff ℝ ∞ μ) (hpos : ∀ x, 0 < μ x)
    (htan : ∀ p ∈ S.carrier, (γ (heightTime p) = fderiv ℝ φ (heightTime p) (1, 0) ∧
        μ (heightTime p) = fderiv ℝ φ (heightTime p) (0, 1)) ∨
      timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p)) :
    ∃ S', IsTimeImage φ γ μ S S' := by
  set F : SurfaceSpace → Fin 2 → SurfaceSpace := fun q i ↦
    timeLinear (γ (heightTime (timeMap ψ q))) (μ (heightTime (timeMap ψ q)))
      (S.frame (timeMap ψ q) i)
  refine ⟨⟨timeMap ψ ⁻¹' S.carrier, F, fun q hq ↦ ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
    fun p ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := S.isSubmanifold _ hq
    exact ⟨{
      domain := c.domain
      source := timeMap ψ ⁻¹' c.source
      param := timeMap φ ∘ c.param
      coord := c.coord ∘ timeMap ψ
      isOpen_domain := c.isOpen_domain
      isOpen_source := c.isOpen_source.preimage (contDiff_timeMap h.contDiff_inv).continuous
      contDiffOn_param := (contDiff_timeMap h.contDiff).comp_contDiffOn c.contDiffOn_param
      contDiffOn_coord := c.contDiffOn_coord.comp (contDiff_timeMap h.contDiff_inv).contDiffOn
        fun _ hp ↦ hp
      param_mem := fun x hx ↦ by
        simpa [h.timeMap_inv_apply] using c.param_mem x hx
      coord_mem := fun p hp ↦ c.coord_mem _ hp
      coord_param := fun x hx ↦ by simpa [h.timeMap_inv_apply] using c.coord_param x hx
      param_coord := fun p hp ↦ by
        simp [c.param_coord _ hp, h.timeMap_apply_inv] }, hc⟩
  · have hψ := contDiff_timeMap h.contDiff_inv
    refine contDiffOn_pi.2 fun i ↦
        contDiffOn_timeLinear (hγ.comp (contDiff_heightTime.comp hψ)).contDiffOn
      (hμ.comp (contDiff_heightTime.comp hψ)).contDiffOn
      ((contDiffOn_pi.1 S.contDiffOn_frame i).comp hψ.contDiffOn fun _ hp ↦ hp)
  · set p := timeMap ψ q
    have hv := S.isTangentFrame p hq
    refine ⟨hq, hv.2.1.map' (timeLinear _ _).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_timeLinear _ (hpos _).ne')), fun i ↦ ?_⟩
    have hd : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p),
        timeLinear (fderiv ℝ φ (heightTime p) (1, 0)) (fderiv ℝ φ (heightTime p) (0, 1)) v ∈
          Submodule.span ℝ (tangentConeAt ℝ (timeMap ψ ⁻¹' S.carrier) q) := fun v hv' ↦ by
      have := mapsTo_span_tangentConeAt (hasFDerivAt_timeMap h.contDiff p).hasFDerivWithinAt
        (t := timeMap ψ ⁻¹' S.carrier) (fun r hr ↦ by simpa [h.timeMap_inv_apply] using hr) hv'
      rwa [h.timeMap_apply_inv] at this
    change timeLinear (γ (heightTime p)) (μ (heightTime p)) (S.frame p i) ∈ _
    rw [timeLinear_eq_add_smul (fderiv ℝ φ (heightTime p) (1, 0))
      (fderiv ℝ φ (heightTime p) (0, 1))]
    refine Submodule.add_mem _ (hd _ (hv.2.2 i)) ?_
    rcases htan p hq with ⟨hg, hm⟩ | ht
    · simp [hg, hm]
    · have := hd _ ht
      rw [show timeLinear (fderiv ℝ φ (heightTime p) (1, 0)) (fderiv ℝ φ (heightTime p) (0, 1))
        timeVec = fderiv ℝ φ (heightTime p) (0, 1) • timeVec by
          simp [timeLinear_apply, timeVec]] at this
      exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (h.pos _).ne').1 this)
  · funext i
    simp [F, congrFun (S.frame_eq_zero _ hq) i]
  · simp [h.timeMap_inv_apply]
  · simp [F, h.timeMap_inv_apply]

namespace IsTimeImage

/-- The points of a time image, through the inverse change of time. -/
theorem mem_iff (hI : IsTimeImage φ γ μ S S') (h : IsTimeChange φ ψ) (q : SurfaceSpace) :
    q ∈ S'.carrier ↔ timeMap ψ q ∈ S.carrier := by
  rw [← (hI (timeMap ψ q)).1, h.timeMap_apply_inv]

/-- The frame of a time image, through the inverse change of time. -/
theorem frame_eq (hI : IsTimeImage φ γ μ S S') (h : IsTimeChange φ ψ) (q : SurfaceSpace)
    (i : Fin 2) : S'.frame q i = timeLinear (γ (heightTime (timeMap ψ q)))
      (μ (heightTime (timeMap ψ q))) (S.frame (timeMap ψ q) i) := by
  rw [← (hI (timeMap ψ q)).2 i, h.timeMap_apply_inv]

/-- The linear map of a time image carries tangent vectors to tangent vectors. -/
theorem timeLinear_mem (hI : IsTimeImage φ γ μ S S') {p : SurfaceSpace} (hp : p ∈ S.carrier)
    {v : SurfaceSpace} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p)) :
    timeLinear (γ (heightTime p)) (μ (heightTime p)) v ∈
      Submodule.span ℝ (tangentConeAt ℝ S'.carrier (timeMap φ p)) := by
  obtain ⟨a, rfl⟩ := (S.isTangentFrame p hp).exists_sum_smul_eq S.isSubmanifold hv
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, ← (hI p).2 i]
  exact Submodule.smul_mem _ _ ((S'.isTangentFrame _ ((hI p).1.2 hp)).2.2 i)

/-- The differential of the change of time carries tangent vectors to tangent vectors. -/
theorem fderiv_mem (hI : IsTimeImage φ γ μ S S') (h : IsTimeChange φ ψ) {p : SurfaceSpace}
    {v : SurfaceSpace} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p)) :
    timeLinear (fderiv ℝ φ (heightTime p) (1, 0)) (fderiv ℝ φ (heightTime p) (0, 1)) v ∈
      Submodule.span ℝ (tangentConeAt ℝ S'.carrier (timeMap φ p)) :=
  mapsTo_span_tangentConeAt (hasFDerivAt_timeMap h.contDiff p).hasFDerivWithinAt
    (fun r hr ↦ (hI r).1.2 hr) hv

end IsTimeImage

/-- At points outside a closed set outside which a change of time is the identity, its
differential is the identity. -/
theorem fderiv_eq_snd_of_notMem (hK : IsClosed K) (hfix : ∀ x ∉ K, φ x = x.2) {x : ℝ × ℝ}
    (hx : x ∉ K) : fderiv ℝ φ x (1, 0) = 0 ∧ fderiv ℝ φ x (0, 1) = 1 := by
  have : φ =ᶠ[𝓝 x] fun y : ℝ × ℝ ↦ y.2 :=
    eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hx) hfix
  rw [this.fderiv_eq, fderiv_snd]
  exact ⟨rfl, rfl⟩

/-- A time image along a change of time that is the identity outside a compact part of the plane,
with coefficients trivial there, is an equivalent surface. -/
theorem IsTimeImage.isFramedDiffeo (hI : IsTimeImage φ γ μ S T) (h : IsTimeChange φ ψ)
    (hpos : ∀ x, 0 < μ x) (hK : IsClosed K)
    (hfix : ∀ x ∉ K, φ x = x.2 ∧ γ x = 0 ∧ μ x = 1) :
    S.IsFramedDiffeo K T (timeMap φ) (timeMap ψ) := by
  have hψfix : ∀ q : SurfaceSpace, heightTime q ∉ K → timeMap ψ q = q := fun q hq ↦ by
    conv_lhs => rw [← timeMap_eq_self (φ := φ) (q := q) (hfix _ hq).1]
    exact h.timeMap_inv_apply q
  have hψ := contDiff_timeMap h.contDiff_inv
  have hm : MapsTo (timeMap ψ) T.carrier S.carrier := fun q hq ↦ (hI.mem_iff h q).1 hq
  refine ⟨⟨fun p hp ↦ (hI p).1.2 hp, hm,
    ⟨fun p _ ↦ h.timeMap_inv_apply p, fun q _ ↦ h.timeMap_apply_inv q⟩⟩,
    ⟨(contDiff_timeMap h.contDiff).contDiffOn, hψ.contDiffOn⟩,
    ⟨fun p _ hp ↦ timeMap_eq_self (hfix _ hp).1, fun q _ hq ↦ hψfix q hq⟩, ?_⟩
  -- the pushed frame is the frame of `S` moved by the differential
  set B : SurfaceSpace → Fin 2 → SurfaceSpace := fun q i ↦
    timeLinear (fderiv ℝ φ (heightTime (timeMap ψ q)) (1, 0))
      (fderiv ℝ φ (heightTime (timeMap ψ q)) (0, 1)) (S.frame (timeMap ψ q) i)
  have hpush : EqOn B (S.pushFrame (timeMap φ) (timeMap ψ)) T.carrier := fun q hq ↦ funext fun i ↦
    (fderivWithin_apply_of_mem_span (hasFDerivAt_timeMap h.contDiff _).hasFDerivWithinAt
      ((S.isTangentFrame _ (hm hq)).2.2 i)).symm
  have hD := h.contDiff.fderiv_right (m := ∞) (by simp)
  have hx := contDiff_heightTime.comp hψ
  have hB : ContDiffOn ℝ ∞ B T.carrier := contDiffOn_pi.2 fun i ↦
    contDiffOn_timeLinear ((hD.comp hx).clm_apply contDiff_const).contDiffOn
      ((hD.comp hx).clm_apply contDiff_const).contDiffOn
      ((contDiffOn_pi.1 S.contDiffOn_frame i).comp hψ.contDiffOn hm)
  refine (framingsIsotopic_of_segment (T := T) hB T.contDiffOn_frame (fun q hq r hr ↦ ?_)
    (fun q hq hqK ↦ ?_) fun _ _ _ ↦ rfl).congr hpush fun _ _ ↦ rfl
  · set p := timeMap ψ q with hp
    have hpS : p ∈ S.carrier := hm hq
    have hqp : timeMap φ p = q := h.timeMap_apply_inv q
    set a := fderiv ℝ φ (heightTime p) (1, 0)
    set b := fderiv ℝ φ (heightTime p) (0, 1)
    have key : (1 - r) • B q + r • T.frame q = fun i ↦
        timeLinear ((1 - r) * a + r * γ (heightTime p)) ((1 - r) * b + r * μ (heightTime p))
          (S.frame p i) := funext fun i ↦ by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hI.frame_eq h q i]
      simp only [B, ← hp, timeLinear_apply, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul, a, b]
      refine ⟨by ring, by ring, ?_⟩
      module
    have hpos' : 0 < (1 - r) * b + r * μ (heightTime p) := by
      rcases hr.1.eq_or_lt with h0 | h0
      · simp [← h0, b, h.pos]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr.2) (h.pos _).le)
          (mul_pos h0 (hpos _))
    rw [key]
    refine ⟨hq, (S.isTangentFrame p hpS).2.1.map' (timeLinear _ _).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_timeLinear _ hpos'.ne')), fun i ↦ ?_⟩
    have h1 := hI.fderiv_mem h ((S.isTangentFrame p hpS).2.2 i)
    have h2 := hI.timeLinear_mem hpS ((S.isTangentFrame p hpS).2.2 i)
    rw [hqp] at h1 h2
    have := congrFun key i
    change timeLinear _ _ (S.frame p i) ∈ _
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hI.frame_eq h q i] at this
    rw [← this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  · have hqq := hψfix q hqK
    funext i
    obtain ⟨h1, h2⟩ := fderiv_eq_snd_of_notMem hK (fun x hx ↦ (hfix x hx).1) hqK
    simp [B, hI.frame_eq h q i, hqq, h1, h2, (hfix _ hqK).2.1, (hfix _ hqK).2.2]

/-- A time image along a compactly supported change of time, with coefficients trivial outside a
compact set, is equivalent to the surface. -/
theorem IsTimeImage.isEquivalent (hI : IsTimeImage φ γ μ S T) (h : IsTimeChange φ ψ)
    (hpos : ∀ x, 0 < μ x) (hK : IsCompact K)
    (hfix : ∀ x ∉ K, φ x = x.2 ∧ γ x = 0 ∧ μ x = 1) : S.IsEquivalent T :=
  ⟨K, hK, _, _, hI.isFramedDiffeo h hpos hK.isClosed hfix⟩

end FramedSurface

end CobordismLow
