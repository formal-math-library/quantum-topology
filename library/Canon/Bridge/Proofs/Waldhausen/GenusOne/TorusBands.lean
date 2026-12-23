/-
The bands along the two axes of a torus with coordinates from the plane.
-/
import Canon.Bridge.Proofs.Waldhausen.GenusOne.TorusPlane
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The axes of a torus level

The axis of a torus level with coordinates from the plane is the core of a band, given by the
complex logarithm.  Two axes cross once, and a band missing both lies in the open square, so that
by the Jordan curve theorem it separates the torus.

* `WaldhausenSphere.PlaneCover.axisBand`: the band along the first axis.
* `WaldhausenSphere.PlaneCover.crossesOnce_axisBand`: the axes cross once.
* `WaldhausenSphere.PlaneCover.not_isPreconnected_diff`: curves off both axes separate.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- The coordinates of the torus of the complex number `w` modulo `2 π i`. -/
def cylinderCoord : ℂ →L[ℝ] ℝ × ℝ :=
  ((2 * π)⁻¹ • Complex.imCLM).prod ((2 * π)⁻¹ • Complex.reCLM)

/-- The cylinder coordinates are the imaginary and the real part over `2π`. -/
theorem cylinderCoord_apply (w : ℂ) : cylinderCoord w = (w.im / (2 * π), w.re / (2 * π)) := by
  simp [cylinderCoord, div_eq_inv_mul]

/-- The complex number with given cylinder coordinates. -/
def cylinderPoint : ℝ × ℝ →L[ℝ] ℂ :=
  (2 * π) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ))

/-- The complex number with the cylinder coordinates of `w` is `w`. -/
theorem cylinderPoint_cylinderCoord (w : ℂ) : cylinderPoint (cylinderCoord w) = w := by
  have : (2 * π) ≠ 0 := by positivity
  apply Complex.ext <;> simp [cylinderPoint, cylinderCoord_apply, -Complex.ofReal_div] <;>
    field_simp

/-- The square of the plane between the axes and their translates. -/
def openSquare : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- The open square is open. -/
theorem isOpen_openSquare : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo

/-- An injective linear map of the plane carries the axes to independent vectors. -/
theorem linearIndependent_pair_of_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ × ℝ →ₗ[ℝ] E) (hT : Injective T) {r : ℝ} (hr : r ≠ 0) :
    LinearIndependent ℝ ![T (r, 0), T (0, r)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [← map_smul, ← map_smul, ← map_add, map_eq_zero_iff _ hT] at hst
  simpa [hr] using hst

namespace PlaneCover

/-- Logarithms of one number have one image. -/
theorem apply_cylinderCoord_of_exp_eq (f : PlaneCover h) {w w' : ℂ}
    (hw : Complex.exp w = Complex.exp w') :
    f.toFun (cylinderCoord w) = f.toFun (cylinderCoord w') := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
  rw [← f.apply_add (cylinderCoord w') (n, 0)]
  congr 1
  have : (2 * π) ≠ 0 := by positivity
  ext <;> simp [cylinderCoord_apply, latticePoint]
  field_simp

/-- A logarithm near a non-zero number, equal to the principal one there. -/
theorem exists_local_log {z₀ : ℂ} (h₀ : z₀ ≠ 0) :
    ∃ g : ℂ → ℂ, ContDiffAt ℝ ∞ g z₀ ∧ g z₀ = Complex.log z₀ ∧
      ∀ᶠ z in 𝓝 z₀, Complex.exp (g z) = z := by
  refine ⟨fun z => Complex.log (z / z₀) + Complex.log z₀, ?_, by simp [h₀], ?_⟩
  · refine ContDiffAt.add (ContDiffAt.comp (g := Complex.log) z₀ ?_
      (contDiffAt_id.div_const z₀)) contDiffAt_const
    refine ((Complex.contDiffAt_log (n := ∞) ?_).restrict_scalars ℝ)
    simp [h₀, Complex.one_mem_slitPlane]
  · filter_upwards [isOpen_ne.mem_nhds h₀] with z hz
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hz h₀), Complex.exp_log h₀,
      div_mul_cancel₀ _ h₀]

/-- A number of norm between one half and two is not zero. -/
theorem ne_zero_of_norm_mem {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2) : z ≠ 0 := by
  rintro rfl
  norm_num at hz

/-- The band along the first axis. -/
def axisBand (f : PlaneCover h) : Band h where
  toFun z := f.toFun (cylinderCoord (Complex.log z))
  contMDiffOn := by
    intro z₀ hz₀
    obtain ⟨g, hg, -, hge⟩ := exists_local_log (ne_zero_of_norm_mem hz₀)
    refine ((f.contMDiff.contMDiffAt.comp z₀
      (cylinderCoord.contDiff.contDiffAt.comp z₀ hg).contMDiffAt).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
    filter_upwards [hge, isOpen_ne.mem_nhds (ne_zero_of_norm_mem hz₀)] with z hz hz0
    exact f.apply_cylinderCoord_of_exp_eq (by rw [hz, Complex.exp_log hz0])
  injOn z hz z' hz' hzz' := by
    obtain ⟨⟨m, n⟩, ha⟩ := (f.apply_eq_iff _ _).1 hzz'
    simp only [Prod.ext_iff, cylinderCoord_apply, latticePoint, Prod.fst_add, Prod.snd_add,
      Complex.log_re] at ha
    obtain ⟨ha₁, ha₂⟩ := ha
    have hbound : ∀ {x : ℂ}, ‖x‖ ∈ Ioo (1 / 2 : ℝ) 2 → |Real.log ‖x‖| < Real.log 2 := fun {x} hx =>
      abs_lt.2 ⟨by
        rw [← Real.log_inv, ← one_div]
        exact Real.log_lt_log (by norm_num) hx.1,
        Real.log_lt_log ((norm_pos_iff.2 (ne_zero_of_norm_mem hx))) hx.2⟩
    have hn : (n : ℝ) * (2 * π) = Real.log ‖z'‖ - Real.log ‖z‖ := by
      field_simp at ha₂
      linarith
    have hn0 : n = 0 := by
      have h1 := abs_lt.1 (hbound hz)
      have h2 := abs_lt.1 (hbound hz')
      have h3 := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
      have h4 := Real.pi_gt_three
      have h5 : -1 < (n : ℝ) := by nlinarith
      have h6 : (n : ℝ) < 1 := by nlinarith
      have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
      omega
    have hlog : Complex.log z' = Complex.log z + m * (2 * π * Complex.I) := by
      apply Complex.ext
      · simp [Complex.log_re, hn0] at hn ⊢
        linarith
      · simp
        field_simp at ha₁
        simp [Complex.log_im] at ha₁ ⊢
        linarith
    have := congrArg Complex.exp hlog
    rwa [Complex.exp_log (ne_zero_of_norm_mem hz'), Complex.exp_eq_exp_iff_exists_int.2 ⟨m, rfl⟩,
      Complex.exp_log (ne_zero_of_norm_mem hz), eq_comm] at this
  exists_leftInverse z₀ hz₀ := by
    obtain ⟨g, hg, hg₀, hge⟩ := exists_local_log (ne_zero_of_norm_mem hz₀)
    obtain ⟨P, hP, hPe⟩ := f.exists_leftInverse (cylinderCoord (Complex.log z₀))
    refine ⟨fun x => Complex.exp (cylinderPoint (P x)),
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp cylinderPoint.contDiff).contMDiff.contMDiffAt.comp
        _ hP, ?_⟩
    have hc : ContinuousAt (fun z => cylinderCoord (g z)) z₀ :=
      cylinderCoord.continuous.continuousAt.comp hg.continuousAt
    filter_upwards [hge, isOpen_ne.mem_nhds (ne_zero_of_norm_mem hz₀),
      hc.eventually (hg₀.symm ▸ hPe)] with z hz hz0 hzP
    rw [f.apply_cylinderCoord_of_exp_eq (w' := g z) (by rw [hz, Complex.exp_log hz0]), hzP,
      cylinderPoint_cylinderCoord, hz]
  map_eq_zero _ _ := f.map_eq_zero _

/-- The band on the turn `s` is the point `(s, 0)`. -/
theorem axisBand_exp (f : PlaneCover h) (s : ℝ) :
    f.axisBand.toFun (Complex.exp ((2 * π * s : ℝ) * Complex.I)) = f.toFun (s, 0) := by
  show f.toFun (cylinderCoord (Complex.log _)) = _
  rw [f.apply_cylinderCoord_of_exp_eq (w' := (2 * π * s : ℝ) * Complex.I)
    (Complex.exp_log (Complex.exp_ne_zero _))]
  congr 1
  have : (2 * π) ≠ 0 := by positivity
  ext <;> simp [cylinderCoord_apply]

/-- Every point of the unit circle is a turn in the unit interval. -/
theorem exists_turn {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : I, Complex.exp ((2 * π * t : ℝ) * Complex.I) = z := by
  refine ⟨⟨Int.fract (z.arg / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have h1 : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  refine Eq.trans ?_ h1
  show Complex.exp ((2 * π * Int.fract (z.arg / (2 * π)) : ℝ) * Complex.I) = _
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-⌊z.arg / (2 * π)⌋, ?_⟩
  have : (2 * π) ≠ 0 := by positivity
  rw [show 2 * π * Int.fract (z.arg / (2 * π)) =
    z.arg + (-⌊z.arg / (2 * π)⌋ : ℤ) * (2 * π) by
      rw [Int.fract, Int.cast_neg]
      field_simp
      ring]
  push_cast
  ring

/-- The core is the image of the first axis. -/
theorem core_axisBand (f : PlaneCover h) : f.axisBand.core = range fun s : ℝ => f.toFun (s, 0) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := exists_turn (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨t, (f.axisBand_exp t).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, by simp [Complex.norm_exp], f.axisBand_exp s⟩

/-- A disc on the turns of the axis makes the band null. -/
theorem isNullIn_axisBand (f : PlaneCover h) {C : Set N} {D : ℂ → N}
    (hD : ContinuousOn D (closedBall 0 1)) (hDC : MapsTo D (closedBall 0 1) C)
    (hDe : ∀ t : I, D (Complex.exp ((2 * π * t : ℝ) * Complex.I)) = f.toFun (t, 0)) :
    f.axisBand.IsNullIn C :=
  ⟨D, hD, hDC, fun z hz => by
    obtain ⟨t, rfl⟩ := exists_turn (mem_sphere_zero_iff_norm.1 hz)
    rw [hDe, f.axisBand_exp]⟩

/-- The coordinates exchanged. -/
def swap (f : PlaneCover h) : PlaneCover h := f.reparametrise (LinearEquiv.prodComm ℤ ℤ ℤ)

/-- The exchanged cover at a point is the cover at the exchanged point. -/
theorem swap_apply (f : PlaneCover h) (p : ℝ × ℝ) : f.swap.toFun p = f.toFun (p.2, p.1) := by
  show f.toFun (latticeExtend _ p) = _
  rw [latticeExtend_apply]
  simp [latticePoint]

/-- The differential of a plane cover is injective. -/
theorem injective_mfderiv (f : PlaneCover h) (p : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f.toFun p) := by
  obtain ⟨P, hP, hPe⟩ := f.exists_leftInverse p
  have hc := ((hP.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((f.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := id) (by filter_upwards [hPe] with v hv; exact hv.symm)
  have he := hc.mfderiv.symm.trans (hasMFDerivAt_id p).mfderiv
  intro v w hvw
  have h1 := DFunLike.congr_fun he v
  have h2 := DFunLike.congr_fun he w
  exact (h1.symm.trans (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) P (f.toFun p)) hvw)).trans h2

/-- The velocity of the axis at the crossing. -/
theorem velocity_axisBand_one (f : PlaneCover h) :
    f.axisBand.velocity 1 = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f.toFun 0 ((2 * π)⁻¹, 0) := by
  have hlog : HasFDerivAt Complex.log (ContinuousLinearMap.id ℝ ℂ) 1 := by
    have := ((Complex.hasStrictDerivAt_log Complex.one_mem_slitPlane).hasDerivAt.hasFDerivAt
      ).restrictScalars ℝ
    exact this.congr_fderiv (by ext v; simp)
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (fun z => cylinderCoord (Complex.log z)) 1
      (cylinderCoord.comp (ContinuousLinearMap.id ℝ ℂ)) :=
    (cylinderCoord.hasFDerivAt.comp 1 hlog).hasMFDerivAt
  have h0 : cylinderCoord (Complex.log 1) = 0 := by simp
  have := (((f.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp 1 hcomp).mfderiv
  show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f.toFun ∘ fun z => cylinderCoord (Complex.log z)) 1
    (Complex.I * 1) = _
  rw [this, h0]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f.toFun 0 (cylinderCoord (Complex.I * 1)) = _
  congr 1
  simp [cylinderCoord_apply]
  rfl

/-- The velocity of the second axis at the crossing. -/
theorem velocity_axisBand_swap_one (f : PlaneCover h) :
    f.swap.axisBand.velocity 1 = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f.toFun 0 (0, (2 * π)⁻¹) := by
  set T := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hT : f.swap.toFun = f.toFun ∘ T := funext fun p => f.swap_apply p
  rw [velocity_axisBand_one, hT]
  have := (((f.contMDiff (T 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ × ℝ)
    T.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [this, map_zero]
  rfl

/-- The two axes cross once, transversely. -/
theorem crossesOnce_axisBand (f : PlaneCover h) : f.axisBand.CrossesOnce f.swap.axisBand := by
  refine ⟨1, 1, norm_one, norm_one, ?_, ?_, ?_⟩
  · show f.toFun _ = f.swap.toFun _
    rw [swap_apply]
    simp [Prod.mk_zero_zero]
  · have h0 : f.axisBand.toFun 1 = f.toFun (0, 0) := by
      show f.toFun _ = _
      simp [Prod.mk_zero_zero]
    rw [core_axisBand, core_axisBand, h0]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, rfl⟩, 0, f.swap_apply _⟩)
    rintro x ⟨⟨s, rfl⟩, t, ht⟩
    change f.swap.toFun (t, 0) = f.toFun (s, 0) at ht
    rw [swap_apply] at ht
    obtain ⟨⟨m, n⟩, ha⟩ := (f.apply_eq_iff _ _).1 ht.symm
    simp only [latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at ha
    show f.toFun (s, 0) = f.toFun (0, 0)
    exact (f.apply_eq_iff _ _).2 ⟨(m, 0), by ext <;> simp [latticePoint]; linarith [ha.1]⟩
  · have hπ : (2 * π)⁻¹ ≠ 0 := by positivity
    rw [velocity_axisBand_one, velocity_axisBand_swap_one]
    let T : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun v => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f.toFun 0 v
        map_add' := fun v w => map_add _ v w
        map_smul' := fun r v => map_smul _ r v }
    exact linearIndependent_pair_of_injective T (f.injective_mfderiv 0) hπ

/-- A band missing both axes separates the torus. -/
theorem not_isPreconnected_diff [T2Space N] (f : PlaneCover h) (c : Band h)
    (ha : Disjoint c.core f.axisBand.core) (hb : Disjoint c.core f.swap.axisBand.core) :
    ¬ IsPreconnected ({x | h x = 0} \ c.core) := by
  set q : openSquare → {x // h x = 0} := fun p => ⟨f.toFun p, f.map_eq_zero _⟩
  have hinj : ∀ p ∈ openSquare, ∀ p' ∈ openSquare, f.toFun p = f.toFun p' → p = p' := by
    intro p hp p' hp' hpp'
    obtain ⟨⟨m, n⟩, rfl⟩ := (f.apply_eq_iff _ _).1 hpp'
    simp only [openSquare, latticePoint, mem_prod, mem_Ioo, Prod.fst_add, Prod.snd_add] at hp hp'
    have hint : ∀ k : ℤ, -1 < (k : ℝ) → (k : ℝ) < 1 → (k : ℝ) = 0 := fun k h1 h2 => by
      have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      exact_mod_cast (show k = 0 by omega)
    have hm := hint m (by linarith) (by linarith)
    have hn := hint n (by linarith) (by linarith)
    ext <;> simp [latticePoint, hm, hn]
  have hq : IsOpenEmbedding q := .of_continuous_injective_isOpenMap
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun p p' hpp' => Subtype.ext (hinj _ p.2 _ p'.2 (congrArg Subtype.val hpp')))
    (f.isOpenQuotientMap.isOpenMap.comp isOpen_openSquare.isOpenMap_subtype_val)
  -- the curve read in the square
  have hlift : ∀ z : Circle, ∃ p : openSquare, q p = c.loop z := by
    intro z
    obtain ⟨p, hp⟩ := f.exists_apply_eq (c.loop z).2
    have hcore : (c.loop z : N) ∈ c.core := ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), rfl⟩
    set p' : ℝ × ℝ := (Int.fract p.1, Int.fract p.2)
    have hp' : f.toFun p' = c.loop z :=
      ((f.apply_eq_iff _ _).2 ⟨(⌊p.1⌋, ⌊p.2⌋), by ext <;> simp [p', latticePoint]⟩).trans hp
    have h1 : p'.1 ≠ 0 := fun h1 => disjoint_left.1 hb hcore <| by
      rw [core_axisBand]
      refine ⟨p'.2, ?_⟩
      show f.swap.toFun (p'.2, 0) = _
      rw [← hp', swap_apply, ← h1]
    have h2 : p'.2 ≠ 0 := fun h2 => disjoint_left.1 ha hcore <| by
      rw [core_axisBand]
      refine ⟨p'.1, ?_⟩
      show f.toFun (p'.1, 0) = _
      rw [← hp', ← h2]
    exact ⟨⟨p', ⟨(Int.fract_nonneg _).lt_of_ne' h1, Int.fract_lt_one _⟩,
      ⟨(Int.fract_nonneg _).lt_of_ne' h2, Int.fract_lt_one _⟩⟩, Subtype.ext hp'⟩
  choose β hβ using hlift
  have hβc : Continuous β := hq.isEmbedding.continuous_iff.2
    (by simpa only [comp_def, hβ] using c.loop.continuous)
  set e := Complex.equivRealProdCLM
  set γ : Circle → ℂ := fun z => e.symm (β z)
  have hγ : Continuous γ := e.symm.continuous.comp (continuous_subtype_val.comp hβc)
  have hγinj : Injective γ := fun z w hzw => by
    have := congrArg Subtype.val
      ((hβ z).symm.trans ((congrArg q (Subtype.ext (e.symm.injective hzw))).trans (hβ w)))
    exact Circle.ext (c.injOn (Band.norm_mem (Circle.norm_coe z))
      (Band.norm_mem (Circle.norm_coe w)) this)
  set J := range γ
  have hJc : IsCompact J := isCompact_range hγ
  have hJQ : ∀ w ∈ J, e w ∈ openSquare := by
    rintro _ ⟨z, rfl⟩
    simp [γ, (β z).2]
  have hJcore : ∀ w ∈ J, f.toFun (e w) ∈ c.core := by
    rintro _ ⟨z, rfl⟩
    refine ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), ?_⟩
    rw [show e (γ z) = (β z : ℝ × ℝ) from e.apply_symm_apply _]
    exact (congrArg Subtype.val (hβ z)).symm
  have hinside : ∀ w ∈ Jordan.inside J, e w ∈ openSquare := by
    intro w hw
    by_contra hwQ
    -- a ray from `w` away from the square
    have he : ∀ x : ℂ, e x = (x.re, x.im) := fun x => rfl
    obtain ⟨v, hv, hray⟩ : ∃ v : ℂ, v ≠ 0 ∧ ∀ s : ℝ, 0 ≤ s → e (w + s • v) ∉ openSquare := by
      simp only [openSquare, mem_prod, mem_Ioo, not_and_or, not_lt] at hwQ
      rcases hwQ with (h1 | h1) | (h1 | h1)
      · exact ⟨-1, by simp, fun s hs h2 => by
          simp [openSquare, he] at h1 h2
          linarith [h2.1.1]⟩
      · exact ⟨1, by simp, fun s hs h2 => by
          simp [openSquare, he] at h1 h2
          linarith [h2.1.2]⟩
      · exact ⟨-Complex.I, by simp, fun s hs h2 => by
          simp [openSquare, he] at h1 h2
          linarith [h2.2.1]⟩
      · exact ⟨Complex.I, by simp, fun s hs h2 => by
          simp [openSquare, he] at h1 h2
          linarith [h2.2.2]⟩
    set R := (fun s : ℝ => w + s • v) '' Ici 0
    have hR : R ⊆ connectedComponentIn Jᶜ w :=
      (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
        ⟨0, self_mem_Ici, by simp⟩ (by rintro _ ⟨s, hs, rfl⟩ hJ; exact hray s hs (hJQ _ hJ))
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hw.2.subset hR)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC w ⟨0, self_mem_Ici, by simp⟩)
    set s := (C + ‖w‖ + 1) / ‖v‖
    have hs : 0 ≤ s := by positivity
    have h1 := hC _ ⟨s, hs, rfl⟩
    have h2 := norm_sub_le (w + s • v) w
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)] at h2
    linarith
  -- the two parts
  have hJcl : IsClosed J := hJc.isClosed
  have hIopen : IsOpen (Jordan.inside J) := Jordan.isOpen_inside hJcl
  obtain ⟨w₀, hw₀⟩ := Jordan.inside_nonempty_of_not_isPreconnected hJc
    (Jordan.not_isPreconnected_compl_range hγ hγinj)
  set K := closure (Jordan.inside J)
  have hKsub : ∀ w ∈ K, w ∈ Jordan.inside J ∨ w ∈ J := fun w hw => by
    rw [show K = _ from closure_eq_self_union_frontier _] at hw
    exact hw.imp id fun h1 => Jordan.frontier_inside_subset hJcl h1
  have hKQ : ∀ w ∈ K, e w ∈ openSquare := fun w hw =>
    (hKsub w hw).elim (hinside w) (hJQ w)
  have hK : IsCompact K := (Jordan.isBounded_inside hJc).isCompact_closure
  have hopen : IsOpen ((fun w => (⟨f.toFun (e w), f.map_eq_zero _⟩ : {x // h x = 0})) ''
      Jordan.inside J) :=
    (f.isOpenQuotientMap.isOpenMap.comp e.toHomeomorph.isOpenMap) _ hIopen
  obtain ⟨u, hu, hu'⟩ := isOpen_induced_iff.1 hopen
  have hmemu : ∀ {x} (hx : h x = 0), x ∈ u ↔ ∃ w ∈ Jordan.inside J, f.toFun (e w) = x :=
    fun {x} hx => (Set.ext_iff.1 hu' ⟨x, hx⟩).trans (by simp)
  set v := ((fun w => f.toFun (e w)) '' K)ᶜ
  have hv : IsOpen v := (hK.image (f.continuous.comp e.continuous)).isClosed.isOpen_compl
  intro hpre
  have hsub : {x | h x = 0} \ c.core ⊆ u ∪ v := by
    rintro x ⟨hx, hxc⟩
    by_cases hxv : x ∈ v
    · exact .inr hxv
    · obtain ⟨w, hw, rfl⟩ := not_not.1 hxv
      rcases hKsub w hw with h1 | h1
      · exact .inl ((hmemu hx).2 ⟨w, h1, rfl⟩)
      · exact absurd (hJcore w h1) hxc
  have hne₁ : (({x | h x = 0} \ c.core) ∩ u).Nonempty := by
    refine ⟨f.toFun (e w₀), ⟨f.map_eq_zero _, ?_⟩, (hmemu (f.map_eq_zero _)).2 ⟨w₀, hw₀, rfl⟩⟩
    rintro ⟨z, hz, hzw⟩
    have hw : e.symm (β ⟨z, hz⟩) = w₀ := by
      rw [hinj (β ⟨z, hz⟩) (β _).2 (e w₀) (hinside _ hw₀)
        ((congrArg Subtype.val (hβ _)).trans hzw)]
      exact e.symm_apply_apply w₀
    exact hw₀.1 ⟨⟨z, hz⟩, hw⟩
  have hne₂ : (({x | h x = 0} \ c.core) ∩ v).Nonempty := by
    refine ⟨f.toFun (0, 0), ⟨f.map_eq_zero _, disjoint_right.1 ha ?_⟩, ?_⟩
    · rw [core_axisBand]
      exact ⟨0, rfl⟩
    · rintro ⟨w, hw, hw0⟩
      obtain ⟨⟨m, n⟩, hmn⟩ := (f.apply_eq_iff _ _).1 hw0
      have hQ := hKQ w hw
      simp only [openSquare, mem_prod, mem_Ioo] at hQ
      simp only [Prod.ext_iff, Prod.fst_add, latticePoint] at hmn
      have h1 : -1 < m ∧ m < 0 := ⟨by exact_mod_cast (show (-1 : ℝ) < m by linarith [hmn.1]),
        by exact_mod_cast (show (m : ℝ) < 0 by linarith [hmn.1])⟩
      omega
  obtain ⟨x, hx, hxu, hxv⟩ := hpre u v hu hv hsub hne₁ hne₂
  obtain ⟨w, hw, rfl⟩ := (hmemu hx.1).1 hxu
  exact hxv ⟨w, subset_closure hw, rfl⟩

end PlaneCover

end WaldhausenSphere
