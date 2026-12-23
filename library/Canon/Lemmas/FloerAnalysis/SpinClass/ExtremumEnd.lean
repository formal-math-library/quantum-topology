/-
The end of a flowed circle at a source and its turns there.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.PlaneTurning
import Canon.Lemmas.FloerAnalysis.SpinClass.SourceChart

/-!
# The end of a flowed circle at a source

A circle of a surface crossed once by the flow is carried backwards onto a simple loop of a small
sphere about a source.  Let a connected set on one side of the circle contain the base point.
Then on a cap of the sphere off the trajectory of the base point every lift of the field to
spinors gives the velocity of the loop one turn, with the sign told by the side.

## Main definitions and results

* `FloerAnalysis.SpinClass.moved`, `FloerAnalysis.SpinClass.velocity`: the flowed surface.
* `FloerAnalysis.SpinClass.IsSided`: a circle of the surface with a side holding the base point.
* `FloerAnalysis.SpinClass.exists_cap_winds`: the cap and the turns.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree ComplexConjugate

noncomputable section

namespace FloerAnalysis

namespace SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {w : ∀ q : M, TangentSpace (𝓡 3) q} {Θ : ℝ → M → M} {ψ : ℝ × ℝ → M}

omit [T2Space M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The surface carried along by the flow. -/
def moved (Θ : ℝ → M → M) (ψ : ℝ × ℝ → M) (a : ℝ × ℝ × ℝ) : M := Θ a.1 (ψ a.2)

/-- The velocity of the flowed surface. -/
def velocity (Θ : ℝ → M → M) (ψ : ℝ × ℝ → M) (a v : ℝ × ℝ × ℝ) :
    TangentSpace (𝓡 3) (moved Θ ψ a) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) a v

/-- A smooth flow of the field, defined for all times. -/
structure IsFlow (w : ∀ q : M, TangentSpace (𝓡 3) q) (Θ : ℝ → M → M) : Prop where
  /-- The field is smooth. -/
  smooth_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)
  /-- The flow is smooth. -/
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun a : ℝ × M => Θ a.1 a.2
  /-- It starts at the identity. -/
  zero : ∀ q, Θ 0 q = q
  /-- Its orbits are trajectories. -/
  isIntegralCurve : ∀ q, IsMIntegralCurve (fun t => Θ t q) w
  /-- It is a group of maps. -/
  add : ∀ s t q, Θ (s + t) q = Θ s (Θ t q)

/-- The circle `ψ (·, 0)` has on the side `0 < l` the connected set `R` through `z`, all of whose
points tend backwards to the zero `p`, and no trajectory meets `R` or the circle twice. -/
structure IsSided (w : ∀ q : M, TangentSpace (𝓡 3) q) (Θ : ℝ → M → M) (ψ : ℝ × ℝ → M)
    (R : Set M) (p z : M) : Prop where
  /-- The surface is smooth. -/
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ
  /-- The circle closes up. -/
  periodic : ∀ θ, ψ (θ + 2 * π, 0) = ψ (θ, 0)
  /-- The circle is simple. -/
  injOn : InjOn (fun θ => ψ (θ, 0)) (Ico 0 (2 * π))
  /-- The side is connected. -/
  isPreconnected : IsPreconnected R
  /-- It holds the base point. -/
  base_mem : z ∈ R
  /-- It misses the circle. -/
  circle_not_mem : ∀ θ, ψ (θ, 0) ∉ R
  /-- It is the side of positive parameters. -/
  side : ∀ θ, ∀ᶠ l in 𝓝[>] (0 : ℝ), ψ (θ, l) ∈ R
  /-- Its points and those of the circle tend backwards to the zero. -/
  tendsto : ∀ q ∈ R ∪ range (fun θ => ψ (θ, 0)), w q ≠ 0 ∧
    Tendsto (fun t => Θ t q) atBot (𝓝 p)
  /-- No trajectory meets them twice. -/
  once : ∀ q ∈ R ∪ range (fun θ => ψ (θ, 0)), ∀ q' ∈ R ∪ range (fun θ => ψ (θ, 0)),
    ∀ t, Θ t q = q' → q = q'

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The flowed surface is smooth. -/
theorem contMDiff_moved (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun a : ℝ × M => Θ a.1 a.2)
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (moved Θ ψ) :=
  hΘ.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contMDiff.prodMk
    (hψ.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).contMDiff))

/-- The length is homogeneous. -/
theorem len_smul {a : ℝ} (ha : 0 ≤ a) (y : ℝ × ℂ) : len (a • y) = a * len y := by
  rw [len, len, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg ha, smul_eq_mul,
    show (a * y.1) ^ 2 + (a * ‖y.2‖) ^ 2 = a ^ 2 * (y.1 ^ 2 + ‖y.2‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- The point of the plane does not see positive factors. -/
theorem toPlane_smul {a : ℝ} (ha : 0 < a) (y : ℝ × ℂ) : toPlane (a • y) = toPlane y := by
  simp only [toPlane, len_smul ha.le, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul,
    ← mul_sub]
  push_cast
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 ha.ne')]

/-- The scale is homogeneous. -/
theorem planeScale_smul {a : ℝ} (ha : 0 < a) (y : ℝ × ℂ) :
    planeScale (a • y) = a * planeScale y := by
  simp only [planeScale, len_smul ha.le, Prod.smul_fst, smul_eq_mul]
  ring

/-- Off the positive ray the point of the plane and the scale are smooth. -/
theorem contDiffAt_toPlane {y : ℝ × ℂ} (hy : y ≠ 0) (h : y.2 ≠ 0 ∨ y.1 < 0) :
    ContDiffAt ℝ ∞ toPlane y ∧ ContDiffAt ℝ ∞ planeScale y := by
  have hs : ContDiffAt ℝ ∞ (fun v : ℝ × ℂ => v.1 ^ 2 + ‖v.2‖ ^ 2) y :=
    (contDiffAt_fst.pow 2).add ((contDiff_norm_sq ℝ).contDiffAt.comp y contDiffAt_snd)
  have hne : y.1 ^ 2 + ‖y.2‖ ^ 2 ≠ 0 := by
    rw [← len_sq]
    exact (pow_pos (len_pos hy) 2).ne'
  have hl : ContDiffAt ℝ ∞ (fun v : ℝ × ℂ => len v - v.1) y :=
    (hs.sqrt hne).sub contDiffAt_fst
  have hpos : len y - y.1 ≠ 0 := by
    have := planeScale_pos h
    rw [planeScale] at this
    linarith
  have hc : ContDiffAt ℝ ∞ (fun v : ℝ × ℂ => ((len v - v.1 : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y hl
  exact ⟨contDiffAt_snd.mul (hc.inv (Complex.ofReal_ne_zero.2 hpos)), hl.div_const 2⟩

/-- A curve off the positive ray moves radially and in the plane. -/
theorem exists_hasDerivAt_polar {Z : ℝ → ℝ × ℂ} {Z' : ℝ × ℂ} {t : ℝ} (hZ : HasDerivAt Z Z' t)
    (h0 : Z t ≠ 0) (hoff : (Z t).2 ≠ 0 ∨ (Z t).1 < 0) :
    ∃ (c : ℝ) (k : ℂ), HasDerivAt (fun s => toPlane (Z s)) k t ∧
      Z' = c • planePoint (toPlane (Z t)) + planeScale (Z t) • planeVel (toPlane (Z t)) k := by
  obtain ⟨h1, h2⟩ := contDiffAt_toPlane h0 hoff
  have hk := ((h1.differentiableAt (by simp)).comp t hZ.differentiableAt).hasDerivAt
  have hc := ((h2.differentiableAt (by simp)).comp t hZ.differentiableAt).hasDerivAt
  refine ⟨deriv (planeScale ∘ Z) t, _, hk, ?_⟩
  have h3 := hc.smul (hasDerivAt_planePoint hk)
  have hev : ∀ᶠ s in 𝓝 t, (Z s).2 ≠ 0 ∨ (Z s).1 < 0 := by
    rcases hoff with h | h
    · exact ((continuous_snd.tendsto _).comp hZ.continuousAt).eventually
        (isOpen_ne.mem_nhds h) |>.mono fun _ => Or.inl
    · exact ((continuous_fst.tendsto _).comp hZ.continuousAt).eventually
        (gt_mem_nhds h) |>.mono fun _ => Or.inr
  rw [hZ.unique (h3.congr_of_eventuallyEq (hev.mono fun s hs => (smul_planePoint hs).symm))]
  exact add_comm _ _

/-- A positive factor of the vector does not change its spinors. -/
theorem isSpinor_of_smul {v : ℝ × ℂ} {s : ℂ × ℂ} {r : ℝ} (hr : 0 < r) (h : IsSpinor (r • v) s) :
    IsSpinor v s := by
  obtain ⟨h1, h2⟩ := h
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  simp only [len_smul hr.le, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul,
    map_mul, Complex.conj_ofReal] at h1 h2
  push_cast at h1 h2
  refine ⟨mul_left_cancel₀ hr0 ?_, mul_left_cancel₀ hr0 ?_⟩ <;> push_cast
  · linear_combination h1
  · linear_combination h2

/-- Near a positive multiple of the pole the point of the plane is far out. -/
theorem eventually_lt_toPlane {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∀ᶠ y in 𝓝 (c • ((1, 0) : ℝ × ℂ)), y.2 ≠ 0 → R < ‖toPlane y‖ := by
  have h1 : ∀ᶠ y : ℝ × ℂ in 𝓝 (c • ((1, 0) : ℝ × ℂ)), c / 2 < y.1 :=
    (continuous_fst.tendsto _).eventually (lt_mem_nhds (by simp; linarith))
  have h2 : ∀ᶠ y : ℝ × ℂ in 𝓝 (c • ((1, 0) : ℝ × ℂ)), ‖y.2‖ * (max R 0 + 1) < c := by
    have hcont : Continuous fun y : ℝ × ℂ => ‖y.2‖ * (max R 0 + 1) := by fun_prop
    exact (hcont.tendsto _).eventually (gt_mem_nhds (by simp [hc]))
  filter_upwards [h1, h2] with y hy1 hy2 hy
  have hn : 0 < ‖y.2‖ := norm_pos_iff.2 hy
  have hp := planeScale_pos (Or.inl hy)
  rw [planeScale] at hp
  have hsq := len_sq y
  rw [toPlane, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    lt_div_iff₀ (by linarith)]
  have hkey : (len y - y.1) * c ≤ ‖y.2‖ * ‖y.2‖ := by nlinarith
  nlinarith [le_max_left R 0, le_max_right R 0]

/-- The determinant of vectors along a cap. -/
theorem triple_polar (ζ h k : ℂ) (r c c' : ℝ) :
    triple (r • planePoint ζ) (c • planePoint ζ + r • planeVel ζ h)
      (c' • planePoint ζ + r • planeVel ζ k) =
      r ^ 3 * (-4 * (1 + Complex.normSq ζ) * (conj h * k).im) := by
  rw [← triple_planeVel]
  simp [triple]
  ring

variable [CompactSpace M] {p z : M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {R : Set M}

namespace SourceChart

variable (C : SourceChart w Θ L p z)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of the coordinates on the flowed surface. -/
theorem hasFDerivAt_coord (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (moved Θ ψ)) {a : ℝ × ℝ × ℝ}
    (ha : moved Θ ψ a ∈ C.e.source) :
    ∃ A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ, HasFDerivAt (fun b => C.coord (moved Θ ψ b)) A a ∧
      ∀ v, L (moved Θ ψ a) (velocity Θ ψ a v) = C.localMap (C.coord (moved Θ ψ a)) (A v) := by
  have h1 := (C.linear.mDifferentiable.mdifferentiableAt ha).hasMFDerivAt.comp a
    (hΦ.mdifferentiableAt (by simp) (x := a)).hasMFDerivAt
  have h2 : HasFDerivAt (fun b => C.e (moved Θ ψ b))
      (show ℝ × ℝ × ℝ →L[ℝ] R3 from (mfderiv (𝓡 3) (𝓡 3) C.e (moved Θ ψ a)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved Θ ψ) a)) a :=
    hasMFDerivAt_iff_hasFDerivAt.1 h1
  exact ⟨_, (C.ℓ.symm : R3 →L[ℝ] ℝ × ℂ).hasFDerivAt.comp a h2, fun v => C.apply_eq ha _⟩

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- The coordinates of two times of one point are positively proportional. -/
theorem toPlane_coord_eq (hadd : ∀ s t q, Θ (s + t) q = Θ s (Θ t q)) {q : M} {t t' : ℝ}
    (ht : Θ t q ∈ C.dom) (ht' : Θ t' q ∈ C.dom) :
    toPlane (C.coord (Θ t q)) = toPlane (C.coord (Θ t' q)) := by
  wlog hle : t ≤ t' generalizing t t'
  · exact (this ht' ht (le_of_not_ge hle)).symm
  have h := (C.coord_flow ht' (sub_nonpos.2 hle)).2
  rw [← hadd, sub_add_cancel] at h
  rw [h, toPlane_smul (Real.exp_pos _)]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- The coordinates are continuous. -/
theorem continuousOn_coord : ContinuousOn C.coord C.dom :=
  C.ℓ.symm.continuous.comp_continuousOn (C.e.continuousOn.mono inter_subset_left)

omit [CompactSpace M] in
/-- Away from the base point the coordinates on the side and on the circle are off the positive
ray. -/
theorem off_ray (hΘ : IsFlow w Θ) (hS : IsSided w Θ ψ R p z) (hwp : w p = 0) {q : M}
    (hq : q ∈ R ∪ range (fun θ => ψ (θ, 0))) (hqz : q ≠ z) {t : ℝ} (ht : Θ t q ∈ C.dom) :
    C.coord (Θ t q) ≠ 0 ∧ ((C.coord (Θ t q)).2 ≠ 0 ∨ (C.coord (Θ t q)).1 < 0) := by
  have hY : C.coord (Θ t q) ≠ 0 := fun h => (hS.tendsto q hq).1 (by
    have hp' : Θ t q = p := C.injOn_coord ht C.mem_dom (by
      show C.coord (Θ t q) = C.ℓ.symm (C.e p)
      rw [h, C.map_zero', map_zero])
    have := eq_const_of_zero hΘ.smooth_field (hΘ.isIntegralCurve q) (t₀ := t)
      (by rw [hp']; exact hwp) 0
    simp only [hΘ.zero] at this
    rw [this, hp']
    exact hwp)
  refine ⟨hY, or_iff_not_imp_left.2 fun h => ?_⟩
  rw [not_not] at h
  by_contra hle
  have hpos : 0 < (C.coord (Θ t q)).1 :=
    lt_of_le_of_ne (not_lt.1 hle) fun e => hY (Prod.ext e.symm h)
  obtain ⟨u, hu⟩ := C.exists_eq_of_axis hΘ.add hΘ.zero ht hpos
    (Prod.ext (by simp) (by simp [h]))
  exact hqz (hS.once z (Or.inl hS.base_mem) q hq (-t + u)
    (by rw [hΘ.add, ← hu, ← hΘ.add, neg_add_cancel, hΘ.zero])).symm

omit [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The circle is not at the base point. -/
theorem _root_.FloerAnalysis.SpinClass.IsSided.circle_ne (hS : IsSided w Θ ψ R p z) (θ : ℝ) :
    ψ (θ, 0) ≠ z := fun h => hS.circle_not_mem θ (h ▸ hS.base_mem)

omit [CompactSpace M] in
/-- A far time brings the circle into a cap inside the ball. -/
theorem exists_time (hΘ : IsFlow w Θ) (hS : IsSided w Θ ψ R p z) (hwp : w p = 0) :
    ∃ T a b ρ : ℝ, 0 < a ∧ (∀ θ, moved Θ ψ (-T, θ, 0) ∈ C.dom) ∧
      (∀ θ, (planeScale (C.coord (moved Θ ψ (-T, θ, 0))),
        toPlane (C.coord (moved Θ ψ (-T, θ, 0)))) ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ) ∧
      ∀ c ∈ Icc a b ×ˢ closedBall (0 : ℂ) ρ, c.1 • planePoint c.2 ∈ C.coordBall := by
  have hΘt : ∀ t, Continuous fun q => Θ t q := fun t =>
    hΘ.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hψc : Continuous fun θ : ℝ => ψ (θ, (0 : ℝ)) :=
    hS.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hperfun : Periodic (fun θ => ψ (θ, (0 : ℝ))) (2 * π) := hS.periodic
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, ∀ θ, Θ (-T₀) (ψ (θ, 0)) ∈ C.dom := by
    choose τ hτ using fun θ => ((hS.tendsto _ (Or.inr ⟨θ, rfl⟩)).2.eventually
      (C.isOpen_dom.mem_nhds C.mem_dom)).exists
    obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).elim_finite_subcover
      (fun θ => (fun θ' => Θ (τ θ) (ψ (θ', 0))) ⁻¹' C.dom)
      (fun θ => C.isOpen_dom.preimage ((hΘt _).comp hψc)) fun θ _ => mem_iUnion.2 ⟨θ, hτ θ⟩
    obtain ⟨B, hB⟩ := (F.finite_toSet.image fun θ => -τ θ).bddAbove
    refine ⟨B, fun θ => ?_⟩
    obtain ⟨y, hy, e⟩ := hperfun.exists_mem_Ico₀ (by positivity) θ
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hF (Ico_subset_Icc_self hy))
    rw [e]
    have h1 := (C.coord_flow (show Θ (τ i) (ψ (y, 0)) ∈ C.dom from hyi)
      (show -B - τ i ≤ 0 by linarith [hB ⟨i, hi, rfl⟩])).1
    rwa [← hΘ.add, sub_add_cancel] at h1
  set Y₀ : ℝ → ℝ × ℂ := fun θ => C.coord (Θ (-T₀) (ψ (θ, 0))) with hY₀
  have hY₀c : Continuous Y₀ := C.continuousOn_coord.comp_continuous ((hΘt _).comp hψc) hT₀
  have hoff : ∀ θ, Y₀ θ ≠ 0 ∧ ((Y₀ θ).2 ≠ 0 ∨ (Y₀ θ).1 < 0) := fun θ =>
    C.off_ray hΘ hS hwp (Or.inr ⟨θ, rfl⟩) (hS.circle_ne θ) (hT₀ θ)
  have hY₀p : Periodic Y₀ (2 * π) := fun θ => by simp only [hY₀, hS.periodic]
  have hηc : Continuous fun θ => toPlane (Y₀ θ) := continuous_iff_continuousAt.2 fun θ =>
    (contDiffAt_toPlane (hoff θ).1 (hoff θ).2).1.continuousAt.comp hY₀c.continuousAt
  have hsc : Continuous fun θ => planeScale (Y₀ θ) := continuous_iff_continuousAt.2 fun θ =>
    (contDiffAt_toPlane (hoff θ).1 (hoff θ).2).2.continuousAt.comp hY₀c.continuousAt
  obtain ⟨ρ, hρ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hηc.continuousOn
  obtain ⟨θ₁, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.2 (by positivity)) hsc.continuousOn
  obtain ⟨θ₂, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMaxOn
    (nonempty_Icc.2 (by positivity)) hsc.continuousOn
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (f := fun ζ => C.ℓ (planePoint ζ))
    (C.ℓ.continuous.comp continuous_planePoint).continuousOn
  obtain ⟨u, hu, hu0⟩ : ∃ u : ℝ, Real.exp (-u) * planeScale (Y₀ θ₂) * (|K| + 1) < C.δ ∧ 0 ≤ u :=
    ((((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (planeScale (Y₀ θ₂))).mul_const
      (|K| + 1)).eventually (gt_mem_nhds (show 0 * planeScale (Y₀ θ₂) * (|K| + 1) < C.δ by
        simpa using C.δ_pos))).and (eventually_ge_atTop (0 : ℝ))).exists
  have hTeq : ∀ θ, moved Θ ψ (-(T₀ + u), θ, 0) = Θ (-u) (Θ (-T₀) (ψ (θ, 0))) := fun θ => by
    rw [← hΘ.add]
    show Θ (-(T₀ + u)) (ψ (θ, 0)) = _
    ring_nf
  refine ⟨T₀ + u, Real.exp (-u) * planeScale (Y₀ θ₁), Real.exp (-u) * planeScale (Y₀ θ₂), ρ,
    mul_pos (Real.exp_pos _) (planeScale_pos (hoff θ₁).2), fun θ => ?_, fun θ => ?_,
    fun c hc => ?_⟩
  · rw [hTeq]
    exact (C.coord_flow (hT₀ θ) (neg_nonpos.2 hu0)).1
  · obtain ⟨y, hy, e⟩ := hY₀p.exists_mem_Ico₀ (by positivity) θ
    have hy' := Ico_subset_Icc_self hy
    rw [hTeq, (C.coord_flow (hT₀ θ) (neg_nonpos.2 hu0)).2, planeScale_smul (Real.exp_pos _),
      toPlane_smul (Real.exp_pos _), show C.coord (Θ (-T₀) (ψ (θ, 0))) = Y₀ y from e]
    exact ⟨⟨mul_le_mul_of_nonneg_left (hmin hy') (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left (hmax hy') (Real.exp_pos _).le⟩,
      mem_closedBall_zero_iff.2 (hρ y hy')⟩
  · show C.ℓ (c.1 • planePoint c.2) ∈ ball (0 : R3) C.δ
    have hc0 : 0 ≤ c.1 :=
      (mul_pos (Real.exp_pos _) (planeScale_pos (hoff θ₁).2)).le.trans hc.1.1
    rw [map_smul, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
    calc c.1 * ‖C.ℓ (planePoint c.2)‖
        ≤ Real.exp (-u) * planeScale (Y₀ θ₂) * (|K| + 1) :=
          mul_le_mul hc.1.2 ((hK _ hc.2).trans (by linarith [le_abs_self K])) (norm_nonneg _)
            (hc0.trans hc.1.2)
      _ < C.δ := hu

/-- The loop of the circle in the plane at the time `-T`. -/
def loop (ψ : ℝ × ℝ → M) (T : ℝ) (θ : ℝ) : ℂ := toPlane (C.coord (moved Θ ψ (-T, θ, 0)))

/-- The scale of the loop. -/
def radius (ψ : ℝ × ℝ → M) (T : ℝ) (θ : ℝ) : ℝ := planeScale (C.coord (moved Θ ψ (-T, θ, 0)))

omit [CompactSpace M] in
/-- The loop and its scale are continuously differentiable and closed. -/
theorem loop_spec (hΘ : IsFlow w Θ) (hS : IsSided w Θ ψ R p z) (hwp : w p = 0) {T : ℝ}
    (hT : ∀ θ, moved Θ ψ (-T, θ, 0) ∈ C.dom) :
    ContDiff ℝ 1 (C.loop ψ T) ∧ ContDiff ℝ 1 (C.radius ψ T) ∧
      Periodic (C.loop ψ T) (2 * π) ∧ Periodic (C.radius ψ T) (2 * π) ∧
      ∀ θ, C.radius ψ T θ • planePoint (C.loop ψ T θ) = C.coord (moved Θ ψ (-T, θ, 0)) := by
  have hΦ := contMDiff_moved hΘ.smooth hS.smooth
  have hoff : ∀ θ, C.coord (moved Θ ψ (-T, θ, 0)) ≠ 0 ∧
      ((C.coord (moved Θ ψ (-T, θ, 0))).2 ≠ 0 ∨ (C.coord (moved Θ ψ (-T, θ, 0))).1 < 0) := fun θ =>
    C.off_ray hΘ hS hwp (q := ψ (θ, 0)) (Or.inr ⟨θ, rfl⟩) (hS.circle_ne θ) (hT θ)
  have hY : ContDiff ℝ 1 fun θ => C.coord (moved Θ ψ (-T, θ, 0)) :=
    contDiff_iff_contDiffAt.2 fun θ => by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun θ : ℝ => C.e (moved Θ ψ (-T, θ, 0))) θ :=
        ((contMDiffAt_of_mem_maximalAtlas C.linear.1 (hT θ).1).of_le (by simp)).comp θ
          ((hΦ.of_le (by simp)).contMDiffAt.comp θ
            ((contDiff_const (c := -T)).prodMk
              (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))).contMDiff.contMDiffAt)
      exact C.ℓ.symm.contDiff.contDiffAt.comp θ (contMDiffAt_iff_contDiffAt.1 h1)
  refine ⟨contDiff_iff_contDiffAt.2 fun θ =>
      ((contDiffAt_toPlane (hoff θ).1 (hoff θ).2).1.of_le (by simp)).comp θ hY.contDiffAt,
    contDiff_iff_contDiffAt.2 fun θ =>
      ((contDiffAt_toPlane (hoff θ).1 (hoff θ).2).2.of_le (by simp)).comp θ hY.contDiffAt,
    fun θ => ?_, fun θ => ?_, fun θ => smul_planePoint (hoff θ).2⟩ <;>
    simp only [loop, radius, moved, hS.periodic]

omit [CompactSpace M] in
/-- The velocity of the loop, and the direction towards the side, in the coordinates. -/
theorem loop_directions (hΘ : IsFlow w Θ) (hS : IsSided w Θ ψ R p z) (hwp : w p = 0) {T : ℝ}
    (hT : ∀ θ, moved Θ ψ (-T, θ, 0) ∈ C.dom) (θ : ℝ) :
    (∃ c : ℝ, L _ (velocity Θ ψ (-T, θ, 0) (0, 1, 0)) =
        C.localMap (C.coord (moved Θ ψ (-T, θ, 0))) (c • planePoint (C.loop ψ T θ) +
          C.radius ψ T θ • planeVel (C.loop ψ T θ) (deriv (C.loop ψ T) θ))) ∧
      ∃ (c : ℝ) (k : ℂ), HasDerivAt (fun l => toPlane (C.coord (moved Θ ψ (-T, θ, l)))) k 0 ∧
        L _ (velocity Θ ψ (-T, θ, 0) (0, 0, 1)) =
          C.localMap (C.coord (moved Θ ψ (-T, θ, 0))) (c • planePoint (C.loop ψ T θ) +
            C.radius ψ T θ • planeVel (C.loop ψ T θ) k) := by
  obtain ⟨A, hA, hAv⟩ := C.hasFDerivAt_coord (contMDiff_moved hΘ.smooth hS.smooth) (hT θ).1
  obtain ⟨hY0, hYoff⟩ := C.off_ray hΘ hS hwp (q := ψ (θ, 0)) (Or.inr ⟨θ, rfl⟩) (hS.circle_ne θ)
    (hT θ)
  have h1 : HasDerivAt (fun x : ℝ => ((-T, x, 0) : ℝ × ℝ × ℝ)) (0, 1, 0) θ :=
    (hasDerivAt_const θ (-T)).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
  have h2 : HasDerivAt (fun x : ℝ => ((-T, θ, x) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
    (hasDerivAt_const _ (-T)).prodMk ((hasDerivAt_const _ θ).prodMk (hasDerivAt_id (0 : ℝ)))
  have e1 : HasDerivAt (fun x => C.coord (moved Θ ψ (-T, x, 0))) (A (0, 1, 0)) θ :=
    HasFDerivAt.comp_hasDerivAt (l := fun b => C.coord (moved Θ ψ b)) θ hA h1
  have e2 : HasDerivAt (fun x => C.coord (moved Θ ψ (-T, θ, x))) (A (0, 0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun b => C.coord (moved Θ ψ b)) 0 hA h2
  refine ⟨?_, ?_⟩
  · obtain ⟨c, k, hk, e⟩ := exists_hasDerivAt_polar e1 hY0 hYoff
    refine ⟨c, ?_⟩
    rw [hAv, e, show deriv (C.loop ψ T) θ = k from hk.deriv]
    rfl
  · obtain ⟨c, k, hk, e⟩ := exists_hasDerivAt_polar e2 hY0 hYoff
    exact ⟨c, k, hk, by rw [hAv, e]; rfl⟩

omit [CompactSpace M] in
/-- **The turning of the loop**: one turn, forwards when the side of the base point is on the
right. -/
theorem winds_loop (hΘ : IsFlow w Θ) (hS : IsSided w Θ ψ R p z) (hwp : w p = 0)
    (hLi : ∀ q, Injective (L q))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) {T : ℝ}
    (hT : ∀ θ, moved Θ ψ (-T, θ, 0) ∈ C.dom) {ν : ℤ} (hν : ν = 1 ∨ ν = -1)
    (hdet : ∀ θ, 0 < (ν : ℝ) * triple (L _ (w (moved Θ ψ (-T, θ, 0))))
      (L _ (velocity Θ ψ (-T, θ, 0) (0, 1, 0))) (L _ (velocity Θ ψ (-T, θ, 0) (0, 0, 1)))) :
    (∀ θ, deriv (C.loop ψ T) θ ≠ 0) ∧ Winds (deriv (C.loop ψ T)) ν := by
  obtain ⟨hη, -, hηp, -, hYeq⟩ := C.loop_spec hΘ hS hwp hT
  set η := C.loop ψ T with hηdef
  have hΘt : ∀ t, Continuous fun q => Θ t q := fun t =>
    hΘ.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hoff : ∀ θ, (C.coord (moved Θ ψ (-T, θ, 0))).2 ≠ 0 ∨
      (C.coord (moved Θ ψ (-T, θ, 0))).1 < 0 := fun θ =>
    (C.off_ray hΘ hS hwp (q := ψ (θ, 0)) (Or.inr ⟨θ, rfl⟩) (hS.circle_ne θ) (hT θ)).2
  have hsign : ∀ θ, ∃ k, HasDerivAt (fun l => toPlane (C.coord (moved Θ ψ (-T, θ, l)))) k 0 ∧
      (ν : ℝ) * (conj (deriv η θ) * k).im < 0 := by
    intro θ
    obtain ⟨⟨c₁, h1⟩, c₂, k, hk, h2⟩ := C.loop_directions hΘ hS hwp hT θ
    refine ⟨k, hk, ?_⟩
    have hD := hdet θ
    rw [C.apply_field (hT θ).1, h1, h2] at hD
    change 0 < (ν : ℝ) * triple ((C.localMap _).toLinearMap _) ((C.localMap _).toLinearMap _)
      ((C.localMap _).toLinearMap _) at hD
    rw [triple_map, ← hYeq θ, triple_polar] at hD
    have hdetpos := (C.localMap_spec hLi hLc).2.2
      (C.radius ψ T θ • planePoint (η θ)) (by
        rw [hYeq]
        show C.ℓ (C.ℓ.symm (C.e _)) ∈ ball (0 : R3) C.δ
        rw [C.ℓ.apply_symm_apply]
        exact (hT θ).2)
    have hrpos : 0 < C.radius ψ T θ := planeScale_pos (hoff θ)
    have hn := Complex.normSq_nonneg (η θ)
    set D := LinearMap.det (C.localMap (C.radius ψ T θ • planePoint (η θ))).toLinearMap
    have hQ : 0 < D * C.radius ψ T θ ^ 3 * 4 * (1 + Complex.normSq (η θ)) := by positivity
    by_contra hge
    nlinarith [mul_nonneg hQ.le (not_lt.1 hge)]
  have hreg : ∀ θ, deriv η θ ≠ 0 := fun θ h => by
    obtain ⟨k, -, hk⟩ := hsign θ
    simp [h] at hk
  have hinj : InjOn η (Ico 0 (2 * π)) := fun θ hθ θ' hθ' h => by
    refine hS.injOn hθ hθ' ?_
    have hr : ∀ θ, 0 < C.radius ψ T θ := fun θ => planeScale_pos (hoff θ)
    have h1 := C.eq_flow_of_smul hΘ.add hΘ.zero (hT θ) (hT θ') (div_pos (hr θ) (hr θ')) (by
      rw [← hYeq, ← hYeq, h, smul_smul, div_mul_cancel₀ _ (hr θ').ne'])
    simp only [moved] at h1
    refine (hS.once _ (Or.inr ⟨θ', rfl⟩) _ (Or.inr ⟨θ, rfl⟩)
      (Real.log (C.radius ψ T θ / C.radius ψ T θ')) ?_).symm
    have h2 := congrArg (Θ T) h1
    rwa [← hΘ.add, add_neg_cancel, hΘ.zero, ← hΘ.add, ← hΘ.add,
      show T + Real.log (C.radius ψ T θ / C.radius ψ T θ') + -T =
        Real.log (C.radius ψ T θ / C.radius ψ T θ') by ring, eq_comm] at h2
  refine ⟨hreg, ?_⟩
  have : PreconnectedSpace R := Subtype.preconnectedSpace hS.isPreconnected
  choose τ hτ using fun q : R => ((hS.tendsto q (Or.inl q.2)).2.eventually
    (C.isOpen_dom.mem_nhds C.mem_dom)).exists
  set f : R → ℂ := fun q => toPlane (C.coord (Θ (τ q) q)) with hf
  set x₀ : R := ⟨z, hS.base_mem⟩
  have hfeq : ∀ (q : R) (t : ℝ), Θ t q ∈ C.dom → f q = toPlane (C.coord (Θ t q)) :=
    fun q t ht => C.toPlane_coord_eq hΘ.add (hτ q) ht
  have hne : ∀ q : R, q ≠ x₀ → (q : M) ≠ z := fun q hq h => hq (Subtype.ext h)
  have hcontat : ∀ q : R, ContinuousAt (fun q' : R => C.coord (Θ (τ q) q')) q := fun q =>
    ContinuousAt.comp (g := C.coord) (f := fun q' : R => Θ (τ q) q')
      (C.continuousOn_coord.continuousAt (C.isOpen_dom.mem_nhds (hτ q)))
      ((hΘt (τ q)).comp continuous_subtype_val).continuousAt
  have hnear : ∀ q : R, ∀ᶠ q' : R in 𝓝 q, Θ (τ q) q' ∈ C.dom := fun q =>
    ((hΘt (τ q)).comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (C.isOpen_dom.mem_nhds (hτ q))
  have hfc : ∀ q, q ≠ x₀ → ContinuousAt f q := fun q hq => by
    have ho := C.off_ray hΘ hS hwp (Or.inl q.2) (hne q hq) (hτ q)
    exact (ContinuousAt.comp (g := toPlane) (f := fun q' : R => C.coord (Θ (τ q) q'))
      (contDiffAt_toPlane ho.1 ho.2).1.continuousAt (hcontat q)).congr
      ((hnear q).mono fun q' h => (hfeq q' _ h).symm)
  have hfoff : ∀ q, q ≠ x₀ → f q ∉ range η := by
    rintro q hq ⟨θ, hθ⟩
    have ho := C.off_ray hΘ hS hwp (Or.inl q.2) (hne q hq) (hτ q)
    have hr : 0 < C.radius ψ T θ := planeScale_pos (hoff θ)
    have h1 := C.eq_flow_of_smul hΘ.add hΘ.zero (hτ q) (hT θ)
      (div_pos (planeScale_pos ho.2) hr) (by
        rw [← hYeq θ, smul_smul, div_mul_cancel₀ _ hr.ne', hθ]
        exact (smul_planePoint ho.2).symm)
    simp only [moved] at h1
    set a := Real.log (planeScale (C.coord (Θ (τ q) q)) / C.radius ψ T θ)
    have h2 := congrArg (Θ (T + -a)) h1
    rw [← hΘ.add, ← hΘ.add, ← hΘ.add, show T + -a + a + -T = 0 by ring, hΘ.zero] at h2
    have h3 := hS.once q (Or.inl q.2) (ψ (θ, 0)) (Or.inr ⟨θ, rfl⟩) _ h2
    exact hS.circle_not_mem θ (h3 ▸ q.2)
  have hinf : ∀ B, ∀ᶠ q in 𝓝 x₀, q ≠ x₀ → B < ‖f q‖ := fun B => by
    obtain ⟨c, hc, he⟩ := C.coord_trajectory hΘ.add (t := τ x₀) (hτ x₀)
    have ht : Tendsto (fun q' : R => C.coord (Θ (τ x₀) q')) (𝓝 x₀)
        (𝓝 (c • ((1, 0) : ℝ × ℂ))) := he ▸ (hcontat x₀).tendsto
    filter_upwards [ht.eventually (eventually_lt_toPlane hc B), hnear x₀,
      ht.eventually ((continuous_fst.tendsto _).eventually
        (lt_mem_nhds (show 0 < (c • ((1, 0) : ℝ × ℂ)).1 by simpa using hc)))] with q h1 h2 h3 hq
    rw [hfeq q _ h2]
    exact h1 ((C.off_ray hΘ hS hwp (Or.inl q.2) (hne q hq) h2).2.resolve_right h3.le.not_gt)
  have hcase : ∀ θ, ∃ (g : ℝ → ℂ) (k : ℂ), HasDerivAt g k 0 ∧ g 0 = η θ ∧
      (ν : ℝ) * (conj (deriv η θ) * k).im < 0 ∧ ∀ᶠ l in 𝓝[>] 0, ∃ q ≠ x₀, f q = g l := by
    intro θ
    obtain ⟨k, hk, hneg⟩ := hsign θ
    refine ⟨fun l => toPlane (C.coord (moved Θ ψ (-T, θ, l))), k, hk, rfl, hneg, ?_⟩
    have hcont : Continuous fun l : ℝ => ψ (θ, l) :=
      hS.smooth.continuous.comp (continuous_const.prodMk continuous_id)
    have hnez : ∀ᶠ l in 𝓝[>] (0 : ℝ), ψ (θ, l) ≠ z :=
      eventually_nhdsWithin_of_eventually_nhds (hcont.continuousAt.eventually_ne (hS.circle_ne θ))
    have hdom : ∀ᶠ l in 𝓝[>] (0 : ℝ), Θ (-T) (ψ (θ, l)) ∈ C.dom :=
      eventually_nhdsWithin_of_eventually_nhds (((hΘt _).comp hcont).continuousAt.preimage_mem_nhds
        (C.isOpen_dom.mem_nhds (hT θ)))
    filter_upwards [hS.side θ, hnez, hdom] with l h1 h2 h3
    exact ⟨⟨ψ (θ, l), h1⟩, fun h => h2 (congrArg Subtype.val h), hfeq _ _ h3⟩
  rcases hν with rfl | rfl
  · exact winds_deriv_of_right hη hreg hηp hinj x₀ hfc hfoff hinf fun θ => by
      obtain ⟨g, k, h1, h2, h3, h4⟩ := hcase θ
      exact ⟨g, k, h1, h2, by simpa using h3, h4⟩
  · have hder : ∀ θ, deriv (fun t => conj (η t)) θ = conj (deriv η θ) := fun θ =>
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
        (hη.differentiable one_ne_zero θ).hasDerivAt).deriv
    have h := winds_deriv_of_right (η := fun t => conj (η t))
      (Complex.conjCLE.contDiff.comp hη) (fun θ => by rw [hder]; simpa using hreg θ)
      (fun θ => by simp only [hηp θ])
      (fun s hs t ht h => hinj hs ht ((starRingEnd ℂ).injective h))
      x₀ (f := fun q => conj (f q))
      (fun q hq => Complex.continuous_conj.continuousAt.comp (hfc q hq))
      (fun q hq ⟨θ, hθ⟩ => hfoff q hq ⟨θ, (starRingEnd ℂ).injective hθ⟩)
      (fun B => (hinf B).mono fun q h hq => by simpa using h hq) fun θ => by
        obtain ⟨g, k, h1, h2, h3, h4⟩ := hcase θ
        refine ⟨fun l => conj (g l), conj k,
          Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1,
          by simp only [h2], ?_, h4.mono fun l ⟨q, hq, e⟩ => ⟨q, hq, by simp only [e]⟩⟩
        rw [hder, Complex.conj_conj]
        simp at h3 ⊢
        linarith
    rw [show deriv (fun t => conj (η t)) = fun θ => conj (deriv η θ) from funext hder] at h
    simpa using h.conj

end SourceChart

/-- **The end at a source.**  The circle of a sided surface, flowed far backwards, lies on a
compact set of points with the source as backward limit and off the trajectory of the base point,
on which every lift of the field gives its velocity the turns `-ν`, where `ν` is the orientation
of the circle followed by the direction towards the side. -/
theorem exists_cap_winds (hΘ : IsFlow w Θ) (hS : IsSided w Θ ψ R p z)
    (hLi : ∀ q, Injective (L q)) (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {e : OpenPartialHomeomorph M R3} (hlin : IsLinearIn w e fun _ => 1) (hp : p ∈ e.source)
    (hep : e p = 0) (hwp : w p = 0) {ν : ℤ} (hν : ν = 1 ∨ ν = -1)
    (hdet : ∀ t θ, 0 < (ν : ℝ) * triple (L _ (w (moved Θ ψ (t, θ, 0))))
      (L _ (velocity Θ ψ (t, θ, 0) (0, 1, 0))) (L _ (velocity Θ ψ (t, θ, 0) (0, 0, 1)))) :
    ∃ (P : Set M) (T : ℝ), IsCompact P ∧
      (∀ q ∈ P, w q ≠ 0 ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p) ∧ ∀ t, Θ t z ≠ q) ∧
      (∀ θ, moved Θ ψ (-T, θ, 0) ∈ P) ∧
      ∀ s : M → ℂ × ℂ, ContinuousOn s P → (∀ q ∈ P, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
        Winds (fun θ => normal (s (moved Θ ψ (-T, θ, 0)))
          (L _ (velocity Θ ψ (-T, θ, 0) (0, 1, 0)))) (-ν) := by
  have hzS := hS.tendsto z (Or.inl hS.base_mem)
  obtain ⟨C⟩ := exists_sourceChart (L := L) hΘ.smooth_field hΘ.isIntegralCurve hΘ.zero hLi hlin hp
    hep hzS.2 fun t h => hzS.1 (by
      have := eq_const_of_zero hΘ.smooth_field (hΘ.isIntegralCurve z) (t₀ := t)
        (by rw [h]; exact hwp) 0
      simp only [hΘ.zero] at this
      rw [this, h]
      exact hwp)
  obtain ⟨hLmc, hLmi, -⟩ := C.localMap_spec hLi hLc
  obtain ⟨T, a, b, ρ, ha, hT, hmem, hball⟩ := C.exists_time hΘ hS hwp
  obtain ⟨hη, hr, hηp, hrp, hYeq⟩ := C.loop_spec hΘ hS hwp hT
  obtain ⟨hreg, hturn⟩ := C.winds_loop hΘ hS hwp hLi hLc hT hν (hdet (-T))
  set K := Icc a b ×ˢ closedBall (0 : ℂ) ρ
  set point : ℝ × ℂ → M := fun c => C.e.symm (C.ℓ (c.1 • planePoint c.2))
  have hpc : ContinuousOn point K :=
    C.e.continuousOn_symm.comp ((C.ℓ.continuous.comp
      (continuous_fst.smul (continuous_planePoint.comp continuous_snd))).continuousOn)
      fun c hc => C.ball_subset (hball c hc)
  have hpt : ∀ c ∈ K, point c ∈ C.dom ∧ C.coord (point c) = c.1 • planePoint c.2 := fun c hc => by
    have ht := C.ball_subset (hball c hc)
    refine ⟨⟨C.e.map_target ht, ?_⟩, ?_⟩
    · rw [mem_preimage, C.e.right_inv ht]
      exact hball c hc
    · show C.ℓ.symm (C.e (C.e.symm _)) = _
      rw [C.e.right_inv ht, C.ℓ.symm_apply_apply]
  have hcurve : ∀ θ, point (C.radius ψ T θ, C.loop ψ T θ) = moved Θ ψ (-T, θ, 0) := fun θ =>
    C.injOn_coord (hpt _ (hmem θ)).1 (hT θ) ((hpt _ (hmem θ)).2.trans (hYeq θ))
  refine ⟨point '' K, T, (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn hpc,
    ?_, fun θ => ⟨_, hmem θ, hcurve θ⟩, fun s hs hsp => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨hd, hcoord⟩ := hpt c hc
    have hc0 : 0 < c.1 := ha.trans_le hc.1.1
    refine ⟨fun h => ?_, ?_, fun t h => ?_⟩
    · have h1 := C.apply_field (q := point c) hd.1
      rw [h, map_zero, hcoord] at h1
      exact smul_ne_zero hc0.ne' (planePoint_ne_zero c.2)
        (hLmi _ (hball c hc) (h1.symm.trans (map_zero _).symm))
    · have hy : Tendsto (fun t => C.e.symm (Real.exp t • C.e (point c))) atBot (𝓝 p) := by
        have h1 : Tendsto (fun t => Real.exp t • C.e (point c)) atBot (𝓝 (0 : R3)) := by
          simpa using Real.tendsto_exp_atBot.smul_const (C.e (point c))
        have h2 := (C.e.continuousAt_symm (C.ball_subset (mem_ball_self C.δ_pos))).tendsto.comp h1
        rwa [← C.map_zero', C.e.left_inv C.mem_source] at h2
      refine hy.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht => ?_)
      rw [← C.flow_eq _ hd.2 t ht, C.e.left_inv hd.1]
    · obtain ⟨c', hc', he⟩ := C.coord_trajectory hΘ.add (t := t) (h ▸ hd)
      rw [h, hcoord] at he
      have h2 : c.1 • (2 * c.2) = c' • (0 : ℂ) := congrArg Prod.snd he
      rw [smul_zero, smul_eq_zero, or_iff_right hc0.ne', mul_eq_zero] at h2
      have h3 : c.1 * (Complex.normSq c.2 - 1) = c' * 1 := congrArg Prod.fst he
      simp [h2.resolve_left two_ne_zero] at h3
      linarith
  have hsK : ContinuousOn (fun c => s (point c)) K := hs.comp hpc fun c hc => mem_image_of_mem _ hc
  have hspK : ∀ c ∈ K,
      IsSpinor (C.localMap (c.1 • planePoint c.2) (planePoint c.2)) (s (point c)) ∧
        s (point c) ≠ 0 := fun c hc => by
    obtain ⟨h1, h2⟩ := hsp _ (mem_image_of_mem point hc)
    rw [C.apply_field (hpt c hc).1.1, (hpt c hc).2, map_smul] at h1
    exact ⟨isSpinor_of_smul (ha.trans_le hc.1.1) h1, h2⟩
  have hball0 : (0 : ℝ × ℂ) ∈ C.coordBall := by
    show C.ℓ 0 ∈ ball (0 : R3) C.δ
    rw [map_zero]
    exact mem_ball_self C.δ_pos
  have hcap := cap_winds
    ((convex_ball (0 : R3) C.δ).linear_preimage C.ℓ.toLinearEquiv.toLinearMap)
    hball0 hball hLmc hLmi C.det_pos hsK hspK hr.continuous hrp hη hreg hηp hmem hturn
  have hscale := winds_zero_of_convex (convex_Ioi (0 : ℝ))
    (μ := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousOn
    (fun x hx => Complex.ofReal_ne_zero.2 hx.ne') hr.continuous
    (fun θ => ha.trans_le (hmem θ).1.1) hrp
  have hfinal := hscale.mul hcap
  rw [zero_add] at hfinal
  convert hfinal using 1
  funext θ
  obtain ⟨⟨c, hc⟩, -⟩ := C.loop_directions hΘ hS hwp hT θ
  have hzero := normal_eq_zero (hspK (C.radius ψ T θ, C.loop ψ T θ) (hmem θ)).1
  simp only [hcurve θ, hYeq θ] at hzero
  have hlinear : ∀ (σ : ℂ × ℂ) (U V : ℝ × ℂ), normal σ (U + V) = normal σ U + normal σ V :=
    fun σ U V => by simp only [normal_eq, Prod.fst_add, Prod.snd_add, map_add]; push_cast; ring
  simp only [hcurve θ, hYeq θ]
  rw [hc, map_add, map_smul, map_smul, hlinear, normal_smul, normal_smul]
  show ((c : ℝ) : ℂ) * normal _ _ + _ = _
  rw [hzero, mul_zero, zero_add]

end SpinClass

end FloerAnalysis
