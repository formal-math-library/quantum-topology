/-
Gluing a field and a height to a side flow along the edge of its side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Gluing to a side flow

A field outside the side of a flow which crosses the edge in the same directions is continued by
the field of the flow in a thin collar outside the edge, so the flow itself is unchanged.  Its
height is matched with that of the flow by way of a multiple of `s - K s h`, which increases near
the edge along every field that crosses it in these directions.  Two heights with the sign of
`s` on the edge blend, the outer one times a large constant, into one that increases: the rate of
the weight times the difference is non-negative on the edge and flat where `s` vanishes.

## Main results

* `Canon.Sutured.exists_blend_height`: two heights blend in thin collars.
* `Canon.Sutured.SideFlow.exists_gluing`: the glued field and height.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The weight that rises from zero at `p` to one at `q`. -/
def riseWeight (p q t : ℝ) : ℝ := smoothTransition ((t - p) / (q - p))

theorem contDiff_riseWeight (p q : ℝ) : ContDiff ℝ ∞ (riseWeight p q) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem riseWeight_mem_Icc (p q t : ℝ) : riseWeight p q t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The weight is constant off the interval and its derivative vanishes there. -/
theorem riseWeight_of_le {p q t : ℝ} (hpq : p < q) :
    (t ≤ p → riseWeight p q t = 0 ∧ deriv (riseWeight p q) t = 0) ∧
      (q ≤ t → riseWeight p q t = 1 ∧ deriv (riseWeight p q) t = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : riseWeight p q t = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    exact ⟨h0, IsLocalMin.deriv_eq_zero <| Eventually.of_forall fun u =>
      h0.trans_le (riseWeight_mem_Icc p q u).1⟩
  · have h1 : riseWeight p q t = 1 :=
      smoothTransition.one_of_one_le (by rw [one_le_div (sub_pos.2 hpq)]; linarith)
    exact ⟨h1, IsLocalMax.deriv_eq_zero <| Eventually.of_forall fun u =>
      (riseWeight_mem_Icc p q u).2.trans h1.ge⟩

/-- The slope of the weight is at most a constant over the length of the interval. -/
theorem exists_deriv_riseWeight_le :
    ∃ C, ∀ p q, p < q → ∀ t, deriv (riseWeight p q) t ∈ Icc 0 (C / (q - p)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨C, fun p q hpq t => ?_⟩
  have hmono : Monotone (riseWeight p q) := fun a b hab => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  refine ⟨hmono.deriv_nonneg, ?_⟩
  have hd : deriv (riseWeight p q) t = deriv smoothTransition ((t - p) / (q - p)) / (q - p) := by
    have h1 := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((t - p) / (q - p))).hasDerivAt.comp t (((hasDerivAt_id t).sub_const p).div_const (q - p))
    rw [show riseWeight p q = smoothTransition ∘ fun u => (id u - p) / (q - p) from rfl, h1.deriv]
    ring
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  by_cases hu : (t - p) / (q - p) ∈ Icc (0 : ℝ) 1
  · rw [hd]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hC _ hu)) (by linarith)
  · rw [mem_Icc, not_and_or, not_le, not_le, div_neg_iff, lt_div_iff₀ (sub_pos.2 hpq)] at hu
    have h0 : deriv (riseWeight p q) t = 0 := by
      rcases hu with (⟨-, h'⟩ | ⟨h', -⟩) | h'
      · linarith
      · exact ((riseWeight_of_le hpq).1 (by linarith)).2
      · exact ((riseWeight_of_le hpq).2 (by linarith)).2
    rw [h0]
    exact div_nonneg hC0 (by linarith)

variable {h s : N → ℝ} {X : N → E3}

/-- The rate of a weight of `h`. -/
private theorem rateAlong_comp {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h) (X : N → E3) (x : N) :
    rateAlong X (fun y => ψ (h y)) x = deriv ψ (h x) * rateAlong X h x := by
  have h1 := (hψ (h x)).hasFDerivAt.hasMFDerivAt.comp x (hh x).hasMFDerivAt
  rw [rateAlong, show (fun y => ψ (h y)) = ψ ∘ h from rfl, h1.mfderiv]
  show fderiv ℝ ψ (h x) (rateAlong X h x) = _
  rw [fderiv_eq_deriv_mul]

/-- The rate of the blend of two functions by a weight of `h`. -/
private theorem rateAlong_blend {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h) {a b : N → ℝ}
    (ha : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) a) (hb : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) b) (M : ℝ)
    (X : N → E3) (x : N) :
    rateAlong X (fun y => ψ (h y) * a y + (1 - ψ (h y)) * (M * b y)) x =
      ψ (h x) * rateAlong X a x + (1 - ψ (h x)) * (M * rateAlong X b x) +
        deriv ψ (h x) * rateAlong X h x * (a x - M * b x) := by
  have hψh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) fun y => ψ (h y) := hψ.mdifferentiable.comp hh
  have h1 := ((hψh x).hasMFDerivAt.mul (ha x).hasMFDerivAt).add
    (((hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) x).sub (hψh x).hasMFDerivAt).mul
      ((hb x).hasMFDerivAt.const_smul M))
  rw [← rateAlong_comp hψ hh X x, rateAlong, rateAlong, rateAlong, rateAlong,
    show (fun y => ψ (h y) * a y + (1 - ψ (h y)) * (M * b y)) =
      (fun y => ψ (h y)) * a + ((fun _ : N => (1 : ℝ)) - fun y => ψ (h y)) * M • b from rfl,
    h1.mfderiv]
  set Dψ : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ψ (h y)) x
  set Da : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x
  set Db : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x
  show (ψ (h x) • Da + a x • Dψ + ((1 - ψ (h x)) • M • Db + (M * b x) • ((0 : E3 →L[ℝ] ℝ) - Dψ)))
    (X x) = ψ (h x) * Da (X x) + (1 - ψ (h x)) * (M * Db (X x)) + Dψ (X x) * (a x - M * b x)
  simp
  ring

/-- The rate of `s - K (s h)`. -/
private theorem rateAlong_steep (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h)
    (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) (K : ℝ) (X : N → E3) (x : N) :
    rateAlong X (fun y => s y - K * (s y * h y)) x =
      rateAlong X s x - K * (s x * rateAlong X h x + h x * rateAlong X s x) := by
  have h1 := (hs x).hasMFDerivAt.sub
    (((hs x).hasMFDerivAt.mul (hh x).hasMFDerivAt).const_smul K)
  rw [rateAlong, rateAlong, rateAlong,
    show (fun y => s y - K * (s y * h y)) = s - K • (s * h) from rfl, h1.mfderiv]
  set Ds : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x
  set Dh : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
  show (Ds - K • (s x • Dh + h x • Ds)) (X x) =
    Ds (X x) - K * (s x * Dh (X x) + h x * Ds (X x))
  simp
  ring

/-- The rate along a combination of two fields. -/
private theorem rateAlong_between (w : N → ℝ) (X Y : N → E3) (u : N → ℝ) (x : N) :
    rateAlong (fun y => w y • X y + (1 - w y) • Y y) u x =
      w x * rateAlong X u x + (1 - w x) * rateAlong Y u x := by
  let A : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  show A (w x • X x + (1 - w x) • Y x) = w x * A (X x) + (1 - w x) * A (Y x)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A property near the zeros of `h` holds in a thin collar. -/
private theorem exists_collar [CompactSpace N] (hh : Continuous h) {p : N → Prop}
    (hp : ∀ q, h q = 0 → ∀ᶠ x in 𝓝 q, p x) : ∃ δ > 0, ∀ x, |h x| ≤ δ → p x := by
  set O := interior {x | p x}
  have hpos : ∀ x ∈ Oᶜ, 0 < |h x| := fun x hx =>
    abs_pos.2 fun h0 => hx (mem_interior_iff_mem_nhds.2 (hp x h0))
  rcases (Oᶜ).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x _ => interior_subset (show x ∈ O from ?_)⟩
    exact not_not.1 fun hx => (eq_empty_iff_forall_notMem.1 he x) hx
  obtain ⟨x₀, hx₀, hmin⟩ :=
    isOpen_interior.isClosed_compl.isCompact.exists_isMinOn hne hh.abs.continuousOn
  refine ⟨|h x₀| / 2, half_pos (hpos x₀ hx₀),
    fun x hx => interior_subset (not_not.1 fun hxO => ?_)⟩
  have hle : |h x₀| ≤ |h x| := hmin hxO
  linarith [hpos x₀ hx₀]

variable [IsManifold (𝓡 3) ∞ N]

/-- A chart led by `h`, with the rates read by the derivatives of the functions in it. -/
private theorem exists_coords (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {q : N}
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h q ≠ 0) (X : N → E3) :
    ∃ (e : OpenPartialHomeomorph N E3) (v : E3), q ∈ e.source ∧
      (∀ y ∈ e.source, e y 0 = h y) ∧ v 0 = rateAlong X h q ∧
      ∀ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∃ L : E3 →L[ℝ] ℝ,
        HasStrictFDerivAt (u ∘ e.symm) L (e q) ∧ L v = rateAlong X u q := by
  obtain ⟨e, he, hq, -, -, hev⟩ := exists_chart_function hh hd
  have hes : MDifferentiableAt (𝓡 3) (𝓡 3) e q :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hstrict : ∀ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∃ L : E3 →L[ℝ] ℝ,
      HasStrictFDerivAt (u ∘ e.symm) L (e q) ∧
        L (mfderiv (𝓡 3) (𝓡 3) e q (X q)) = rateAlong X u q := by
    intro u hu
    have hcd : ContDiffAt ℝ ∞ (u ∘ e.symm) (e q) :=
      contMDiffAt_iff_contDiffAt.1 ((hu _).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hq))))
    refine ⟨_, hcd.hasStrictFDerivAt (by simp), ?_⟩
    have heq : u =ᶠ[𝓝 q] (u ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hq] with z hz
      simp [e.left_inv hz]
    rw [rateAlong, heq.mfderiv_eq,
      mfderiv_comp q (hcd.differentiableAt (by simp)).mdifferentiableAt hes, mfderiv_eq_fderiv]
    rfl
  refine ⟨e, mfderiv (𝓡 3) (𝓡 3) e q (X q), hq, hev, ?_, hstrict⟩
  obtain ⟨L, hL, hLv⟩ := hstrict h hh
  have hproj : HasFDerivAt (h ∘ e.symm) (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) (e q) := by
    refine (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds (e.map_source hq)] with z hz
    show h (e.symm z) = z 0
    rw [← hev _ (e.map_target hz), e.right_inv hz]
  rw [← hLv, hL.hasFDerivAt.unique hproj]
  rfl

/-- A product of two functions vanishing at a point of the level `h = 0`, non-negative on that
level, is flat next to it. -/
private theorem eventually_neg_mul_abs_le (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {q : N}
    (hq : h q = 0) (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h q ≠ 0) {u v : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hu0 : u q = 0) (hv0 : v q = 0) (huv : ∀ x, h x = 0 → 0 ≤ u x * v x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 q, -(ε * |h x|) ≤ u x * v x := by
  obtain ⟨e, v₀, hqe, hev, -, hstrict⟩ := exists_coords hh hd (fun _ => (0 : E3))
  obtain ⟨Lu, hLu, -⟩ := hstrict u hu
  obtain ⟨Lv, hLv, -⟩ := hstrict v hv
  have hP := hLu.mul hLv
  rw [show (u ∘ e.symm) (e q) = 0 by simp [e.left_inv hqe, hu0],
    show (v ∘ e.symm) (e q) = 0 by simp [e.left_inv hqe, hv0], zero_smul, zero_smul,
    add_zero, hasStrictFDerivAt_iff_isLittleO] at hP
  have hb := hP.bound hε
  set foot : E3 → E3 := fun z => z - z 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hfoot : foot (e q) = e q := by simp [foot, hev q hqe, hq]
  have hc : ContinuousAt (fun x => (e x, foot (e x))) q :=
    (e.continuousAt hqe).prodMk ((show Continuous foot by fun_prop).continuousAt.comp
      (e.continuousAt hqe))
  have ht : ∀ᶠ x in 𝓝 q, foot (e x) ∈ e.target :=
    ((show Continuous foot by fun_prop).continuousAt.comp (e.continuousAt hqe)).eventually_mem
      (e.open_target.mem_nhds (by simpa [hfoot] using e.map_source hqe))
  have hb' : ∀ᶠ x in 𝓝 q, _ :=
    hc.tendsto.eventually (by simpa [hfoot] using hb)
  filter_upwards [hb', ht, e.open_source.mem_nhds hqe] with x hx hxt hxs
  have hzero : h (e.symm (foot (e x))) = 0 := by
    rw [← hev _ (e.map_target hxt), e.right_inv hxt]
    simp [foot]
  have hnn := huv _ hzero
  have hnorm : ‖e x - foot (e x)‖ = |h x| := by
    simp [foot, norm_smul, hev x hxs]
  simp only [e.left_inv hxs, hnorm] at hx
  linarith [abs_le.1 hx]

/-- On the level `h = 0`, a function that vanishes with `s` and increases along a direction in
which `s` increases is positive next to the zero where `s` is. -/
private theorem eventually_pos_of_rate (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {q : N}
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h q ≠ 0) (hXh : rateAlong X h q = 0) {σ γ : N → ℝ}
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ) (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ γ)
    (hσ0 : σ q = 0) (hγ0 : ∀ x, h x = 0 → σ x = 0 → γ x = 0)
    (hσX : 0 < rateAlong X σ q) (hγX : 0 < rateAlong X γ q) :
    ∀ᶠ x in 𝓝 q, h x = 0 → 0 < σ x → 0 < γ x := by
  obtain ⟨e, v, hqe, hev, hv, hstrict⟩ := exists_coords hh hd X
  obtain ⟨S, hS, hSv⟩ := hstrict σ hσ
  obtain ⟨G, hG, hGv⟩ := hstrict γ hγ
  rw [hasStrictFDerivAt_iff_isLittleO] at hS hG
  set a := rateAlong X σ q
  set b := rateAlong X γ q
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hSv; linarith
  set ε := min a b / (2 * ‖v‖) with hεdef
  have hε : 0 < ε := div_pos (lt_min hσX hγX) (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((hS.bound hε).and (hG.bound hε)).and
      ((continuous_fst.tendsto (e q, e q)).eventually (e.open_target.mem_nhds (e.map_source hqe))))
  have hT : Tendsto (fun x => dist (e x) (e q) + 2 * |σ x| / a * ‖v‖) (𝓝 q) (𝓝 0) := by
    have h1 : ContinuousAt (fun x => dist (e x) (e q) + 2 * |σ x| / a * ‖v‖) q :=
      ((e.continuousAt hqe).dist continuousAt_const).add
        ((((continuousAt_const).mul hσ.continuous.continuousAt.abs).div_const a).mul
          continuousAt_const)
    simpa [ContinuousAt, hσ0] using h1
  filter_upwards [hT.eventually (gt_mem_nhds hr), e.open_source.mem_nhds hqe] with x hx hxs h0 hpos
  set T := 2 * σ x / a
  have hT0 : 0 ≤ T := by positivity
  rw [abs_of_pos hpos] at hx
  have hin : ∀ t ∈ Icc (0 : ℝ) T, dist (e x, e x - t • v) (e q, e q) < r := fun t ht => by
    have h1 : t * ‖v‖ ≤ T * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 hv0.le
    have h2 : dist (e x - t • v) (e q) ≤ dist (e x) (e q) + t * ‖v‖ := by
      refine (dist_triangle _ (e x) _).trans (le_of_eq ?_)
      rw [dist_eq_norm (e x - t • v) (e x), sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht.1, add_comm]
    have h3 : 0 ≤ t * ‖v‖ := mul_nonneg ht.1 hv0.le
    rw [Prod.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have hest : ∀ t ∈ Icc (0 : ℝ) T, e x - t • v ∈ e.target ∧
      |σ x - σ (e.symm (e x - t • v)) - t * a| ≤ t * (a / 2) ∧
      |γ x - γ (e.symm (e x - t • v)) - t * b| ≤ t * (b / 2) := fun t ht => by
    obtain ⟨⟨hs', hg'⟩, -⟩ := hball (hin t ht)
    have htar : e x - t • v ∈ e.target := by
      have := hball (y := (e x - t • v, e x - t • v)) ?_
      · exact this.2
      · have := hin t ht
        rw [Prod.dist_eq, max_lt_iff] at this
        rw [Prod.dist_eq]
        exact max_lt this.2 this.2
    simp only [comp_apply, e.left_inv hxs, sub_sub_cancel, map_smul, hSv, hGv, smul_eq_mul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hs' hg'
    refine ⟨htar, hs'.trans ?_, hg'.trans ?_⟩
    · calc ε * (t * ‖v‖) = t * (min a b / 2) := by rw [hεdef]; field_simp
        _ ≤ t * (a / 2) := mul_le_mul_of_nonneg_left (by linarith [min_le_left a b]) ht.1
    · calc ε * (t * ‖v‖) = t * (min a b / 2) := by rw [hεdef]; field_simp
        _ ≤ t * (b / 2) := mul_le_mul_of_nonneg_left (by linarith [min_le_right a b]) ht.1
  have hcont : ContinuousOn (fun t => σ (e.symm (e x - t • v))) (Icc 0 T) :=
    hσ.continuous.comp_continuousOn
      (e.continuousOn_symm.comp (by fun_prop) fun t ht => (hest t ht).1)
  have hle : σ (e.symm (e x - T • v)) ≤ 0 := by
    have h1 := (abs_le.1 (hest T (right_mem_Icc.2 hT0)).2.1).1
    have h2 : T * a = 2 * σ x := by rw [show T = 2 * σ x / a from rfl]; field_simp
    linarith
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hT0 hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, by simp [e.left_inv hxs, hpos.le]⟩)
  obtain ⟨htt, hs', hg'⟩ := hest t ht
  simp only at htz
  have hh0 : h (e.symm (e x - t • v)) = 0 := by
    rw [← hev _ (e.map_target htt), e.right_inv htt]
    simp [hev x hxs, h0, hv, hXh]
  rw [htz, sub_zero] at hs'
  rw [hγ0 _ hh0 htz, sub_zero] at hg'
  have ht0 : 0 < t := ht.1.lt_of_ne fun h' => by
    rw [← h', zero_smul, sub_zero, e.left_inv hxs] at htz
    linarith
  nlinarith [abs_le.1 hg']

/-- A field crosses the edge of a side outwards where `0 < s` and inwards where `s < 0`. -/
private structure IsCrossing (h s : N → ℝ) (X : N → E3) : Prop where
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)
  rate_edge : ∃ c : N → ℝ, Continuous c ∧
    ∀ x, h x = 0 → 0 < c x ∧ rateAlong X h x = -(c x * s x)
  rate_sign : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong X s x

/-- A multiple of a height with the sign of `s` on the edge outgrows any other there. -/
private theorem exists_multiple_gt (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hX : IsCrossing h s X) {a b : N → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b)
    (has : ∀ x, h x = 0 → (0 < a x ↔ 0 < s x) ∧ (a x = 0 ↔ s x = 0))
    (hbs : ∀ x, h x = 0 → (0 < b x ↔ 0 < s x) ∧ (b x = 0 ↔ s x = 0))
    (hbX : ∀ x, h x = 0 → 0 < rateAlong X b x) :
    ∃ M > 0, ∀ x, h x = 0 → s x ≠ 0 → 0 < s x * (M * b x - a x) := by
  have hsb : ∀ x, h x = 0 → s x ≠ 0 → 0 < s x * b x := fun x hx hne => by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne (not_lt.1 fun hb' => ?_) fun hb' => ?_)
      · linarith [(hbs x hx).1.1 hb']
      · exact hne ((hbs x hx).2.1 hb')
    · exact mul_pos hpos ((hbs x hx).1.2 hpos)
  have hmono : ∀ {M M' : ℝ}, M ≤ M' → ∀ x, h x = 0 → s x ≠ 0 →
      0 < s x * (M * b x - a x) → 0 < s x * (M' * b x - a x) := fun hMM x hx hne hp => by
    nlinarith [hsb x hx hne]
  have hloc : ∀ q, h q = 0 → ∃ M : ℝ, ∀ᶠ x in 𝓝 q,
      h x = 0 → s x ≠ 0 → 0 < s x * (M * b x - a x) := by
    intro q hq
    by_cases hsq : s q = 0
    · obtain ⟨M, hM⟩ := exists_gt (rateAlong X a q / rateAlong X b q)
      rw [div_lt_iff₀ (hbX q hq)] at hM
      obtain ⟨c, -, hc⟩ := hX.rate_edge
      have hXh : rateAlong X h q = 0 := by rw [(hc q hq).2, hsq, mul_zero, neg_zero]
      set g := fun x => M * b x - a x
      have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := (contMDiff_const.mul hb).sub ha
      have hgX : 0 < rateAlong X g q := by
        have h1 := ((hb q).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul M |>.sub
          ((ha q).mdifferentiableAt (by simp)).hasMFDerivAt
        rw [rateAlong, show g = M • b - a from rfl, h1.mfderiv]
        show 0 < M * rateAlong X b q - rateAlong X a q
        linarith
      have hg0 : ∀ x, h x = 0 → s x = 0 → g x = 0 := fun x hx h0 => by
        simp [g, (has x hx).2.2 h0, (hbs x hx).2.2 h0]
      have hpos := eventually_pos_of_rate hh.contMDiff (hh.regular q hq) hXh hs hg hsq hg0
        (hX.rate_sign q hq hsq) hgX
      have hnegY : ∀ u : N → ℝ, rateAlong (fun y => -X y) (fun y => -u y) q = rateAlong X u q :=
        fun u => by
          rw [rateAlong, show (fun y => -u y) = -u from rfl, mfderiv_neg]
          let A : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u q
          show (-A) (-X q) = A (X q)
          simp
      have hneg := eventually_pos_of_rate (X := fun y => -X y) hh.contMDiff (hh.regular q hq)
        (by rw [rateAlong]; exact (map_neg _ _).trans (neg_eq_zero.2 hXh)) hs.neg hg.neg
        (by simp [hsq]) (fun x hx h0 => by simp [hg0 x hx (by simpa using h0)])
        (by rw [hnegY]; exact hX.rate_sign q hq hsq) (by rw [hnegY]; exact hgX)
      refine ⟨M, ?_⟩
      filter_upwards [hpos, hneg] with x hp hn hx hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_pos_of_neg_of_neg hlt (neg_pos.1 (hn hx (neg_pos.2 hlt)))
      · exact mul_pos hgt (hp hx hgt)
    · obtain ⟨M, hM⟩ := exists_gt (s q * a q / (s q * b q))
      rw [div_lt_iff₀ (hsb q hq hsq)] at hM
      have hc : Continuous fun x => s x * (M * b x - a x) :=
        hs.continuous.mul ((continuous_const.mul hb.continuous).sub ha.continuous)
      exact ⟨M, (hc.continuousAt.eventually (lt_mem_nhds (by linarith))).mono fun x hx _ _ => hx⟩
  choose! M hM using hloc
  obtain ⟨t, hts, hcov⟩ := hh.isCompact_zeros.elim_nhds_subcover
    (fun q => interior {x | h x = 0 → s x ≠ 0 → 0 < s x * (M q * b x - a x)})
    fun q hq => interior_mem_nhds.2 (hM q hq)
  obtain ⟨Mt, hMt⟩ := (t.image M).bddAbove
  refine ⟨max Mt 1, lt_max_of_lt_right one_pos, fun x hx hne => ?_⟩
  obtain ⟨q, hqt, hxq⟩ := mem_iUnion₂.1 (hcov hx)
  exact hmono ((hMt (Finset.mem_image_of_mem M hqt)).trans (le_max_left _ _)) x hx hne
    ((interior_subset hxq : x ∈ {x | _}) hx hne)

variable [CompactSpace N]

/-- **Two heights blend.**  With the outer one times a large constant, a weight of slope at most
`C / δ` blends two heights with the sign of `s` on the edge into one that increases along a
crossing field in the collar of width `δ`, for every small `δ`. -/
theorem exists_blend_height (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hXr : ∃ c : N → ℝ, Continuous c ∧
      ∀ x, h x = 0 → 0 < c x ∧ rateAlong X h x = -(c x * s x))
    (hXs : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong X s x) {a b : N → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b)
    (has : ∀ x, h x = 0 → (0 < a x ↔ 0 < s x) ∧ (a x = 0 ↔ s x = 0))
    (hbs : ∀ x, h x = 0 → (0 < b x ↔ 0 < s x) ∧ (b x = 0 ↔ s x = 0))
    (haX : ∀ x, h x = 0 → 0 < rateAlong X a x) (hbX : ∀ x, h x = 0 → 0 < rateAlong X b x) :
    ∃ M > 0, ∀ C > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∀ t, ψ t ∈ Icc (0 : ℝ) 1) → (∀ t, deriv ψ t ∈ Icc 0 (C / δ)) → ∀ x, |h x| ≤ δ →
        0 < rateAlong X (fun y => ψ (h y) * a y + (1 - ψ (h y)) * (M * b y)) x := by
  obtain ⟨M, hM, hgt⟩ := exists_multiple_gt hh hs ⟨hX, hXr, hXs⟩ ha hb has hbs hbX
  refine ⟨M, hM, fun C hC => ?_⟩
  obtain ⟨c, -, hc⟩ := hXr
  have hrh := contMDiff_rateAlong hh.contMDiff hX
  have hra := (contMDiff_rateAlong ha hX).continuous
  have hrb := (contMDiff_rateAlong hb hX).continuous
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ x, h x = 0 →
      η < rateAlong X a x ∧ η < M * rateAlong X b x := by
    rcases {x | h x = 0}.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (eq_empty_iff_forall_notMem.1 he x)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hh.isCompact_zeros.exists_isMinOn hne
      (hra.min (continuous_const.mul hrb)).continuousOn
    have hp : 0 < min (rateAlong X a x₀) (M * rateAlong X b x₀) :=
      lt_min (haX x₀ hx₀) (mul_pos hM (hbX x₀ hx₀))
    refine ⟨_, half_pos hp, fun x hx => lt_min_iff.1 ((half_lt_self hp).trans_le ?_)⟩
    exact hmin hx
  set u := rateAlong X h
  set v := fun x => a x - M * b x
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v := ha.sub (contMDiff_const.mul hb)
  have huv : ∀ x, h x = 0 → s x ≠ 0 → 0 < u x * v x := fun x hx hne => by
    have := mul_pos (hc x hx).1 (hgt x hx hne)
    have he : u x * v x = c x * (s x * (M * b x - a x)) := by
      simp only [u, v, (hc x hx).2]
      ring
    linarith
  have huv0 : ∀ x, h x = 0 → s x = 0 → u x = 0 ∧ v x = 0 := fun x hx h0 =>
    ⟨by simp [u, (hc x hx).2, h0], by simp [v, (has x hx).2.2 h0, (hbs x hx).2.2 h0]⟩
  have hflat : ∀ q, h q = 0 → ∀ᶠ x in 𝓝 q,
      -(η / (2 * C) * |h x|) ≤ u x * v x ∧ η < rateAlong X a x ∧
        η < M * rateAlong X b x := by
    intro q hq
    refine Eventually.and ?_ ((hra.continuousAt.eventually (lt_mem_nhds (hle q hq).1)).and
      ((continuous_const.mul hrb).continuousAt.eventually (lt_mem_nhds (hle q hq).2)))
    by_cases hsq : s q = 0
    · refine eventually_neg_mul_abs_le hh.contMDiff hq (hh.regular q hq) hrh hv
        (huv0 q hq hsq).1 (huv0 q hq hsq).2 (fun x hx => ?_) (by positivity)
      by_cases h0 : s x = 0
      · simp [(huv0 x hx h0).1]
      · exact (huv x hx h0).le
    · refine ((hrh.continuous.mul hv.continuous).continuousAt.eventually
        (lt_mem_nhds (huv q hq hsq))).mono fun x hx => le_trans ?_ hx.le
      exact neg_nonpos.2 (by positivity)
  obtain ⟨δ₀, hδ₀, hcol⟩ := exists_collar hh.contMDiff.continuous hflat
  refine ⟨δ₀, hδ₀, fun δ hδ hδle ψ hψ hψ01 hψ' x hx => ?_⟩
  obtain ⟨hp, hxa, hxb⟩ := hcol x (hx.trans hδle)
  rw [rateAlong_blend hψ (hh.contMDiff.mdifferentiable (by simp))
    (ha.mdifferentiable (by simp)) (hb.mdifferentiable (by simp))]
  obtain ⟨h0, h1⟩ := hψ01 (h x)
  obtain ⟨hd0, hdC⟩ := hψ' (h x)
  have hmain : η ≤ ψ (h x) * rateAlong X a x + (1 - ψ (h x)) * (M * rateAlong X b x) := by
    nlinarith [mul_le_mul_of_nonneg_left hxa.le h0,
      mul_le_mul_of_nonneg_left hxb.le (sub_nonneg.2 h1)]
  have hsmall : deriv ψ (h x) * (η / (2 * C) * |h x|) ≤ η / 2 :=
    calc deriv ψ (h x) * (η / (2 * C) * |h x|) ≤ C / δ * (η / (2 * C) * δ) :=
          mul_le_mul hdC (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
            (by positivity)
      _ = η / 2 := by field_simp
  have := mul_le_mul_of_nonneg_left hp hd0
  rw [mul_assoc]
  linarith

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- On the edge a combination of two functions with the sign of `s` has that sign. -/
private theorem sign_combination {w A B σ : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hA : (0 < A ↔ 0 < σ) ∧ (A = 0 ↔ σ = 0)) (hB : (0 < B ↔ 0 < σ) ∧ (B = 0 ↔ σ = 0)) :
    (0 < w * A + (1 - w) * B ↔ 0 < σ) ∧ (w * A + (1 - w) * B = 0 ↔ σ = 0) := by
  have hn : σ < 0 → A < 0 ∧ B < 0 := fun hσ =>
    ⟨lt_of_le_of_ne (not_lt.1 fun h => by linarith [hA.1.1 h]) fun h => hσ.ne (hA.2.1 h),
      lt_of_le_of_ne (not_lt.1 fun h => by linarith [hB.1.1 h]) fun h => hσ.ne (hB.2.1 h)⟩
  rcases lt_trichotomy σ 0 with hσ | hσ | hσ
  · obtain ⟨ha, hb⟩ := hn hσ
    have : w * A + (1 - w) * B < 0 := by
      rcases eq_or_lt_of_le hw.1 with rfl | hw0
      · linarith
      · nlinarith [mul_neg_of_pos_of_neg hw0 ha,
          mul_nonneg (sub_nonneg.2 hw.2) (neg_nonneg.2 hb.le)]
    exact ⟨iff_of_false this.not_gt hσ.not_gt, iff_of_false this.ne hσ.ne⟩
  · simp [hA.2.2 hσ, hB.2.2 hσ, hσ]
  · have ha := hA.1.2 hσ
    have hb := hB.1.2 hσ
    have : 0 < w * A + (1 - w) * B := by
      rcases eq_or_lt_of_le hw.1 with rfl | hw0
      · linarith
      · nlinarith [mul_pos hw0 ha, mul_nonneg (sub_nonneg.2 hw.2) hb.le]
    exact ⟨iff_of_true this hσ, iff_of_false this.ne' hσ.ne'⟩

variable {o : Manifold.Orientation (𝓡 3) N}

/-- **Gluing to a side flow.**  A field and a height round the edge of the side of a flow, crossing
it as the flow does and with the sign of `s` on it, continue the flow outside: the field is that of
the flow on the side and the given one outside a thin collar, everywhere between the two, and one
height, that of the flow inside and a multiple of the given one outside, increases in the
collar. -/
theorem SideFlow.exists_gluing (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (F : SideFlow o h s) {W : N → E3} {f : N → ℝ}
    (hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) N))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hWr : ∃ c : N → ℝ, Continuous c ∧
      ∀ x, h x = 0 → 0 < c x ∧ rateAlong W h x = -(c x * s x))
    (hWs : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong W s x)
    (hfW : ∀ x, h x = 0 → 0 < rateAlong W f x)
    (hfs : ∀ x, h x = 0 → (0 < f x ↔ 0 < s x) ∧ (f x = 0 ↔ s x = 0))
    {U : Set N} (hU : IsOpen U) (hhU : ∀ x, h x = 0 → x ∈ U) :
    ∃ (M δ : ℝ) (Z : N → E3) (H : N → ℝ), 0 < M ∧ 0 < δ ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N)) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x, |h x| ≤ δ → x ∈ U) ∧
      (∀ x, 0 ≤ h x → Z x = F.field x) ∧ (∀ x, h x ≤ -δ → Z x = W x) ∧
      (∀ x, ∃ w ∈ Icc (0 : ℝ) 1, Z x = w • F.field x + (1 - w) • W x) ∧
      (∀ x, δ ≤ h x → H x = F.height x) ∧ (∀ x, h x ≤ -δ → H x = M * f x) ∧
      (∀ x, |h x| ≤ δ → 0 < rateAlong Z H x) ∧
      ∀ x, h x = 0 → (0 < H x ↔ 0 < s x) ∧ (H x = 0 ↔ s x = 0) := by
  set X := F.field
  have hX := F.contMDiff_field
  have hhd := hh.contMDiff.mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hsd := hs.mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  -- a function that increases along both fields
  obtain ⟨cX, -, hcX⟩ := F.rate_edge
  obtain ⟨cW, hcWc, hcW⟩ := hWr
  have hK : ∃ K : ℝ, ∀ x, h x = 0 → 0 < rateAlong X s x + K * (-(s x * rateAlong X h x)) ∧
      0 < rateAlong W s x + K * (-(s x * rateAlong W h x)) := by
    have hsq : ∀ x, h x = 0 → 0 ≤ -(s x * rateAlong X h x) ∧ 0 ≤ -(s x * rateAlong W h x) :=
      fun x hx => by
        rw [(hcX x hx).2, (hcW x hx).2]
        constructor <;> nlinarith [(hcX x hx).1, (hcW x hx).1, sq_nonneg (s x)]
    have hcont : ∀ {Y : N → E3}, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N)) → ∀ K : ℝ, Continuous fun x =>
          rateAlong Y s x + K * (-(s x * rateAlong Y h x)) := fun hY K =>
      (contMDiff_rateAlong hs hY).continuous.add (continuous_const.mul
        (hs.continuous.mul (contMDiff_rateAlong hh.contMDiff hY).continuous).neg)
    have hloc : ∀ q, h q = 0 → ∃ K : ℝ, ∀ᶠ x in 𝓝 q,
        0 < rateAlong X s x + K * (-(s x * rateAlong X h x)) ∧
          0 < rateAlong W s x + K * (-(s x * rateAlong W h x)) := by
      intro q hq
      suffices ∃ K : ℝ, 0 < rateAlong X s q + K * (-(s q * rateAlong X h q)) ∧
          0 < rateAlong W s q + K * (-(s q * rateAlong W h q)) by
        obtain ⟨K, h1, h2⟩ := this
        exact ⟨K, ((hcont hX K).continuousAt.eventually (lt_mem_nhds h1)).and
          ((hcont hW K).continuousAt.eventually (lt_mem_nhds h2))⟩
      by_cases h0 : s q = 0
      · exact ⟨0, by simpa using F.rate_sign q hq h0, by simpa using hWs q hq h0⟩
      · have hp : ∀ {c : ℝ}, 0 < c → 0 < c * (s q * s q) := fun hc =>
          mul_pos hc (mul_self_pos.2 h0)
        have hev : ∀ {c d : ℝ}, 0 < c → ∀ᶠ K in atTop, 0 < d + K * (c * (s q * s q)) :=
          fun {c d} hc =>
          ((tendsto_id.atTop_mul_const (hp hc)).eventually_gt_atTop (-d)).mono fun K hK => by
            simp only [id] at hK; linarith
        obtain ⟨K, h1, h2⟩ := ((hev (d := rateAlong X s q) (hcX q hq).1).and
          (hev (d := rateAlong W s q) (hcW q hq).1)).exists
        refine ⟨K, ?_, ?_⟩
        · rw [(hcX q hq).2]; linarith
        · rw [(hcW q hq).2]; linarith
    choose! K hKq using hloc
    obtain ⟨t, -, hcov⟩ := hh.isCompact_zeros.elim_nhds_subcover
      (fun q => interior {x | 0 < rateAlong X s x + K q * (-(s x * rateAlong X h x)) ∧
        0 < rateAlong W s x + K q * (-(s x * rateAlong W h x))})
      fun q hq => interior_mem_nhds.2 (hKq q hq)
    obtain ⟨Kt, hKt⟩ := (t.image K).bddAbove
    refine ⟨Kt, fun x hx => ?_⟩
    obtain ⟨q, hqt, hxq⟩ := mem_iUnion₂.1 (hcov hx)
    obtain ⟨h1, h2⟩ := (interior_subset hxq : x ∈ {x | _})
    have hle := hKt (Finset.mem_image_of_mem K hqt)
    exact ⟨by nlinarith [(hsq x hx).1], by nlinarith [(hsq x hx).2]⟩
  obtain ⟨K, hK⟩ := hK
  set G := fun x => s x - K * (s x * h x)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := hs.sub (contMDiff_const.mul (hs.mul hh.contMDiff))
  have hGs : ∀ x, h x = 0 → (0 < G x ↔ 0 < s x) ∧ (G x = 0 ↔ s x = 0) := fun x hx => by
    simp [G, hx]
  have hGrate : ∀ x, h x = 0 → 0 < rateAlong X G x ∧ 0 < rateAlong W G x := fun x hx => by
    rw [rateAlong_steep hhd hsd, rateAlong_steep hhd hsd, hx]
    constructor <;> linarith [hK x hx]
  -- the collars
  obtain ⟨M₁, hM₁, hblend₁⟩ := exists_blend_height hh hs hW ⟨cW, hcWc, hcW⟩ hWs hG hf hGs hfs
    (fun x hx => (hGrate x hx).2) hfW
  obtain ⟨M₂, hM₂, hblend₂⟩ := exists_blend_height hh hs hX F.rate_edge F.rate_sign
    F.contMDiff_height hG F.height_edge hGs
    (fun x hx => F.increases x hx.ge fun h0 => by
      have := hGrate x hx
      simp only [rateAlong, show X x = 0 from h0] at this
      exact this.1.ne' ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x).map_zero))
    (fun x hx => (hGrate x hx).1)
  obtain ⟨C₀, hC₀⟩ := exists_deriv_riseWeight_le
  set C := 3 * max C₀ 1
  have hC : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hblend₁ C hC
  obtain ⟨δ₂, hδ₂, h₂⟩ := hblend₂ C hC
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_collar (p := fun x => x ∈ U ∧
      0 < rateAlong X G x ∧ 0 < rateAlong W G x) hh.contMDiff.continuous fun q hq =>
    (Eventually.and (hU.eventually_mem (hhU q hq))
      (((contMDiff_rateAlong hG hX).continuous.continuousAt.eventually
        (lt_mem_nhds (hGrate q hq).1)).and
      ((contMDiff_rateAlong hG hW).continuous.continuousAt.eventually
        (lt_mem_nhds (hGrate q hq).2))))
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := by positivity
  set ψ₁ := riseWeight (-δ) (-2 * δ / 3)
  set ψ₀ := riseWeight (-2 * δ / 3) (-δ / 3)
  set ψ₂ := riseWeight (-δ / 3) δ
  have hw₁ := fun t => riseWeight_of_le (p := -δ) (q := -2 * δ / 3) (t := t) (by linarith)
  have hw₀ := fun t => riseWeight_of_le (p := -2 * δ / 3) (q := -δ / 3) (t := t) (by linarith)
  have hw₂ := fun t => riseWeight_of_le (p := -δ / 3) (q := δ) (t := t) (by linarith)
  have hslope : ∀ p q, δ / 3 ≤ q - p → ∀ t, deriv (riseWeight p q) t ∈ Icc 0 (C / δ) := by
    intro p q hpq t
    obtain ⟨h0, h1⟩ := hC₀ p q (by linarith) t
    refine ⟨h0, h1.trans ((div_le_div_of_nonneg_right (le_max_left _ 1) (by linarith)).trans ?_)⟩
    rw [div_le_div_iff₀ (by linarith) hδ]
    nlinarith [show 0 < max C₀ 1 by positivity]
  have hdiff : ∀ p q, Differentiable ℝ (riseWeight p q) := fun p q =>
    (contDiff_riseWeight p q).differentiable (by simp)
  have hsm : ∀ p q, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => riseWeight p q (h x) := fun p q =>
    (contDiff_riseWeight p q).contMDiff.comp hh.contMDiff
  set H₁ := fun x => ψ₁ (h x) * G x + (1 - ψ₁ (h x)) * (M₁ * f x)
  have hH₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H₁ :=
    ((hsm _ _).mul hG).add ((contMDiff_const.sub (hsm _ _)).mul (contMDiff_const.mul hf))
  refine ⟨M₂ * M₁, δ, fun x => ψ₀ (h x) • X x + (1 - ψ₀ (h x)) • W x,
    fun x => ψ₂ (h x) * F.height x + (1 - ψ₂ (h x)) * (M₂ * H₁ x),
    mul_pos hM₂ hM₁, hδ, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x => ⟨_, riseWeight_mem_Icc _ _ _, rfl⟩, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · exact ContMDiff.add_section ((hsm _ _).smul_section hX)
      ((contMDiff_const.sub (hsm _ _)).smul_section hW)
  · exact ((hsm _ _).mul F.contMDiff_height).add
      ((contMDiff_const.sub (hsm _ _)).mul (contMDiff_const.mul hH₁))
  · exact (h₃ x (hx.trans (by simp [δ]))).1
  · simp only [ψ₀, ((hw₀ _).2 (by linarith : -δ / 3 ≤ h x)).1]
    simp [X]
  · simp only [ψ₀, ((hw₀ _).1 (by linarith : h x ≤ -2 * δ / 3)).1]
    simp
  · simp [ψ₂, ((hw₂ _).2 hx).1]
  · simp only [ψ₂, H₁, ψ₁, ((hw₂ _).1 (by linarith : h x ≤ -δ / 3)).1, ((hw₁ _).1 hx).1]
    ring
  · obtain ⟨-, hGX, hGW⟩ := h₃ x (hx.trans (by simp [δ]))
    rw [rateAlong_between (fun y => ψ₀ (h y)),
      rateAlong_blend (hdiff _ _) hhd (F.contMDiff_height.mdifferentiable (by simp))
        (hH₁.mdifferentiable (by simp)) M₂ X,
      rateAlong_blend (hdiff _ _) hhd (F.contMDiff_height.mdifferentiable (by simp))
        (hH₁.mdifferentiable (by simp)) M₂ W]
    have hr : ∀ Y : N → E3, rateAlong Y H₁ x = ψ₁ (h x) * rateAlong Y G x +
        (1 - ψ₁ (h x)) * (M₁ * rateAlong Y f x) +
          deriv ψ₁ (h x) * rateAlong Y h x * (G x - M₁ * f x) := fun Y =>
      rateAlong_blend (hdiff _ _) hhd (hG.mdifferentiable (by simp))
        (hf.mdifferentiable (by simp)) M₁ Y x
    rcases le_total (h x) (-2 * δ / 3) with hlo | hlo
    · obtain ⟨e0, -⟩ := (hw₀ _).1 hlo
      obtain ⟨e2, d2⟩ := (hw₂ _).1 (by linarith : h x ≤ -δ / 3)
      have := h₁ δ hδ (min_le_left _ _) ψ₁ (hdiff _ _) (riseWeight_mem_Icc _ _)
        (hslope _ _ (by linarith)) x hx
      simp only [ψ₀, e0, e2, d2]
      have := mul_pos hM₂ this
      simpa using this
    obtain ⟨e1, d1⟩ := (hw₁ _).2 hlo
    rcases le_total (h x) (-δ / 3) with hmid | hhi
    · obtain ⟨e2, d2⟩ := (hw₂ _).1 hmid
      obtain ⟨hw0, hw1⟩ := riseWeight_mem_Icc (-2 * δ / 3) (-δ / 3) (h x)
      simp only [ψ₀, e2, d2, hr, ψ₁, e1, d1]
      rcases eq_or_lt_of_le hw0 with h0 | h0
      · rw [← h0]
        simpa using mul_pos hM₂ hGW
      · nlinarith [mul_pos h0 (mul_pos hM₂ hGX),
          mul_nonneg (sub_nonneg.2 hw1) (mul_pos hM₂ hGW).le]
    · obtain ⟨e0, -⟩ := (hw₀ _).2 hhi
      have := h₂ δ hδ (le_trans (min_le_right _ _) (min_le_left _ _)) ψ₂ (hdiff _ _)
        (riseWeight_mem_Icc _ _) (hslope _ _ (by linarith)) x hx
      rw [rateAlong_blend (hdiff _ _) hhd (F.contMDiff_height.mdifferentiable (by simp))
        (hG.mdifferentiable (by simp))] at this
      simp only [ψ₀, e0, hr, H₁, ψ₁, e1, d1]
      simpa using this
  · have e1 : ψ₁ (h x) = 1 := ((hw₁ _).2 (by linarith)).1
    refine sign_combination (riseWeight_mem_Icc _ _ _) (F.height_edge x hx) ?_
    simp only [H₁, e1]
    simp [G, hx, mul_pos_iff_of_pos_left hM₂, hM₂.ne']

end Canon.Sutured

end
