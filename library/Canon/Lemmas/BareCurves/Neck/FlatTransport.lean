/-
Transport of tangent vectors that is given in flat coordinates.
-/
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.BareCurves.Linear.TransportExists
import Canon.Lemmas.BareCurves.Neck.FlatParts

/-!
# Transport in flat coordinates

Tangent vectors along a holomorphic curve are carried to nearby curves by complex linear maps.  In
flat coordinates, where the threefold is `ℝ³`, such maps can be written down.

## Main results

* `BareCurves.IsFlatChart.mem_range_curveDeriv_iff`: the tangent planes of a curve in coordinates.
* `BareCurves.IsFlatChart.isTransport`: linear maps that are given in flat coordinates are a
  transport.
* `BareCurves.IsFlatChart.isTransport_of_end`: the transport near a node.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J₀ : ℝ → EndoField E X} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)}

/-- A flat chart at other times. -/
theorem IsFlatChart.comp_time (h : IsFlatChart J₀ i φ U) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    IsFlatChart (fun e => J₀ (σ e)) i (fun e => φ (σ e)) {q | (σ q.1, q.2) ∈ U} where
  isOpen := h.isOpen.preimage ((hσ.continuous.comp continuous_fst).prodMk continuous_snd)
  contMDiffOn := h.contMDiffOn.comp (f := fun q : ℝ × X => (σ q.1, q.2))
    ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hq => hq
  injOn e := h.injOn (σ e)
  mem_range_iff _ hq := h.mem_range_iff _ hq
  injective_mfderiv _ hq := h.injective_mfderiv _ hq
  mfderiv_structure _ hq := h.mfderiv_structure _ hq

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

section Tangent

variable (h : IsFlatChart J₀ i φ U) {t : ℝ} {y : S → X} {p : S} (hp : (t, y p) ∈ U)
include h hp

/-- The derivative of a curve in flat coordinates. -/
theorem IsFlatChart.hasMFDerivAt_curve (hy : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) y p) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => φ t (y q)) p
      ((chartVector (φ t) (y p)).comp (curveDeriv (E := E) y p)) :=
  ((h.contMDiffAt hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hy.hasMFDerivAt

variable {l : (Fin 3 → ℂ) →L[ℂ] ℂ} {Γ : ℂ → Fin 3 → ℂ} {τ : Fin 3 → ℂ}
  (hΓ : HasDerivAt Γ τ (l (φ t (y p)))) (hΓy : ∀ᶠ q in 𝓝 p, φ t (y q) = Γ (l (φ t (y q))))
include hΓ hΓy

/-- In flat coordinates the tangent vectors of a curve are multiples of the derivative `τ` of a
complex parametrisation. -/
theorem IsFlatChart.chartVector_curveDeriv (hy : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) y p)
    (d : EuclideanSpace ℝ (Fin 2)) : chartVector (φ t) (y p) (curveDeriv (E := E) y p d) =
      l (chartVector (φ t) (y p) (curveDeriv (E := E) y p d)) • τ := by
  have h1 := h.hasMFDerivAt_curve hp hy
  have h2 := (l.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt.comp p h1
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 (((hΓ.hasFDerivAt.restrictScalars
    ℝ).hasMFDerivAt.comp p h2).congr_of_eventuallyEq hΓy)) d

end Tangent

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The tangent plane of a holomorphic curve in flat coordinates. -/
theorem IsFlatChart.mem_range_curveDeriv_iff (h : IsFlatChart J₀ i φ U) {t : ℝ} {y : S → X}
    (hu : IsBorderedCurve (J₀ t) i y) {p : S} (hp : (t, y p) ∈ U) {l : (Fin 3 → ℂ) →L[ℂ] ℂ}
    {Γ : ℂ → Fin 3 → ℂ} {τ : Fin 3 → ℂ} (hΓ : HasDerivAt Γ τ (l (φ t (y p))))
    (hΓy : ∀ᶠ q in 𝓝 p, φ t (y q) = Γ (l (φ t (y q)))) {v : E} :
    v ∈ range (curveDeriv (E := E) y p) ↔ ∃ c : ℂ, chartVector (φ t) (y p) v = c • τ := by
  have h1 := h.chartVector_curveDeriv hp hΓ hΓy ((hu.contMDiff p).mdifferentiableAt (by simp))
  have hi : Function.Injective (chartVector (E := E) (φ t) (y p)) := h.injective_mfderiv _ hp
  let κ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ := (l.restrictScalars ℝ).toLinearMap ∘ₗ
    (chartVector (φ t) (y p)).toLinearMap ∘ₗ (curveDeriv (E := E) y p).toLinearMap
  have hκ : Function.Injective κ := fun a b hab => hu.injective p (hi (by
    rw [h1 a, h1 b]
    exact congrArg (· • τ) hab))
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨_, h1 d⟩
  · rintro ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hκ c
    exact ⟨d, hi ((h1 d).trans hc.symm)⟩

/-- **Transport in flat coordinates.**  The maps that are given by `A` in the coordinates are a
transport. -/
theorem IsFlatChart.isTransport (h : IsFlatChart J₀ i φ U) {y : ℝ → S → X}
    (hu : IsBorderedCurve (J₀ 0) i (y 0)) {K : Set S} (hK : ∀ p ∈ K, (0, y 0 p) ∈ U)
    (hs : ∀ p ∈ K, ∀ᶠ r in 𝓝 (0, p),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => y q.1 q.2) r)
    {A : ℝ × S → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} (hA : ∀ p ∈ K, ∀ᶠ r in 𝓝 (0, p),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) ∞ A r)
    (hA₀ : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, A (0, q) = .id ℂ (Fin 3 → ℂ))
    (hAt : ∀ p ∈ K, ∀ᶠ r in 𝓝 (0, p), ∀ d,
      A r (chartVector (φ 0) (y 0 r.2) (curveDeriv (E := E) (y 0) r.2 d)) =
        chartVector (φ r.1) (y r.1 r.2) (curveDeriv (E := E) (y r.1) r.2 d))
    (hb : ∀ p ∈ K, ∀ᶠ r in 𝓝 (0, p), r.2 ∈ (𝓡∂ 2).boundary S → y r.1 r.2 ∈ range i ∧
      ∀ z, (∀ k, (z k).im = 0) → ∀ k, (A r z k).im = 0) {Θ : ℝ → S → E →L[ℝ] E}
    (hΘ : ∀ p ∈ K, ∀ᶠ r in 𝓝 (0, p), ∀ v, (r.1, y r.1 r.2) ∈ U →
      chartVector (φ r.1) (y r.1 r.2) (Θ r.1 r.2 v) = A r (chartVector (φ 0) (y 0 r.2) v)) :
    IsTransport J₀ i 0 y K Θ fun e p => (Θ e p).inverse := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; omega)
  have hU₀ (p) (hp : p ∈ K) : ∀ᶠ r : ℝ × S in 𝓝 (0, p), (0, y 0 r.2) ∈ U :=
    (continuousAt_const.prodMk ((hu.contMDiff p).continuousAt.comp_of_eq continuousAt_snd
      rfl)).eventually (h.isOpen.mem_nhds (hK p hp))
  have hU (p) (hp : p ∈ K) : ∀ᶠ r : ℝ × S in 𝓝 (0, p), (r.1, y r.1 r.2) ∈ U :=
    (continuousAt_fst.prodMk (hs p hp).self_of_nhds.continuousAt).eventually
      (h.isOpen.mem_nhds (hK p hp))
  have hi {r : ℝ × S} (hr : (r.1, y r.1 r.2) ∈ U) :
      Function.Injective (chartVector (E := E) (φ r.1) (y r.1 r.2)) := h.injective_mfderiv _ hr
  refine isTransport_inverse hu.contMDiff (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_) fun p hp => ?_
  · filter_upwards [hU₀ p hp, (hU p hp).eventually_nhds, hs p hp, hA p hp,
      (hΘ p hp).eventually_nhds] with r h1 h2 h3 h4 h5 w hw
    have h6 := h.contMDiffAt_chartVector_family (e := fun _ : ℝ × S => 0) h1 contMDiffAt_const hw
    have h7 := (ContinuousLinearMap.restrictScalarsL ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) ℝ ℝ).contMDiff
      |>.contMDiffAt.comp r h4
    refine (h.contMDiffAt_inverse_family (e := Prod.fst) h2.self_of_nhds contMDiffAt_fst
      hu.finrank_eq h3 (h7.clm_apply h6)).congr_of_eventuallyEq ?_
    filter_upwards [h2, h5] with q hq hq'
    refine congrArg (fun v => (⟨y q.1 q.2, v⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
    exact ((h.isInvertible_chartVector hu.finrank_eq hq).inverse_apply_eq.2
      (hq' (w q) hq).symm).symm
  · have h1 : Tendsto (fun q : S => ((0 : ℝ), q)) (𝓝 p) (𝓝 (0, p)) :=
      (continuous_const.prodMk continuous_id).tendsto p
    filter_upwards [hA₀ p hp, h1.eventually (hU p hp), h1.eventually (hΘ p hp)] with q hq hqU hq'
    refine ContinuousLinearMap.ext fun v => hi (r := (0, q)) hqU ((hq' v hqU).trans ?_)
    rw [hq]
    rfl
  · filter_upwards [hU₀ p hp, hU p hp, hΘ p hp] with r h1 h2 h3 v
    refine hi h2 ((h3 _ h2).trans ?_)
    have h4 : chartVector (φ 0) (y 0 r.2) (structureAt (J₀ 0) (y 0 r.2) v) =
      Complex.I • chartVector (φ 0) (y 0 r.2) v := h.mfderiv_structure _ h1 v
    have h5 (v : E) : chartVector (φ r.1) (y r.1 r.2) (structureAt (J₀ r.1) (y r.1 r.2) v) =
      Complex.I • chartVector (φ r.1) (y r.1 r.2) v := h.mfderiv_structure _ h2 v
    rw [h4, map_smul, h5, h3 v h2]
  · filter_upwards [hAt p hp, hU p hp, hΘ p hp] with r h1 h2 h3 d
    exact ⟨d, hi h2 ((h3 _ h2).trans (h1 d))⟩
  · filter_upwards [hb p hp, hU₀ p hp, hU p hp, hΘ p hp] with r h1 h2 h3 h4 hr m v hm
    obtain ⟨⟨m', hm'⟩, h5⟩ := h1 hr
    have hd (m : M) := (hu.isSmoothEmbedding.contMDiff m).mdifferentiableAt (by simp)
    have h6 (k) : (chartVector (E := E) (φ 0) (y 0 r.2) (threefoldDeriv i m v) k).im = 0 := by
      rw [← hm] at h2 ⊢
      exact h.im_apply_mfderiv h2 ((h.contMDiffAt h2).mdifferentiableAt (by simp)).hasMFDerivAt
        (hd m) v k
    obtain ⟨v', hv'⟩ := h.exists_threefoldDeriv_eq (hm' ▸ h3) (hd m')
      (hu.injective_threefoldDeriv m') (h5 _ h6)
    rw [hm'] at hv'
    exact ⟨m', v', hm', hi h3 ((h4 _ h3).trans hv'.symm)⟩

/-- **Transport near a node.**  In the coordinates the curves are `κ b + (e ^ 2 / κ) b'`, where `κ`
is a complex coordinate of the curve for `e = 0`, and the maps are given by `A (e / κ)`. -/
theorem IsFlatChart.isTransport_of_end (h : IsFlatChart J₀ i φ U) {y : ℝ → S → X}
    (hu : IsBorderedCurve (J₀ 0) i (y 0)) {K : Set S} (hK : ∀ p ∈ K, (0, y 0 p) ∈ U)
    (hs : ∀ p ∈ K, ∀ᶠ r in 𝓝 (0, p),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => y q.1 q.2) r)
    {b b' : Fin 3 → ℂ} {l : (Fin 3 → ℂ) →L[ℂ] ℂ} (hb : l b = 1) (hb' : l b' = 0)
    (hy : ∀ p ∈ K, l (φ 0 (y 0 p)) ≠ 0 ∧ ∀ᶠ r in 𝓝 (0, p), φ r.1 (y r.1 r.2) =
      l (φ 0 (y 0 r.2)) • b + (r.1 ^ 2 / l (φ 0 (y 0 r.2))) • b')
    {A : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} (hA : ContDiff ℝ ∞ A) (hA₀ : A 0 = .id ℂ (Fin 3 → ℂ))
    (hAb : ∀ s, A s b = b - s ^ 2 • b')
    (hr : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → (l (φ 0 (y 0 q))).im = 0 ∧
      (∀ k, (b k).im = 0 ∧ (b' k).im = 0) ∧
        ∀ s : ℂ, s.im = 0 → ∀ z, (∀ k, (z k).im = 0) → ∀ k, (A s z k).im = 0)
    {Θ : ℝ → S → E →L[ℝ] E} (hΘ : ∀ p ∈ K, ∀ᶠ r in 𝓝 (0, p), ∀ v, (r.1, y r.1 r.2) ∈ U →
      chartVector (φ r.1) (y r.1 r.2) (Θ r.1 r.2 v) =
        A (r.1 / l (φ 0 (y 0 r.2))) (chartVector (φ 0) (y 0 r.2) v)) :
    IsTransport J₀ i 0 y K Θ fun e p => (Θ e p).inverse := by
  let κ (q : S) : ℂ := l (φ 0 (y 0 q))
  have hκ (p) (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, (0, y 0 q) ∈ U ∧ κ q ≠ 0 := by
    have h1 : ContinuousAt κ p := l.continuous.continuousAt.comp
      ((h.contMDiffAt (hK p hp)).continuousAt.comp (hu.contMDiff p).continuousAt)
    exact ((continuousAt_const.prodMk (hu.contMDiff p).continuousAt).eventually
      (h.isOpen.mem_nhds (hK p hp))).and (h1.eventually_ne (hy p hp).1)
  have hφ (t : ℝ) {a : ℂ} (ha : a ≠ 0) :
      HasDerivAt (fun a : ℂ => a • b + (t ^ 2 / a : ℂ) • b') (b - ((t / a) ^ 2 : ℂ) • b') a := by
    have h1 := ((hasDerivAt_id a).smul_const b).add
      (((hasDerivAt_inv ha).const_mul (t ^ 2 : ℂ)).smul_const b')
    refine h1.congr_deriv ?_
    rw [one_smul, sub_eq_add_neg, ← neg_smul, div_pow]
    congr 2
    ring
  refine h.isTransport hu hK hs (A := fun r => A (r.1 / κ r.2)) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_) hΘ
  · filter_upwards [continuousAt_snd.eventually (hκ p hp)] with r hr
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ κ r.2 := (l.restrictScalars ℝ).contMDiff.contMDiffAt.comp
      r.2 ((h.contMDiffAt hr.1).comp r.2 (hu.contMDiff r.2))
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 / z.2) (r.1, κ r.2) := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_fst.mul (contDiffAt_snd.inv hr.2)
    exact hA.contMDiff.contMDiffAt.comp r (h2.contMDiffAt.comp r
      ((Complex.ofRealCLM.contMDiff.contMDiffAt.comp r contMDiffAt_fst).prodMk_space
        (h1.comp r contMDiffAt_snd)))
  · refine .of_forall fun q => ?_
    simp [hA₀]
  · have hU : ∀ᶠ r : ℝ × S in 𝓝 (0, p), (r.1, y r.1 r.2) ∈ U :=
      (continuousAt_fst.prodMk (hs p hp).self_of_nhds.continuousAt).eventually
        (h.isOpen.mem_nhds (hK p hp))
    have h1 (t : ℝ) (q : S) : Tendsto (fun q : S => (t, q)) (𝓝 q) (𝓝 (t, q)) :=
      (continuous_const.prodMk continuous_id).tendsto q
    have h2 : ∀ᶠ q in 𝓝 p, φ 0 (y 0 q) = κ q • b := ((h1 0 p).eventually (hy p hp).2).mono
      fun q hq => by simpa using hq
    filter_upwards [continuousAt_snd.eventually h2.eventually_nhds, (hy p hp).2.eventually_nhds,
      continuousAt_snd.eventually (hκ p hp).eventually_nhds, hU, hs p hp] with r h2 h3 h4 h5 h6 d
    have h3' : ∀ᶠ q in 𝓝 r.2, φ r.1 (y r.1 q) = κ q • b + (r.1 ^ 2 / κ q : ℂ) • b' :=
      (h1 r.1 r.2).eventually h3
    have h7 : ∀ᶠ q in 𝓝 r.2, l (φ r.1 (y r.1 q)) = κ q := h3'.mono fun q hq => by
      rw [hq, map_add, map_smul, map_smul, hb, hb', smul_zero, add_zero, smul_eq_mul, mul_one]
    have h8 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) (y r.1) r.2 :=
      (ContMDiffAt.comp (f := fun q => (r.1, q)) r.2 h6
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have h9 := (hu.contMDiff r.2).mdifferentiableAt (by simp)
    have hr := h4.self_of_nhds
    have e1 := h.chartVector_curveDeriv hr.1 (l := l) (Γ := fun a => a • b) (τ := b)
      (by simpa using (hasDerivAt_id (l (φ 0 (y 0 r.2)))).smul_const b) h2 h9 d
    have e2 := h.chartVector_curveDeriv h5 (l := l) (hφ r.1 (h7.self_of_nhds ▸ hr.2))
      ((h3'.and h7).mono fun q hq => by rw [hq.2, hq.1]) h8 d
    have e3 := hasMFDerivAt_unique ((l.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt.comp r.2
      (h.hasMFDerivAt_curve hr.1 h9)) (((l.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt.comp r.2
        (h.hasMFDerivAt_curve h5 h8)).congr_of_eventuallyEq (h7.mono fun q hq => hq.symm))
    have e4 : l (chartVector (φ 0) (y 0 r.2) (curveDeriv (E := E) (y 0) r.2 d)) =
      l (chartVector (φ r.1) (y r.1 r.2) (curveDeriv (E := E) (y r.1) r.2 d)) :=
        DFunLike.congr_fun e3 d
    rw [e1, e2, map_smul, hAb, e4, h7.self_of_nhds]
  · have hU : ∀ᶠ r : ℝ × S in 𝓝 (0, p), (r.1, y r.1 r.2) ∈ U :=
      (continuousAt_fst.prodMk (hs p hp).self_of_nhds.continuousAt).eventually
        (h.isOpen.mem_nhds (hK p hp))
    filter_upwards [continuousAt_snd.eventually (hr p hp), (hy p hp).2, hU] with r h1 h2 h3 h4
    obtain ⟨h5, h6, h7⟩ := h1 h4
    have h8 {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 ∧ (z / w).im = 0 := by
      simp [Complex.mul_im, Complex.div_im, hz, hw]
    refine ⟨(h.mem_range_iff _ h3).2 fun k => ?_, h7 _ (h8 (Complex.ofReal_im _) h5).2⟩
    rw [h2]
    have h9 : ((r.1 ^ 2 : ℂ)).im = 0 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_im _
    exact (Complex.add_im _ _).trans ((congrArg₂ (· + ·) (h8 h5 (h6 k).1).1
      (h8 (h8 h9 h5).2 (h6 k).2).1).trans (add_zero 0))

end BareCurves

end
