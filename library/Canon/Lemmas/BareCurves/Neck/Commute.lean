/-
Rotations of the normal planes of curves with a band or a hole commute with an operator.
-/
import Canon.Lemmas.BareCurves.Neck.FlatFields
import Canon.Lemmas.BareCurves.Neck.MapInverse
import Canon.Lemmas.BareCurves.Neck.Model

/-!
# The rotations over the thin parts commute with the operators

## Main results

* `BareCurves.Band.Turns.eventually_commute`, `BareCurves.Hole.Turns.eventually_commute`: over the
  thin parts the linearised equation with the terms of order zero commutes with the rotations.
-/

open ComplexConjugate Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The antilinear part of a linear map on the plane. -/
theorem apply_add_smul_apply_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (G : ℂ →L[ℝ] V) (z : ℂ) : G z + Complex.I • G (Complex.I * z) =
      conj z • (G 1 + Complex.I • G Complex.I) := by
  have h (z : ℂ) : G z = (z.re : ℂ) • G 1 + (z.im : ℂ) • G Complex.I := by
    have h1 : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : conj z = (z.re : ℂ) - z.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [h z, h (Complex.I * z), h2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add, Complex.ofReal_neg]
  match_scalars
  · ring
  · linear_combination (z.im : ℂ) * Complex.I_mul_I

variable {Ω : Set ℂ} {τ e : ℂ → Fin 3 → ℂ} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}

section Functions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The Cauchy-Riemann operator on the functions of a complex coordinate `κ`. -/
theorem dbar_of_eventually_eq_comp {κ : S → ℂ} {p : S} {κ' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ}
    (hκ : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) κ p κ') (hκt : ∀ d, κ' (turn d) = Complex.I * κ' d)
    {F : S → Fin 3 → ℂ} {G : ℂ → Fin 3 → ℂ} (hG : DifferentiableAt ℝ G (κ p))
    (hF : ∀ᶠ q in 𝓝 p, F q = G (κ q)) (d : EuclideanSpace ℝ (Fin 2)) :
    dbar F p d = conj (κ' d) • antiDeriv G (κ p) := by
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) F p ((fderiv ℝ G (κ p)).comp κ') :=
    (hG.hasFDerivAt.hasMFDerivAt.comp p hκ).congr_of_eventuallyEq hF
  rw [antiDeriv, ← apply_add_smul_apply_mul, ← hκt]
  unfold dbar
  rw [h1.mfderiv]
  rfl

/-- On a surface with the complex coordinate `κ` the Cauchy-Riemann operator with the term `W`
commutes with the rotation `N`, up to multiples of `τ`. -/
theorem IsTurnModel.exists_dbar_eq (hN : IsTurnModel Ω τ N W e) (hΩ : IsOpen Ω) {κ : S → ℂ} {p : S}
    (hp : κ p ∈ Ω) {κ' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ}
    (hκ : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) κ p κ') (hκt : ∀ d, κ' (turn d) = Complex.I * κ' d)
    (hi : Injective κ') {w : S → Fin 3 → ℂ}
    (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) w p) (d : EuclideanSpace ℝ (Fin 2)) :
    ∃ c : ℂ, dbar (fun q => N (κ q) (w q)) p d + conj (κ' d) • W (κ p) (N (κ p) (w p)) =
      N (κ p) (dbar w p d + conj (κ' d) • W (κ p) (w p)) + c • τ (κ p) := by
  let w' : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℂ) := mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) w p
  have hw' : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) w p w' := hw.hasMFDerivAt
  obtain ⟨g, hg⟩ := κ'.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let L : ℂ →L[ℝ] (Fin 3 → ℂ) := w'.comp g.toContinuousLinearMap
  have hL (d : EuclideanSpace ℝ (Fin 2)) : L (κ' d) = w' d :=
    congrArg w' (LinearMap.congr_fun hg d)
  -- the affine function with the same value and derivative
  let f : ℂ → Fin 3 → ℂ := fun a => w p + L (a - κ p)
  have hf : HasFDerivAt f L (κ p) := by
    have h := (L.hasFDerivAt.comp (κ p) ((hasFDerivAt_id (κ p)).sub_const (κ p))).const_add (w p)
    rwa [ContinuousLinearMap.comp_id] at h
  have hfp : f (κ p) = w p := by simp [f]
  obtain ⟨c, hc⟩ := hN.commute _ hp f hf.differentiableAt
  have hNd : DifferentiableAt ℝ N (κ p) :=
    (hN.contDiffOn_turn.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  let ev : ℂ × (Fin 3 → ℂ) → Fin 3 → ℂ := fun q => N q.1 q.2
  have hev : HasFDerivAt ev (fderiv ℝ ev (κ p, w p)) (κ p, w p) := by
    have h : DifferentiableAt ℝ (fun a => (N a).restrictScalars ℝ) (κ p) :=
      (ContinuousLinearMap.restrictScalarsL ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) ℝ ℝ).differentiableAt.comp _
        hNd
    have h' : DifferentiableAt ℝ (fun q : ℂ × (Fin 3 → ℂ) => (N q.1).restrictScalars ℝ)
        (κ p, w p) := DifferentiableAt.comp (g := fun a => (N a).restrictScalars ℝ)
          (f := fun q : ℂ × (Fin 3 → ℂ) => q.1) (κ p, w p) h differentiableAt_fst
    exact (h'.clm_apply differentiableAt_snd).hasFDerivAt
  have h1 : HasFDerivAt (fun a => N a (f a))
      ((fderiv ℝ ev (κ p, w p)).comp ((ContinuousLinearMap.id ℝ ℂ).prod L)) (κ p) := by
    rw [← hfp] at hev ⊢
    exact hev.comp (κ p) ((hasFDerivAt_id (κ p)).prodMk hf)
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => N (κ q) (w q)) p
      ((fderiv ℝ ev (κ p, w p)).comp (κ'.prod w')) :=
    hev.hasMFDerivAt.comp p ⟨hκ.1.prodMk hw'.1, hκ.2.prodMk hw'.2⟩
  have h3 : dbar (fun q => N (κ q) (w q)) p d =
      conj (κ' d) • antiDeriv (fun a => N a (f a)) (κ p) := by
    have h4 : dbar (fun q => N (κ q) (w q)) p d = fderiv ℝ ev (κ p, w p) (κ' d, w' d) +
        Complex.I • fderiv ℝ ev (κ p, w p) (κ' (turn d), w' (turn d)) := by
      unfold dbar
      rw [h2.mfderiv]
      rfl
    rw [antiDeriv, h1.fderiv, ← apply_add_smul_apply_mul, h4, ← hL, ← hL, hκt]
    rfl
  have h4 : dbar w p d = conj (κ' d) • antiDeriv f (κ p) := by
    rw [antiDeriv, hf.fderiv, ← apply_add_smul_apply_mul, ← hκt, hL, hL]
    rfl
  refine ⟨conj (κ' d) * c, ?_⟩
  rw [hfp] at hc
  rw [h3, h4, ← smul_add, ← smul_add, map_smul, hc, smul_add, mul_smul]

end Functions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} {J' : ℝ → EndoField E X} {i : M → X}

/-- Flat coordinates are complex coordinates on holomorphic curves. -/
theorem IsFlatChart.hasMFDerivAt_comp [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)}
    (hφ : IsFlatChart J' i φ U) {t : ℝ} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}
    (hu : IsBorderedCurve (J' t) i u) {p : S} (hp : (t, u p) ∈ U) (l : (Fin 3 → ℂ) →L[ℂ] ℂ) :
    let κ' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      (l.restrictScalars ℝ).comp ((chartVector (φ t) (u p)).comp (curveDeriv (E := E) u p))
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => l (φ t (u q))) p κ' ∧
      ∀ d, κ' (turn d) = Complex.I * κ' d := by
  refine ⟨(l.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt.comp p
    (((hφ.contMDiffAt hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((hu.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt), fun d => ?_⟩
  change l (chartVector (E := E) (φ t) (u p) (curveDeriv u p (turn d))) = _
  rw [hu.isHolomorphic]
  have h1 : chartVector (E := E) (φ t) (u p) (structureAt (J' t) (u p) (curveDeriv u p d)) =
    Complex.I • chartVector (E := E) (φ t) (u p) (curveDeriv u p d) := hφ.mfderiv_structure _ hp _
  rw [h1, map_smul]
  rfl

/-- If the rotation `I` and the term `A` are given by the model in the coordinates, then the
linearised equation with this term **commutes with the rotation**. -/
theorem IsTurnModel.bundleOperator_comp [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hN : IsTurnModel Ω τ N W e) (hΩ : IsOpen Ω)
    {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} (hφ : IsFlatChart J' i φ U) {t : ℝ} {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}
    (hu : IsBorderedCurve (J' t) i u) {I : S → E →L[ℝ] E} (hI : IsNormalRotation (J' t) u I)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {p : S} (hp : (t, u p) ∈ U)
    {l : (Fin 3 → ℂ) →L[ℂ] ℂ} (hl : l (φ t (u p)) ∈ Ω) {Γ : ℂ → Fin 3 → ℂ}
    (hΓ : DifferentiableAt ℝ Γ (l (φ t (u p))))
    (hΓu : ∀ᶠ q in 𝓝 p, φ t (u q) = Γ (l (φ t (u q))))
    (hIN : ∀ᶠ q in 𝓝 p, ∀ v, chartVector (φ t) (u q) (I q v) =
      N (l (φ t (u q))) (chartVector (φ t) (u q) v))
    (hAW : ∀ v d, chartVector (φ t) (u p) (A p v d) =
      conj (l (chartVector (φ t) (u p) (curveDeriv (E := E) u p d))) •
        W (l (φ t (u p))) (chartVector (φ t) (u p) v)) {w : S → E} (hw : IsSmoothAlong u w) :
    bundleOperator (J' t) u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
      (I p).comp (bundleOperator (J' t) u (fun p => -(I p).comp (I p)) A w p) := by
  let C (q : S) : E →L[ℝ] (Fin 3 → ℂ) := chartVector (φ t) (u q)
  have hCi : Injective (C p) := hφ.injective_mfderiv _ hp
  let κ (q : S) : ℂ := l (φ t (u q))
  let κ' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (l.restrictScalars ℝ).comp ((C p).comp (curveDeriv u p))
  have hφu : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => φ t (u q)) p
      ((C p).comp (curveDeriv (E := E) u p)) :=
    ((hφ.contMDiffAt hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((hu.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨hκ, hκt⟩ : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) κ p κ' ∧
    ∀ d, κ' (turn d) = Complex.I * κ' d := hφ.hasMFDerivAt_comp hu hp l
  have hκi : Injective κ' := by
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => φ t (u q)) p
        ((fderiv ℝ Γ (κ p)).comp κ') :=
      (hΓ.hasFDerivAt.hasMFDerivAt.comp p hκ).congr_of_eventuallyEq hΓu
    have h2 : (C p).comp (curveDeriv (E := E) u p) = (fderiv ℝ Γ (κ p)).comp κ' :=
      hasMFDerivAt_unique hφu h1
    intro d d' h
    refine hu.injective p (hCi ?_)
    have h3 := DFunLike.congr_fun h2
    exact (h3 d).trans ((congrArg (fderiv ℝ Γ (κ p)) h).trans (h3 d').symm)
  have hCw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => C q (w q)) p :=
    (hφ.contMDiffAt_chartVector hp (hw p)).mdifferentiableAt (by simp)
  ext d
  refine hCi ?_
  obtain ⟨c, hc⟩ := hN.exists_dbar_eq hΩ (κ := κ) hl hκ hκt hκi hCw d
  have h1 : C p (linearisedEquation (J' t) u (fun q => I q (w q)) p d) =
      dbar (fun q => N (κ q) (C q (w q))) p d := by
    refine (hφ.chartVector_linearisedEquation hu.isAlmostComplexStructure hu.isHolomorphic
      (hI.1 w hw) hp d).trans ?_
    have h : (fun q => chartVector (φ t) (u q) (I q (w q))) =ᶠ[𝓝 p]
        fun q => N (κ q) (C q (w q)) := hIN.mono fun q hq => hq (w q)
    simp only [dbar, h.mfderiv_eq]
  have h2 : C p (linearisedEquation (J' t) u w p d) = dbar (fun q => C q (w q)) p d :=
    hφ.chartVector_linearisedEquation hu.isAlmostComplexStructure hu.isHolomorphic hw hp d
  have hI' (v : E) : C p (I p v) = N (κ p) (C p v) := hIN.self_of_nhds v
  have hA (v : E) : C p (A p v d) = conj (κ' d) • W (κ p) (C p v) := hAW v d
  have hs : κ p ∈ Ω := hl
  have hτ : N (κ p) (τ (κ p)) = 0 := (hN.turn_eq_zero_iff _ hs _).2 ⟨1, (one_smul ℂ _).symm⟩
  simp only [bundleOperator, add_apply, ContinuousLinearMap.comp_apply, neg_apply, map_add, map_neg,
    hI', hA, h1, h2, map_smul]
  rw [eq_sub_of_add_eq hc]
  simp only [map_add, map_sub, map_smul, hτ, hN.turn_cube _ hs, hN.turn_term _ hs,
    smul_zero, add_zero, smul_neg, neg_sub, neg_neg, map_neg]
  abel

variable {t₀ : ℝ} {u : BareMap (range i)}

section Band

variable {B : Band J' i t₀ u}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The points of the thin part of a curve with a band. -/
theorem Band.eventually_exists_eq (B : Band J' i t₀ u) {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ ^ 2)
    (hρ : ρ ∈ Ioc 0 B.radius) {p : (B.curve r).carrier}
    (hp : p ∉ B.map r '' (B.left '' halfDisc ρ ∪ B.right '' halfDisc ρ)ᶜ) :
    ∀ᶠ q in 𝓝 p, ∃ a ∈ halfDisc ρ, r < ρ * ‖a‖ ∧ B.map r (B.left a) = q := by
  have := (B.curve r).borderedRiemannSurface.toT2Space
  have hr' : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr, hrρ.trans_le (pow_le_pow_left₀ hρ.1.le hρ.2 2)⟩
  have hsub' : halfDisc ρ ⊆ halfDisc B.radius := fun a ha => ⟨ha.1, ha.2.trans_le hρ.2⟩
  have hO {α : ℂ → u.carrier} (hα : IsEdgeDisc B.radius α) : IsOpen (α '' halfDisc ρ) := by
    convert hα.isOpen_image (isOpen_ball (x := (0 : ℂ)) (ε := ρ)) using 2
    ext a
    exact ⟨fun h => ⟨hsub' h, mem_ball_zero_iff.2 h.2⟩, fun h => ⟨h.1.1, mem_ball_zero_iff.1 h.2⟩⟩
  have hsub : (B.left '' halfDisc ρ ∪ B.right '' halfDisc ρ)ᶜ ⊆
      offDiscs B.radius r B.left B.right := by
    intro x hx a ha har
    have h1 : a ∈ halfDisc ρ := ⟨ha.1, by nlinarith [hρ.1, hρ.2]⟩
    exact ⟨fun h => hx (.inl ⟨a, h1, h.symm⟩), fun h => hx (.inr ⟨a, h1, h.symm⟩)⟩
  have hc : IsClosed (B.map r '' (B.left '' halfDisc ρ ∪ B.right '' halfDisc ρ)ᶜ) :=
    ((hO B.isEdgeDisc_left).union (hO B.isEdgeDisc_right)).isClosed_compl.isCompact
      |>.image_of_continuousOn ((B.contMDiffOn_map r hr').continuousOn.mono hsub) |>.isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds hp] with q hq
  obtain ⟨x, hx, rfl⟩ := B.surjOn_map r hr' (mem_univ q)
  have key {y : u.carrier} (h : B.map r y = B.map r x) :
      y ∈ B.left '' halfDisc ρ ∪ B.right '' halfDisc ρ := by
    by_contra h'
    exact hq ⟨y, h', h⟩
  obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := key rfl
  · obtain ⟨b, hb, hab, -, h⟩ := B.exists_map_left_eq hr' (hsub' ha)
      ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint (hsub' ha)).1 hx)
    refine ⟨a, ha, ?_, rfl⟩
    obtain ⟨a', ha', h'⟩ | ⟨b', hb', h'⟩ := key h.symm
    · exact absurd ⟨b, hb, h'.symm⟩ (disjoint_left.1 B.disjoint ⟨a', hsub' ha', rfl⟩)
    · obtain rfl := B.isEdgeDisc_right.injOn (hsub' hb') hb h'
      rw [← hab, mul_comm]
      exact mul_lt_mul_of_pos_right hb'.2 (pos_of_mul_pos_left (hab ▸ hr) (norm_nonneg _))
  · obtain ⟨a, ha, hab, -, h⟩ := B.exists_map_right_eq hr' (hsub' hb)
      ((left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm (hsub' hb)).1 (offDiscs_swap ▸ hx))
    obtain ⟨a', ha', h'⟩ | ⟨b', hb', h'⟩ := key h.symm
    · obtain rfl := B.isEdgeDisc_left.injOn (hsub' ha') ha h'
      refine ⟨a', ha', ?_, h.symm⟩
      rw [← hab, mul_comm]
      exact mul_lt_mul_of_pos_right hb.2 (pos_of_mul_pos_left (hab ▸ hr) (norm_nonneg _))
    · exact absurd ⟨b', hsub' hb', rfl⟩ (disjoint_left.1 B.disjoint ⟨a, ha, h'.symm⟩)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coordinates of the curves with a band. -/
theorem Band.chart_curve (B : Band J' i t₀ u) {r : ℝ} (hr : r ∈ Ioo 0 (B.radius ^ 2)) {a : ℂ}
    (ha : a ∈ halfDisc B.radius) (har : r < B.radius * ‖a‖) :
    B.path r (B.left a) = (B.curve r).toFun (B.map r (B.left a)) ∧
      (r, (B.curve r).toFun (B.map r (B.left a))) ∈ B.region ∧
        B.chart r ((B.curve r).toFun (B.map r (B.left a))) = ![a, -r / a, 0] := by
  have h1 := B.curve_map r hr _ ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).2 har)
  rw [h1]
  exact ⟨rfl, B.path_left r (by simpa [abs_of_pos hr.1] using hr.2) a ha
    ((abs_of_pos hr.1).trans_le har.le)⟩

/-- Over the thin parts of the curves with a **band** the linearised equation with the terms of
order zero commutes with the rotations. -/
theorem Band.Turns.eventually_commute [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (T : B.Turns N W) (hN : IsBandModel N W e)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 T.size) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w,
      IsSmoothAlong (B.curve (ε ^ 2)).toFun w →
      ∀ p ∉ B.map (ε ^ 2) '' (B.left '' halfDisc ρ ∪ B.right '' halfDisc ρ)ᶜ,
        bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
            (fun p => -(T.turn ε p).comp (T.turn ε p)) (T.term ε) (fun q => T.turn ε q (w q)) p =
          (T.turn ε p).comp (bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
            (fun p => -(T.turn ε p).comp (T.turn ε p)) (T.term ε) w p) := by
  filter_upwards [hB, T.isBoundaryRotation, T.turn_left, T.term_left, Ioo_mem_nhdsGT hρ.1] with ε
    hu hI hIN hAW hε w hw p hp
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hr : 0 < ε ^ 2 := pow_pos hε.1 2
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, hρ.2.trans T.size_lt.le⟩
  have hrρ : ε ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr, hrρ.trans_le (pow_le_pow_left₀ hρ.1.le hρB.2 2)⟩
  let l : (Fin 3 → ℂ) →L[ℂ] ℂ := (ε : ℂ)⁻¹ • ContinuousLinearMap.proj 0
  let Γ (b : ℂ) : Fin 3 → ℂ := ![ε * b, -ε / b, 0]
  let Q (q : (B.curve (ε ^ 2)).carrier) (a : ℂ) : Prop := a ∈ halfDisc ρ ∧ ε ^ 2 < ρ * ‖a‖ ∧
    (ε ^ 2, (B.curve (ε ^ 2)).toFun q) ∈ B.region ∧
    B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun q) = Γ (a / ε) ∧
    l (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun q)) = a / ε ∧
    B.map (ε ^ 2) (B.left a) = q ∧ B.path (ε ^ 2) (B.left a) = (B.curve (ε ^ 2)).toFun q
  have hl (z : Fin 3 → ℂ) : l z = z 0 / ε := by
    change (ε : ℂ)⁻¹ * z 0 = _
    field_simp
  have hQ : ∀ᶠ q in 𝓝 p, ∃ a, Q q a := by
    filter_upwards [B.eventually_exists_eq hr hrρ hρB hp] with q hq
    obtain ⟨a, h1, h2, rfl⟩ := hq
    obtain ⟨h4, h5, h6⟩ := B.chart_curve hrB ⟨h1.1, h1.2.trans_le hρB.2⟩
      (h2.trans_le (mul_le_mul_of_nonneg_right hρB.2 (norm_nonneg a)))
    refine ⟨a, h1, h2, h5, h6.trans ?_, ?_, rfl, h4⟩
    · simp only [Γ]
      rw [mul_div_cancel₀ _ hε0, div_div_eq_mul_div, neg_mul, ← sq, Complex.ofReal_pow]
    · rw [hl, h6]
      rfl
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7⟩ := hQ.self_of_nhds
  have ha : a / ε ≠ 0 :=
    div_ne_zero (norm_pos_iff.1 (pos_of_mul_pos_right (hr.trans h2) hρ.1.le)) hε0
  refine hN.1.bundleOperator_comp ?_ B.isFlatChart hu hI.1 h3 (l := l) (Γ := Γ) ?_ ?_ ?_ ?_ ?_ hw
  · exact isOpen_ne.inter (isOpen_lt continuous_const Complex.continuous_im)
  · rw [h5]
    refine ⟨ha, ?_⟩
    rw [Complex.div_ofReal_im]
    exact lt_of_lt_of_le (by norm_num) (div_nonneg h1.1 hε.1.le)
  · rw [h5]
    refine differentiableAt_pi.2 fun k => ?_
    fin_cases k
    · change DifferentiableAt ℝ (fun b : ℂ => ε * b) (a / ε)
      fun_prop
    · change DifferentiableAt ℝ (fun b : ℂ => -ε / b) (a / ε)
      fun_prop (disch := exact ha)
    · exact differentiableAt_const 0
  · filter_upwards [hQ] with q ⟨a, h⟩
    rw [h.2.2.2.2.1]
    exact h.2.2.2.1
  · filter_upwards [hQ] with q ⟨a, h⟩ v
    have h8 := hIN a ⟨h.1.1, h.1.2.trans_le hρ.2⟩
      (h.2.1.trans_le (mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg a))) v
    rwa [h.2.2.2.2.2.1, h.2.2.2.2.2.2, ← h.2.2.2.2.1] at h8
  · intro v d
    have h8 := hAW a ⟨h1.1, h1.2.trans_le hρ.2⟩
      (h2.trans_le (mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg a))) v d
    rw [hl, map_div₀, Complex.conj_ofReal, h5]
    simpa only [h6, h7] using h8

end Band

section Hole

variable {B : Hole J' i t₀ u}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The disc at the node is embedded onto an open set. -/
theorem Hole.isOpen_image_disc (B : Hole J' i t₀ u) {O : Set ℂ} (hO : IsOpen O)
    (h : O ⊆ ball 0 B.radius) : IsOpen (B.disc '' O) := by
  convert B.isOpenEmbedding_disc.isOpenMap _ (hO.preimage continuous_subtype_val) using 1
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, h ha⟩, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The points of the thin part of a curve with a hole. -/
theorem Hole.eventually_exists_eq (B : Hole J' i t₀ u) {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ ^ 2)
    (hρ : ρ ∈ Ioc 0 B.radius) {p : (B.curve r).carrier}
    (hp : p ∉ B.map r '' (B.disc '' ball 0 ρ)ᶜ) :
    ∀ᶠ q in 𝓝 p, ∃ a : ℂ, r ≤ ‖a‖ ^ 2 ∧ ‖a‖ < ρ ∧ B.map r (B.disc a) = q := by
  have := (B.curve r).borderedRiemannSurface.toT2Space
  have hr' : r ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr, hrρ.trans_le (pow_le_pow_left₀ hρ.1.le hρ.2 2)⟩
  have hO : IsOpen (B.disc '' ball 0 ρ) := B.isOpen_image_disc isOpen_ball (ball_subset_ball hρ.2)
  have hsub : (B.disc '' ball 0 ρ)ᶜ ⊆ (B.disc '' {a | ‖a‖ ^ 2 < r})ᶜ :=
    compl_subset_compl.2 (image_mono fun a (ha : ‖a‖ ^ 2 < r) => mem_ball_zero_iff.2
      (lt_of_pow_lt_pow_left₀ 2 hρ.1.le (ha.trans hrρ)))
  have hc : IsClosed (B.map r '' (B.disc '' ball 0 ρ)ᶜ) :=
    (hO.isClosed_compl.isCompact.image_of_continuousOn
      ((B.contMDiffOn_map r hr').continuousOn.mono hsub)).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds hp] with q hq
  obtain ⟨x, hx, rfl⟩ := (B.bijOn_map r hr').surjOn (mem_univ q)
  by_cases h : x ∈ B.disc '' ball 0 ρ
  · obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, not_lt.1 fun h => hx ⟨a, h, rfl⟩, mem_ball_zero_iff.1 ha, rfl⟩
  · exact absurd ⟨x, h, rfl⟩ hq

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The points of the disc that are left over. -/
theorem Hole.disc_notMem (B : Hole J' i t₀ u) {r : ℝ} (hr : r ∈ Ioo 0 (B.radius ^ 2)) {a : ℂ}
    (ha : ‖a‖ < B.radius) (har : r ≤ ‖a‖ ^ 2) : B.disc a ∉ B.disc '' {a | ‖a‖ ^ 2 < r} := by
  rintro ⟨b, hb, hab⟩
  have h1 : b ∈ ball 0 B.radius :=
    mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (lt_trans hb hr.2))
  have h2 := injOn_iff_injective.2 B.isOpenEmbedding_disc.injective h1 (mem_ball_zero_iff.2 ha) hab
  exact har.not_gt (h2 ▸ hb)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coordinates of the curves with a hole. -/
theorem Hole.chart_curve (B : Hole J' i t₀ u) {r : ℝ} (hr : r ∈ Ioo 0 (B.radius ^ 2)) {a : ℂ}
    (ha : ‖a‖ < B.radius) (har : r ≤ ‖a‖ ^ 2) :
    B.path r (B.disc a) = (B.curve r).toFun (B.map r (B.disc a)) ∧
      (r, (B.curve r).toFun (B.map r (B.disc a))) ∈ B.region ∧
        B.chart r ((B.curve r).toFun (B.map r (B.disc a))) =
          ![a + r / a, -Complex.I * (a - r / a), 0] := by
  rw [B.curve_map r hr _ (B.disc_notMem hr ha har)]
  refine ⟨rfl, B.path_disc r (by simpa [abs_of_pos hr.1] using hr.2) a (mem_ball_zero_iff.2 ha) ?_⟩
  rw [abs_of_pos hr.1]
  refine har.trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right ha.le (norm_nonneg a)

/-- Over the thin parts of the curves with a **hole** the linearised equation with the terms of
order zero commutes with the rotations. -/
theorem Hole.Turns.eventually_commute [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (T : B.Turns N W) (hN : IsHoleModel N W e)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 T.size) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w,
      IsSmoothAlong (B.curve (ε ^ 2)).toFun w → ∀ p ∉ B.map (ε ^ 2) '' (B.disc '' ball 0 ρ)ᶜ,
        bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
            (fun p => -(T.turn ε p).comp (T.turn ε p)) (T.term ε) (fun q => T.turn ε q (w q)) p =
          (T.turn ε p).comp (bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
            (fun p => -(T.turn ε p).comp (T.turn ε p)) (T.term ε) w p) := by
  filter_upwards [hB, T.isBoundaryRotation, T.turn_disc, T.term_disc, Ioo_mem_nhdsGT hρ.1] with ε
    hu hI hIN hAW hε w hw p hp
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hr : 0 < ε ^ 2 := pow_pos hε.1 2
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, hρ.2.trans T.size_lt.le⟩
  have hrρ : ε ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr, hrρ.trans_le (pow_le_pow_left₀ hρ.1.le hρB.2 2)⟩
  let l : (Fin 3 → ℂ) →L[ℂ] ℂ := (2 * ε : ℂ)⁻¹ •
    (ContinuousLinearMap.proj 0 + Complex.I • ContinuousLinearMap.proj 1)
  let Γ (b : ℂ) : Fin 3 → ℂ := ![ε * b + ε / b, -Complex.I * (ε * b - ε / b), 0]
  let Q (q : (B.curve (ε ^ 2)).carrier) (a : ℂ) : Prop := ε ≤ ‖a‖ ∧ ‖a‖ < ρ ∧
    (ε ^ 2, (B.curve (ε ^ 2)).toFun q) ∈ B.region ∧
    B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun q) = Γ (a / ε) ∧
    l (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun q)) = a / ε ∧
    B.map (ε ^ 2) (B.disc a) = q ∧ B.path (ε ^ 2) (B.disc a) = (B.curve (ε ^ 2)).toFun q
  have hQ : ∀ᶠ q in 𝓝 p, ∃ a, Q q a := by
    filter_upwards [B.eventually_exists_eq hr hrρ hρB hp] with q hq
    obtain ⟨a, h1, h2, rfl⟩ := hq
    have h3 : ε ≤ ‖a‖ := (pow_le_pow_iff_left₀ hε.1.le (norm_nonneg a) two_ne_zero).1 h1
    have ha : a ≠ 0 := norm_pos_iff.1 (hε.1.trans_le h3)
    obtain ⟨h4, h5, h6⟩ := B.chart_curve hrB (h2.trans_le hρB.2) h1
    refine ⟨a, h3, h2, h5, h6.trans ?_, ?_, rfl, h4⟩
    · simp only [Γ]
      rw [mul_div_cancel₀ _ hε0, div_div_eq_mul_div, ← sq, Complex.ofReal_pow]
    · rw [h6]
      change (2 * ε : ℂ)⁻¹ * (a + (ε ^ 2 : ℝ) / a +
        Complex.I * (-Complex.I * (a - (ε ^ 2 : ℝ) / a))) = a / ε
      field_simp
      linear_combination -(a ^ 2 - (ε ^ 2 : ℝ)) * Complex.I_mul_I
  have hl (z : Fin 3 → ℂ) : l z = (z 0 + Complex.I * z 1) / 2 / ε := by
    change (2 * ε : ℂ)⁻¹ * (z 0 + Complex.I * z 1) = _
    field_simp
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7⟩ := hQ.self_of_nhds
  have ha : a ≠ 0 := norm_pos_iff.1 (hε.1.trans_le h1)
  have haε : 1 ≤ ‖a / ε‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
    exact (one_le_div hε.1).2 h1
  refine hN.1.bundleOperator_comp (isOpen_lt continuous_const continuous_norm) B.isFlatChart hu hI.1
    h3 (l := l) (Γ := Γ) ?_ ?_ ?_ ?_ ?_ hw
  · rw [h5]
    exact lt_of_lt_of_le (by norm_num) haε
  · rw [h5]
    have h8 : a / ε ≠ 0 := div_ne_zero ha hε0
    refine differentiableAt_pi.2 fun k => ?_
    fin_cases k
    · change DifferentiableAt ℝ (fun b : ℂ => ε * b + ε / b) (a / ε)
      fun_prop (disch := exact h8)
    · change DifferentiableAt ℝ (fun b : ℂ => -Complex.I * (ε * b - ε / b)) (a / ε)
      fun_prop (disch := exact h8)
    · exact differentiableAt_const 0
  · filter_upwards [hQ] with q ⟨a, h⟩
    rw [h.2.2.2.2.1]
    exact h.2.2.2.1
  · filter_upwards [hQ] with q ⟨a, h⟩ v
    have h8 := hIN a (mem_ball_zero_iff.2 (h.2.1.trans_le hρ.2)) h.1 v
    rwa [h.2.2.2.2.2.1, h.2.2.2.2.2.2, ← h.2.2.2.2.1] at h8
  · intro v d
    have h8 := hAW a (mem_ball_zero_iff.2 (h2.trans_le hρ.2)) h1 v d
    rw [hl, map_div₀, Complex.conj_ofReal, h5]
    simpa only [h6, h7] using h8

end Hole

end BareCurves
