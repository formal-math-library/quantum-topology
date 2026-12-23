/-
Lemmas only: parts of surfaces that consist of sheets over a ring.
-/
import Canon.Lemmas.BareCurves.DoubleFunctions
import Canon.Lemmas.BareCurves.HalfParts
import Canon.Lemmas.BareCurves.Node.Sheets
import Canon.Lemmas.BareCurves.RealAnnulus
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Filled

/-!
# Parts of surfaces that consist of sheets

Near a node a curve is a part of a surface on which some functions are holomorphic, and real along
the boundary.  Over a ring, or half ring, this part consists of known sheets.  It can be filled by
discs, or it is a neck.

## Main definitions

* `BareCurves.IsSheetedPart`: such a part.
* `BareCurves.HasDiscs`: the part consists of discs.
* `BareCurves.HasNeck`: the part is a neck.

## Main results

* `BareCurves.IsSheetedPart.exists_hasDiscs`, `BareCurves.IsSheetedPart.exists_hasNeck`: both cases
  from functions on the double.
-/

open Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

open Double in
/-- A map is immersed if the surface is a holomorphic function of one of its coordinates. -/
theorem Double.eq_zero_of_apply_eq_upper [BorderedRiemannSurface S] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : S → V} {y : S}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f y) {ψ : V → ℂ} (hψ : DifferentiableAt ℝ ψ (f y))
    {g : ℂ → Double S} (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (ψ (f y)))
    (h : ∀ᶠ x in 𝓝 y, g (ψ (f x)) = upper x) {ξ : TangentSpace (𝓡∂ 2) y}
    (hξ : mvfderiv (𝓡∂ 2) f y ξ = 0) : ξ = 0 := by
  have h1 : DifferentiableAt ℂ (fun z => chartAt ℂ (upper y) (g z)) (ψ (f y)) := by
    refine (MDifferentiableAt.comp (ψ (f y)) ?_ hg).differentiableAt
    rw [h.self_of_nhds]
    exact mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)
  have h2 : ∀ᶠ x in 𝓝 y, extChartAt (𝓡∂ 2) y x = StatementNotions.OpenModuli.toComplex.symm
      (chartAt ℂ (upper y) (g (ψ (f x)))) := by
    filter_upwards [h] with x hx
    rw [hx]
    exact (StatementNotions.OpenModuli.toComplex.symm_apply_eq.2 (coord_upper _ x)).symm
  let G (v : V) : EuclideanSpace ℝ (Fin 2) :=
    StatementNotions.OpenModuli.toComplex.symm (chartAt ℂ (upper y) (g (ψ v)))
  have h3 : DifferentiableAt ℝ G (f y) :=
    StatementNotions.OpenModuli.toComplex.symm.differentiableAt.comp (f y)
      ((h1.restrictScalars ℝ).comp (f y) hψ)
  have h4 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) y) y
      ((fderiv ℝ G (f y)).comp (mvfderiv (𝓡∂ 2) f y)) :=
    (h3.hasFDerivAt.hasMFDerivAt.comp y hf.hasMFDerivAt).congr_of_eventuallyEq h2
  refine (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (mem_extChartAt_source y)).injective ?_
  rw [h4.mfderiv]
  exact (congrArg (fderiv ℝ G (f y)) hξ).trans ((map_zero _).trans (map_zero _).symm)

open Double in
/-- A map is immersed if a coordinate of the double is a function of it. -/
theorem Double.eq_zero_of_mvfderiv_eq_zero [BorderedRiemannSurface S] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : S → V} {O : Set (Double S)} (hO : IsOpen O)
    {a : Double S → ℂ}
    (ha : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a O) (hai : InjOn a O) {y : S} (hy : upper y ∈ O)
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f y) {ψ : V → ℂ} (hψ : DifferentiableAt ℝ ψ (f y))
    (h : ∀ᶠ x in 𝓝 y, a (upper x) = ψ (f x)) {ξ : TangentSpace (𝓡∂ 2) y}
    (hξ : mvfderiv (𝓡∂ 2) f y ξ = 0) : ξ = 0 := by
  have hl := StableMappingClass.Moduli.isLocalDiffeomorphAt_of_injOn hO ha hai hy
  refine Double.eq_zero_of_apply_eq_upper hf hψ (g := hl.localInverse) ?_ ?_ hξ
  · rw [← h.self_of_nhds]
    exact hl.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  · filter_upwards [h, isClosedEmbedding_upper.continuous.continuousAt.eventually
      hl.localInverse_eventuallyEq_left] with x hx hx'
    rwa [Function.comp_apply, id, hx] at hx'

theorem im_sub_div (ρ : ℝ) (a : ℂ) : (a - ρ / a).im = a.im * (1 + ρ / Complex.normSq a) := by
  rw [Complex.sub_im, Complex.div_im]
  simp
  ring

theorem neg_div_sub_div {ρ b : ℂ} (hρ : ρ ≠ 0) (hb : b ≠ 0) :
    -ρ / b - ρ / (-ρ / b) = b - ρ / b ∧ -ρ / b + ρ / (-ρ / b) = -(b + ρ / b) := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The large root of the equation of a neck is bounded. -/
theorem norm_lt_of_neck {m ρ r : ℝ} (hm : |m| ≤ r) (hρ : 4 * |ρ| ≤ r ^ 2)
    {a : ℂ} {c : ℝ} (hc : ‖(m : ℂ) + a - ρ / a‖ ≤ c) (ha : |ρ| ≤ ‖a‖ ^ 2) : ‖a‖ ≤ c + 2 * r := by
  have hr : 0 ≤ r := (abs_nonneg m).trans hm
  have h1 : ‖(ρ : ℂ) / a‖ ≤ r / 2 := by
    rcases eq_or_ne a 0 with rfl | h0
    · rw [div_zero, norm_zero]
      positivity
    · have h2 := norm_pos_iff.2 h0
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ h2]
      by_contra! h3
      nlinarith [abs_nonneg ρ]
  have h2 : a = (m + a - ρ / a) - m + ρ / a := by ring
  have h3 : ‖(m : ℂ)‖ ≤ r := by rwa [Complex.norm_real, Real.norm_eq_abs]
  calc ‖a‖ = ‖(m + a - ρ / a) - m + ρ / a‖ := congrArg norm h2
    _ ≤ _ := by linarith [norm_add_le ((m + a - ρ / a) - m) (ρ / a),
      norm_sub_le ((m : ℂ) + a - ρ / a) m]

/-- On the open part `N` of a surface the functions `f` are holomorphic, and real along the
boundary.  The first of them is a proper map to the disc of radius `R`, and over its outer ring, or
half ring, `N` consists of the sheets `e k`. -/
structure IsSheetedPart (f : S → Fin 3 → ℂ) (N : Set S) (r R : ℝ) {n : ℕ} (Ω : Set ℂ)
    (e : Fin n → ℂ → S) : Prop where
  isOpen : IsOpen N
  mdifferentiableAt : ∀ y ∈ N, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) f y
  mvfderiv_eq : ∀ y ∈ N, mvfderiv (𝓡∂ 2) f y (EuclideanSpace.single 0 (1 : ℝ)) =
    Complex.I • mvfderiv (𝓡∂ 2) f y (EuclideanSpace.single 1 (1 : ℝ))
  im_eq_zero : ∀ y ∈ N, y ∈ (𝓡∂ 2).boundary S → ∀ j, (f y j).im = 0
  norm_lt : ∀ y ∈ N, ‖f y 0‖ < R
  isCompact : ∀ s < R, IsCompact {y ∈ N | ‖f y 0‖ ≤ s}
  exists_ne : ∀ y, connectedComponent y ⊆ N → ∃ y' ∈ connectedComponent y, f y' ≠ f y
  continuousOn : ∀ k, ContinuousOn (e k) {a ∈ Ω | r < ‖a‖ ∧ ‖a‖ < R}
  apply_sheet : ∀ k, ∀ a ∈ Ω, r < ‖a‖ → ‖a‖ < R → e k a ∈ N ∧ f (e k a) 0 = a ∧
    (e k a ∈ (𝓡∂ 2).boundary S ↔ a ∉ interior Ω)
  eq_of_eq : ∀ k l, ∀ a ∈ Ω, r < ‖a‖ → ‖a‖ < R → e k a = e l a → k = l
  exists_eq : ∀ y ∈ N, r < ‖f y 0‖ → f y 0 ∈ Ω ∧ ∃ k, y = e k (f y 0)

/-- The function `A` is holomorphic on the disc of radius `R`, and real on the real line. -/
def IsRealOn (R : ℝ) (A : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ A (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, A (conj z) = conj (A z)

/-- The part `N` consists of the discs `s k`, which are the graphs of `A + ε k * B`. -/
structure HasDiscs (f : S → Fin 3 → ℂ) (N : Set S) (R : ℝ) {n : ℕ} (Ω : Set ℂ) (ε : Fin n → ℂ)
    (s : Fin n → ℂ → S) (A B : Fin 3 → ℂ → ℂ) : Prop where
  isRealOn : ∀ j, IsRealOn R (A j) ∧ IsRealOn R (B j)
  continuousOn : ∀ k, ContinuousOn (s k) {a ∈ Ω | ‖a‖ < R}
  apply_disc : ∀ k, ∀ a ∈ Ω, ‖a‖ < R → s k a ∈ N ∧ f (s k a) 0 = a ∧
    ∀ j, f (s k a) j = A j a + ε k * B j a
  eq_of_eq : ∀ k l, ∀ a ∈ Ω, ‖a‖ < R → s k a = s l a → k = l
  exists_eq : ∀ y ∈ N, f y 0 ∈ Ω ∧ ∃ k, y = s k (f y 0)
  mvfderiv_eq_zero : ∀ y ∈ N, ∀ ξ, mvfderiv (𝓡∂ 2) f y ξ = 0 → ξ = 0

/-- The part `N` is a neck: the functions are `A + ε k * V * w`, where `w` is a square root of
`(s - m) ^ 2 + 4 * ρ`. -/
structure HasNeck (f : S → Fin 3 → ℂ) (N : Set S) (r R : ℝ) {n : ℕ} (Ω : Set ℂ) (ε : Fin n → ℂ)
    (e : Fin n → ℂ → S) (m ρ : ℝ) (A V : Fin 3 → ℂ → ℂ) : Prop where
  isRealOn : ∀ j, IsRealOn R (A j) ∧ IsRealOn R (V j)
  abs_le : |m| ≤ r
  abs_le' : 4 * |ρ| ≤ r ^ 2
  pos : Ω = halfDisc 2 → 0 < ρ
  neg : Ω = ball 0 2 → ρ < 0
  ne_zero : ∀ z, ‖z‖ ≤ 1 → V 1 z ≠ 0
  apply_sheet : ∀ k, ∀ a ∈ Ω, 2 * r < ‖a‖ → ‖a‖ < R → ∀ j,
    f (e k a) j = A j a + ε k * V j a * neckRoot m ρ a
  exists_eq : ∀ y ∈ N, ‖f y 0‖ ≤ 1 → ∃ k, ∃ a ∈ Ω, |ρ| ≤ ‖a‖ ^ 2 ∧ f y 0 = m + a - ρ / a ∧
    ∀ j, f y j = A j (f y 0) + ε k * V j (f y 0) * (a + ρ / a)
  exists_mem : ∀ k, ∀ a ∈ Ω, |ρ| ≤ ‖a‖ ^ 2 → ‖m + a - ρ / a‖ ≤ 1 → ∃ y ∈ N,
    f y 0 = m + a - ρ / a ∧ ∀ j, f y j = A j (f y 0) + ε k * V j (f y 0) * (a + ρ / a)
  eq_of_eq : ∀ y ∈ N, ∀ y' ∈ N, ‖f y 0‖ ≤ 1 → f y 0 = f y' 0 → f y 1 = f y' 1 → y = y'
  mem_boundary : ∀ y ∈ N, ‖f y 0‖ ≤ 1 → (∀ j, (f y j).im = 0) → y ∈ (𝓡∂ 2).boundary S
  mvfderiv_eq_zero : ∀ y ∈ N, ‖f y 0‖ ≤ 1 → ∀ ξ, mvfderiv (𝓡∂ 2) f y ξ = 0 → ξ = 0

namespace IsSheetedPart

open Double

variable {f : S → Fin 3 → ℂ} {N : Set S} {r R : ℝ} {n : ℕ} {Ω : Set ℂ}
  {e : Fin n → ℂ → S} (h : IsSheetedPart f N r R Ω e)
include h

theorem mdifferentiableOn_extend [BorderedRiemannSurface S] (j : Fin 3) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extend fun y => f y j) (fold ⁻¹' N) := by
  have h1 (y : S) (hy : y ∈ N) : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun y => f y j) y
      ((ContinuousLinearMap.proj (R := ℝ) j : (Fin 3 → ℂ) →L[ℝ] ℂ).comp (mvfderiv (𝓡∂ 2) f y)) :=
    (ContinuousLinearMap.proj (R := ℝ) j : (Fin 3 → ℂ) →L[ℝ] ℂ).hasMFDerivAt.comp y
      (h.mdifferentiableAt y hy).hasMFDerivAt
  refine Double.mdifferentiableOn_extend h.isOpen (fun y hy => (h1 y hy).mdifferentiableAt)
    (fun y hy => ?_) fun y hy hb => h.im_eq_zero y hy hb j
  have h2 : mvfderiv (𝓡∂ 2) (fun y => f y j) y =
      (ContinuousLinearMap.proj (R := ℝ) j : (Fin 3 → ℂ) →L[ℝ] ℂ).comp (mvfderiv (𝓡∂ 2) f y) :=
    (h1 y hy).mfderiv
  rw [h2]
  exact congrFun (h.mvfderiv_eq y hy) j

theorem extend_swap {x : Double S} (hx : fold x ∈ N) (j : Fin 3) :
    extend (fun y => f y j) (swap x) = conj (extend (fun y => f y j) x) :=
  Double.extend_swap fun hb => h.im_eq_zero _ hx hb j

theorem norm_extend {x : Double S} (hx : fold x ∈ N) (j : Fin 3) :
    ‖extend (fun y => f y j) x‖ = ‖f (fold x) j‖ := by
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower x
  · rw [extend_upper]
    rfl
  · rw [extend_lower (s := s) fun hb => h.im_eq_zero s hx hb j, Complex.norm_conj]
    rfl

theorem isCompact_extend [BorderedRiemannSurface S] [CompactSpace S] {K : Set ℂ}
    (hKR : K ⊆ ball 0 R) (hK : IsCompact K) :
    IsCompact (fold ⁻¹' N ∩ extend (fun y => f y 0) ⁻¹' K) := by
  obtain ⟨s, hs, hKs⟩ : ∃ s < R, K ⊆ closedBall 0 s := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨R - 1, by linarith, empty_subset _⟩
    · obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z‖, mem_ball_zero_iff.1 (hKR hz), fun w hw => mem_closedBall_zero_iff.2 (hm hw)⟩
  have h1 : IsClosed (fold ⁻¹' {y ∈ N | ‖f y 0‖ ≤ s}) := (h.isCompact s hs).isClosed.preimage
    continuous_fold
  have h2 : fold ⁻¹' {y ∈ N | ‖f y 0‖ ≤ s} ⊆ fold ⁻¹' N := fun x hx => hx.1
  have h3 := ((h.mdifferentiableOn_extend 0).continuousOn.mono h2).preimage_isClosed_of_isClosed h1
    hK.isClosed
  convert h3.isCompact using 1
  ext x
  refine ⟨fun hx => ⟨⟨hx.1, ?_⟩, hx.2⟩, fun hx => ⟨h2 hx.1, hx.2⟩⟩
  rw [← h.norm_extend hx.1]
  exact mem_closedBall_zero_iff.1 (hKs hx.2)

/-- The first function is nowhere constant. -/
theorem not_eventually_eq [BorderedRiemannSurface S] [CompactSpace S]
    (hΩ : Ω = halfDisc 2 ∨ Ω = ball 0 2) (hrR : r < R) {x : Double S} (hx : fold x ∈ N) :
    ¬∀ᶠ y in 𝓝 x, extend (fun y => f y 0) y = extend (fun y => f y 0) x := by
  have hN : IsOpen (fold ⁻¹' N) := h.isOpen.preimage continuous_fold
  have hr {x : Double S} (hx : fold x ∈ N)
      (hx' : ∀ᶠ y in 𝓝 x, extend (fun y => f y 0) y = extend (fun y => f y 0) x) :
      ‖extend (fun y => f y 0) x‖ ≤ r := by
    by_contra! hr
    rw [h.norm_extend hx] at hr
    obtain ⟨hz, k, hk⟩ := h.exists_eq _ hx hr
    set z := f (fold x) 0
    have h1 : Tendsto (fun t : ℝ => z + t * Complex.I) (𝓝[>] 0) (𝓝 z) := by
      have h2 : Continuous fun t : ℝ => z + t * Complex.I := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t * Complex.I ∈ {a ∈ Ω | r < ‖a‖ ∧ ‖a‖ < R} := by
      have h3 := h1.norm.eventually_lt_const (h.norm_lt _ hx)
      have h4 := h1.norm.eventually_const_lt hr
      obtain rfl | rfl := hΩ
      · filter_upwards [h3, h4, h1.norm.eventually_lt_const hz.2, self_mem_nhdsWithin]
          with t ht ht' ht2 ht0
        exact ⟨⟨by simpa using add_nonneg hz.1 (le_of_lt ht0), ht2⟩, ht', ht⟩
      · filter_upwards [h3, h4, h1.eventually (isOpen_ball.mem_nhds hz)] with t ht ht' ht2
        exact ⟨ht2, ht', ht⟩
    have h3 : Tendsto (fun t : ℝ => e k (z + t * Complex.I)) (𝓝[>] 0) (𝓝 (fold x)) := by
      rw [hk]
      exact (h.continuousOn k z ⟨hz, hr, h.norm_lt _ hx⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h1, h2⟩)
    have h4 : ∀ᶠ y in 𝓝 (fold x), f y 0 = z := by
      obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower x
      · filter_upwards [isClosedEmbedding_upper.continuous.continuousAt.eventually hx'] with y hy
        rw [extend_upper, extend_upper] at hy
        exact hy
      · filter_upwards [isClosedEmbedding_lower.continuous.continuousAt.eventually hx',
          h.isOpen.mem_nhds hx] with y hy hyN
        rw [extend_lower (s := s) fun hb => h.im_eq_zero s hx hb 0,
          extend_lower fun hb => h.im_eq_zero y hyN hb 0] at hy
        exact star_injective hy
    obtain ⟨t, ht, ht2, ht0⟩ := ((h3.eventually h4).and (h2.and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ)))).exists
    rw [(h.apply_sheet k _ ht2.1 ht2.2.1 ht2.2.2).2.1] at ht
    simp at ht
    exact (mem_Ioi.1 ht0).ne' ht
  intro hx'
  obtain ⟨C, hC, hxC, hCN⟩ := exists_isClopen_of_eventually_eq hN (h.mdifferentiableOn_extend 0)
    (h.isCompact_extend (closedBall_subset_ball hrR) (isCompact_closedBall 0 r)) inter_subset_left
    (fun x hx h' => ⟨hx, mem_closedBall_zero_iff.2 (hr hx h')⟩) hx hx'
  -- the functions are constant on this component
  have := ChartedSpace.locallyConnectedSpace ℂ (Double S)
  have h1 := hC.connectedComponent_subset hxC
  have h2 (j : Fin 3) : ∀ y ∈ connectedComponent x,
      extend (fun y => f y j) y = extend (fun y => f y j) x := fun y hy =>
    ((h.mdifferentiableOn_extend j).mono (h1.trans hCN)).apply_eq_of_isPreconnected_isCompact_isOpen
      isPreconnected_connectedComponent isClosed_connectedComponent.isCompact
        isOpen_connectedComponent hy mem_connectedComponent
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower x
  · have h3 := isClosedEmbedding_upper.continuous.image_connectedComponent_subset s
    obtain ⟨y, hy, hne⟩ := h.exists_ne s fun y hy => hCN (h1 (h3 (mem_image_of_mem _ hy)))
    refine hne (funext fun j => ?_)
    have h4 := h2 j _ (h3 (mem_image_of_mem _ hy))
    rwa [extend_upper, extend_upper] at h4
  · have h3 := isClosedEmbedding_lower.continuous.image_connectedComponent_subset s
    have h5 : connectedComponent s ⊆ N := fun y hy => hCN (h1 (h3 (mem_image_of_mem _ hy)))
    obtain ⟨y, hy, hne⟩ := h.exists_ne s h5
    refine hne (funext fun j => ?_)
    have h4 := h2 j _ (h3 (mem_image_of_mem _ hy))
    rw [extend_lower (s := s) fun hb => h.im_eq_zero s hx hb j,
      extend_lower fun hb => h.im_eq_zero y (h5 hy) hb j] at h4
    exact star_injective h4

/-- The coordinate of an annulus turns the part into a neck. -/
theorem exists_hasNeck [BorderedRiemannSurface S] {ε : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0) {m ρ : ℝ}
    {a : Double S → ℂ} (hR : 1 < R) (hmr : |m| ≤ r) (hρr : 4 * |ρ| ≤ r ^ 2)
    (hρ1 : Ω = halfDisc 2 → 0 < ρ) (hρ2 : Ω = ball 0 2 → ρ < 0)
    (had : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a (fold ⁻¹' N)) (hai : InjOn a (fold ⁻¹' N))
    (haF : ∀ x ∈ fold ⁻¹' N, extend (fun y => f y 0) x = m + a x - ρ / a x)
    (hae : ∀ k, ∀ z ∈ Ω, 2 * r < ‖z‖ → ‖z‖ < R →
      c * (a (upper (e k z)) + ρ / a (upper (e k z))) = ε k * neckRoot m ρ z)
    (hf : ∀ g : Double S → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (fold ⁻¹' N) →
      (∀ x ∈ fold ⁻¹' N, g (swap x) = conj (g x)) →
        ∃ A V : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 R) ∧ DifferentiableOn ℂ V (ball 0 R) ∧
          (∀ z ∈ ball (0 : ℂ) R, A (conj z) = conj (A z) ∧ V (conj z) = conj (V z)) ∧
            ∀ x ∈ fold ⁻¹' N, g x = A (extend (fun y => f y 0) x) +
              c * V (extend (fun y => f y 0) x) * (a x + ρ / a x))
    (hf' : ∃ A V : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 R) ∧ DifferentiableOn ℂ V (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, A (conj z) = conj (A z) ∧ V (conj z) = conj (V z)) ∧
        (∀ z, ‖z‖ ≤ 1 → V z ≠ 0) ∧
          ∀ x ∈ fold ⁻¹' N, extend (fun y => f y 1) x = A (extend (fun y => f y 0) x) +
            c * V (extend (fun y => f y 0) x) * (a x + ρ / a x))
    (hU : ∀ y ∈ N, ‖f y 0‖ ≤ 1 → ∃ k, ∃ b ∈ Ω, |ρ| ≤ ‖b‖ ^ 2 ∧
      a (upper y) - ρ / a (upper y) = b - ρ / b ∧
        c * (a (upper y) + ρ / a (upper y)) = ε k * (b + ρ / b))
    (hU' : ∀ k, ∀ b ∈ Ω, |ρ| ≤ ‖b‖ ^ 2 → ‖m + b - ρ / b‖ ≤ 1 → ∃ y ∈ N,
      a (upper y) - ρ / a (upper y) = b - ρ / b ∧
        c * (a (upper y) + ρ / a (upper y)) = ε k * (b + ρ / b)) :
    ∃ A V, HasNeck f N r R Ω ε e m ρ A V := by
  have h1 (j : Fin 3) : ∃ A V : ℂ → ℂ, IsRealOn R A ∧ IsRealOn R V ∧
      (j = 1 → ∀ z, ‖z‖ ≤ 1 → V z ≠ 0) ∧ ∀ x ∈ fold ⁻¹' N, extend (fun y => f y j) x =
        A (extend (fun y => f y 0) x) + V (extend (fun y => f y 0) x) *
          (c * (a x + ρ / a x)) := by
    rcases eq_or_ne j 1 with rfl | hj
    · obtain ⟨A, V, hA, hV, hAV, hV0, hg⟩ := hf'
      exact ⟨A, V, ⟨hA, fun z hz => (hAV z hz).1⟩, ⟨hV, fun z hz => (hAV z hz).2⟩, fun _ => hV0,
        fun x hx => (hg x hx).trans (by ring)⟩
    · obtain ⟨A, V, hA, hV, hAV, hg⟩ := hf _ (h.mdifferentiableOn_extend j)
        fun x hx => h.extend_swap hx j
      exact ⟨A, V, ⟨hA, fun z hz => (hAV z hz).1⟩, ⟨hV, fun z hz => (hAV z hz).2⟩,
        fun h1 => absurd h1 hj, fun x hx => (hg x hx).trans (by ring)⟩
  choose A V hA hV hV0 hAV using h1
  have hup (y : S) (hy : y ∈ N) : upper y ∈ fold ⁻¹' N := hy
  have hF (y : S) (hy : y ∈ N) : f y 0 = m + (a (upper y) - ρ / a (upper y)) := by
    have h1 := haF _ (hup y hy)
    rw [extend_upper] at h1
    rw [h1]
    ring
  have hfy (y : S) (hy : y ∈ N) (j : Fin 3) : f y j = A j (f y 0) + V j (f y 0) *
      (c * (a (upper y) + ρ / a (upper y))) := by
    have h1 := hAV j _ (hup y hy)
    rwa [extend_upper, extend_upper] at h1
  -- the first two functions separate the points of the double
  have hinj {x x' : Double S} (hx : x ∈ fold ⁻¹' N) (hx' : x' ∈ fold ⁻¹' N)
      (hx1 : ‖extend (fun y => f y 0) x‖ ≤ 1)
      (h0 : extend (fun y => f y 0) x = extend (fun y => f y 0) x')
      (h1 : extend (fun y => f y 1) x = extend (fun y => f y 1) x') : x = x' := by
    refine hai hx hx' ?_
    rw [hAV 1 x hx, hAV 1 x' hx', ← h0] at h1
    have h2 := mul_left_cancel₀ hc (mul_left_cancel₀ (hV0 1 rfl _ hx1) (add_left_cancel h1))
    rw [haF x hx, haF x' hx'] at h0
    linear_combination (h0 + h2) / 2
  refine ⟨A, V, fun j => ⟨hA j, hV j⟩, hmr, hρr, hρ1, hρ2, hV0 1 rfl, fun k z hz hzr hzR j => ?_,
    fun y hy hy1 => ?_, fun k b hb hbρ hb1 => ?_, fun y hy y' hy' hy1 h0 h1 => ?_,
    fun y hy hy1 him => ?_, fun y hy hy1 ξ hξ => ?_⟩
  · have h1 := h.apply_sheet k z hz (by linarith [(abs_nonneg m).trans hmr]) hzR
    rw [hfy _ h1.1, h1.2.1, hae k z hz hzr hzR]
    ring
  · obtain ⟨k, b, hb, hbρ, h1, h2⟩ := hU y hy hy1
    refine ⟨k, b, hb, hbρ, ?_, fun j => ?_⟩
    · rw [hF y hy, h1]
      ring
    · rw [hfy y hy j, h2]
      ring
  · obtain ⟨y, hy, h1, h2⟩ := hU' k b hb hbρ hb1
    refine ⟨y, hy, ?_, fun j => ?_⟩
    · rw [hF y hy, h1]
      ring
    · rw [hfy y hy j, h2]
      ring
  · refine isClosedEmbedding_upper.injective (hinj (hup y hy) (hup y' hy') ?_ ?_ ?_)
    · rwa [extend_upper]
    · rwa [extend_upper, extend_upper]
    · rwa [extend_upper, extend_upper]
  · have h1 (j : Fin 3) : extend (fun y => f y j) (swap (upper y)) =
        extend (fun y => f y j) (upper y) := by
      rw [h.extend_swap (hup y hy), extend_upper]
      exact Complex.conj_eq_iff_im.2 (him j)
    have h2 : swap (upper y) ∈ fold ⁻¹' N := by rwa [mem_preimage, fold_swap]
    have h3 := hinj h2 (hup y hy) (by rwa [h1, extend_upper]) (h1 0) (h1 1)
    rw [swap_upper, eq_comm, upper_eq_lower_iff] at h3
    exact h3.2
  · have hR1 : f y 0 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hy1.trans_lt hR)
    have h0 (j : Fin 3) : DifferentiableAt ℝ (fun v : Fin 3 → ℂ => v j) (f y) := by fun_prop
    have hd {B : ℂ → ℂ} (hB : IsRealOn R B) :
        DifferentiableAt ℝ (fun v : Fin 3 → ℂ => B (v 0)) (f y) :=
      DifferentiableAt.comp (f y)
        ((hB.1.differentiableAt (isOpen_ball.mem_nhds hR1)).restrictScalars ℝ) (h0 0)
    have hV1 := hV0 1 rfl _ hy1
    refine Double.eq_zero_of_mvfderiv_eq_zero (h.isOpen.preimage continuous_fold) had hai (hup y hy)
      (h.mdifferentiableAt y hy)
      (ψ := fun v => 2⁻¹ * (v 0 - m + (v 1 - A 1 (v 0)) * (V 1 (v 0) * c)⁻¹)) ?_ ?_ hξ
    · exact (((h0 0).sub_const _).fun_add (((h0 1).fun_sub (hd (hA 1))).fun_mul
        (((hd (hV 1)).mul_const c).fun_inv (mul_ne_zero hV1 hc)))).const_mul 2⁻¹
    · have h1 : ContinuousAt (fun y => V 1 (f y 0)) y :=
        ContinuousAt.comp (f := fun y => f y 0) ((hV 1).1.continuousOn.continuousAt
          (isOpen_ball.mem_nhds hR1))
          ((continuous_apply 0).continuousAt.comp (h.mdifferentiableAt y hy).continuousAt)
      filter_upwards [h1.eventually_ne hV1, h.isOpen.mem_nhds hy] with y' h2 hy'
      have h3 : (f y' 1 - A 1 (f y' 0)) * (V 1 (f y' 0) * c)⁻¹ =
          a (upper y') + ρ / a (upper y') := by
        rw [hfy y' hy' 1, add_sub_cancel_left, ← mul_assoc, ← div_eq_mul_inv,
          mul_div_cancel_left₀ _ (mul_ne_zero h2 hc)]
      rw [h3, hF y' hy']
      ring

/-- Discs in the double whose upper halves cover the part turn it into discs. -/
theorem exists_hasDiscs [BorderedRiemannSurface S] {ε : Fin n → ℂ} {s : Fin n → ℂ → Double S}
    (hs : ∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (s k) (ball 0 R))
    (hsN : ∀ k, ∀ z ∈ ball 0 R, s k z ∈ fold ⁻¹' N ∧ extend (fun y => f y 0) (s k z) = z)
    (hne : ∀ k l, ∀ z ∈ ball 0 R, s k z = s l z → k = l)
    (hsu : ∀ k, ∀ z ∈ Ω, ‖z‖ < R → s k z ∈ range upper)
    (hall : ∀ y ∈ N, f y 0 ∈ Ω ∧ ∃ k, upper y = s k (f y 0))
    (hf : ∀ g : Double S → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (fold ⁻¹' N) →
      (∀ x ∈ fold ⁻¹' N, g (swap x) = conj (g x)) →
        ∃ A B : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 R) ∧ DifferentiableOn ℂ B (ball 0 R) ∧
          ∀ z ∈ ball (0 : ℂ) R, A (conj z) = conj (A z) ∧ B (conj z) = conj (B z) ∧
            ∀ k, g (s k z) = A z + ε k * B z) :
    ∃ A B, HasDiscs f N R Ω ε (fun k z => fold (s k z)) A B := by
  choose A B hA hB hAB using fun j : Fin 3 => hf _ (h.mdifferentiableOn_extend j)
    fun x hx => h.extend_swap hx j
  have hu (k : Fin n) (z : ℂ) (hz : z ∈ Ω) (hzR : ‖z‖ < R) : upper (fold (s k z)) = s k z := by
    obtain ⟨y, hy⟩ := hsu k z hz hzR
    rw [← hy]
    rfl
  have hfs (k : Fin n) (z : ℂ) (hz : z ∈ Ω) (hzR : ‖z‖ < R) (j : Fin 3) :
      f (fold (s k z)) j = extend (fun y => f y j) (s k z) := by
    conv_rhs => rw [← hu k z hz hzR, extend_upper]
  refine ⟨A, B, fun j => ⟨⟨hA j, fun z hz => (hAB j z hz).1⟩, hB j, fun z hz => (hAB j z hz).2.1⟩,
    fun k => continuous_fold.comp_continuousOn
      ((hs k).continuousOn.mono fun z hz => mem_ball_zero_iff.2 hz.2),
    fun k z hz hzR => ?_, fun k l z hz hzR hkl => ?_, fun y hy => ?_, fun y hy ξ hξ => ?_⟩
  · have h1 := hsN k z (mem_ball_zero_iff.2 hzR)
    exact ⟨h1.1, (hfs k z hz hzR 0).trans h1.2,
      fun j => (hfs k z hz hzR j).trans ((hAB j z (mem_ball_zero_iff.2 hzR)).2.2 k)⟩
  · refine hne k l z (mem_ball_zero_iff.2 hzR) ?_
    rw [← hu k z hz hzR, ← hu l z hz hzR, hkl]
  · obtain ⟨h1, k, h2⟩ := hall y hy
    exact ⟨h1, k, congrArg fold h2⟩
  · obtain ⟨-, k, h2⟩ := hall y hy
    have hR (x : S) (hx : x ∈ N) : f x 0 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (h.norm_lt x hx)
    have h0 : ContinuousAt (fun x => f x 0) y :=
      (continuous_apply 0).continuousAt.comp (h.mdifferentiableAt y hy).continuousAt
    have h3 (l : Fin n) (hl : l ≠ k) : ∀ᶠ x in 𝓝 y, upper x ≠ s l (f x 0) :=
      (isClosedEmbedding_upper.continuous.continuousAt.ne_iff_eventually_ne (ContinuousAt.comp
        (f := fun x => f x 0) ((hs l).continuousOn.continuousAt (isOpen_ball.mem_nhds (hR y hy)))
          h0)).1 fun h4 => hl (hne l k _ (hR y hy) (h4.symm.trans h2))
    refine Double.eq_zero_of_apply_eq_upper (h.mdifferentiableAt y hy) (ψ := fun v => v 0)
      (by fun_prop) (g := s k) ((hs k).mdifferentiableAt (isOpen_ball.mem_nhds (hR y hy))) ?_ hξ
    filter_upwards [h.isOpen.mem_nhds hy, eventually_all.2 fun l => eventually_all.2 (h3 l)]
      with x hx hx'
    obtain ⟨-, l, h4⟩ := hall x hx
    by_cases hl : l = k
    · rw [h4, hl]
    · exact absurd h4 (hx' l hl)

end IsSheetedPart

end BareCurves
