/-
Bordered diagrams of genus one on the torus of two angles.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.RiemannSurface.AngleTorusSquare
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Bordered diagrams on the torus of two angles

* `solidTorus`: the standard diagram of the solid torus, with the puncture at `(1, 1)`, the two
  coordinate circles as arcs and the circle `v = -1` as `β`.
* `crossing`: the diagram with empty boundary circle and one crossing of the circles `α` and `β`.
-/

namespace BorderedFloer.AnalyticDiagramTest

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer

/-! ### The torus of two angles -/

/-- The torus of two angles is the boundary of the handlebody of genus one. -/
theorem torus_genus_one : Nonempty (AngleTorus ≃ₜ frontier (Manifold3.handlebody 1)) :=
  Manifold3.nonempty_homeomorph_frontier_handlebody_one.map Homeomorph.symm

/-- The circle `u ↦ (u, v)`. -/
noncomputable def horizontal (v : Circle) (u : Circle) : AngleTorus := AngleTorus.mk u v

/-- The circle `u ↦ (v, u)`. -/
noncomputable def vertical (v : Circle) (u : Circle) : AngleTorus := AngleTorus.mk v u

/-- The horizontal circle is the set of points with that second angle. -/
theorem range_horizontal (v : Circle) : range (horizontal v) = {q | q.2 = v} :=
  Set.ext fun q => ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨q.1, Prod.ext rfl (Eq.symm h)⟩⟩

/-- The vertical circle is the set of points with that first angle. -/
theorem range_vertical (v : Circle) : range (vertical v) = {q | q.1 = v} :=
  Set.ext fun q => ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨q.2, Prod.ext (Eq.symm h) rfl⟩⟩

/-- A horizontal circle is embedded, a vertical one too. -/
theorem isEmbedding_circles (v : Circle) :
    Topology.IsEmbedding (horizontal v) ∧ Topology.IsEmbedding (vertical v) :=
  ⟨((continuous_mk continuous_id continuous_const).isClosedEmbedding
      fun _ _ h => congrArg Prod.fst h).isEmbedding,
    ((continuous_mk continuous_const continuous_id).isClosedEmbedding
      fun _ _ h => congrArg Prod.snd h).isEmbedding⟩

/-- The velocity of a horizontal circle is one, that of a vertical circle is `i`. -/
theorem velocity_circles (v s : Circle) :
    velocity (horizontal v) s = 1 ∧ velocity (vertical v) s = Complex.I :=
  ⟨deriv_chartAt_fst v s, deriv_chartAt_snd v s⟩

/-- A curve whose velocity in the chart at its point is not zero has nonzero differential. -/
theorem mfderiv_ne_zero_of_deriv {γ : ℝ → AngleTorus} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) (t : ℝ)
    (h : deriv (fun θ => chartAt ℂ (γ t) (γ θ)) t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t ≠ 0 := by
  intro h0
  rw [Manifold.mfderiv_eq_fderiv_chart ((hγ t).mdifferentiableAt (by simp))] at h0
  refine h ?_
  have e : deriv (fun θ => chartAt ℂ (γ t) (γ θ)) t =
      fderiv ℝ (chartAt ℂ (γ t) ∘ γ ∘ (chartAt ℝ t).symm) (chartAt ℝ t t) 1 := rfl
  rw [e]
  exact congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h0

/-- The two kinds of circles are smoothly embedded. -/
theorem isSmoothEmbedding_circles (v : Circle) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (horizontal v) ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (vertical v) := by
  have key : ∀ (c : Circle → AngleTorus) (w : ℂ), w ≠ 0 → Function.Injective c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (c ∘ Circle.exp) → (∀ s, velocity c s = w) →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
    intro c w hw hinj hsm hv
    rw [← Manifold.circleDescent_comp_exp c]
    refine Manifold.isSmoothEmbedding_circleDescent (by simp) hsm (Circle.periodic_exp.comp c)
      (fun t => mfderiv_ne_zero_of_deriv hsm t ?_) fun s t h => ?_
    · have e : deriv (fun θ => chartAt ℂ ((c ∘ Circle.exp) t) ((c ∘ Circle.exp) (t + θ))) 0 =
          deriv (fun θ => chartAt ℂ ((c ∘ Circle.exp) t) ((c ∘ Circle.exp) θ)) t := by
        rw [deriv_comp_const_add (f := fun θ => chartAt ℂ ((c ∘ Circle.exp) t)
          ((c ∘ Circle.exp) θ)), add_zero]
      rw [← e]
      have e' := hv (Circle.exp t)
      simp only [velocity, ← Circle.exp_add] at e'
      exact e'.symm ▸ hw
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hinj h)
      exact ⟨m, by linarith⟩
  exact ⟨key _ 1 one_ne_zero (fun _ _ h => congrArg Prod.fst h) (contMDiff_fst v)
      fun s => (velocity_circles v s).1,
    key _ Complex.I Complex.I_ne_zero (fun _ _ h => congrArg Prod.snd h) (contMDiff_snd v)
      fun s => (velocity_circles v s).2⟩

/-- The circles are smooth. -/
theorem contMDiff_circles (v : Circle) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (horizontal v) ∧ ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (vertical v) :=
  ⟨(isSmoothEmbedding_circles v).1.contMDiff, (isSmoothEmbedding_circles v).2.contMDiff⟩

/-- The rotation of the plane by a quarter of a right angle, clockwise. -/
noncomputable def rotation : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (Complex.exp ((-(π / 4) : ℝ) * Complex.I)) (Complex.exp_ne_zero _)

/-- The chart at a puncture: the chart of the torus, turned. -/
noncomputable def endChart (p : AngleTorus) : OpenPartialHomeomorph AngleTorus ℂ :=
  ((AngleTorus.chart p).trans
    (OpenPartialHomeomorph.ofSet (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball)).transHomeomorph
      rotation

/-- The unit disc lies in the square of every chart. -/
theorem ball_subset_target (p : AngleTorus) :
    Metric.ball (0 : ℂ) 1 ⊆ (AngleTorus.chart p).target := fun z hz => by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h1 := (Complex.abs_re_le_norm z).trans_lt hz'
  have h2 := (Complex.abs_im_le_norm z).trans_lt hz'
  rw [abs_lt] at h1 h2
  have := Real.pi_gt_three
  exact ⟨⟨by change -π < z.re; linarith, by change z.re < π; linarith⟩,
    ⟨by change -π < z.im; linarith, by change z.im < π; linarith⟩⟩

/-- The rotation keeps the norm. -/
theorem norm_rotation (z : ℂ) : ‖rotation z‖ = ‖z‖ := by
  change ‖Complex.exp ((-(π / 4) : ℝ) * Complex.I) * z‖ = ‖z‖
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Membership in the domain of the chart at a puncture. -/
theorem mem_endChart_source (p q : AngleTorus) :
    q ∈ (endChart p).source ↔ q ∈ (AngleTorus.chart p).source ∧ ‖AngleTorus.chart p q‖ < 1 := by
  simp [endChart]

/-- The chart at a puncture maps onto the unit disc. -/
theorem endChart_target (p : AngleTorus) : (endChart p).target = Metric.ball 0 1 := by
  ext w
  have h : ‖rotation.symm w‖ = ‖w‖ := by
    conv_rhs => rw [← rotation.apply_symm_apply w, norm_rotation]
  simp only [endChart, OpenPartialHomeomorph.transHomeomorph_target,
    OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target, mem_preimage,
    mem_inter_iff, OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply,
    mem_ball_zero_iff, id_eq, h]
  exact ⟨And.left, fun hw => ⟨hw, ball_subset_target p (mem_ball_zero_iff.2 (h ▸ hw))⟩⟩

/-- The axioms of the chart at the puncture. -/
theorem endChart_spec (p : AngleTorus) :
    p ∈ (endChart p).source ∧ endChart p p = 0 ∧ (endChart p).target = Metric.ball 0 1 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (endChart p) (endChart p).source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (endChart p).symm (endChart p).target := by
  have h0 : AngleTorus.chart p p = 0 := by
    simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
  have hp : p ∈ (endChart p).source := (mem_endChart_source p p).2
    ⟨⟨self_mem_angleChart_source p.1, self_mem_angleChart_source p.2⟩, by simp [h0]⟩
  refine ⟨hp, ?_, endChart_target p, ?_, ?_⟩
  · change rotation (AngleTorus.chart p p) = 0
    simp [h0, rotation]
  · intro q hq
    have hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) rotation :=
      mdifferentiable_iff_differentiable.2 (differentiable_id.const_mul _)
    exact (hr.comp_mdifferentiableOn
      ((contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := p)).mdifferentiableOn (by simp))
      q ((mem_endChart_source p q).1 hq).1).mono fun r hr => ((mem_endChart_source p r).1 hr).1
  · intro w hw
    have hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) rotation.symm :=
      mdifferentiable_iff_differentiable.2 (differentiable_id.const_mul _)
    have hsub : MapsTo rotation.symm (endChart p).target (AngleTorus.chart p).target :=
        fun z hz => by
      refine ball_subset_target p (mem_ball_zero_iff.2 ?_)
      rw [endChart_target, mem_ball_zero_iff] at hz
      rwa [← rotation.apply_symm_apply z, norm_rotation] at hz
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := p)).mdifferentiableOn
      (by simp)).comp hr.mdifferentiableOn hsub w hw

/-- A point of the chart at the puncture has angles close to those of the puncture. -/
theorem near_puncture {p q : AngleTorus} (hq : q ∈ (endChart p).source) :
    ∃ x y : ℝ, |x| < 1 ∧ |y| < 1 ∧ q.1 = p.1 * Circle.exp x ∧ q.2 = p.2 * Circle.exp y := by
  obtain ⟨hs, hn⟩ := (mem_endChart_source p q).1 hq
  refine ⟨(AngleTorus.chart p q).re, (AngleTorus.chart p q).im,
    (Complex.abs_re_le_norm _).trans_lt hn, (Complex.abs_im_le_norm _).trans_lt hn, ?_, ?_⟩
  · conv_lhs => rw [← (AngleTorus.chart p).left_inv hs, AngleTorus.chart_symm_apply]
    rfl
  · conv_lhs => rw [← (AngleTorus.chart p).left_inv hs, AngleTorus.chart_symm_apply]
    rfl

/-- Angles less than one away from `a` do not reach `b` when `b = a exp (i c)` with `|c| ≥ 1`
and `|c| ≤ π`. -/
theorem ne_of_near {a : Circle} {x c : ℝ} (hx : |x| < 1) (h1 : 1 ≤ c) (h2 : c ≤ π) :
    a * Circle.exp x ≠ a * Circle.exp c := by
  intro h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
  have := Real.pi_gt_three
  rw [abs_lt] at hx
  rcases le_or_gt 0 m with hm0 | hm0
  · have : (0 : ℝ) ≤ m * (2 * π) := by positivity
    linarith
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith

/-- Off a horizontal circle and one further point the torus is connected. -/
theorem isConnected_compl_horizontal (a : ℝ) (p : AngleTorus) (ha0 : 0 < a) (ha : a < 2 * π)
    (v : Circle) (hp : p.2 = v * Circle.exp a) :
    IsConnected ({p} ∪ {q : AngleTorus | q.2 = v})ᶜ := by
  have hv : ∀ θ : ℝ, θ ∈ Ioo 0 (2 * π) → v * Circle.exp θ ≠ v := fun θ hθ h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 h)
    have h0 : (0 : ℝ) < m := by
      by_contra h'
      nlinarith [hθ.1, Real.pi_pos]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by exact_mod_cast h0)
    nlinarith [hθ.2, Real.pi_pos]
  have hθ : ∀ θ : ℝ, θ ∈ Ioo 0 (2 * π) → θ ≠ a → v * Circle.exp θ ≠ v * Circle.exp a :=
    fun θ hθ hne h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
      have : m = 0 := by
        have h0 : (m : ℝ) < 1 := by nlinarith [hθ.2, Real.pi_pos]
        have h1 : (-1 : ℝ) < m := by nlinarith [hθ.1, Real.pi_pos]
        have : m < 1 := by exact_mod_cast h0
        have : -1 < m := by exact_mod_cast h1
        omega
      exact hne (by simpa [this] using hm)
  let f : ℝ × ℝ → AngleTorus := fun t => AngleTorus.mk (p.1 * Circle.exp t.1) (v * Circle.exp t.2)
  have hf : Continuous f := continuous_mk
    (continuous_const.mul (Circle.exp.continuous.comp continuous_fst))
    (continuous_const.mul (Circle.exp.continuous.comp continuous_snd))
  let T : Set (ℝ × ℝ) :=
    (Ioo 0 (2 * π) ×ˢ Ioo 0 (2 * π)) ∪ (Icc 0 (2 * π) ×ˢ Ioo 0 a) ∪ (Icc 0 (2 * π) ×ˢ Ioo a (2 * π))
  have hT : IsConnected T := by
    have hpi : (0 : ℝ) < 2 * π := Real.two_pi_pos
    refine IsConnected.union ⟨(1, (a + 2 * π) / 2), Or.inl ⟨⟨by norm_num, by
      have := Real.pi_gt_three; linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨⟨by norm_num, by
      have := Real.pi_gt_three; linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      (IsConnected.union ⟨(1, a / 2), ⟨⟨by norm_num, by have := Real.pi_gt_three; linarith⟩,
        ⟨by linarith, by linarith⟩⟩, ⟨⟨by norm_num, by have := Real.pi_gt_three; linarith⟩,
        ⟨by linarith, by linarith⟩⟩⟩
        ((isConnected_Ioo hpi).prod (isConnected_Ioo hpi))
        ((isConnected_Icc hpi.le).prod (isConnected_Ioo ha0)))
      ((isConnected_Icc hpi.le).prod (isConnected_Ioo ha))
  convert hT.image f hf.continuousOn using 1
  ext q
  constructor
  · intro hq
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, mem_ofPred_eq, not_or] at hq
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Ico (0 : ℝ) (2 * π), q.1 = p.1 * Circle.exp x := by
      obtain ⟨x, hx⟩ := Circle.exp_surjective (q.1 / p.1)
      refine ⟨toIcoMod Real.two_pi_pos 0 x, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x, ?_⟩
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, hx,
        mul_div_cancel]
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ioo (0 : ℝ) (2 * π), q.2 = v * Circle.exp y := by
      obtain ⟨y, hy⟩ := Circle.exp_surjective (q.2 / v)
      have e : q.2 = v * Circle.exp (toIcoMod Real.two_pi_pos 0 y) := by
        rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, hy,
          mul_div_cancel]
      have hmem : toIcoMod Real.two_pi_pos 0 y ∈ Ico (0 : ℝ) (2 * π) := by
        simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 y
      refine ⟨_, ⟨lt_of_le_of_ne hmem.1 fun h0 => hq.2 ?_, hmem.2⟩, e⟩
      rw [e, ← h0, Circle.exp_zero, mul_one]
    refine ⟨(x, y), ?_, Prod.ext hx'.symm hy'.symm⟩
    rcases hx.1.eq_or_lt with h0 | h0
    · have hya : y ≠ a := fun hya => hq.1 (Prod.ext
        (by rw [hx', ← h0, Circle.exp_zero, mul_one]) (by rw [hy', hya, hp]))
      rcases lt_or_gt_of_ne hya with h | h
      · exact Or.inl (Or.inr ⟨⟨hx.1, hx.2.le⟩, ⟨hy.1, h⟩⟩)
      · exact Or.inr ⟨⟨hx.1, hx.2.le⟩, ⟨h, hy.2⟩⟩
    · exact Or.inl (Or.inl ⟨⟨h0, hx.2⟩, hy⟩)
  · rintro ⟨⟨x, y⟩, ht, rfl⟩
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, mem_ofPred_eq, not_or]
    rcases ht with (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩
    · refine ⟨fun h => ?_, hv y hy⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 (congrArg Prod.fst h))
      have h0 : (0 : ℝ) < m := by
        by_contra h'
        nlinarith [hx.1, Real.pi_pos]
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by exact_mod_cast h0)
      nlinarith [hx.2, Real.pi_pos]
    · have hy' : y ∈ Ioo 0 (2 * π) := ⟨hy.1, hy.2.trans ha⟩
      exact ⟨fun h => hθ y hy' hy.2.ne ((congrArg Prod.snd h).trans hp), hv y hy'⟩
    · have hy' : y ∈ Ioo 0 (2 * π) := ⟨ha0.trans hy.1, hy.2⟩
      exact ⟨fun h => hθ y hy' hy.1.ne' ((congrArg Prod.snd h).trans hp), hv y hy'⟩

/-- Off a vertical circle and one further point the torus is connected. -/
theorem isConnected_compl_vertical (a : ℝ) (p : AngleTorus) (ha0 : 0 < a) (ha : a < 2 * π)
    (v : Circle) (hp : p.1 = v * Circle.exp a) :
    IsConnected ({p} ∪ {q : AngleTorus | q.1 = v})ᶜ := by
  let σ : AngleTorus → AngleTorus := fun q => AngleTorus.mk q.2 q.1
  have hσ : Continuous σ := continuous_mk AngleTorus.continuous_snd AngleTorus.continuous_fst
  convert (isConnected_compl_horizontal a (σ p) ha0 ha v hp).image σ hσ.continuousOn using 1
  ext q
  constructor
  · intro hq
    refine ⟨σ q, ?_, rfl⟩
    rintro (h | h)
    · exact hq (Or.inl (congrArg σ h))
    · exact hq (Or.inr h)
  · rintro ⟨r, hr, rfl⟩ (h | h)
    · exact hr (Or.inl (congrArg σ h))
    · exact hr (Or.inr h)

/-- The circle `θ ↦ exp (i θ)` at half a turn is not one. -/
theorem exp_pi_ne_one : Circle.exp π ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    nlinarith [Real.pi_pos]
  have : 2 * m = 1 := by exact_mod_cast h2
  omega

/-! ### The solid torus -/

/-- The pointed matched circle of the torus. -/
def torusCircle : PointedMatchedCircle 1 where
  matching := ![0, 1, 0, 1]
  card_fiber := by decide
  connected p q := by
    have h : ∀ p q, ∃ j : Fin 4, (surgeryNext ![(0 : Fin 2), 1, 0, 1])^[(j : ℕ)] p = q := by decide
    obtain ⟨j, hj⟩ := h p q
    exact ⟨j, hj⟩

/-- The directions of the ends of the two coordinate circles in the turned chart. -/
noncomputable def directions : Fin 4 → ℝ :=
  ![-(π / 4), -(3 * π / 4), -(5 * π / 4), -(7 * π / 4)]

/-- The directions in the chart of the torus, before the turn. -/
theorem turned_direction (q : Fin 4) :
    Complex.exp ((directions q : ℂ) * Complex.I) =
      rotation (![1, -Complex.I, -1, Complex.I] q) := by
  have e : ∀ (t : ℝ), Complex.exp ((-(π / 4) + t : ℝ) * Complex.I) =
      rotation (Complex.exp ((t : ℂ) * Complex.I)) := fun t => by
    change _ = Complex.exp ((-(π / 4) : ℝ) * Complex.I) * _
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  fin_cases q
  · have := e 0
    simpa [directions] using this
  · have h := e (-(π / 2))
    rw [show (-(π / 4) + -(π / 2) : ℝ) = -(3 * π / 4) by ring] at h
    have hh : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [hh] at h
    simpa [directions] using h
  · have h := e (-π)
    rw [show (-(π / 4) + -π : ℝ) = -(5 * π / 4) by ring] at h
    have hh : Complex.exp (((-π : ℝ) : ℂ) * Complex.I) = -1 := by
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hh] at h
    simpa [directions] using h
  · have h := e (-(3 * π / 2))
    rw [show (-(π / 4) + -(3 * π / 2) : ℝ) = -(7 * π / 4) by ring] at h
    have hh : Complex.exp (((-(3 * π / 2) : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [show ((-(3 * π / 2) : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I - 2 * π * Complex.I by
        push_cast; ring, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I,
        div_one]
    rw [hh] at h
    simpa [directions] using h

/-- In the turned chart at `(1, 1)` a point is on the horizontal circle exactly when, before the
turn, its imaginary part vanishes, and on the vertical one when its real part does. -/
theorem symm_mem_axes {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (((endChart (AngleTorus.mk 1 1)).symm z).2 = 1 ↔ (rotation.symm z).im = 0) ∧
      (((endChart (AngleTorus.mk 1 1)).symm z).1 = 1 ↔ (rotation.symm z).re = 0) := by
  have hn : ‖rotation.symm z‖ < 1 := by
    rwa [← norm_rotation, rotation.apply_symm_apply, ← mem_ball_zero_iff]
  have key : ∀ x : ℝ, |x| < 1 → ((1 : Circle) * Circle.exp x = 1 ↔ x = 0) := fun x hx => by
    constructor
    · intro h
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (by simpa using h)
      have := Real.pi_gt_three
      rw [abs_lt] at hx
      have h0 : (m : ℝ) < 1 := by nlinarith
      have h1 : (-1 : ℝ) < m := by nlinarith
      have : m < 1 := by exact_mod_cast h0
      have : -1 < m := by exact_mod_cast h1
      have hm0 : m = 0 := by omega
      simpa [hm0] using hm
    · rintro rfl; simp
  exact ⟨key _ ((Complex.abs_im_le_norm _).trans_lt hn),
    key _ ((Complex.abs_re_le_norm _).trans_lt hn)⟩

/-- The chart at `(1, 1)` misses the circle `v = -1`. -/
theorem endChart_disjoint {p : AngleTorus} {q : AngleTorus} (hq : q ∈ (endChart p).source)
    {c : ℝ} (h1 : 1 ≤ c) (h2 : c ≤ π) :
    q.1 ≠ p.1 * Circle.exp c ∧ q.2 ≠ p.2 * Circle.exp c := by
  obtain ⟨x, y, hx, hy, e1, e2⟩ := near_puncture hq
  exact ⟨e1 ▸ ne_of_near hx h1 h2, e2 ▸ ne_of_near hy h1 h2⟩

/-- The two coordinate circles. -/
noncomputable def coordinateCircle : Fin (2 * 1) → Circle → AngleTorus :=
  ![horizontal 1, vertical 1]

/-- The rays of the two arcs in the chart at the puncture. -/
theorem coordinate_rays (i : Fin (2 * 1)) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (endChart (AngleTorus.mk 1 1)).symm z ∈ range (coordinateCircle i) ↔
      z = 0 ∨ ∃ q, torusCircle.matching q = i ∧
        z = (‖z‖ : ℂ) * Complex.exp ((directions q : ℂ) * Complex.I) := by
  obtain ⟨hH, hV⟩ := symm_mem_axes hz
  obtain ⟨w, rfl⟩ : ∃ w, z = rotation w := ⟨rotation.symm z, (rotation.apply_symm_apply z).symm⟩
  rw [rotation.symm_apply_apply] at hH hV
  have hmul : ∀ (r : ℝ) (u : ℂ), (r : ℂ) * rotation u = rotation ((r : ℂ) * u) := fun r u =>
    mul_left_comm _ _ _
  have h0 : rotation w = 0 ↔ w = 0 := by simp [rotation]
  simp only [turned_direction, norm_rotation, hmul, rotation.injective.eq_iff, h0]
  fin_cases i
  · change (endChart (AngleTorus.mk 1 1)).symm (rotation w) ∈ range (horizontal 1) ↔ _
    rw [range_horizontal, mem_ofPred_eq, hH]
    constructor
    · intro him
      rcases le_total 0 w.re with h | h
      · exact Or.inr ⟨0, rfl, Complex.ext (by
          simp [Complex.norm_eq_sqrt_sq_add_sq, him, Real.sqrt_sq h]) (by simp [him])⟩
      · exact Or.inr ⟨2, rfl, Complex.ext (by
          simp [Complex.norm_eq_sqrt_sq_add_sq, him, Real.sqrt_sq_eq_abs, abs_of_nonpos h])
          (by simp [him])⟩
    · rintro (rfl | ⟨q, hq, e⟩)
      · simp
      · rw [e]
        clear e
        fin_cases q <;> simp_all [torusCircle]
  · change (endChart (AngleTorus.mk 1 1)).symm (rotation w) ∈ range (vertical 1) ↔ _
    rw [range_vertical, mem_ofPred_eq, hV]
    constructor
    · intro hre
      rcases le_total 0 w.im with h | h
      · exact Or.inr ⟨3, rfl, Complex.ext (by simp [hre]) (by
          simp [Complex.norm_eq_sqrt_sq_add_sq, hre, Real.sqrt_sq h])⟩
      · exact Or.inr ⟨1, rfl, Complex.ext (by simp [hre]) (by
          simp [Complex.norm_eq_sqrt_sq_add_sq, hre, Real.sqrt_sq_eq_abs, abs_of_nonpos h])⟩
    · rintro (rfl | ⟨q, hq, e⟩)
      · simp
      · rw [e]
        clear e
        fin_cases q <;> simp_all [torusCircle]

/-- The only common point of the two coordinate circles. -/
theorem coordinate_inter (i i' : Fin (2 * 1)) (h : i ≠ i') :
    range (coordinateCircle i) ∩ range (coordinateCircle i') = {AngleTorus.mk 1 1} := by
  have e : range (horizontal 1) ∩ range (vertical 1) = {AngleTorus.mk 1 1} := by
    rw [range_horizontal, range_vertical]
    exact Set.ext fun q => ⟨fun hq => Prod.ext hq.2 hq.1, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  fin_cases i <;> fin_cases i'
  · exact absurd rfl h
  · exact e
  · exact (Set.inter_comm _ _).trans e
  · exact absurd rfl h

/-- The coordinate circles are embedded and regular, through the puncture. -/
theorem coordinate_regular (i : Fin (2 * 1)) :
    Topology.IsEmbedding (coordinateCircle i) ∧ coordinateCircle i 1 = AngleTorus.mk 1 1 ∧
      ∀ s, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (coordinateCircle i) s ∧
        velocity (coordinateCircle i) s ≠ 0 := by
  fin_cases i
  · exact ⟨(isEmbedding_circles 1).1, rfl, fun s => ⟨(contMDiff_circles 1).1 s,
      (velocity_circles 1 s).1.trans_ne one_ne_zero⟩⟩
  · exact ⟨(isEmbedding_circles 1).2, rfl, fun s => ⟨(contMDiff_circles 1).2 s,
      (velocity_circles 1 s).2.trans_ne Complex.I_ne_zero⟩⟩

/-- The circle `v = -1` crosses the coordinate circles transversely. -/
theorem coordinate_transverse (i : Fin (2 * 1)) (s t : Circle)
    (h : coordinateCircle i s = horizontal (Circle.exp π) t) :
    ((starRingEnd ℂ) (velocity (coordinateCircle i) s) *
      velocity (horizontal (Circle.exp π)) t).im ≠ 0 := by
  rw [(velocity_circles _ t).1]
  fin_cases i
  · exact absurd (congrArg Prod.snd h).symm exp_pi_ne_one
  · change ((starRingEnd ℂ) (velocity (vertical 1) s) * 1).im ≠ 0
    rw [(velocity_circles 1 s).2]
    simp

/-- The coordinate circles cut the torus into one square. -/
theorem coordinate_complement (f : Fin (1 - 1) → Circle → AngleTorus) :
    IsConnected ({AngleTorus.mk 1 1} ∪ (⋃ i, range (f i)) ∪ ⋃ i, range (coordinateCircle i))ᶜ := by
  convert isConnected_compl_circles using 2
  ext q
  simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ((rfl | ⟨i, -⟩) | ⟨i, h⟩)
    · exact Or.inl rfl
    · exact i.elim0
    · fin_cases i
      · exact Or.inr (by simpa [coordinateCircle, range_horizontal] using h)
      · exact Or.inl (by simpa [coordinateCircle, range_vertical] using h)
  · rintro (h | h)
    · exact Or.inr ⟨1, by simpa [coordinateCircle, range_vertical] using h⟩
    · exact Or.inr ⟨0, by simpa [coordinateCircle, range_horizontal] using h⟩

/-- The diagram of genus one of the solid torus: the coordinate circles through the puncture as
arcs and the circle `v = -1` as `β`. -/
noncomputable def solidTorus : AnalyticBorderedDiagram torusCircle where
  Surface := AngleTorus
  alphaCount := 0
  genus_spec := torus_genus_one
  puncture := AngleTorus.mk 1 1
  endChart := endChart (AngleTorus.mk 1 1)
  endChart_spec := endChart_spec _
  angle := directions
  angle_spec := by
    refine ⟨Fin.strictAnti_iff_succ_lt.2 fun i => ?_, fun q => ?_⟩
    · fin_cases i <;> simp [directions] <;> nlinarith [Real.pi_pos]
    · fin_cases q <;> simp [directions] <;> constructor <;> nlinarith [Real.pi_pos]
  beta _ := horizontal (Circle.exp π)
  alpha i := i.elim0
  arc := coordinateCircle
  circle_spec := ⟨fun _ => ⟨(isSmoothEmbedding_circles _).1, Set.disjoint_left.2 fun q hq hs =>
      (endChart_disjoint hs (by linarith [Real.pi_gt_three]) le_rfl).2 (by
        rw [range_horizontal] at hq
        exact hq.trans (one_mul _).symm)⟩,
    fun i => i.elim0, fun i j h => absurd (Fin.ext (by omega)) h, fun i => i.elim0⟩
  arc_spec := ⟨fun i => ⟨(coordinate_regular i).1, (coordinate_regular i).2.1,
    fun s _ => (coordinate_regular i).2.2 s, fun i' => i'.elim0⟩, coordinate_inter⟩
  arc_rays := coordinate_rays
  transverse := ⟨fun i => i.elim0, fun i _ s t h => coordinate_transverse i s t h⟩
  connected := ⟨coordinate_complement _, by
    rw [iUnion_const, range_horizontal]
    exact isConnected_compl_horizontal π _ Real.pi_pos (by linarith [Real.pi_pos]) _ (by
      change (1 : Circle) = Circle.exp π * Circle.exp π
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi])⟩

/-- The circle with no points but the basepoint. -/
def emptyCircle : PointedMatchedCircle 0 where
  matching p := p.elim0
  card_fiber i := i.elim0
  connected p := p.elim0

/-- A diagram of genus one with empty boundary circle and crossing circles: that of the three
sphere without a ball. -/
noncomputable def crossing : AnalyticBorderedDiagram emptyCircle where
  Surface := AngleTorus
  alphaCount := 1
  genus_spec := torus_genus_one
  puncture := AngleTorus.mk (Circle.exp π) (Circle.exp π)
  endChart := endChart (AngleTorus.mk (Circle.exp π) (Circle.exp π))
  endChart_spec := endChart_spec _
  angle q := q.elim0
  angle_spec := ⟨fun q => q.elim0, fun q => q.elim0⟩
  beta _ := horizontal 1
  alpha _ := vertical 1
  arc i := i.elim0
  circle_spec := by
    have h : ∀ q ∈ (endChart (AngleTorus.mk (Circle.exp π) (Circle.exp π))).source,
        q.1 ≠ 1 ∧ q.2 ≠ 1 := fun q hq => by
      have := endChart_disjoint hq (c := π) (by linarith [Real.pi_gt_three]) le_rfl
      change q.1 ≠ Circle.exp π * Circle.exp π ∧ q.2 ≠ Circle.exp π * Circle.exp π at this
      rwa [← Circle.exp_add, ← two_mul, Circle.exp_two_pi] at this
    exact ⟨fun _ => ⟨(isSmoothEmbedding_circles _).1, Set.disjoint_left.2 fun q hq hs =>
        (h q hs).2 ((Set.ext_iff.1 (range_horizontal 1) q).1 hq)⟩,
      fun _ => ⟨(isSmoothEmbedding_circles _).2, Set.disjoint_left.2 fun q hq hs =>
        (h q hs).1 ((Set.ext_iff.1 (range_vertical 1) q).1 hq)⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩
  arc_spec := ⟨fun i => i.elim0, fun i => i.elim0⟩
  arc_rays i := i.elim0
  transverse := ⟨fun _ _ s t _ => by
    rw [(velocity_circles _ s).2, (velocity_circles _ t).1]
    simp, fun i => i.elim0⟩
  connected := by
    have e : (1 : Circle) * Circle.exp π = Circle.exp π := one_mul _
    constructor
    · have e0 : ∀ f : Fin (2 * 0) → Set AngleTorus, ⋃ i, f i = ∅ := fun f =>
        iUnion_eq_empty.2 fun i => i.elim0
      simp only [iUnion_const, e0, union_empty, range_vertical]
      exact isConnected_compl_vertical π (AngleTorus.mk (Circle.exp π) (Circle.exp π)) Real.pi_pos
        (by linarith [Real.pi_pos]) 1 e.symm
    · rw [iUnion_const, range_horizontal]
      exact isConnected_compl_horizontal π (AngleTorus.mk (Circle.exp π) (Circle.exp π))
        Real.pi_pos (by linarith [Real.pi_pos]) 1 e.symm

end BorderedFloer.AnalyticDiagramTest
