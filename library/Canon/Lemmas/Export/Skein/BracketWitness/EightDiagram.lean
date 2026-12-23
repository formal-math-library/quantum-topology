import Canon.Lemmas.Export.Skein.BracketWitness.TwistNumbers
import Canon.Lemmas.Skein.Fibred.GraphPictureShadow
import Canon.Lemmas.Skein.Fibred.ShadowDiagram

/-!
# The diagram of the lifted figure eight and its two resolutions

The shadow of the lifted figure eight has one crossing.  Coordinates in which it is the pair of
axes mark the first and third quadrants; the resolution joining them has two circles, the other
resolution has one.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Skein.SurfaceDiagram Diagram Real

/-- Coordinates of the strip `|X| < 1` in which the figure eight is the pair of axes. -/
def crossPlane : OpenPartialHomeomorph Plane Plane where
  toFun p := !₂[4 * (p 1 / √(1 - p 0 * p 0) - p 0), 4 * (p 1 / √(1 - p 0 * p 0) + p 0)]
  invFun v := !₂[(v 1 - v 0) / 8, √(1 - (v 1 - v 0) / 8 * ((v 1 - v 0) / 8)) * ((v 1 + v 0) / 8)]
  source := {p | p 0 * p 0 < 1}
  target := {v | (v 1 - v 0) * (v 1 - v 0) < 64}
  map_source' p (hp : p 0 * p 0 < 1) := by
    simp only [mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  map_target' v (hv : (v 1 - v 0) * (v 1 - v 0) < 64) := by
    simp only [mem_ofPred_eq, Matrix.cons_val_zero]
    nlinarith
  left_inv' p (hp : p 0 * p 0 < 1) := by
    have hr : √(1 - p 0 * p 0) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have h1 : (4 * (p 1 / √(1 - p 0 * p 0) + p 0) - 4 * (p 1 / √(1 - p 0 * p 0) - p 0)) / 8
        = p 0 := by ring
    ext i
    fin_cases i
    · simpa using h1
    · have h2 : (4 * (p 1 / √(1 - p 0 * p 0) + p 0) + 4 * (p 1 / √(1 - p 0 * p 0) - p 0)) / 8
          = p 1 / √(1 - p 0 * p 0) := by ring
      simp [h1, h2, mul_div_cancel₀ _ hr]
  right_inv' v (hv : (v 1 - v 0) * (v 1 - v 0) < 64) := by
    have hr : √(1 - (v 1 - v 0) / 8 * ((v 1 - v 0) / 8)) ≠ 0 :=
      (Real.sqrt_pos.2 (by nlinarith)).ne'
    have h : √(1 - (v 1 - v 0) / 8 * ((v 1 - v 0) / 8)) * ((v 1 + v 0) / 8) /
        √(1 - (v 1 - v 0) / 8 * ((v 1 - v 0) / 8)) = (v 1 + v 0) / 8 := by
      rw [mul_div_assoc, mul_div_cancel₀ _ hr]
    ext i
    fin_cases i <;> simp [h] <;> ring
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by
    refine ContinuousOn.comp (PiLp.continuous_toLp 2 _).continuousOn ?_ (mapsTo_univ _ _)
    refine continuousOn_pi.2 fun i => ?_
    have h : ContinuousOn (fun p : Plane => p 1 / √(1 - p 0 * p 0)) {p | p 0 * p 0 < 1} :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
        (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
    fin_cases i <;> simp <;> fun_prop
  continuousOn_invFun := Continuous.continuousOn (by fun_prop)

/-- The coordinates of the strip are smooth with their inverse. -/
theorem contDiffOn_crossPlane : ContDiffOn ℝ ∞ crossPlane crossPlane.source ∧
    ContDiffOn ℝ ∞ crossPlane.symm crossPlane.target := by
  constructor
  · intro p (hp : p 0 * p 0 < 1)
    refine ContDiffAt.contDiffWithinAt ?_
    have h0 : ContDiffAt ℝ ∞ (fun p : Plane => √(1 - p 0 * p 0)) p :=
      ContDiffAt.sqrt (by fun_prop) (sub_pos.2 hp).ne'
    have h : ContDiffAt ℝ ∞ (fun p : Plane => p 1 / √(1 - p 0 * p 0)) p :=
      ContDiffAt.div (by fun_prop) h0 (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
    refine contDiffAt_piLp' 2 fun i => ?_
    fin_cases i <;> simp [crossPlane] <;> fun_prop
  · intro v (hv : (v 1 - v 0) * (v 1 - v 0) < 64)
    refine ContDiffAt.contDiffWithinAt ?_
    have h0 : ContDiffAt ℝ ∞
        (fun v : Plane => √(1 - (v 1 - v 0) / 8 * ((v 1 - v 0) / 8))) v :=
      ContDiffAt.sqrt (by fun_prop) (ne_of_gt (by nlinarith))
    refine contDiffAt_piLp' 2 fun i => ?_
    fin_cases i <;> simp [crossPlane] <;> fun_prop

/-- The chart of the half-plane in which the figure eight is the pair of axes. -/
def crossChart : OpenPartialHomeomorph (EuclideanHalfSpace 2) Plane :=
  logChart ≫ₕ crossPlane

/-- The chart is smooth. -/
theorem isSmoothChart_crossChart : IsSmoothChart (𝓡 2) crossChart :=
  isSmoothChart_logChart.trans (contMDiffOn_iff_contDiffOn.2 contDiffOn_crossPlane.1)
    (contMDiffOn_iff_contDiffOn.2 contDiffOn_crossPlane.2)

/-- The point of the half-plane with coordinates `X`, `Y` in the logarithmic chart. -/
def pt (X Y : ℝ) : EuclideanHalfSpace 2 := proj !₂[X, Y, 0]

/-- The coordinates of the named points. -/
theorem logChart_pt (X Y : ℝ) : logChart (pt X Y) = !₂[X, Y] := by
  rw [pt, logChart_proj]
  simp

/-- The named points are determined by their coordinates. -/
theorem eq_pt {q : EuclideanHalfSpace 2} (hq : q ∈ logChart.source) {X Y : ℝ}
    (hX : logChart q 0 = X) (hY : logChart q 1 = Y) : q = pt X Y := by
  refine logChart.injOn hq (proj_mem_source _) ?_
  show logChart q = logChart (pt X Y)
  rw [logChart_pt]
  ext i
  fin_cases i <;> simpa

/-- The named points are continuous in their coordinates. -/
theorem continuous_pt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => pt (f t) (g t) :=
  contMDiff_proj.continuous.comp (by fun_prop)

/-- The crossing of the figure eight. -/
def node : EuclideanHalfSpace 2 := pt 0 0

/-- The domain of the crossing chart. -/
theorem mem_source_crossChart {q : EuclideanHalfSpace 2} :
    q ∈ crossChart.source ↔ q ∈ logChart.source ∧ logChart q 0 * logChart q 0 < 1 :=
  Iff.rfl

/-- The crossing chart of a named point. -/
theorem crossChart_pt (X Y : ℝ) : crossChart (pt X Y) =
    !₂[4 * (Y / √(1 - X * X) - X), 4 * (Y / √(1 - X * X) + X)] := by
  show crossPlane (logChart (pt X Y)) = _
  rw [logChart_pt]
  simp [crossPlane]

/-- The named points in the crossing chart. -/
theorem pt_mem_source {X : ℝ} (hX : X * X < 1) (Y : ℝ) : pt X Y ∈ crossChart.source :=
  mem_source_crossChart.2 ⟨proj_mem_source _, by simpa [logChart_pt] using hX⟩

/-- The shadows of the cores along the figure eight are the figure eight. -/
theorem eight_shadows (v : ℝ → Space) (w : ℝ) :
    {y | ∃ i s, proj (bands eightCurve v w i (s, 0)) = y} =
      range fun θ => pt (sin θ) (sin θ * cos θ) := by
  have h : ∀ θ, proj (eightCurve θ) = pt (sin θ) (sin θ * cos θ) := fun θ => by
    refine eq_pt (proj_mem_source _) ?_ ?_ <;> simp [logChart_proj, eightCurve]
  ext y
  simp only [mem_ofPred_eq, bands_core, mem_range]
  constructor
  · rintro ⟨-, s, rfl⟩
    exact ⟨_, (h _).symm⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨0, θ / (2 * π), ?_⟩
    rw [show 2 * π * (θ / (2 * π)) = θ by field_simp, h]

/-- In the crossing chart the figure eight is the pair of axes. -/
theorem mem_eight_iff {q : EuclideanHalfSpace 2} (hq : q ∈ crossChart.source) :
    q ∈ (range fun θ => pt (sin θ) (sin θ * cos θ)) ↔
      crossChart q 0 = 0 ∨ crossChart q 1 = 0 := by
  obtain ⟨hqL, hX⟩ := mem_source_crossChart.1 hq
  obtain ⟨X, Y, rfl⟩ : ∃ X Y, q = pt X Y := ⟨_, _, eq_pt hqL rfl rfl⟩
  rw [logChart_pt] at hX
  simp at hX
  have hr : 0 < √(1 - X * X) := Real.sqrt_pos.2 (by linarith)
  simp only [crossChart_pt, Matrix.cons_val_zero, Matrix.cons_val_one, mem_range,
    mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · rintro ⟨θ, hθ⟩
    have hθ' := congrArg logChart hθ
    rw [logChart_pt, logChart_pt] at hθ'
    have e0 : sin θ = X := by simpa using congrArg (fun v : Plane => v 0) hθ'
    have e1 : sin θ * cos θ = Y := by simpa using congrArg (fun v : Plane => v 1) hθ'
    have hc : √(1 - X * X) = |cos θ| := by
      rw [← e0, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith [sin_sq_add_cos_sq θ]
    have hc0 : cos θ ≠ 0 := fun h0 => by simp [hc, h0] at hr
    rw [← e1, e0, hc]
    rcases abs_choice (cos θ) with h | h <;> rw [h]
    · exact Or.inl (by rw [mul_div_assoc, div_self hc0]; ring)
    · exact Or.inr (by rw [mul_div_assoc, div_neg, div_self hc0]; ring)
  · intro h
    have hb : -1 ≤ X ∧ X ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hY : ∀ a, Y / √(1 - X * X) = a → Y = a * √(1 - X * X) := fun a ha => by
      rw [← ha, div_mul_cancel₀ _ hr.ne']
    rcases h with h | h
    · refine ⟨arcsin X, ?_⟩
      rw [sin_arcsin hb.1 hb.2, cos_arcsin, hY X (by linarith), sq]
    · refine ⟨π - arcsin X, ?_⟩
      rw [sin_pi_sub, cos_pi_sub, sin_arcsin hb.1 hb.2, cos_arcsin, hY (-X) (by linarith), sq]
      congr 1
      ring

/-- The figure eight outside the crossing chart. -/
theorem eight_outside {q : EuclideanHalfSpace 2} (hq : q ∉ crossChart.source)
    (h : q ∈ range fun θ => pt (sin θ) (sin θ * cos θ)) : q = pt 1 0 ∨ q = pt (-1) 0 := by
  obtain ⟨θ, rfl⟩ := h
  have hs : sin θ * sin θ = 1 := by
    by_contra hne
    exact hq (pt_mem_source (lt_of_le_of_ne (by nlinarith [sin_sq_add_cos_sq θ]) hne) _)
  have hc : cos θ = 0 := mul_self_eq_zero.1 (by nlinarith [sin_sq_add_cos_sq θ])
  simp only [hc, mul_zero]
  rcases mul_self_eq_one_iff.1 hs with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

/-- The ends of the strip lie on the figure eight, outside the crossing chart. -/
theorem ends_mem {X : ℝ} (hX : X = 1 ∨ X = -1) :
    pt X 0 ∉ crossChart.source ∧ pt X 0 ∈ range fun θ => pt (sin θ) (sin θ * cos θ) := by
  constructor
  · intro h
    have h' := (mem_source_crossChart.1 h).2
    rcases hX with rfl | rfl <;> simp [logChart_pt] at h'
  · rcases hX with rfl | rfl
    · exact ⟨π / 2, by simp⟩
    · exact ⟨-(π / 2), by simp⟩

/-- The height of the branch of positive slope over the first coordinate. -/
def slope (X : ℝ) : ℝ := X * √(1 - X * X)

/-- The branch of positive slope has slope `1` at the node. -/
theorem hasDerivAt_slope : HasDerivAt slope 1 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).fun_mul ((((hasDerivAt_id (0 : ℝ)).fun_mul
    (hasDerivAt_id (0 : ℝ))).const_sub 1).sqrt (by norm_num))
  show HasDerivAt (fun X => X * √(1 - X * X)) 1 0
  simpa using h

/-- The branch of positive slope is smooth at the node. -/
theorem contDiffAt_slope : ContDiffAt ℝ 1 slope 0 :=
  contDiffAt_id.mul (ContDiffAt.sqrt (by fun_prop) (by norm_num))

/-- The shadow of the core in the logarithmic chart. -/
theorem eight_core_chart (v : ℝ → Space) (w : ℝ) (t : ℝ) :
    logChart (proj (bands eightCurve v w 0 (t, 0))) =
      !₂[sin (2 * π * t), sin (2 * π * t) * cos (2 * π * t)] := by
  rw [bands_core, logChart_proj]
  simp [eightCurve]

/-- Near the parameters of the node the shadow runs along the graphs of `slope` and its
negative. -/
theorem eight_graphs (v : ℝ → Space) (w : ℝ) :
    (∀ᶠ t in 𝓝 (0 : ℝ), logChart (proj (bands eightCurve v w 0 (t, 0))) 1 =
        slope (logChart (proj (bands eightCurve v w 0 (t, 0))) 0)) ∧
      ∀ᶠ t in 𝓝 (1 / 2 : ℝ), logChart (proj (bands eightCurve v w 0 (t, 0))) 1 =
        -slope (logChart (proj (bands eightCurve v w 0 (t, 0))) 0) := by
  have hsq : ∀ s : ℝ, √(1 - sin s * sin s) = |cos s| := fun s => by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith [sin_sq_add_cos_sq s]
  have hc : Continuous fun t : ℝ => cos (2 * π * t) := by fun_prop
  constructor
  · filter_upwards [hc.continuousAt.eventually
      (lt_mem_nhds (show (0 : ℝ) < cos (2 * π * 0) by simp))] with t ht
    rw [eight_core_chart]
    simp [slope, hsq, abs_of_pos ht]
  · filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (show cos (2 * π * (1 / 2)) < 0 by
        rw [show 2 * π * (1 / 2) = π by ring, cos_pi]; norm_num))] with t ht
    rw [eight_core_chart]
    simp [slope, hsq, abs_of_neg ht]

/-- Near the node the marked quadrants of the crossing chart lie above or below both graphs. -/
theorem eventually_pos_iff : ∀ᶠ q in 𝓝 node, (0 < crossChart q 0 * crossChart q 1 ↔
    0 < (logChart q 1 - slope (logChart q 0)) * (logChart q 1 - -slope (logChart q 0))) := by
  filter_upwards [crossChart.open_source.mem_nhds
    (pt_mem_source (by norm_num : (0 : ℝ) * 0 < 1) 0)] with q hq
  obtain ⟨hqL, hX⟩ := mem_source_crossChart.1 hq
  obtain ⟨X, Y, rfl⟩ : ∃ X Y, q = pt X Y := ⟨_, _, eq_pt hqL rfl rfl⟩
  rw [logChart_pt] at hX
  simp at hX
  have hr : 0 < √(1 - X * X) := Real.sqrt_pos.2 (by linarith)
  rw [crossChart_pt, logChart_pt]
  simp only [slope, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize √(1 - X * X) = r at hr ⊢
  have key : 4 * (Y / r - X) * (4 * (Y / r + X)) =
      16 / (r * r) * ((Y - X * r) * (Y - -(X * r))) := by
    field_simp
    ring
  rw [key, mul_pos_iff_of_pos_left (show 0 < 16 / (r * r) by positivity)]

/-- The two parameters of the node. -/
theorem eight_node (v : ℝ → Space) (w : ℝ) {s : ℝ} (hs : sin (2 * π * s) = 0) :
    proj (bands eightCurve v w 0 (s, 0)) = node := by
  rw [bands_core, node]
  refine eq_pt (proj_mem_source _) ?_ ?_ <;> simp [logChart_proj, eightCurve, hs]

/-- The two parameters of the node differ by half a turn. -/
theorem eight_params : sin (2 * π * 0) = 0 ∧ sin (2 * π * (1 / 2)) = 0 ∧
    ∀ i j : Fin 1, ¬ (i = j ∧ ∃ k : ℤ, (1 / 2 : ℝ) = 0 + k) := by
  refine ⟨by simp, by rw [show 2 * π * (1 / 2) = π by ring, sin_pi], ?_⟩
  rintro i j ⟨-, k, hk⟩
  have h2 : (2 * k : ℤ) = 1 := by
    have : (2 * k : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

/-- The height of a point of space in the identical fibre chart. -/
theorem chartHeight_id (q : Space) : chartHeight id q = q 2 :=
  congrArg (fun y : Space => y 2) (Function.leftInverse_invFun Function.injective_id q)

/-- The branch through the parameter `0` is the upper one. -/
theorem eight_upper (v : ℝ → Space) (w : ℝ) (i j : Fin 1) :
    chartHeight id (bands eightCurve v w j (1 / 2, 0)) <
      chartHeight id (bands eightCurve v w i (0, 0)) := by
  rw [chartHeight_id, chartHeight_id, bands_core, bands_core,
    show 2 * π * (1 / 2) = π by ring]
  simp [eightCurve]

/-- The first and third quadrants of the crossing chart are the corners swept counterclockwise
from the upper branch to the lower one. -/
theorem eight_mark {w : ℝ} (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w))
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsShadowDiagram spaceOrientation proj
        (fun i s => bands eightCurve eightNormal w i (s, 0)) D) :
    D.mark node = ((fun q => 0 < crossChart q 0 * crossChart q 1 :
      EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop) := by
  have hn0 : logChart node 0 = 0 := by simp [node, logChart_pt]
  have h := hD.mark_eq_of_linear_graphs_of_lt isFibred_proj (isCoreSystem_of_isBandFamily hb)
    (isRegularOver_eight hb) isFibreChart_id (ContinuousLinearEquiv.refl ℝ Plane) (fun _ _ => rfl)
    (i := 0) (j := 0) (s := 0) (s' := 1 / 2) (y := node) (eight_node _ w eight_params.1)
    (eight_node _ w eight_params.2.1) (proj_mem_source _) (eight_params.2.2 0 0)
    (eight_upper _ w 0 0) (f₁ := slope) (f₂ := fun X => -slope X)
    (by exact hn0 ▸ contDiffAt_slope) (by exact hn0 ▸ contDiffAt_slope.neg)
    (eight_graphs _ w).1 (eight_graphs _ w).2 (δ := 1) one_ne_zero ?_
  · rw [h]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [eventually_pos_iff] with q hq
    exact propext ((Iff.of_eq (congrArg (fun x => 0 < x) (one_mul _))).trans hq.symm)
  · show SignType.sign (1 : ℝ) = SignType.sign
      (deriv slope (logChart node 0) - deriv (fun X => -slope X) (logChart node 0))
    rw [hn0, hasDerivAt_slope.deriv, hasDerivAt_slope.fun_neg.deriv]
    norm_num

/-- The corners swept from the lower branch to the upper one are not the marked ones. -/
theorem eight_not_swapped {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w)) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ¬ ∀ η ∈ Ioo 0 η₀, ((fun q => 0 < crossChart q 0 * crossChart q 1 :
        EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop) =
      ((fun q => q ∈ cornerSet logChart
        (fun t => logChart (proj (bands eightCurve eightNormal w 0 (t, 0))))
        (fun t => logChart (proj (bands eightCurve eightNormal w 0 (t, 0))))
        (1 / 2) 0 η : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop) := by
  intro hall
  have hn0 : logChart node 0 = 0 := by simp [node, logChart_pt]
  have hp := eight_node eightNormal w eight_params.1
  have hp' := eight_node eightNormal w eight_params.2.1
  have hreg := isRegularOver_eight hb
  have hc := isCoreSystem_of_isBandFamily hb
  have hv : ∀ s, deriv (fun t => logChart (proj (bands eightCurve eightNormal w 0 (t, 0)))) s
      ≠ 0 := fun s => hreg.1 logChart id isFibreChart_id 0 s (mem_univ _) (proj_mem_source _)
  have hsm : ∀ s, ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞
      (fun t => logChart (proj (bands eightCurve eightNormal w 0 (t, 0)))) t := fun s =>
    isFibreChart_id.eventually_contDiffAt_comp_core isFibred_proj hc (i := 0) (proj_mem_source _)
  obtain ⟨η₁, hη₁, hev⟩ := eventuallyEq_cornerSet_of_graphs
    (e := logChart) (y := node)
    (γ₁ := fun t => logChart (proj (bands eightCurve eightNormal w 0 (t, 0))))
    (γ₂ := fun t => logChart (proj (bands eightCurve eightNormal w 0 (t, 0))))
    (s₁ := 1 / 2) (s₂ := 0) (hsm _) (hsm _) (proj_mem_source _) (by rw [hp']) (by rw [hp])
    (hv _) (hv _) (f₁ := fun X => -slope X) (f₂ := slope)
    (by exact hn0 ▸ contDiffAt_slope.neg) (by exact hn0 ▸ contDiffAt_slope)
    (eight_graphs _ w).2 (eight_graphs _ w).1 (δ := -1) (by norm_num)
    (by rw [hn0, hasDerivAt_slope.deriv, hasDerivAt_slope.fun_neg.deriv]; norm_num)
  have hm : 0 < min η₀ η₁ / 2 := half_pos (lt_min hη₀ hη₁)
  have hlt : min η₀ η₁ / 2 < min η₀ η₁ := half_lt_self (lt_min hη₀ hη₁)
  have h1 := Filter.Germ.coe_eq.1 (hall _ ⟨hm, hlt.trans_le (min_le_left _ _)⟩)
  have h2 := hev _ ⟨hm, hlt.trans_le (min_le_right _ _)⟩
  have hbad : ∀ᶠ q in 𝓝 node, ¬ 0 < crossChart q 0 * crossChart q 1 := by
    filter_upwards [h1.trans h2, eventually_pos_iff] with q hq hiff hpos
    have hneg := (Iff.of_eq hq).1 hpos
    have hpos' := hiff.1 hpos
    nlinarith
  have htend : Filter.Tendsto (fun t => pt 0 t) (𝓝[≠] 0) (𝓝 node) :=
    ((continuous_pt (f := fun _ => (0 : ℝ)) continuous_const continuous_id).tendsto'
      0 node rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((htend.eventually hbad).and self_mem_nhdsWithin).exists
  refine ht ?_
  rw [crossChart_pt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, Real.sqrt_one,
    div_one, add_zero]
  exact mul_self_pos.2 (mul_ne_zero (by norm_num) ht0)

/-- The crossing chart is a coordinate disc at the crossing of a shadow diagram. -/
theorem eight_isCrossingChart {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w))
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsShadowDiagram spaceOrientation proj
        (fun i s => bands eightCurve eightNormal w i (s, 0)) D) :
    IsCrossingChart D node crossChart where
  isSmoothChart := isSmoothChart_crossChart
  mem_source := pt_mem_source (by norm_num) 0
  map_eq_zero := by
    rw [node, crossChart_pt]
    ext i
    fin_cases i <;> simp
  closedBall_subset v hv := by
    have h0 := (PiLp.norm_apply_le v 0).trans (mem_closedBall_zero_iff.1 hv)
    have h1 := (PiLp.norm_apply_le v 1).trans (mem_closedBall_zero_iff.1 hv)
    rw [Real.norm_eq_abs, abs_le] at h0 h1
    refine ⟨?_, mem_univ _⟩
    show (v 1 - v 0) * (v 1 - v 0) < 64
    nlinarith
  mem_iff q hq := by
    rw [hD.1, eight_shadows, mem_eight_iff hq]
  mark_eq := eight_mark hb hD

/-- The figure eight with the other pair of corners marked at its node is a diagram too. -/
theorem exists_eight_flipped {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w))
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsShadowDiagram spaceOrientation proj
      (fun i s => bands eightCurve eightNormal w i (s, 0)) D) :
    ∃ D' : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2)), D'.carrier = D.carrier ∧
      D'.mark node ≠ D.mark node := by
  classical
  have hc := eight_isCrossingChart hb hD
  set L : Plane ≃L[ℝ] Plane := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[-(v 0), v 1]
      invFun := fun v => !₂[-(v 0), v 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a b => by ext i; fin_cases i <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp } with hL
  set e := crossChart.transHomeomorph L.toHomeomorph with he
  set m : Filter.Germ (𝓝 node) Prop :=
    ((fun q => 0 < e q 0 * e q 1 : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop)
    with hm
  have heq : ∀ q, e q 0 = -crossChart q 0 ∧ e q 1 = crossChart q 1 := fun q => by
    constructor <;> simp [he, hL]
  have hx : IsCrossingAt D.carrier node m := by
    refine ⟨e, hc.isSmoothChart.transLinear L, hc.mem_source, ?_, ?_, rfl⟩
    · show L (crossChart node) = 0
      rw [hc.map_eq_zero, map_zero]
    · ext v
      constructor
      · rintro ⟨q, ⟨hq, hqs⟩, rfl⟩
        refine ⟨?_, e.map_source hqs⟩
        show e q 0 = 0 ∨ e q 1 = 0
        rw [(heq q).1, (heq q).2, neg_eq_zero]
        exact (hc.mem_iff q hqs).1 hq
      · rintro ⟨hv, hvt⟩
        refine ⟨e.symm v, ⟨?_, e.map_target hvt⟩, e.right_inv hvt⟩
        refine (hc.mem_iff _ (e.map_target hvt)).2 ?_
        rw [← neg_eq_zero (a := crossChart (e.symm v) 0), ← (heq _).1, ← (heq _).2,
          e.right_inv hvt]
        exact hv
  refine ⟨{ carrier := D.carrier
            mark := Function.update D.mark node m
            isCompact_carrier := D.isCompact_carrier
            local_model := fun p hp => ?_
            mark_eq := fun p hp => ?_
            end_mem := D.end_mem }, rfl, ?_⟩
  · rcases eq_or_ne p node with rfl | hne
    · exact Or.inr (Or.inl (by rwa [Function.update_self]))
    · rw [Function.update_of_ne hne]
      exact D.local_model p hp
  · rcases eq_or_ne p node with rfl | hne
    · exact absurd (by rwa [Function.update_self]) hp
    · rw [Function.update_of_ne hne] at hp ⊢
      exact D.mark_eq p hp
  · show Function.update D.mark node m node ≠ D.mark node
    rw [Function.update_self, hc.mark_eq]
    intro h
    have hev := Filter.Germ.coe_eq.1 h
    have hbad : ∀ᶠ q in 𝓝 node, ¬ 0 < crossChart q 0 * crossChart q 1 := by
      filter_upwards [hev] with q hq hpos
      have h' := (Iff.of_eq hq).2 hpos
      rw [(heq q).1, (heq q).2] at h'
      linarith
    have htend : Filter.Tendsto (fun t => pt 0 t) (𝓝[≠] 0) (𝓝 node) :=
      ((continuous_pt (f := fun _ => (0 : ℝ)) continuous_const continuous_id).tendsto'
        0 node rfl).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((htend.eventually hbad).and self_mem_nhdsWithin).exists
    refine ht ?_
    rw [crossChart_pt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, Real.sqrt_one,
      div_one, add_zero]
    exact mul_self_pos.2 (mul_ne_zero (by norm_num) ht0)

/-- The only crossing is the node. -/
theorem eight_crossings [T2Space (EuclideanHalfSpace 2)] {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w))
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsShadowDiagram spaceOrientation proj
        (fun i s => bands eightCurve eightNormal w i (s, 0)) D) :
    D.crossings = {node} := by
  refine Subset.antisymm (fun y hy => ?_)
    (singleton_subset_iff.2 (eight_isCrossingChart hb hD).mem_crossings)
  have hcr : IsCrossingAt D.carrier y (D.mark y) := hy
  have hmem : y ∈ D.carrier := hcr.mem
  rw [hD.1] at hmem hcr
  obtain ⟨i, s, rfl⟩ := hmem
  by_cases hc : proj (bands eightCurve eightNormal w i (s, 0)) ∈
      crossingSet proj fun i s => bands eightCurve eightNormal w i (s, 0)
  · obtain ⟨j, k, s', s'', h1, h2, hne⟩ := hc
    have h12 := congrArg logChart (h1.trans h2.symm)
    simp only [logChart_proj_eq, bands_core] at h12
    rw [mem_singleton_iff, ← h1, node]
    refine eq_pt (proj_mem_source _) ?_ ?_ <;>
    · simp only [logChart_proj_eq, bands_core]
      rcases eight_shadow_cases h12 with ⟨m, hm⟩ | ⟨hs, -, -⟩
      · refine absurd ⟨Subsingleton.elim j k, -m, ?_⟩ hne
        apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
        push_cast
        linarith
      · simp [eightCurve, hs]
  · exact absurd hcr (not_isCrossingAt_of_isArcAt ((isRegularOver_eight hb).isArcAt_shadow
      isSmoothlyFibred_proj (isCoreSystem_of_isBandFamily hb) hc) _)

/-- The height of the marked resolution over the coordinate `t`. -/
def bulge (t : ℝ) : ℝ := roundedAbs t / 8

/-- The coordinate `bulge t` stays inside the strip exactly when `t` is short. -/
theorem bulge_sq_lt_iff (t : ℝ) : bulge t * bulge t < 1 ↔ t * t < 64 := by
  have h := abs_le_roundedAbs t
  have h' : bulge t * bulge t = roundedAbs t ^ 2 / 64 := by rw [bulge]; ring
  rw [h']
  constructor
  · intro hlt
    nlinarith [abs_mul_abs_self t, abs_nonneg t]
  · intro ht
    rcases le_or_gt 2 (t * t) with h2 | h2
    · rw [roundedAbs_eq_abs h2, sq_abs]
      linarith
    · linarith [roundedAbs_sq_le t]

/-- At the ends of the parameter interval the bulge reaches the edge of the strip. -/
theorem bulge_eight {t : ℝ} (ht : t = 8 ∨ t = -8) : bulge t = 1 := by
  rcases ht with rfl | rfl <;> rw [bulge, roundedAbs_eq_abs (by norm_num)] <;> norm_num

/-- The circle of the marked resolution on the side of the sign `ε`. -/
def arcA (ε t : ℝ) : EuclideanHalfSpace 2 :=
  pt (ε * bulge t) (√(1 - bulge t * bulge t) * (t / 8))

/-- The half of the circle of the other resolution on the side of the sign `ε`. -/
def arcB (ε X : ℝ) : EuclideanHalfSpace 2 := pt X (ε * (√(1 - X * X) * bulge (8 * X)))

/-- The two arcs are continuous. -/
theorem continuous_arcs (ε : ℝ) : Continuous (arcA ε) ∧ Continuous (arcB ε) := by
  have hc : Continuous bulge := contDiff_roundedAbs.continuous.div_const 8
  exact ⟨continuous_pt (by fun_prop) (by fun_prop), continuous_pt (by fun_prop) (by fun_prop)⟩

/-- The curves of a resolution of the figure eight at its node in the crossing chart. -/
theorem resolution_carrier {D' : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))} {P : Set Plane}
    (hin : ∀ q ∈ crossChart.source, q ∈ D'.carrier ↔ crossChart q ∈ P)
    (hout : ∀ q ∉ crossChart.source,
      q ∈ D'.carrier ↔ q ∈ range fun θ => pt (sin θ) (sin θ * cos θ)) :
    D'.carrier = (crossChart.source ∩ crossChart ⁻¹' P) ∪ {pt 1 0, pt (-1) 0} := by
  ext q
  by_cases hq : q ∈ crossChart.source
  · simp only [hin q hq, mem_union, mem_inter_iff, hq, true_and, mem_preimage, mem_insert_iff,
      mem_singleton_iff, iff_self_or]
    rintro (rfl | rfl)
    exacts [absurd hq (ends_mem (Or.inl rfl)).1, absurd hq (ends_mem (Or.inr rfl)).1]
  · simp only [hout q hq, mem_union, mem_inter_iff, hq, false_and, false_or, mem_insert_iff,
      mem_singleton_iff]
    exact ⟨eight_outside hq, by rintro (rfl | rfl); exacts [(ends_mem (Or.inl rfl)).2,
      (ends_mem (Or.inr rfl)).2]⟩

/-- The marked resolution consists of two circles, one on each side. -/
theorem carrier_A :
    (crossChart.source ∩ crossChart ⁻¹' smoothingA) ∪ {pt 1 0, pt (-1) 0} =
      arcA 1 '' Icc (-8) 8 ∪ arcA (-1) '' Icc (-8) 8 := by
  have hend : ∀ ε, arcA ε 8 = pt ε 0 := fun ε => by
    simp [arcA, bulge_eight (Or.inl rfl)]
  ext q
  constructor
  · rintro (⟨hq, hP⟩ | hq | hq)
    · obtain ⟨hqL, hX⟩ := mem_source_crossChart.1 hq
      obtain ⟨X, Y, rfl⟩ : ∃ X Y, q = pt X Y := ⟨_, _, eq_pt hqL rfl rfl⟩
      rw [logChart_pt] at hX
      simp at hX
      have hr : 0 < √(1 - X * X) := Real.sqrt_pos.2 (by linarith)
      rw [mem_preimage, crossChart_pt] at hP
      simp only [smoothingA, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hP
      set T := 8 * (Y / √(1 - X * X)) with hT
      have hP' : 8 * |X| = roundedAbs T := by
        rw [show (8 : ℝ) * |X| = |8 * X| by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]]
        convert hP using 2 <;> ring
      have hb : bulge T = |X| := by rw [bulge, ← hP']; ring
      have hT2 : T * T < 64 := (bulge_sq_lt_iff T).1 (by rw [hb, abs_mul_abs_self]; exact hX)
      have hmem : T ∈ Icc (-8 : ℝ) 8 := ⟨by nlinarith, by nlinarith⟩
      have hY : √(1 - bulge T * bulge T) * (T / 8) = Y := by
        rw [hb, abs_mul_abs_self, hT, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0),
          mul_div_cancel₀ _ hr.ne']
      rcases abs_choice X with h | h
      · exact Or.inl ⟨T, hmem, by rw [arcA, hY, hb, h, one_mul]⟩
      · exact Or.inr ⟨T, hmem, by rw [arcA, hY, hb, h, neg_one_mul, neg_neg]⟩
    · exact Or.inl ⟨8, by norm_num, hq ▸ hend 1⟩
    · exact Or.inr ⟨8, by norm_num, hq ▸ hend (-1)⟩
  · have h : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → arcA ε '' Icc (-8) 8 ⊆
        (crossChart.source ∩ crossChart ⁻¹' smoothingA) ∪ {pt 1 0, pt (-1) 0} := by
      rintro ε hε _ ⟨t, ht, rfl⟩
      rcases lt_or_ge (t * t) 64 with h | h
      · left
        have hb := (bulge_sq_lt_iff t).2 h
        have hεb : ε * bulge t * (ε * bulge t) = bulge t * bulge t := by
          rcases hε with rfl | rfl <;> ring
        refine ⟨pt_mem_source (by rwa [hεb]) _, ?_⟩
        have hr : √(1 - bulge t * bulge t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
        rw [mem_preimage, arcA, crossChart_pt, hεb]
        simp only [smoothingA, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_div_cancel_left₀ _ hr]
        rw [show 4 * (t / 8 + ε * bulge t) - 4 * (t / 8 - ε * bulge t) = ε * (8 * bulge t) by ring,
          show 4 * (t / 8 - ε * bulge t) + 4 * (t / 8 + ε * bulge t) = t by ring, abs_mul,
          show 8 * bulge t = roundedAbs t by rw [bulge]; ring, abs_of_pos (roundedAbs_pos t)]
        rcases hε with rfl | rfl <;> simp
      · right
        have ht' : t = 8 ∨ t = -8 := by
          rcases lt_or_ge t 0 with hn | hn
          · exact Or.inr (by nlinarith [ht.1])
          · exact Or.inl (by nlinarith [ht.2])
        rw [arcA, bulge_eight ht']
        rcases hε with rfl | rfl <;> simp
    exact fun hq => hq.elim (fun hq => h 1 (Or.inl rfl) hq) fun hq => h (-1) (Or.inr rfl) hq

/-- The other resolution consists of one circle through both ends of the strip. -/
theorem carrier_B :
    (crossChart.source ∩ crossChart ⁻¹' smoothingB) ∪ {pt 1 0, pt (-1) 0} =
      arcB 1 '' Icc (-1) 1 ∪ arcB (-1) '' Icc (-1) 1 := by
  have hend : ∀ ε X : ℝ, X * X = 1 → arcB ε X = pt X 0 := fun ε X hX => by
    simp [arcB, hX]
  ext q
  constructor
  · rintro (⟨hq, hP⟩ | hq | hq)
    · obtain ⟨hqL, hX⟩ := mem_source_crossChart.1 hq
      obtain ⟨X, Y, rfl⟩ : ∃ X Y, q = pt X Y := ⟨_, _, eq_pt hqL rfl rfl⟩
      rw [logChart_pt] at hX
      simp at hX
      have hr : 0 < √(1 - X * X) := Real.sqrt_pos.2 (by linarith)
      rw [mem_preimage, crossChart_pt] at hP
      simp only [smoothingB, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hP
      have hmem : X ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      have hb : |Y / √(1 - X * X)| = bulge (8 * X) := by
        rw [bulge, show |Y / √(1 - X * X)| = |8 * (Y / √(1 - X * X))| / 8 by
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]; ring]
        congr 1
        convert hP using 2 <;> ring
      rcases abs_choice (Y / √(1 - X * X)) with h | h
      · refine Or.inl ⟨X, hmem, ?_⟩
        rw [arcB, ← hb, h, one_mul, mul_div_cancel₀ _ hr.ne']
      · refine Or.inr ⟨X, hmem, ?_⟩
        rw [arcB, ← hb, h, mul_neg, neg_one_mul, neg_neg, mul_div_cancel₀ _ hr.ne']
    · exact Or.inl ⟨1, by norm_num, hq ▸ hend 1 1 (by norm_num)⟩
    · exact Or.inl ⟨-1, by norm_num, hq ▸ hend 1 (-1) (by norm_num)⟩
  · have h : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → arcB ε '' Icc (-1) 1 ⊆
        (crossChart.source ∩ crossChart ⁻¹' smoothingB) ∪ {pt 1 0, pt (-1) 0} := by
      rintro ε hε _ ⟨X, hX', rfl⟩
      rcases lt_or_ge (X * X) 1 with hX | hX
      · left
        have hr : √(1 - X * X) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
        refine ⟨pt_mem_source hX _, ?_⟩
        rw [mem_preimage, arcB, crossChart_pt]
        simp only [smoothingB, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_left_comm ε (√(1 - X * X)), mul_div_cancel_left₀ _ hr]
        rw [show 4 * (ε * bulge (8 * X) + X) - 4 * (ε * bulge (8 * X) - X) = 8 * X by ring,
          show 4 * (ε * bulge (8 * X) - X) + 4 * (ε * bulge (8 * X) + X) =
            ε * (8 * bulge (8 * X)) by ring, abs_mul,
          show 8 * bulge (8 * X) = roundedAbs (8 * X) by rw [bulge]; ring,
          abs_of_pos (roundedAbs_pos _)]
        rcases hε with rfl | rfl <;> simp
      · right
        have hX1 : X * X = 1 := le_antisymm (by nlinarith [hX'.1, hX'.2]) hX
        rw [hend ε X hX1]
        rcases mul_self_eq_one_iff.1 hX1 with rfl | rfl <;> simp
    exact fun hq => hq.elim (fun hq => h 1 (Or.inl rfl) hq) fun hq => h (-1) (Or.inr rfl) hq

/-- The marked resolution has two components, the other one component. -/
theorem ncard_components :
    ((connectedComponentIn (arcA 1 '' Icc (-8) 8 ∪ arcA (-1) '' Icc (-8) 8)) ''
        (arcA 1 '' Icc (-8) 8 ∪ arcA (-1) '' Icc (-8) 8)).ncard = 2 ∧
      ((connectedComponentIn (arcB 1 '' Icc (-1) 1 ∪ arcB (-1) '' Icc (-1) 1)) ''
        (arcB 1 '' Icc (-1) 1 ∪ arcB (-1) '' Icc (-1) 1)).ncard = 1 := by
  set K := arcA 1 '' Icc (-8) 8 with hK
  set L := arcA (-1) '' Icc (-8) 8 with hL
  have hKc : IsPreconnected K := isPreconnected_Icc.image _ (continuous_arcs 1).1.continuousOn
  have hLc : IsPreconnected L := isPreconnected_Icc.image _ (continuous_arcs _).1.continuousOn
  have hval : Continuous fun q : EuclideanHalfSpace 2 => q.1 0 := by fun_prop
  have hK1 : K ⊆ {q | 1 < q.1 0} := by
    rintro _ ⟨t, -, rfl⟩
    simpa [arcA, pt, proj, bulge] using div_pos (roundedAbs_pos t) (by norm_num : (0 : ℝ) < 8)
  have hL1 : L ⊆ {q | q.1 0 < 1} := by
    rintro _ ⟨t, -, rfl⟩
    simpa [arcA, pt, proj, bulge] using div_pos (roundedAbs_pos t) (by norm_num : (0 : ℝ) < 8)
  have hdis : Disjoint {q : EuclideanHalfSpace 2 | 1 < q.1 0} {q | q.1 0 < 1} :=
    disjoint_left.2 fun q h h' => lt_irrefl (1 : ℝ) (h.trans h')
  have hcK : ∀ x ∈ K, connectedComponentIn (K ∪ L) x = K := fun x hx => by
    refine Subset.antisymm (fun y hy => ?_)
      (hKc.subset_connectedComponentIn hx subset_union_left)
    have hsub : connectedComponentIn (K ∪ L) x ⊆ {q | 1 < q.1 0} :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (isOpen_lt continuous_const hval) (isOpen_lt hval continuous_const) hdis
        ((connectedComponentIn_subset _ _).trans (union_subset_union hK1 hL1))
        ⟨x, mem_connectedComponentIn (Or.inl hx), hK1 hx⟩
    exact (connectedComponentIn_subset _ _ hy).resolve_right fun h =>
      disjoint_left.1 hdis (hsub hy) (hL1 h)
  have hcL : ∀ x ∈ L, connectedComponentIn (K ∪ L) x = L := fun x hx => by
    refine Subset.antisymm (fun y hy => ?_)
      (hLc.subset_connectedComponentIn hx subset_union_right)
    have hsub : connectedComponentIn (K ∪ L) x ⊆ {q | q.1 0 < 1} :=
      isPreconnected_connectedComponentIn.subset_right_of_subset_union
        (isOpen_lt continuous_const hval) (isOpen_lt hval continuous_const) hdis
        ((connectedComponentIn_subset _ _).trans (union_subset_union hK1 hL1))
        ⟨x, mem_connectedComponentIn (Or.inr hx), hL1 hx⟩
    exact (connectedComponentIn_subset _ _ hy).resolve_left fun h =>
      disjoint_left.1 hdis (hK1 h) (hsub hy)
  have h8 : (8 : ℝ) ∈ Icc (-8 : ℝ) 8 := by norm_num
  constructor
  · have himg : connectedComponentIn (K ∪ L) '' (K ∪ L) = {K, L} := by
      ext C
      constructor
      · rintro ⟨x, hx | hx, rfl⟩
        exacts [Or.inl (hcK x hx), Or.inr (hcL x hx)]
      · rintro (rfl | rfl)
        exacts [⟨_, Or.inl ⟨8, h8, rfl⟩, hcK _ ⟨8, h8, rfl⟩⟩,
          ⟨_, Or.inr ⟨8, h8, rfl⟩, hcL _ ⟨8, h8, rfl⟩⟩]
    rw [himg, ncard_pair]
    intro h
    exact disjoint_left.1 hdis (hK1 (mem_image_of_mem _ h8))
      (hL1 (h ▸ mem_image_of_mem _ h8))
  · have hB : IsPreconnected (arcB 1 '' Icc (-1) 1 ∪ arcB (-1) '' Icc (-1) 1) :=
      IsPreconnected.union (pt 1 0) ⟨1, by norm_num, by simp [arcB]⟩
        ⟨1, by norm_num, by simp [arcB]⟩
        (isPreconnected_Icc.image _ (continuous_arcs 1).2.continuousOn)
        (isPreconnected_Icc.image _ (continuous_arcs _).2.continuousOn)
    have hne : (arcB 1 '' Icc (-1) 1 ∪ arcB (-1) '' Icc (-1) 1).Nonempty :=
      ⟨_, Or.inl ⟨1, by norm_num, rfl⟩⟩
    rw [(image_congr fun x hx => hB.connectedComponentIn hx).trans (hne.image_const _),
      ncard_singleton]

/-- A resolution of the figure eight at its node has two circles, all bounding discs, when it
joins the marked corners, and one circle otherwise. -/
theorem eight_resolution [T2Space (EuclideanHalfSpace 2)] {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w))
    {D D' : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsShadowDiagram spaceOrientation proj
        (fun i s => bands eightCurve eightNormal w i (s, 0)) D)
    {e : EuclideanHalfSpace 2 → OpenPartialHomeomorph (EuclideanHalfSpace 2) Plane}
    (he : IsCrossingChart D node (e node)) {b : Bool}
    (hin : ∀ q ∈ (e node).source,
      q ∈ D'.carrier ↔ e node q ∈ if b then smoothingA else smoothingB)
    (hout : ∀ q ∉ (e node).source, q ∈ D'.carrier ↔ q ∈ D.carrier)
    (hD' : D'.crossings = ∅) :
    {C | (∃ x ∈ D'.carrier, connectedComponentIn D'.carrier x = C) ∧
      Surface.BoundsSmoothDisk C}.ncard = if b then 2 else 1 := by
  set P : Set Plane := if b then smoothingA else smoothingB with hP
  have hPic : IsPicture P := by
    rw [hP]; split_ifs; exacts [isPicture_smoothingA, isPicture_smoothingB]
  have hc := eight_isCrossingChart hb hD
  have hres : Export.IsResolution D D' e {node} (fun _ => P) :=
    isResolution_of_carrier (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact he)
      (by rw [eight_crossings hb hD]; simp) hD'
      (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hin)
      fun q hq => hout q (hq node (Finset.mem_singleton_self _))
  obtain ⟨D₀, h₀, hc₀⟩ := exists_isResolution (s := {node}) (e := fun _ => crossChart)
    (P := fun _ => P) (D := D) (fun _ _ => hPic)
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hc) (by simp)
  have hc₀' : D₀.crossings = ∅ := by rw [hc₀, eight_crossings hb hD]; simp
  have hiso := hres.isotopicB (empty_subset _) (fun _ _ => hPic)
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact he)
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hc) (by simp) (by simp) h₀
  have hloops : ∀ E : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2)), E.crossings = ∅ →
      loops Surface.BoundsSmoothDisk E =
        connectedComponentIn E.carrier '' E.carrier ∧
      {C | (∃ x ∈ E.carrier, connectedComponentIn E.carrier x = C) ∧
        Surface.BoundsSmoothDisk C} = connectedComponentIn E.carrier '' E.carrier :=
    fun E hE => by
    constructor <;> ext C
    · exact ⟨fun ⟨p, hp, h, _⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ =>
        ⟨p, hp, h.symm, h ▸ boundsSmoothDisk_component hE hp, by simp [hE]⟩⟩
    · exact ⟨fun h => h.1, fun ⟨p, hp, h⟩ => ⟨⟨p, hp, h⟩, h ▸ boundsSmoothDisk_component hE hp⟩⟩
  rw [(hloops D' hD').2, ← (hloops D' hD').1,
    IsotopicB.ncard_loops isotopyInvariant_boundsSmoothDisk hiso, (hloops D₀ hc₀').1,
    resolution_carrier (D' := D₀) (P := P)
      (fun q hq => (h₀.1 node (Finset.mem_singleton_self _) q hq).1)
      (fun q hq => (h₀.2 q fun x _ => hq).1.trans (by rw [hD.1, eight_shadows]))]
  cases b
  · simp only [hP, Bool.false_eq_true, if_false, carrier_B, ncard_components.2]
  · simp only [hP, if_true, carrier_A, ncard_components.1]

end Export.BracketWitness
