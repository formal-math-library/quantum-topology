import Canon.CyclicExpansion.Proofs.Existence.SaddleArcs
import Canon.CyclicExpansion.Proofs.Existence.SaddleWindows

/-!
# The models in the windows of the crossing and of the tilted strands

The arcs over the chart that are the local models in the two windows: the two lines of a crossing,
for either line on top, the graphs and the turns of its smoothings, and the tilted strands with
their smoothing. Angles count modulo whole turns.

## Main results

* `Canon.Saddle.isModelPair_lines`, `Canon.Saddle.isModelPair_graphs`,
  `Canon.Saddle.isModelPair_turns`: the models of the crossing.
* `Canon.Saddle.isModelPair_tilted`, `Canon.Saddle.isModelPair_paired`: those of the tilted
  strands.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Saddle

open Skein (bend smoothingWidth modelBox)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {w : ℝ × ℝ → X}

section

variable (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
include hws

/-- A framed point over the chart in the two factors. -/
theorem chartPoint_eq (q : ℝ × ℝ) (θ : ℝ) (v : ℝ × ℝ) (c : ℝ) :
    chartPoint w q θ v c = (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
      (⟨w q, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w q v⟩, ⟨(circlePush θ).proj, c • (circlePush θ).2⟩) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact mfderiv_turn_apply hws (q, θ) (v, c)

/-- Whole turns do not change a framed point. -/
theorem chartPoint_add_intCast (q : ℝ × ℝ) (θ : ℝ) (k : ℤ) (v : ℝ × ℝ) (c : ℝ) :
    chartPoint w q (θ + k) v c = chartPoint w q θ v c := by
  rw [chartPoint_eq hws, chartPoint_eq hws, circlePush_add_intCast]

theorem chartBand_congr {γ γ' v v' : ℝ → ℝ × ℝ} {θ θ' c c' : ℝ → ℝ} {u u' : ℝ}
    (hγ : γ u = γ' u') (hθ : ∃ k : ℤ, θ u = θ' u' + k) (hv : v u = v' u') (hc : c u = c' u') :
    chartBand w γ θ v c u = chartBand w γ' θ' v' c' u' := by
  obtain ⟨k, hk⟩ := hθ
  rw [chartBand, chartBand, hγ, hk, hv, hc, chartPoint_add_intCast hws]

end

theorem eq_of_eq_add_intCast {x y : ℝ} {k : ℤ} (h : x = y + k) (hlt : |x - y| < 1) : x = y := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  have h3 : (k : ℝ) < 1 := by linarith
  have h4 : (-1 : ℝ) < k := by linarith
  norm_cast at h3 h4
  obtain rfl : k = 0 := by omega
  simpa using h

/-- An arc which, read through the frame, runs over points of the model only. -/
def IsModelArc (G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ) (v₀ : ℝ × ℝ) (c₀ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 3))) (R : ℝ) (γ : ℝ → ℝ × ℝ) (θ : ℝ → ℝ) (v : ℝ → ℝ × ℝ)
    (c : ℝ → ℝ) : Prop :=
  ∀ u ∈ Ioo (-R) R, ∀ p ∈ modelBox, ∀ k : ℤ, γ u = (G p).1 → θ u = (G p).2 + k →
    p ∈ S ∧ v u = v₀ ∧ c u = c₀

theorem isModelPair_of_isModelArc (hw : Injective w) (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    {φ : EuclideanSpace ℝ (Fin 3) → X × Circle}
    {G : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ} {v₀ : ℝ × ℝ} {c₀ : ℝ}
    (hφ : ∀ p ∈ modelBox, tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 1)) φ ⟨p, Skein.vertical⟩ =
      chartPoint w (G p).1 (G p).2 v₀ c₀)
    {S : Set (EuclideanSpace ℝ (Fin 3))} {R : ℝ} {γ γ' v v' : ℝ → ℝ × ℝ} {θ θ' c c' : ℝ → ℝ}
    (h : IsModelArc G v₀ c₀ S R γ θ v c) (h' : IsModelArc G v₀ c₀ S R γ' θ' v' c')
    (hcov : ∀ p ∈ S ∩ modelBox, ∃ u ∈ Ioo (-R) R,
      (γ u = (G p).1 ∧ ∃ k : ℤ, θ u = (G p).2 + k) ∨
        γ' u = (G p).1 ∧ ∃ k : ℤ, θ' u = (G p).2 + k) :
    IsModelPair φ S R (chartBand w γ θ v c) (chartBand w γ' θ' v' c') := by
  have key : ∀ {γ v : ℝ → ℝ × ℝ} {θ c : ℝ → ℝ}, IsModelArc G v₀ c₀ S R γ θ v c →
      ∀ u ∈ Ioo (-R) R, ∀ p ∈ modelBox, ∀ k : ℤ, γ u = (G p).1 → θ u = (G p).2 + k →
      p ∈ S ∧ chartBand w γ θ v c u = tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 1)) φ ⟨p, Skein.vertical⟩ :=
    fun h u hu p hp k hγ hθ => by
      obtain ⟨h1, h2, h3⟩ := h u hu p hp k hγ hθ
      rw [hφ p hp, chartBand, hγ, hθ, h2, h3, chartPoint_add_intCast hws]
      exact ⟨h1, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨u, hu, ⟨hγ, k, hθ⟩ | ⟨hγ, k, hθ⟩⟩ := hcov p hp
    exacts [.inl ⟨u, hu, (key h u hu p hp.2 k hγ hθ).2⟩,
      .inr ⟨u, hu, (key h' u hu p hp.2 k hγ hθ).2⟩]
  · rintro _ hz ⟨p, hp, e⟩
    have hp' : φ p = (chartPoint w (G p).1 (G p).2 v₀ c₀).proj :=
      congrArg Bundle.TotalSpace.proj (hφ p hp)
    rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
      obtain ⟨hγ, k, hθ⟩ := (turn_eq_turn_iff hw).1 ((hp'.symm.trans e).symm.trans rfl)
    · obtain ⟨h1, h2⟩ := key h u hu p hp k hγ hθ
      exact ⟨p, ⟨h1, hp⟩, h2.symm⟩
    · obtain ⟨h1, h2⟩ := key h' u hu p hp k hγ hθ
      exact ⟨p, ⟨h1, hp⟩, h2.symm⟩

theorem abs_coordinates_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    |(p 0 - p 1) / 8| < 1 / 4 ∧ |(p 0 + p 1) / 8| < 1 / 4 ∧ |p 2 / 16| < 1 / 16 ∧
      |(p 0 - p 1) / 16| < 1 / 8 := by
  obtain ⟨a, a'⟩ := abs_lt.1 (hp 0)
  obtain ⟨b, b'⟩ := abs_lt.1 (hp 1)
  obtain ⟨c, c'⟩ := abs_lt.1 (hp 2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/-- The lines of a crossing over the axes with given heights. -/
def axesModel (a b : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 2 = a (p 0)} ∪ {p | p 0 = 0 ∧ p 2 = b (p 1)}

theorem quarterTurn_crossingModel :
    Skein.quarterTurn '' Skein.crossingModel = axesModel 0 (fun x => bend (x ^ 2)) := by
  ext p
  obtain ⟨q, rfl, h0, h1, h2⟩ := Skein.exists_quarterTurn_eq p
  rw [Skein.quarterTurn.injective.mem_set_image]
  simp only [Skein.crossingModel, axesModel, mem_union, mem_ofPred_eq, h0, h1, h2, Pi.zero_apply,
    neg_eq_zero]
  exact or_comm

variable (hw : Injective w) (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
include hw hws

/-- The lines are a crossing when their angles are, modulo whole turns, the heights. -/
theorem isModelPair_lines {θ θ' a b : ℝ → ℝ} (ha : ∀ x, |a x| ≤ 1 / 16)
    (hb : ∀ x, |b x| ≤ 1 / 16) (hθ : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, θ u = a (8 * u) / 16 + m)
    (hθ' : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, θ' u = b (8 * u) / 16 + m) :
    IsModelPair (crossWindow w) (axesModel a b) 2 (lineArc w θ 1) (lineArc w θ' (-1)) := by
  refine isModelPair_of_isModelArc hw hws (G := crossFrame)
    (fun p hp => tangentMap_crossWindow hws hp) ?_ ?_ fun p hp => ?_
  · intro u _ p hp k hγ hk
    obtain ⟨-, hy, hz, -⟩ := abs_coordinates_lt hp
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hγ
    have hu : |(p 0 + p 1) / 8| ≤ 3 / 10 := by linarith
    simp only [one_mul, turnAbscissa_of_le hu] at hx
    have h1 : p 1 = 0 := by linarith
    obtain ⟨m, hm⟩ := hθ _ hu
    rw [hm, show 8 * ((p 0 + p 1) / 8) = p 0 by rw [h1]; ring] at hk
    have h2 : a (p 0) / 16 = p 2 / 16 := by
      refine eq_of_eq_add_intCast (k := k - m)
        (by simp only [crossFrame] at hk; push_cast; linarith) ?_
      have := abs_le.1 (ha (p 0))
      have := abs_lt.1 hz
      rw [abs_lt]; constructor <;> linarith
    exact ⟨.inl ⟨h1, by linarith⟩, rfl, scaleWeight_of_le hu⟩
  · intro u _ p hp k hγ hk
    obtain ⟨-, hy, hz, -⟩ := abs_coordinates_lt hp
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hγ
    have hu : |(p 0 + p 1) / 8| ≤ 3 / 10 := by linarith
    simp only [neg_one_mul, turnAbscissa_of_le hu] at hx
    have h0 : p 0 = 0 := by linarith
    obtain ⟨m, hm⟩ := hθ' _ hu
    rw [hm, show 8 * ((p 0 + p 1) / 8) = p 1 by rw [h0]; ring] at hk
    have h2 : b (p 1) / 16 = p 2 / 16 := by
      refine eq_of_eq_add_intCast (k := k - m)
        (by simp only [crossFrame] at hk; push_cast; linarith) ?_
      have := abs_le.1 (hb (p 1))
      have := abs_lt.1 hz
      rw [abs_lt]; constructor <;> linarith
    exact ⟨.inr ⟨h0, by linarith⟩, rfl, scaleWeight_of_le hu⟩
  · obtain ⟨-, hy, -, -⟩ := abs_coordinates_lt hp.2
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have hu : |(p 0 + p 1) / 8| ≤ 3 / 10 := by linarith
    refine ⟨(p 0 + p 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
    rcases hp.1 with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · obtain ⟨m, hm⟩ := hθ _ hu
      refine .inl ⟨Prod.ext ?_ rfl, m, ?_⟩
      · change 1 * turnAbscissa _ = (p 0 - p 1) / 8
        rw [one_mul, turnAbscissa_of_le hu, h1]; ring
      · rw [hm, show 8 * ((p 0 + p 1) / 8) = p 0 by rw [h1]; ring]
        simp [crossFrame, h2]
    · obtain ⟨m, hm⟩ := hθ' _ hu
      refine .inr ⟨Prod.ext ?_ rfl, m, ?_⟩
      · change -1 * turnAbscissa _ = (p 0 - p 1) / 8
        rw [neg_one_mul, turnAbscissa_of_le hu, h0]; ring
      · rw [hm, show 8 * ((p 0 + p 1) / 8) = p 1 by rw [h0]; ring]
        simp [crossFrame, h2]

/-- The graphs of `± turnWidth` are a smoothing of the crossing. -/
theorem isModelPair_graphs {θ θ' : ℝ → ℝ} (hθ : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, θ u = m)
    (hθ' : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, θ' u = m) :
    IsModelPair (crossWindow w) Skein.smoothingModelA 2
      (graphArc w turnWidth θ (fun _ => 0) scaleWeight)
      (graphArc w (fun u => -turnWidth u) θ' (fun _ => 0) scaleWeight) := by
  have key : ∀ u (p : EuclideanSpace ℝ (Fin 3)), p ∈ modelBox → ∀ k m : ℤ,
      (crossFrame p).1.1 ^ 2 = turnWidth u ^ 2 → u = (crossFrame p).1.2 →
      (m : ℝ) = (crossFrame p).2 + k →
      p ∈ Skein.smoothingModelA ∧ scaleWeight u = 1 / 16 := by
    intro u p hp k m hx hy hk
    obtain ⟨-, hy', hz, -⟩ := abs_coordinates_lt hp
    have hu : |u| ≤ 3 / 10 := by rw [hy]; exact hy'.le.trans (by norm_num)
    rw [sq_turnWidth, turnAbscissa_of_le hu, hy] at hx
    simp only [crossFrame] at hx hy hk
    rw [show 8 * ((p 0 + p 1) / 8) = p 0 + p 1 by ring] at hx
    have h2 : p 2 / 16 = 0 := eq_of_eq_add_intCast (x := p 2 / 16) (y := 0) (k := m - k)
      (by push_cast; linarith) (by rw [sub_zero]; linarith)
    exact ⟨⟨by nlinarith, by linarith⟩, scaleWeight_of_le hu⟩
  refine isModelPair_of_isModelArc hw hws (G := crossFrame)
    (fun p hp => tangentMap_crossWindow hws hp) ?_ ?_ fun p hp => ?_
  · intro u _ p hp k hγ hk
    obtain ⟨hx, hy⟩ := Prod.mk.inj hγ
    have hu : |u| ≤ 3 / 10 := by rw [hy]; exact (abs_coordinates_lt hp).2.1.le.trans (by norm_num)
    obtain ⟨m, hm⟩ := hθ u hu
    obtain ⟨h1, h2⟩ := key u p hp k m (congrArg (· ^ 2) hx.symm) hy (hm ▸ hk)
    exact ⟨h1, rfl, h2⟩
  · intro u _ p hp k hγ hk
    obtain ⟨hx, hy⟩ := Prod.mk.inj hγ
    have hu : |u| ≤ 3 / 10 := by rw [hy]; exact (abs_coordinates_lt hp).2.1.le.trans (by norm_num)
    obtain ⟨m, hm⟩ := hθ' u hu
    obtain ⟨h1, h2⟩ := key u p hp k m ((congrArg (· ^ 2) hx.symm).trans (neg_sq _)) hy (hm ▸ hk)
    exact ⟨h1, rfl, h2⟩
  · obtain ⟨⟨hA, h2⟩, hp⟩ := hp
    obtain ⟨-, hy, -, -⟩ := abs_coordinates_lt hp
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have hu : |(p 0 + p 1) / 8| ≤ 3 / 10 := by linarith
    obtain ⟨m, hm⟩ := hθ _ hu
    obtain ⟨m', hm'⟩ := hθ' _ hu
    refine ⟨(p 0 + p 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
    have hsq : ((p 0 - p 1) / 8) ^ 2 = turnWidth ((p 0 + p 1) / 8) ^ 2 := by
      rw [sq_turnWidth, turnAbscissa_of_le hu,
        show 8 * ((p 0 + p 1) / 8) = p 0 + p 1 by ring]
      linear_combination (-1 / 16) * hA
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact .inl ⟨Prod.ext e.symm rfl, m, by simp [crossFrame, h2, hm]⟩
    · exact .inr ⟨Prod.ext e.symm rfl, m', by simp [crossFrame, h2, hm']⟩

/-- The turns of height `modelHeight` are the other smoothing. -/
theorem isModelPair_turns {θ θ' : ℝ → ℝ} (hθ : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, θ u = m)
    (hθ' : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, θ' u = m) :
    IsModelPair (crossWindow w) Skein.smoothingModelB (31 / 20)
      (turnArc w modelHeight θ scaleWeight 1) (turnArc w modelHeight θ' scaleWeight (-1)) := by
  have small : ∀ u (p : EuclideanSpace ℝ (Fin 3)), p ∈ modelBox →
      (crossFrame p).1.2 ^ 2 = modelHeight u ^ 2 → |u| ≤ 3 / 10 := by
    intro u p hp hy
    rcases lt_or_ge |u| (1 / 16) with h | h
    · linarith
    · have h' := modelHeight_of_ge h
      have := (sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 9 / 10) u).1
      have hlt : |(crossFrame p).1.2| < 1 / 4 := (abs_coordinates_lt hp).2.1
      have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hy
      rw [abs_of_pos (modelHeight_pos u)] at this
      linarith
  have key : ∀ u (p : EuclideanSpace ℝ (Fin 3)), p ∈ modelBox → ∀ k m : ℤ,
      turnAbscissa u = (crossFrame p).1.1 → (crossFrame p).1.2 ^ 2 = modelHeight u ^ 2 →
      (m : ℝ) = (crossFrame p).2 + k →
      p ∈ Skein.smoothingModelB ∧ scaleWeight u = 1 / 16 := by
    intro u p hp k m hx hy hk
    obtain ⟨-, -, hz, -⟩ := abs_coordinates_lt hp
    have hu := small u p hp hy
    rw [turnAbscissa_of_le hu] at hx
    rw [modelHeight, sideStep_eq_zero (by norm_num) (hu.trans (by norm_num)), mul_zero, add_zero,
      sq_sqrt (sq_add_bend_div_pos u).le, hx] at hy
    simp only [crossFrame] at hx hy hk
    rw [show 8 * ((p 0 - p 1) / 8) = p 0 - p 1 by ring] at hy
    have h2 : p 2 / 16 = 0 := eq_of_eq_add_intCast (x := p 2 / 16) (y := 0) (k := m - k)
      (by push_cast; linarith) (by rw [sub_zero]; linarith)
    exact ⟨⟨by nlinarith, by linarith⟩, scaleWeight_of_le hu⟩
  refine isModelPair_of_isModelArc hw hws (G := crossFrame)
    (fun p hp => tangentMap_crossWindow hws hp) ?_ ?_ fun p hp => ?_
  · intro u _ p hp k hγ hk
    obtain ⟨hx, hy⟩ := Prod.mk.inj hγ
    have hy' : (crossFrame p).1.2 ^ 2 = modelHeight u ^ 2 :=
      (congrArg (· ^ 2) hy.symm).trans (by simp)
    obtain ⟨m, hm⟩ := hθ u (small u p hp hy')
    obtain ⟨h1, h2⟩ := key u p hp k m hx hy' (hm ▸ hk)
    exact ⟨h1, rfl, h2⟩
  · intro u _ p hp k hγ hk
    obtain ⟨hx, hy⟩ := Prod.mk.inj hγ
    have hy' : (crossFrame p).1.2 ^ 2 = modelHeight u ^ 2 :=
      (congrArg (· ^ 2) hy.symm).trans (by simp)
    obtain ⟨m, hm⟩ := hθ' u (small u p hp hy')
    obtain ⟨h1, h2⟩ := key u p hp k m hx hy' (hm ▸ hk)
    exact ⟨h1, rfl, h2⟩
  · obtain ⟨⟨hB, h2⟩, hp⟩ := hp
    obtain ⟨hx, -, -, -⟩ := abs_coordinates_lt hp
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have hu : |(p 0 - p 1) / 8| ≤ 3 / 10 := by linarith
    obtain ⟨m, hm⟩ := hθ _ hu
    obtain ⟨m', hm'⟩ := hθ' _ hu
    refine ⟨(p 0 - p 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
    have hsq : ((p 0 + p 1) / 8) ^ 2 = modelHeight ((p 0 - p 1) / 8) ^ 2 := by
      rw [modelHeight, sideStep_eq_zero (by norm_num) (hu.trans (by norm_num)), mul_zero,
        add_zero, sq_sqrt (sq_add_bend_div_pos _).le,
        show 8 * ((p 0 - p 1) / 8) = p 0 - p 1 by ring]
      linear_combination (1 / 16) * hB
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact .inl ⟨Prod.ext (turnAbscissa_of_le hu) ((one_mul _).trans e.symm), m,
        by simp [crossFrame, h2, hm]⟩
    · exact .inr ⟨Prod.ext (turnAbscissa_of_le hu) ((neg_one_mul _).trans e.symm), m',
        by simp [crossFrame, h2, hm']⟩

/-- The tilted strands are a crossing seen from the side. -/
theorem isModelPair_tilted :
    IsModelPair (sideWindow w) Skein.crossingModel 2 (tiltedLeft w) (tiltedRight w) := by
  have hb : ∀ u : ℝ, |u| ≤ 3 / 10 → middle u = 1 ∧ sideStep (3 / 10) (2 / 5) u = 0 :=
    fun u hu => ⟨middle_eq_one hu, sideStep_eq_zero (by norm_num) hu⟩
  refine isModelPair_of_isModelArc hw hws (G := sideFrame)
    (fun p hp => tangentMap_sideWindow hws hp) ?_ ?_ fun p hp => ?_
  · intro u _ p hp k hγ hk
    obtain ⟨-, hy, -, hz⟩ := abs_coordinates_lt hp
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hγ
    obtain ⟨hm, hs⟩ := hb ((p 0 + p 1) / 8) (by linarith)
    simp only [sideFrame] at hx hk
    simp only [tiltLeft, hm, hs] at hx
    simp only [tiltAngle, hm] at hk
    have h1 : 1 * (1 * ((p 0 + p 1) / 8) / 2) = (p 0 - p 1) / 16 := by
      refine eq_of_eq_add_intCast hk ?_
      obtain ⟨a, a'⟩ := abs_lt.1 hy
      obtain ⟨b, b'⟩ := abs_lt.1 hz
      rw [abs_lt]; constructor <;> linarith
    have h1' : p 1 = 0 := by linarith
    rw [show 8 * ((p 0 + p 1) / 8) = p 0 by rw [h1']; ring, h1'] at hx
    exact ⟨.inl ⟨h1', by linear_combination 64 * hx⟩, by simp [hm]; norm_num, hs⟩
  · intro u _ p hp k hγ hk
    obtain ⟨-, hy, -, hz⟩ := abs_coordinates_lt hp
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hγ
    obtain ⟨hm, hs⟩ := hb ((p 0 + p 1) / 8) (by linarith)
    simp only [sideFrame] at hx hk
    simp only [tiltRight, hm, hs] at hx
    simp only [tiltAngle, hm] at hk
    have h1 : -1 * (1 * ((p 0 + p 1) / 8) / 2) = (p 0 - p 1) / 16 := by
      refine eq_of_eq_add_intCast hk ?_
      obtain ⟨a, a'⟩ := abs_lt.1 hy
      obtain ⟨b, b'⟩ := abs_lt.1 hz
      rw [abs_lt]; constructor <;> linarith
    have h0 : p 0 = 0 := by linarith
    rw [h0] at hx
    exact ⟨.inr ⟨h0, by linear_combination 64 * hx⟩, by simp [hm]; norm_num, hs⟩
  · obtain ⟨hp, hbox⟩ := hp
    obtain ⟨-, hy, -, -⟩ := abs_coordinates_lt hbox
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    obtain ⟨hm, hs⟩ := hb ((p 0 + p 1) / 8) (by linarith)
    refine ⟨(p 0 + p 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
    rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · refine .inl ⟨Prod.ext ?_ rfl, 0, ?_⟩
      · simp only [sideFrame, tiltLeft, hm, hs,
          show 8 * ((p 0 + p 1) / 8) = p 0 by rw [h1]; ring]
        rw [h1, h2]; ring
      · simp only [sideFrame, tiltAngle, hm]
        rw [h1]; push_cast; ring
    · refine .inr ⟨Prod.ext ?_ rfl, 0, ?_⟩
      · simp only [sideFrame, tiltRight, hm, hs]
        rw [h0, h2]; ring
      · simp only [sideFrame, tiltAngle, hm]
        rw [h0]; push_cast; ring

/-- Their smoothing pairs the ends the other way. -/
theorem isModelPair_paired :
    IsModelPair (sideWindow w) Skein.smoothingModelA 2 (pairedArc w 1) (pairedArc w (-1)) := by
  have hb : ∀ u : ℝ, |u| ≤ 3 / 10 → middle u = 1 ∧ sideStep (3 / 10) (2 / 5) u = 0 ∧
      signStep (3 / 10) (2 / 5) u = 0 := fun u hu => ⟨middle_eq_one hu,
    sideStep_eq_zero (by norm_num) hu, by
      rw [signStep, ramp_eq_zero (by norm_num) ((le_abs_self u).trans hu),
        ramp_eq_zero (by norm_num) ((neg_le_abs u).trans hu), sub_zero]⟩
  have hW : ∀ x : ℝ, |x| < 2 → smoothingWidth x < 3 := fun x hx => by
    rw [smoothingWidth, sqrt_lt' (by norm_num)]
    nlinarith [Skein.bend_le (x ^ 2), sq_abs x, abs_nonneg x]
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → IsModelArc sideFrame (-1 / 64, 0) 0
      Skein.smoothingModelA 2 (fun u => (pairedAbscissa σ u, u)) (pairedAngle σ)
      (fun u => (-(middle u / 64), 0)) (sideStep (3 / 10) (2 / 5)) := by
    intro σ hσ u _ p hp k hγ hk
    obtain ⟨-, hy, -, hz⟩ := abs_coordinates_lt hp
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hγ
    obtain ⟨hm, hs, he⟩ := hb ((p 0 + p 1) / 8) (by linarith)
    simp only [sideFrame] at hx hk
    simp only [pairedAbscissa, hm, he] at hx
    simp only [pairedAngle, hm] at hk
    have e8 : 8 * ((p 0 + p 1) / 8) = p 0 + p 1 := by ring
    rw [e8] at hx hk
    have hlt := hW (p 0 + p 1) (by
      obtain ⟨a, a'⟩ := abs_lt.1 hy
      rw [abs_lt]; constructor <;> linarith)
    have hpos := Skein.smoothingWidth_pos (p 0 + p 1)
    have h1 : σ * (1 * smoothingWidth (p 0 + p 1) / 16) = (p 0 - p 1) / 16 := by
      refine eq_of_eq_add_intCast hk ?_
      obtain ⟨b, b'⟩ := abs_lt.1 hz
      rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
    have hd : p 0 - p 1 = σ * smoothingWidth (p 0 + p 1) := by linarith
    have hsq := Skein.sq_smoothingWidth (p 0 + p 1)
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine ⟨⟨?_, ?_⟩, by simp [hm]; norm_num, hs⟩
    · linear_combination (-(p 0 - p 1 + σ * smoothingWidth (p 0 + p 1)) / 4) * hd -
        smoothingWidth (p 0 + p 1) ^ 2 / 4 * hσ2 - hsq / 4
    · linear_combination 64 * hx - (p 0 + p 1) * hd
  refine isModelPair_of_isModelArc hw hws (G := sideFrame)
    (fun p hp => tangentMap_sideWindow hws hp) (key 1 (.inl rfl)) (key (-1) (.inr rfl))
    fun p hp => ?_
  obtain ⟨⟨hA, h2⟩, hbox⟩ := hp
  obtain ⟨-, hy, -, -⟩ := abs_coordinates_lt hbox
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  obtain ⟨hm, -, he⟩ := hb ((p 0 + p 1) / 8) (by linarith)
  refine ⟨(p 0 + p 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
  have hsq : (p 0 - p 1) ^ 2 = smoothingWidth (p 0 + p 1) ^ 2 := by
    rw [Skein.sq_smoothingWidth]; linear_combination -4 * hA
  have e8 : 8 * ((p 0 + p 1) / 8) = p 0 + p 1 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · refine .inl ⟨Prod.ext ?_ rfl, 0, ?_⟩
    · simp only [sideFrame, pairedAbscissa, hm, he, e8, ← e, h2]; ring
    · simp only [sideFrame, pairedAngle, hm, e8, ← e]; push_cast; ring
  · refine .inr ⟨Prod.ext ?_ rfl, 0, ?_⟩
    · simp only [sideFrame, pairedAbscissa, hm, he, e8, h2]
      linear_combination (p 0 + p 1) / 64 * e
    · simp only [sideFrame, pairedAngle, hm, e8]; push_cast; linear_combination -e / 16

end Canon.Saddle

end
