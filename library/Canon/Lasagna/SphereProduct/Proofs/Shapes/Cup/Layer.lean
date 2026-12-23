/-
The cup continued by tails that end on the new places.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Zigzag
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Cap

/-!
# The cup with tails

Beyond the radius `1/2` the valley of the zigzag goes on over the radius: near that radius it
follows the arc, and after a short excursion it stays at the new places.  Beside strands that keep
off a window around the arc this is a layer, the composite of the cup with the moving tails.

## Main definitions and results

* `Lasagna.Cup.tail`, `Lasagna.Cup.layerCurve P β δ`: the tails and the curve of the layer.
* `Lasagna.Cup.window P δ`: the window of its places.
* `Lasagna.Cup.exists_layerDiagram`, `Lasagna.Cup.totalMap_layer_eq`: the layer and its map.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace Lasagna.Cup

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k)

/-- The identity near `0`, zero away from it. -/
def excursion (δ s : ℝ) : ℝ :=
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  φ (s / δ) * s

theorem contDiff_excursion (δ : ℝ) : ContDiff ℝ ∞ (excursion δ) :=
  ((ContDiffBump.contDiff _).comp (contDiff_id.div_const δ)).mul contDiff_id

variable {δ : ℝ} (hδ : 0 < δ)

include hδ in
theorem excursion_of_abs_le {s : ℝ} (hs : |s| ≤ δ) : excursion δ s = s := by
  simp only [excursion]
  rw [ContDiffBump.one_of_mem_closedBall _ (by
    simpa [abs_div, abs_of_pos hδ, div_le_one hδ] using hs), one_mul]

include hδ in
theorem excursion_of_le_abs {s : ℝ} (hs : 2 * δ ≤ |s|) : excursion δ s = 0 := by
  simp only [excursion]
  rw [ContDiffBump.zero_of_le_dist _ (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
    exact hs), zero_mul]

include hδ in
/-- The excursion stays near `0` and keeps the sign. -/
theorem excursion_mem (s : ℝ) :
    excursion δ s ∈ Icc (-(2 * δ)) (2 * δ) ∧
      (s ≤ 0 → excursion δ s ≤ 0) ∧ (0 ≤ s → 0 ≤ excursion δ s) := by
  by_cases h : 2 * δ ≤ |s|
  · rw [excursion_of_le_abs hδ h]
    exact ⟨⟨by linarith, by linarith⟩, fun _ => le_rfl, fun _ => le_rfl⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
  simp only [excursion]
  set φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h3 := φ.nonneg (x := s / δ)
  have h4 := φ.le_one (x := s / δ)
  refine ⟨⟨?_, ?_⟩, fun hs => mul_nonpos_of_nonneg_of_nonpos h3 hs, fun hs => mul_nonneg h3 hs⟩ <;>
    rcases le_total 0 s with hs | hs <;> nlinarith

/-- A tail over the radius: it follows the arc from the angle `c` with slope `a`, and stops. -/
def tail (δ a c ρ : ℝ) : ℂ := strandPoint P (c + excursion δ (6 * Real.pi * (ρ - 1 / 2) / a))

/-- The slope of the height at `0`. -/
def startSlope (β : ℝ) : ℝ := 1 - Real.pi / β

/-- The curve of the layer at the angle parameter `t`. -/
def layerPath (β δ t : ℝ) : ℝ × ℂ :=
  if t ≤ 0 then
    (1 / 2 + startSlope β * t / (6 * Real.pi),
      tail P δ (startSlope β) 0 (1 / 2 + startSlope β * t / (6 * Real.pi)))
  else if t ≤ Real.pi then (1 / 2 + height β t / (6 * Real.pi), strandPlace P t)
  else (1 / 2 + (t - Real.pi) / (6 * Real.pi),
    tail P δ 1 Real.pi (1 / 2 + (t - Real.pi) / (6 * Real.pi)))

/-- The curve of the layer, parametrised along the direction of `P`. -/
def layerCurve (β δ u : ℝ) : ℝ × ℂ := layerPath P β δ (P.direction * u)

/-- The parameters of the layer. -/
def layerInterval (β : ℝ) : Set ℝ :=
  signedIcc P.direction (3 * Real.pi / startSlope β) (4 * Real.pi)

/-- The places of the layer. -/
def window (δ : ℝ) : Set ℂ := strandPoint P '' Icc (-(2 * δ)) (Real.pi + 2 * δ)

theorem contDiff_tail (δ a c : ℝ) : ContDiff ℝ ∞ (tail P δ a c) :=
  contDiff_point.comp (contDiff_const.add ((contDiff_excursion δ).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const a)))

include hδ in
/-- The tails stay in the window. -/
theorem tail_mem_window (a : ℝ) {c : ℝ} (hc : c = 0 ∨ c = Real.pi) (ρ : ℝ) :
    tail P δ a c ρ ∈ window P δ := by
  obtain ⟨h1, h2⟩ := (excursion_mem hδ (6 * Real.pi * (ρ - 1 / 2) / a)).1
  refine ⟨_, ?_, rfl⟩
  rcases hc with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]

variable {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hδβ : δ ≤ β / 4)
  (hre : ∀ t, |t| ≤ β → (deriv (strandPoint P) t).re ≠ 0)

include hβ in
theorem startSlope_neg : startSlope β < 0 ∧ -(Real.pi / β) < startSlope β := by
  have hπ := Real.pi_gt_three
  refine ⟨?_, by unfold startSlope; linarith⟩
  rw [startSlope, sub_neg, lt_div_iff₀ hβ.1]
  linarith [hβ.2]

include hβ hδ hδβ in
/-- The excursion has ended at both ends of the shell. -/
theorem excursion_ends {a : ℝ} (ha : a = startSlope β ∨ a = 1) :
    excursion δ (6 * Real.pi * (1 / 2 - 1 / 2) / a) = 0 ∧
      excursion δ (6 * Real.pi * (1 - 1 / 2) / a) = 0 := by
  obtain ⟨hK, hK'⟩ := startSlope_neg hβ
  have hπ := Real.pi_gt_three
  refine ⟨by rw [sub_self, mul_zero, zero_div, excursion_of_abs_le hδ (by simp [hδ.le])],
    excursion_of_le_abs hδ ?_⟩
  rcases ha with rfl | rfl
  · rw [abs_div, abs_of_neg hK, abs_of_pos (by positivity : (0 : ℝ) < 6 * Real.pi * (1 - 1 / 2)),
      le_div_iff₀ (by linarith)]
    have : δ * -startSlope β ≤ β / 4 * (Real.pi / β) :=
      mul_le_mul hδβ (by linarith) (by linarith) (by linarith [hβ.1])
    rw [show β / 4 * (Real.pi / β) = Real.pi / 4 by field_simp [hβ.1.ne']] at this
    linarith
  · rw [div_one, abs_of_pos (by positivity : (0 : ℝ) < 6 * Real.pi * (1 - 1 / 2))]
    linarith [hβ.2]

include hβ hδ hδβ in
/-- The tails run from the ends of the arc to the same places. -/
theorem tail_ends :
    (tail P δ (startSlope β) 0 (1 / 2) = (startEnd P).point ∧
      tail P δ (startSlope β) 0 1 = (startEnd P).point) ∧
    tail P δ 1 Real.pi (1 / 2) = (lastEnd P).point ∧
      tail P δ 1 Real.pi 1 = (lastEnd P).point := by
  obtain ⟨e1, e2⟩ := strandPoint_ends P
  obtain ⟨h0, h1⟩ := excursion_ends hδ hβ hδβ (.inl rfl)
  obtain ⟨h0', h1'⟩ := excursion_ends hδ hβ hδβ (.inr rfl)
  simp only [tail, h0, h1, h0', h1', add_zero]
  exact ⟨⟨e1, e1⟩, e2, e2⟩

include hδ hβ hδβ in
/-- Near the radius `1/2` the layer is the zigzag. -/
theorem layerPath_near {t : ℝ} :
    (|t| ≤ δ → layerPath P β δ t = (1 / 2 + height β t / (6 * Real.pi), strandPlace P t) ∧
      layerPath P β δ t = (1 / 2 + startSlope β * t / (6 * Real.pi),
        tail P δ (startSlope β) 0 (1 / 2 + startSlope β * t / (6 * Real.pi)))) ∧
    (|t - Real.pi| ≤ δ → layerPath P β δ t = (1 / 2 + height β t / (6 * Real.pi), strandPlace P t) ∧
      layerPath P β δ t = (1 / 2 + (t - Real.pi) / (6 * Real.pi),
        tail P δ 1 Real.pi (1 / 2 + (t - Real.pi) / (6 * Real.pi)))) := by
  have hπ := Real.pi_gt_three
  obtain ⟨hK, -⟩ := startSlope_neg hβ
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨t1, t2⟩ := abs_le.1 ht
    have e1 : height β t = startSlope β * t :=
      (height_linear hβ.1 hβ.2).1 (ht.trans hδβ)
    have e2 : strandPlace P t = tail P δ (startSlope β) 0 (1 / 2 + startSlope β * t / (6 * Real.pi)) := by
      rw [strandPlace_of_mem P ⟨by linarith [hβ.2], by linarith [hβ.2]⟩, tail, add_sub_cancel_left,
        show 6 * Real.pi * (startSlope β * t / (6 * Real.pi)) / startSlope β = t by
          field_simp [hK.ne], excursion_of_abs_le hδ ht, zero_add]
    rw [layerPath]
    split_ifs with h h'
    · exact ⟨by rw [e1, e2], rfl⟩
    · exact ⟨rfl, by rw [e1, e2]⟩
    · exfalso; linarith [hβ.2]
  · obtain ⟨t1, t2⟩ := abs_le.1 ht
    have e1 : height β t = t - Real.pi :=
      (height_linear hβ.1 hβ.2).2 (ht.trans (by linarith [hβ.1]))
    have e2 : strandPlace P t = tail P δ 1 Real.pi (1 / 2 + (t - Real.pi) / (6 * Real.pi)) := by
      rw [strandPlace_of_mem P ⟨by linarith [hβ.2], by linarith [hβ.2]⟩, tail, add_sub_cancel_left,
        show 6 * Real.pi * ((t - Real.pi) / (6 * Real.pi)) / 1 = t - Real.pi by field_simp,
        excursion_of_abs_le hδ ht, add_sub_cancel]
    rw [layerPath]
    split_ifs with h h'
    · exfalso; linarith [hβ.2]
    · exact ⟨rfl, by rw [e1, e2]⟩
    · exact ⟨by rw [e1, e2], rfl⟩

include hδ hβ hδβ in
theorem contDiff_layerCurve : ContDiff ℝ ∞ (layerCurve P β δ) := by
  refine ContDiff.comp (contDiff_iff_contDiffAt.2 fun t => ?_) (contDiff_const.mul contDiff_id)
  have hπ := Real.pi_gt_three
  have hs : ∀ a b c : ℝ, ContDiff ℝ ∞ fun t : ℝ => 1 / 2 + a * (t - b) / c := fun a b c =>
    contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const c)
  rcases lt_or_ge t δ with h | h
  · have e : layerPath P β δ =ᶠ[𝓝 t] fun x => (1 / 2 + startSlope β * x / (6 * Real.pi),
        tail P δ (startSlope β) 0 (1 / 2 + startSlope β * x / (6 * Real.pi))) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rcases le_or_gt x 0 with hx' | hx'
      · rw [layerPath, if_pos hx']
      · exact ((layerPath_near P hδ hβ hδβ).1 (abs_le.2 ⟨by linarith, le_of_lt hx⟩)).2
    have hf : ContDiff ℝ ∞ fun x : ℝ => 1 / 2 + startSlope β * x / (6 * Real.pi) := by
      simpa using hs (startSlope β) 0 (6 * Real.pi)
    exact (hf.prodMk ((contDiff_tail P _ _ _).comp hf)).contDiffAt.congr_of_eventuallyEq e
  rcases lt_or_ge (Real.pi - δ) t with h' | h'
  · have e : layerPath P β δ =ᶠ[𝓝 t] fun x => (1 / 2 + (x - Real.pi) / (6 * Real.pi),
        tail P δ 1 Real.pi (1 / 2 + (x - Real.pi) / (6 * Real.pi))) := by
      filter_upwards [Ioi_mem_nhds h'] with x hx
      rcases le_or_gt x Real.pi with hx' | hx'
      · exact ((layerPath_near P hδ hβ hδβ).2
          (abs_le.2 ⟨by linarith [show Real.pi - δ < x from hx], by linarith⟩)).2
      · rw [layerPath, if_neg (by linarith), if_neg (by linarith)]
    have hf : ContDiff ℝ ∞ fun x : ℝ => 1 / 2 + (x - Real.pi) / (6 * Real.pi) := by
      simpa using hs 1 Real.pi (6 * Real.pi)
    exact (hf.prodMk ((contDiff_tail P _ _ _).comp hf)).contDiffAt.congr_of_eventuallyEq e
  · have e : layerPath P β δ =ᶠ[𝓝 t] fun x => (1 / 2 + height β x / (6 * Real.pi),
        strandPlace P x) := by
      filter_upwards [Ioi_mem_nhds (show 0 < t by linarith),
        Iio_mem_nhds (show t < Real.pi by linarith)] with x hx hx'
      rw [layerPath, if_neg (not_le.2 hx), if_pos (le_of_lt hx')]
    exact ((contDiff_const.add ((contDiff_height β).div_const _)).prodMk
      (contDiff_strandPlace P)).contDiffAt.congr_of_eventuallyEq e

include hδ hβ hδβ in
/-- Where the radius of the layer is stationary it is the zigzag. -/
theorem layerPath_fst_deriv {t : ℝ} :
    (t < δ → deriv (fun x => (layerPath P β δ x).1) t = startSlope β / (6 * Real.pi)) ∧
    (Real.pi - δ < t → deriv (fun x => (layerPath P β δ x).1) t = 1 / (6 * Real.pi)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : (fun x => (layerPath P β δ x).1) =ᶠ[𝓝 t]
        fun x => 1 / 2 + startSlope β * x / (6 * Real.pi) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rcases le_or_gt x 0 with hx' | hx'
      · rw [layerPath, if_pos hx']
      · rw [((layerPath_near P hδ hβ hδβ).1 (abs_le.2 ⟨by linarith, le_of_lt hx⟩)).2]
    rw [e.deriv_eq, ((((hasDerivAt_id' t).const_mul (startSlope β)).div_const
      (6 * Real.pi)).const_add (1 / 2)).deriv, mul_one]
  · have e : (fun x => (layerPath P β δ x).1) =ᶠ[𝓝 t]
        fun x => 1 / 2 + (x - Real.pi) / (6 * Real.pi) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rcases le_or_gt x Real.pi with hx' | hx'
      · rw [((layerPath_near P hδ hβ hδβ).2
          (abs_le.2 ⟨by linarith [show Real.pi - δ < x from hx], by linarith⟩)).2]
      · rw [layerPath, if_neg (by linarith [Real.pi_pos]), if_neg (by linarith)]
    rw [e.deriv_eq, ((((hasDerivAt_id' t).sub_const Real.pi).div_const
      (6 * Real.pi)).const_add (1 / 2)).deriv]

include hδ in
/-- The places of the layer are in the window. -/
theorem layerPath_mem_window (t : ℝ) : (layerPath P β δ t).2 ∈ window P δ := by
  have hπ := Real.pi_gt_three
  rw [layerPath]
  split_ifs with h h'
  · exact tail_mem_window P hδ _ (.inl rfl) _
  · exact ⟨t, ⟨by linarith, by linarith⟩,
      (strandPlace_of_mem P ⟨by linarith, by linarith⟩).symm⟩
  · exact tail_mem_window P hδ _ (.inr rfl) _

include hδ hβ hδβ in
/-- The layer does not meet itself. -/
theorem layerPath_injective {s t : ℝ} (h : layerPath P β δ s = layerPath P β δ t) : s = t := by
  have hπ := Real.pi_gt_three
  obtain ⟨hK, -⟩ := startSlope_neg hβ
  have hδ' : δ ≤ 1 / 64 := by linarith [hβ.2]
  have key : ∀ x, ∃ θ ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2),
      (layerPath P β δ x).2 = strandPoint P θ ∧ (x ≤ 0 → θ ≤ 0) ∧
      (x ∈ Ioc 0 Real.pi → θ = x) ∧ (Real.pi < x → Real.pi ≤ θ) := by
    intro x
    by_cases h0 : x ≤ 0
    · obtain ⟨⟨g1, g2⟩, -⟩ := excursion_mem hδ (6 * Real.pi * (startSlope β * x / (6 * Real.pi)) / startSlope β)
      refine ⟨_, ⟨?_, ?_⟩, by rw [layerPath, if_pos h0, tail, add_sub_cancel_left], fun _ => ?_,
        fun hx => absurd h0 (not_le.2 hx.1), fun hx => absurd h0 (by linarith)⟩
      · linarith
      · linarith
      · rw [zero_add]
        refine (excursion_mem hδ _).2.1 ?_
        rw [show 6 * Real.pi * (startSlope β * x / (6 * Real.pi)) / startSlope β = x by
          field_simp [hK.ne]]
        exact h0
    by_cases h1 : x ≤ Real.pi
    · refine ⟨x, ⟨by linarith, by linarith⟩, ?_, fun hx => absurd hx h0, fun _ => rfl,
        fun hx => absurd h1 (not_le.2 hx)⟩
      rw [layerPath, if_neg h0, if_pos h1,
        strandPlace_of_mem P ⟨by linarith, by linarith⟩]
    · obtain ⟨⟨g1, g2⟩, -, g3⟩ := excursion_mem hδ (6 * Real.pi * ((x - Real.pi) / (6 * Real.pi)) / 1)
      refine ⟨_, ⟨?_, ?_⟩, by rw [layerPath, if_neg h0, if_neg h1, tail, add_sub_cancel_left],
        fun hx => absurd hx h0, fun hx => absurd hx.2 h1, fun _ => ?_⟩
      · linarith
      · linarith
      · refine le_add_of_nonneg_right (g3 ?_)
        rw [show 6 * Real.pi * ((x - Real.pi) / (6 * Real.pi)) / 1 = x - Real.pi by field_simp]
        linarith
  obtain ⟨θ, hθ, eθ, a1, a2, a3⟩ := key s
  obtain ⟨θ', hθ', eθ', b1, b2, b3⟩ := key t
  obtain rfl : θ = θ' := point_injective (startRadius_mem P) (endRadius_mem P) P.direction_eq hθ hθ'
    (by rw [← strandPoint, ← eθ, h, eθ']; rfl)
  have hfst := congrArg Prod.fst h
  have h6 : (6 : ℝ) * Real.pi ≠ 0 := by positivity
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt t 0 with ht | ht
  · simp only [layerPath, if_pos hs, if_pos ht, add_right_inj, div_left_inj' h6] at hfst
    exact mul_left_cancel₀ hK.ne hfst
  · rcases le_or_gt t Real.pi with ht' | ht'
    · exact absurd (b2 ⟨ht, ht'⟩ ▸ a1 hs) (by linarith)
    · linarith [a1 hs, b3 ht']
  · rcases le_or_gt s Real.pi with hs' | hs'
    · exact absurd (a2 ⟨hs, hs'⟩ ▸ b1 ht) (by linarith)
    · linarith [b1 ht, a3 hs']
  · rcases le_or_gt s Real.pi with hs' | hs' <;> rcases le_or_gt t Real.pi with ht' | ht'
    · rw [← a2 ⟨hs, hs'⟩, ← b2 ⟨ht, ht'⟩]
    · obtain rfl : s = Real.pi := by linarith [a2 ⟨hs, hs'⟩, b3 ht']
      simp only [layerPath, if_neg (not_le.2 hs), le_refl, if_true, if_neg (not_le.2 ht),
        if_neg (not_le.2 ht'), (height_zeros hβ.1 hβ.2).2.2, add_right_inj, div_left_inj' h6]
        at hfst
      linarith
    · obtain rfl : t = Real.pi := by linarith [b2 ⟨ht, ht'⟩, a3 hs']
      simp only [layerPath, if_neg (not_le.2 ht), le_refl, if_true, if_neg (not_le.2 hs),
        if_neg (not_le.2 hs'), (height_zeros hβ.1 hβ.2).2.2, add_right_inj, div_left_inj' h6]
        at hfst
      linarith
    · simp only [layerPath, if_neg (not_le.2 hs), if_neg (not_le.2 ht), if_neg (not_le.2 hs'),
        if_neg (not_le.2 ht'), add_right_inj, div_left_inj' h6] at hfst
      linarith

include hδ hβ hδβ hre in
/-- **The layer** beside strands that keep off the window. -/
theorem exists_layerDiagram (T : Knot.Tube L) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 3))
    (w : Strand k → ℝ → ℂ) (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (hw0 : ∀ a, w a r = a.point) (hw1 : ∀ a, w a 1 = a.point)
    (hwinj : ∀ a b, ∀ ρ ∈ Icc r 1, a.1 = b.1 → w a ρ = w b ρ → a = b)
    (hoff : ∀ a, a.1 = P.1 → ∀ ρ, w a ρ ∉ window P δ) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k P.1)),
      (∀ x, (D.ball ()).toFun x = r • x) ∧ D.surface.HasShape T
        (Shape.strands k w (Icc r 1) ∪ Shape.arc P.1 (layerCurve P β δ) (layerInterval P β)) ∧
      ∀ j p v, (j, p, v) ∈
          Shape.strands k w (Icc r 1) ∪ Shape.arc P.1 (layerCurve P β δ) (layerInterval P β) →
        0 < p.1 ∧ (v.1 = 0 → v.2.re ≠ 0) := by
  obtain ⟨hβ0, hβ'⟩ := id hβ
  have hπ := Real.pi_gt_three
  have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
  obtain ⟨hK, hK'⟩ := startSlope_neg hβ
  set tl := 3 * Real.pi / startSlope β
  have htl : tl < 0 := div_neg_of_pos_of_neg (by positivity) hK
  obtain ⟨lo, hi, hlt, e, hends⟩ := exists_signedIcc_eq P.direction_eq
    (show tl < 4 * Real.pi by linarith)
  have hmem : ∀ u ∈ Icc lo hi, P.direction * u ∈ Icc tl (4 * Real.pi) := fun u hu =>
    (mem_signedIcc P.direction_eq).1 (e ▸ hu)
  have hrad : ∀ t ∈ Icc tl (4 * Real.pi), (layerPath P β δ t).1 ∈ Ioc (1 / 3 : ℝ) 1 ∧
      (t ∈ Ioo tl (4 * Real.pi) → (layerPath P β δ t).1 < 1) := by
    intro t ht
    have hA : t ≤ 0 → startSlope β * t ∈ Icc 0 (3 * Real.pi) ∧
        (tl < t → startSlope β * t < 3 * Real.pi) := fun h => by
      have e3 : startSlope β * tl = 3 * Real.pi := mul_div_cancel₀ _ hK.ne
      refine ⟨⟨mul_nonneg_of_nonpos_of_nonpos hK.le h, ?_⟩, fun h' => ?_⟩
      · rw [← e3]; exact mul_le_mul_of_nonpos_left ht.1 hK.le
      · rw [← e3]; exact mul_lt_mul_of_neg_left h' hK
    by_cases h0 : t ≤ 0
    · obtain ⟨⟨g1, g2⟩, g3⟩ := hA h0
      simp only [layerPath, if_pos h0]
      have := div_nonneg g1 h6.le
      have := (div_le_iff₀ h6).2 (show startSlope β * t ≤ 1 / 2 * (6 * Real.pi) by linarith)
      refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
      have := (div_lt_iff₀ h6).2
        (show startSlope β * t < 1 / 2 * (6 * Real.pi) by linarith [g3 h.1])
      linarith
    by_cases h1 : t ≤ Real.pi
    · simp only [layerPath, if_neg h0, if_pos h1]
      obtain ⟨g1, -⟩ := height_mem hβ0 hβ' (t := t) ⟨by linarith, by linarith⟩
      have g2 : height β t ≤ 0 := by
        rcases eq_or_lt_of_le h1 with h | h
        · rw [h, (height_zeros hβ0 hβ').2.2]
        · exact ((height_sign hβ0 hβ' t).1 ⟨not_le.1 h0, h⟩).le
      have := div_nonpos_of_nonpos_of_nonneg g2 h6.le
      have := (lt_div_iff₀ h6).2 (show -(1 / 6) * (6 * Real.pi) < height β t by linarith)
      exact ⟨⟨by linarith, by linarith⟩, fun _ => by linarith⟩
    · simp only [layerPath, if_neg h0, if_neg h1]
      have := div_nonneg (show 0 ≤ t - Real.pi by linarith) h6.le
      have := (div_le_iff₀ h6).2 (show t - Real.pi ≤ 1 / 2 * (6 * Real.pi) by linarith [ht.2])
      refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
      have := (div_lt_iff₀ h6).2 (show t - Real.pi < 1 / 2 * (6 * Real.pi) by linarith [h.2])
      linarith
  have hder : ∀ u, (deriv (layerCurve P β δ) u).1 =
      deriv (fun x => (layerPath P β δ x).1) (P.direction * u) * P.direction := fun u => by
    have hd := (contDiff_layerCurve P hδ hβ hδβ).differentiable (by simp) u
    have h1 : DifferentiableAt ℝ (fun x => (layerPath P β δ x).1) (P.direction * u) := by
      have e : (fun x => (layerPath P β δ x).1) =
          fun x => (layerCurve P β δ (P.direction * x)).1 := funext fun x => by
        simp only [layerCurve, direction_mul_cancel]
      rw [e]
      exact ((((contDiff_layerCurve P hδ hβ hδβ).comp
        (contDiff_const.mul contDiff_id)).fst).differentiable (by simp)) _
    exact ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u hd.hasDerivAt).unique
      (h1.hasDerivAt.comp u (by simpa using (hasDerivAt_id u).const_mul P.direction))
  obtain ⟨⟨-, te⟩, -, te'⟩ := tail_ends P hδ hβ hδβ
  have hendl : layerCurve P β δ (P.direction * tl) = (1, (startEnd P).point) ∧
      0 < (startEnd P).direction * (deriv (layerCurve P β δ) (P.direction * tl)).1 := by
    have e3 : 1 / 2 + startSlope β * tl / (6 * Real.pi) = 1 := by
      rw [mul_div_cancel₀ _ hK.ne]; field_simp; ring
    refine ⟨?_, ?_⟩
    · simp only [layerCurve, direction_mul_cancel, layerPath, if_pos htl.le, e3, te]
    · rw [hder, direction_mul_cancel, (layerPath_fst_deriv P hδ hβ hδβ).1 (by linarith),
        (startEnd_spec P).2, show -P.direction * (startSlope β / (6 * Real.pi) * P.direction) =
          -(startSlope β / (6 * Real.pi)) * (P.direction * P.direction) by ring,
        show P.direction * P.direction = 1 by
          rcases P.direction_eq with h | h <;> simp [h], mul_one, neg_pos]
      exact div_neg_of_neg_of_pos hK h6
  have hendr : layerCurve P β δ (P.direction * (4 * Real.pi)) = (1, (lastEnd P).point) ∧
      0 < (lastEnd P).direction *
        (deriv (layerCurve P β δ) (P.direction * (4 * Real.pi))).1 := by
    have e3 : 1 / 2 + (4 * Real.pi - Real.pi) / (6 * Real.pi) = 1 := by field_simp; ring
    refine ⟨?_, ?_⟩
    · simp only [layerCurve, direction_mul_cancel, layerPath,
        if_neg (not_le.2 (show (0 : ℝ) < 4 * Real.pi by linarith)),
        if_neg (not_le.2 (show Real.pi < 4 * Real.pi by linarith)), e3, te']
    · rw [hder, direction_mul_cancel, (layerPath_fst_deriv P hδ hβ hδβ).2 (by linarith),
        (lastEnd_spec P).2]
      rcases P.direction_eq with h | h <;> rw [h] <;> norm_num <;> positivity
  have hprof := Shape.isProfile_layers (k := k) (l := addPair k P.1) (β := Unit) (r := r)
    (by linarith [hr.2]) w hw (Strand.old P.1)
    (fun a => ⟨(Strand.old_spec k _ a).1, (Strand.old_spec k _ a).2.2⟩) hw0
    (fun a => (hw1 a).trans (Strand.old_spec k _ a).2.1.symm) hwinj (fun _ => P.1)
    (fun _ => layerCurve P β δ) (fun _ => contDiff_layerCurve P hδ hβ hδβ) (fun _ => lo)
    (fun _ => hi) (fun _ => hlt)
    (fun _ u hu => ⟨hr.2.trans_lt (hrad _ (hmem u hu)).1.1, (hrad _ (hmem u hu)).1.2⟩)
    (fun _ u hu => (hrad _ (hmem u (Ioo_subset_Icc_self hu))).2 (by
      obtain ⟨h1, h2⟩ := hmem u (Ioo_subset_Icc_self hu)
      have hne : ∀ x, P.direction * u = x → u = P.direction * x := fun x hx => by
        rw [← hx, direction_mul_cancel]
      refine ⟨lt_of_le_of_ne h1 fun h => ?_, lt_of_le_of_ne h2 fun h => ?_⟩
      · rcases hends with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith [hne _ h.symm, hu.1, hu.2]
      · rcases hends with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith [hne _ h, hu.1, hu.2]))
    (fun _ u _ h => by
      rw [hder, mul_eq_zero, or_iff_left P.direction_ne_zero] at h
      set t := P.direction * u with ht
      by_cases h1 : t < δ
      · rw [(layerPath_fst_deriv P hδ hβ hδβ).1 h1] at h
        simp [hK.ne, Real.pi_ne_zero] at h
      by_cases h2 : Real.pi - δ < t
      · rw [(layerPath_fst_deriv P hδ hβ hδβ).2 h2] at h
        simp [Real.pi_ne_zero] at h
      have hev : layerCurve P β δ =ᶠ[𝓝 u] zigCurve P β := by
        have hc : ContinuousAt (fun x => P.direction * x) u :=
          (continuous_const.mul continuous_id).continuousAt
        filter_upwards [hc.preimage_mem_nhds (Ioo_mem_nhds (show (0 : ℝ) < t by linarith)
          (show t < Real.pi by linarith))] with x hx
        rw [layerCurve, layerPath, if_neg (not_le.2 hx.1), if_pos hx.2.le]
        rfl
      rw [hev.deriv_eq]
      refine zigCurve_re_ne_zero P hβ hre ?_
      have e' := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u
        ((contDiff_layerCurve P hδ hβ hδβ).differentiable (by simp) u).hasDerivAt
      rw [← hev.deriv_eq, hder, h, zero_mul])
    (fun _ _ u hu v hv _ h => ⟨rfl, mul_left_cancel₀ P.direction_ne_zero
      (layerPath_injective P hδ hβ hδβ h)⟩)
    (fun a _ u _ ha h => hoff a ha _ (h ▸ layerPath_mem_window P hδ _))
    (fun _ u hu => by
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu with rfl | rfl
      exacts [⟨startEnd P, (startEnd_spec P).1.symm, hendl⟩,
        ⟨lastEnd P, (lastEnd_spec P).1.symm, hendr⟩,
        ⟨lastEnd P, (lastEnd_spec P).1.symm, hendr⟩,
        ⟨startEnd P, (startEnd_spec P).1.symm, hendl⟩])
    (fun a => by
      rcases Strand.old_or_new k P.1 a with h | h
      · exact .inl h
      refine .inr ⟨(), ?_⟩
      rcases (ends_new P a).2 h with rfl | rfl
      · refine ⟨P.direction * tl, ?_, (startEnd_spec P).1.symm, hendl.1⟩
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl rfl, .inr rfl]
      · refine ⟨P.direction * (4 * Real.pi), ?_, (lastEnd_spec P).1.symm, hendr.1⟩
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inr rfl, .inl rfl])
  have hS : Shape.ofCurves (Shape.layerComp fun _ : Unit => P.1)
      (Shape.layerCurves r k w (fun _ : Unit => layerCurve P β δ) (fun _ => lo) fun _ => hi) =
      Shape.strands k w (Icc r 1) ∪
        Shape.arc P.1 (layerCurve P β δ) (layerInterval P β) := by
    rw [Shape.ofCurves_layers (by linarith [hr.2]) (fun _ => hlt)
      (fun a => (hw a).differentiable (by simp))
      (fun _ => (contDiff_layerCurve P hδ hβ hδβ).differentiable (by simp)), iUnion_const,
      layerInterval, e]
  obtain ⟨D, hDb, hD⟩ := hprof.exists_diagram T ⟨hr.1, by linarith [hr.2]⟩
  rw [hS] at hD
  exact ⟨D, hDb, hD, fun j p v h => hprof.pos_and_re hr.1 (hS.symm ▸ h)⟩

/-- The paths of a cable with a further pair: the old ones and two for the ends of the arc. -/
def extendPaths (w : Strand k → ℝ → ℂ) (μ μ' : ℝ → ℂ) : Strand (addPair k P.1) → ℝ → ℂ :=
  Function.extend (Strand.old P.1) w fun b => if b = startEnd P then μ else μ'

theorem extendPaths_spec (w : Strand k → ℝ → ℂ) (μ μ' : ℝ → ℂ) :
    (∀ a, extendPaths P w μ μ' (Strand.old P.1 a) = w a) ∧
      extendPaths P w μ μ' (startEnd P) = μ ∧ extendPaths P w μ μ' (lastEnd P) = μ' := by
  have hne : ∀ b, b = startEnd P ∨ b = lastEnd P → ∀ a, Strand.old P.1 a ≠ b := fun b hb a h => by
    rcases (ends_new P b).1 hb with rfl | rfl <;> exact Strand.old_ne_born a _ h
  have hse : lastEnd P ≠ startEnd P := fun h => by
    have := congrArg Strand.direction h
    rw [(lastEnd_spec P).2, (startEnd_spec P).2] at this
    rcases P.direction_eq with e | e <;> rw [e] at this <;> norm_num at this
  refine ⟨fun a => Strand.old_injective.extend_apply _ _ a, ?_, ?_⟩
  · rw [extendPaths, Function.extend_apply' _ _ _ fun ⟨a, h⟩ => hne _ (.inl rfl) a h, if_pos rfl]
  · rw [extendPaths, Function.extend_apply' _ _ _ fun ⟨a, h⟩ => hne _ (.inr rfl) a h, if_neg hse]

/-- The strands of extended paths. -/
theorem strands_extendPaths (w : Strand k → ℝ → ℂ) (μ μ' : ℝ → ℂ) (J : Set ℝ) :
    Shape.strands (addPair k P.1) (extendPaths P w μ μ') J = Shape.strands k w J ∪
      Shape.graph P.1 μ (-P.direction) J ∪ Shape.graph P.1 μ' P.direction J := by
  obtain ⟨h0, h1, h2⟩ := extendPaths_spec P w μ μ'
  obtain ⟨s1, s2⟩ := startEnd_spec P
  obtain ⟨l1, l2⟩ := lastEnd_spec P
  rw [Shape.strands_eq_iUnion, Shape.strands_eq_iUnion]
  ext q
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    rcases Strand.old_or_new k P.1 a with ⟨b, rfl⟩ | h
    · obtain ⟨o1, -, o3⟩ := Strand.old_spec k P.1 b
      rw [h0, o1, o3] at ha
      exact .inl (.inl ⟨b, ha⟩)
    · rcases (ends_new P a).2 h with rfl | rfl
      · rw [h1, s1, s2] at ha; exact .inl (.inr ha)
      · rw [h2, l1, l2] at ha; exact .inr ha
  · rintro ((⟨b, hb⟩ | h) | h)
    · obtain ⟨o1, -, o3⟩ := Strand.old_spec k P.1 b
      exact ⟨Strand.old P.1 b, by rwa [h0, o1, o3]⟩
    · exact ⟨startEnd P, by rwa [h1, s1, s2]⟩
    · exact ⟨lastEnd P, by rwa [h2, l1, l2]⟩

include hδ hβ hδβ in
/-- **The layer is the cup followed by the tails.** -/
theorem totalMap_layer_eq (A : Theory.{v} R N) {w : Strand k → ℝ → ℂ}
    (hlow : ∀ a, ∀ ρ : ℝ, ρ < 3 / 5 → w a ρ = a.point)
    {D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k P.1))}
    (hDb : ∀ x, (D.ball ()).toFun x = (2 / 3 : ℝ) • x)
    (hD : D.surface.HasShape T (cupShape P β))
    {E : Diagram (fun _ : Unit => cable T (addPair k P.1)) (cable T (addPair k P.1))}
    (hEb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE : E.surface.HasShape T (Shape.strands (addPair k P.1)
      (extendPaths P w (tail P δ (startSlope β) 0) (tail P δ 1 Real.pi)) (Icc (1 / 2) 1)))
    {X : Diagram (fun _ : Unit => cable T k) (cable T (addPair k P.1))}
    (hXb : ∀ x, (X.ball ()).toFun x = (1 / 3 : ℝ) • x)
    (hX : X.surface.HasShape T (Shape.strands k w (Icc (1 / 3) 1) ∪
      Shape.arc P.1 (layerCurve P β δ) (layerInterval P β))) :
    A.totalMap X = A.totalMap E ∘ₗ A.totalMap D := by
  refine A.totalMap_comp D E X hDb hEb (fun x => by rw [hXb]; norm_num) hD hE hX ?_
  have hπ := Real.pi_gt_three
  obtain ⟨hK, -⟩ := startSlope_neg hβ
  have htl : 3 * Real.pi / startSlope β < 0 := div_neg_of_pos_of_neg (by positivity) hK
  have hsm := contDiff_layerCurve P hδ hβ hδβ
  have hseg : ∀ (μ : ℝ → ℂ), ContDiff ℝ ∞ μ → ∀ (σ' a b K c : ℝ), σ' = 1 ∨ σ' = -1 → a < b →
      (∀ t ∈ Icc a b, layerPath P β δ t = (1 / 2 + K * (t - c) / (6 * Real.pi),
        μ (1 / 2 + K * (t - c) / (6 * Real.pi)))) →
      0 < σ' * P.direction * K →
      uIcc (1 / 2 + K * (a - c) / (6 * Real.pi)) (1 / 2 + K * (b - c) / (6 * Real.pi)) =
        Icc (1 / 2 : ℝ) 1 →
      Shape.arc P.1 (layerCurve P β δ) (signedIcc P.direction a b) =
        Shape.graph P.1 μ σ' (Icc (1 / 2) 1) := by
    intro μ hμ σ' a b K c hσ' hab heq hsign himg
    obtain ⟨lo, hi, hlt, e, hends⟩ := exists_signedIcc_eq P.direction_eq hab
    set H : ℝ → ℝ := fun u => 1 / 2 + K * (P.direction * u - c) / (6 * Real.pi)
    have hH : ∀ u, HasDerivAt H (K * P.direction / (6 * Real.pi)) u := fun u => by
      have := ((((hasDerivAt_id' u).const_mul P.direction).sub_const c).const_mul K).div_const
        (6 * Real.pi) |>.const_add (1 / 2)
      exact this.congr_deriv (by ring)
    rw [e, Shape.arc_eq_graph P.1 (hsm.differentiable (by simp)) (H := H)
      (fun u => (hH u).differentiableAt) (hμ.differentiable (by simp)) hlt
      (fun u hu => heq _ ((mem_signedIcc P.direction_eq).1 (e ▸ hu))) hσ' fun u _ => by
        rw [(hH u).deriv, ← mul_div_assoc]
        exact div_pos (by linarith) (by positivity)]
    congr 1
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [H, direction_mul_cancel]
    · exact himg
    · rw [uIcc_comm]; exact himg
  have hsq : P.direction * P.direction = 1 := by
    rcases P.direction_eq with h | h <;> simp [h]
  have hneg := hseg (tail P δ (startSlope β) 0) (contDiff_tail P _ _ _) (-P.direction)
    (3 * Real.pi / startSlope β) 0 (startSlope β) 0
    (by rcases P.direction_eq with h | h <;> simp [h]) htl
    (fun t ht => by simp only [sub_zero, layerPath, if_pos ht.2])
    (by rw [neg_mul, hsq]; linarith)
    (by
      rw [sub_zero, sub_zero, mul_div_cancel₀ _ hK.ne, mul_zero, zero_div, add_zero, uIcc_of_ge]
      · congr 1; field_simp; ring
      · exact le_add_of_nonneg_right (by positivity))
  have hpos := hseg (tail P δ 1 Real.pi) (contDiff_tail P _ _ _) P.direction
    Real.pi (4 * Real.pi) 1 Real.pi P.direction_eq (by linarith)
    (fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, ((layerPath_near P hδ hβ hδβ).2 (by simp [hδ.le])).2, one_mul]
      · rw [layerPath, if_neg (by linarith), if_neg (not_le.2 h), one_mul])
    (by rw [hsq]; norm_num)
    (by
      rw [sub_self, mul_zero, zero_div, add_zero, uIcc_of_le]
      · congr 1; field_simp; ring
      · exact le_add_of_nonneg_right
          (div_nonneg (by linarith) (by positivity)))
  have hmid : Shape.arc P.1 (layerCurve P β δ) (signedIcc P.direction 0 Real.pi) =
      Shape.arc P.1 (zigCurve P β) (signedIcc P.direction 0 Real.pi) := by
    obtain ⟨lo, hi, hlt, e, -⟩ := exists_signedIcc_eq P.direction_eq Real.pi_pos
    rw [e]
    refine Shape.arc_congr P.1 (hsm.differentiable (by simp))
      ((contDiff_zigCurve P β).differentiable (by simp)) hlt fun u hu => ?_
    obtain ⟨h1, h2⟩ := (mem_signedIcc P.direction_eq).1 (e ▸ hu)
    rcases eq_or_lt_of_le h1 with h | h
    · exact ((layerPath_near P hδ hβ hδβ).1 (by rw [← h]; simp [hδ.le])).1
    · rw [layerCurve, layerPath, if_neg (not_le.2 h), if_pos h2]; rfl
  have hfun : (fun u => ((1 / 2 : ℝ) * (cupCurve P β u).1, (cupCurve P β u).2)) = zigCurve P β :=
    funext fun u => Prod.ext (by simp [cupCurve]) rfl
  rw [cupShape, Shape.scale_union, Shape.scale_strands_const k (by norm_num),
    Shape.scale_arc _ _ _ _ ((contDiff_cupCurve P β).differentiable (by simp)), hfun, mul_one,
    show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num,
    Shape.strands_congr k (w := Shape.constPath k) (w' := w) (J := Icc (1 / 3) (1 / 2))
      fun a ρ hρ => by
        filter_upwards [Iio_mem_nhds (show ρ < 3 / 5 by linarith [hρ.2])] with x hx
        exact (hlow a x hx).symm,
    strands_extendPaths, ← hneg, ← hpos, ← hmid,
    ← Shape.strands_Icc_union k (w := w) (show (1 : ℝ) / 3 ≤ 1 / 2 by norm_num)
      (show (1 : ℝ) / 2 ≤ 1 by norm_num), layerInterval,
    ← signedIcc_union (σ := P.direction) htl.le (show (0 : ℝ) ≤ 4 * Real.pi by linarith),
    ← signedIcc_union (σ := P.direction) (show (0 : ℝ) ≤ Real.pi by linarith)
      (show Real.pi ≤ 4 * Real.pi by linarith), Shape.arc_union, Shape.arc_union]
  ac_rfl

end Lasagna.Cup

end
