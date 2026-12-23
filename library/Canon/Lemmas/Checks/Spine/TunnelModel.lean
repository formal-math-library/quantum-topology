/-
The rounded tube about a tunnel retracts to the tunnel and the ends of the tube.
-/
import Canon.Lemmas.Checks.Spine.Retract
import Canon.Manifold3.TunnelNumber

/-!
# The spine of a rounded tube

In the chart of a tunnel, the part `|z| ≤ 1` of the rounded tube about the axis retracts to the
axis and the two planes `|z| = 1`: the points move away from the middle of the tube and towards the
axis.

## Main results

* `Checks.Spine.isCompact_tunnelCore`, `Checks.Spine.isRetract_tunnelCore`: the part of the tube
  between the planes is compact, and the retraction in the chart.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Checks.Spine

open Manifold3

/-- A product with a quotient of a smaller quantity is continuous also where the quantity
vanishes. -/
theorem continuousOn_div_mul {X : Type*} [TopologicalSpace X] {S : Set X} {r ρ g : X → ℝ}
    (hr : ContinuousOn r S) (hρ : ContinuousOn ρ S) (hg : ContinuousOn g S)
    (hrρ : ∀ x ∈ S, |r x| ≤ ρ x) (hgρ : ∀ x ∈ S, |g x| ≤ ρ x) :
    ContinuousOn (fun x => r x / ρ x * g x) S := by
  intro x hx
  by_cases h : ρ x = 0
  · have hg0 : g x = 0 := abs_nonpos_iff.1 (h ▸ hgρ x hx)
    have hlim : Tendsto g (𝓝[S] x) (𝓝 0) := hg0 ▸ hg x hx
    rw [ContinuousWithinAt, hg0, mul_zero]
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun y hy => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 hlim)
    rw [norm_mul, Real.norm_eq_abs, abs_div]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ ((hrρ y hy).trans (le_abs_self _)) (abs_nonneg _))
  · exact ((hr x hx).div (hρ x hx) h).mul (hg x hx)

/-- The distance from the axis. -/
def axisDist (q : EuclideanSpace ℝ (Fin 3)) : ℝ := √(q 0 ^ 2 + q 1 ^ 2)

/-- The part of the rounded tube between the planes `|z| = 1`. -/
def tunnelCore : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q ∈ tunnelModel ∧ |q 2| ≤ 1 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1}

/-- The factor by which the retraction shrinks the distance from the axis. -/
def shrink (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max 0 (|q 2| * (1 + axisDist q) - 1) / axisDist q

/-- The third coordinate after the retraction. -/
def height (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max (-1) (min 1 (q 2 * (1 + axisDist q)))

/-- The deformation of the rounded tube. -/
def tunnelDeformation (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - p.1) * p.2 0 + p.1 * (shrink p.2 * p.2 0), (1 - p.1) * p.2 1 + p.1 * (shrink p.2 * p.2 1),
    (1 - p.1) * p.2 2 + p.1 * height p.2]

variable {q : EuclideanSpace ℝ (Fin 3)}

/-- The distance of a point from the axis is not negative. -/
theorem axisDist_nonneg (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ axisDist q := Real.sqrt_nonneg _

/-- The square of the distance of a point from the axis is the sum of the squares of its first two
coordinates. -/
theorem sq_axisDist (q : EuclideanSpace ℝ (Fin 3)) : axisDist q ^ 2 = q 0 ^ 2 + q 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The numerator of the factor is at most the distance from the axis. -/
theorem max_le_axisDist (h : |q 2| ≤ 1) : max 0 (|q 2| * (1 + axisDist q) - 1) ≤ axisDist q := by
  have := axisDist_nonneg q
  refine max_le this ?_
  nlinarith

/-- The factor lies between zero and one. -/
theorem shrink_mem (h : |q 2| ≤ 1) : shrink q ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (le_max_left _ _) (axisDist_nonneg q),
    div_le_one_of_le₀ (max_le_axisDist h) (axisDist_nonneg q)⟩

/-- The retraction is continuous between the planes. -/
theorem continuousOn_tunnelDeformation :
    ContinuousOn tunnelDeformation (univ ×ˢ {q | |q 2| ≤ 1}) := by
  have hc : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i => by fun_prop
  have hρ : Continuous axisDist := by unfold axisDist; fun_prop
  have hs : ∀ i : Fin 3, (i = 0 ∨ i = 1) → ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin 3) => shrink q * q i) {q | |q 2| ≤ 1} := fun i hi => by
    refine continuousOn_div_mul (by fun_prop) hρ.continuousOn (hc i).continuousOn
      (fun q hq => ?_) fun q _ => ?_
    · rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le_axisDist hq
    · refine Real.abs_le_sqrt ?_
      rcases hi with rfl | rfl
      exacts [le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)]
  have hp : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ {q : EuclideanSpace ℝ (Fin 3) | |q 2| ≤ 1})
      {q | |q 2| ≤ 1} := fun p hp => hp.2
  have h0 := (hs 0 (Or.inl rfl)).comp continuousOn_snd hp
  have h1 := (hs 1 (Or.inr rfl)).comp continuousOn_snd hp
  have h2 : Continuous height := by unfold height; fun_prop
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact (by fun_prop : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (1 - p.1) * p.2 0) _).add (continuousOn_fst.mul h0)
  · exact (by fun_prop : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (1 - p.1) * p.2 1) _).add (continuousOn_fst.mul h1)
  · exact (by fun_prop : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (1 - p.1) * p.2 2 + p.1 * height p.2)).continuousOn

/-- The coordinates of the deformation. -/
theorem tunnelDeformation_apply (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    tunnelDeformation (s, q) 0 = (1 - s + s * shrink q) * q 0 ∧
      tunnelDeformation (s, q) 1 = (1 - s + s * shrink q) * q 1 ∧
        tunnelDeformation (s, q) 2 = (1 - s) * q 2 + s * height q := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [tunnelDeformation] <;> ring

/-- The points move away from the middle of the tube and stay between the planes. -/
theorem height_mem (h : |q 2| ≤ 1) :
    0 ≤ q 2 ∧ q 2 ≤ height q ∧ height q ≤ 1 ∨ q 2 ≤ 0 ∧ height q ≤ q 2 ∧ -1 ≤ height q := by
  have hρ := axisDist_nonneg q
  have h' := abs_le.1 h
  rcases le_total 0 (q 2) with h0 | h0
  · refine Or.inl ⟨h0, le_max_of_le_right (le_min h'.2 ?_), max_le (by norm_num) (min_le_left _ _)⟩
    nlinarith
  · refine Or.inr ⟨h0, max_le h'.1 ((min_le_right _ _).trans ?_), le_max_left _ _⟩
    nlinarith

/-- The deformation stays in the tube. -/
theorem tunnelDeformation_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ tunnelCore) :
    tunnelDeformation (s, q) ∈ tunnelCore := by
  obtain ⟨hm, hz, hr⟩ := hq
  obtain ⟨h0, h1, h2⟩ := tunnelDeformation_apply s q
  obtain ⟨hc0, hc1⟩ := shrink_mem hz
  have hf0 : 0 ≤ 1 - s + s * shrink q := by nlinarith [hs.1, hs.2]
  have hf1 : 1 - s + s * shrink q ≤ 1 := by nlinarith [hs.1, hs.2]
  have hρ : tunnelDeformation (s, q) 0 ^ 2 + tunnelDeformation (s, q) 1 ^ 2 ≤
      q 0 ^ 2 + q 1 ^ 2 := by
    rw [h0, h1, mul_pow, mul_pow, ← mul_add]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hf0 hf1)
  have hz' : |tunnelDeformation (s, q) 2| ≤ 1 ∧ q 2 ^ 2 ≤ tunnelDeformation (s, q) 2 ^ 2 := by
    rw [h2]
    have hz1 := abs_le.1 hz
    rcases height_mem hz with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have h3 : q 2 ≤ (1 - s) * q 2 + s * height q := by nlinarith [hs.1]
      have h4 : (1 - s) * q 2 + s * height q ≤ 1 := by nlinarith [hs.1, hs.2]
      exact ⟨abs_le.2 ⟨by linarith, h4⟩, pow_le_pow_left₀ ha h3 2⟩
    · have h3 : (1 - s) * q 2 + s * height q ≤ q 2 := by nlinarith [hs.1]
      have h4 : -1 ≤ (1 - s) * q 2 + s * height q := by nlinarith [hs.1, hs.2]
      exact ⟨abs_le.2 ⟨h4, by linarith⟩, by nlinarith⟩
  refine ⟨?_, hz'.1, hρ.trans hr⟩
  have hχ := Real.smoothTransition.monotone hρ
  have hm' : 1 ≤ q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2)) := hm
  show 1 ≤ tunnelDeformation (s, q) 2 ^ 2 + 2 * (1 - Real.smoothTransition
    (tunnelDeformation (s, q) 0 ^ 2 + tunnelDeformation (s, q) 1 ^ 2))
  linarith [hz'.2]

/-- The deformation ends on the axis or on the planes. -/
theorem tunnelDeformation_one (q : EuclideanSpace ℝ (Fin 3)) :
    |tunnelDeformation (1, q) 2| = 1 ∨
      tunnelDeformation (1, q) 0 = 0 ∧ tunnelDeformation (1, q) 1 = 0 := by
  obtain ⟨h0, h1, h2⟩ := tunnelDeformation_apply 1 q
  rw [h0, h1, h2]
  have hρ := axisDist_nonneg q
  rcases le_total (|q 2| * (1 + axisDist q)) 1 with h | h
  · right
    have hs : shrink q = 0 := by
      rw [shrink, max_eq_left (by linarith), zero_div]
    simp [hs]
  · left
    rw [sub_self, zero_mul, zero_add, one_mul, height]
    rcases le_total 0 (q 2) with h' | h'
    · rw [abs_of_nonneg h'] at h
      rw [min_eq_left h, max_eq_right (by norm_num), abs_one]
    · rw [abs_of_nonpos h'] at h
      rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_one]

/-- The axis and the planes stay where they are. -/
theorem tunnelDeformation_eq (s : ℝ) (hz : |q 2| ≤ 1) (h : |q 2| = 1 ∨ q 0 = 0 ∧ q 1 = 0) :
    tunnelDeformation (s, q) = q := by
  obtain ⟨h0, h1, h2⟩ := tunnelDeformation_apply s q
  have hρ := axisDist_nonneg q
  have hsq := sq_axisDist q
  have hheight : height q = q 2 := by
    rcases h with h | ⟨ha, hb⟩
    · rcases (abs_eq zero_le_one).1 h with h | h
      · rw [height, h, one_mul, min_eq_left (by linarith), max_eq_right (by norm_num)]
      · rw [height, h, min_eq_right (by linarith), max_eq_left (by linarith)]
    · have h0 : axisDist q = 0 := by rw [axisDist, ha, hb]; simp
      have hz' := abs_le.1 hz
      rw [height, h0, add_zero, mul_one, min_eq_right hz'.2, max_eq_right hz'.1]
  have hshrink : ∀ i : Fin 3, i = 0 ∨ i = 1 → shrink q * q i = q i := fun i hi => by
    by_cases hd : axisDist q = 0
    · have h0 : q 0 = 0 ∧ q 1 = 0 := by
        rw [hd] at hsq
        constructor <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      rcases hi with rfl | rfl
      exacts [by rw [h0.1, mul_zero], by rw [h0.2, mul_zero]]
    · rcases h with h | ⟨ha, hb⟩
      · rw [shrink, h, one_mul, add_sub_cancel_left, max_eq_right hρ, div_self hd, one_mul]
      · exact absurd (by rw [axisDist, ha, hb]; simp) hd
  ext i
  fin_cases i
  · show tunnelDeformation (s, q) 0 = q 0
    linear_combination h0 + s * hshrink 0 (Or.inl rfl)
  · show tunnelDeformation (s, q) 1 = q 1
    linear_combination h1 + s * hshrink 1 (Or.inr rfl)
  · show tunnelDeformation (s, q) 2 = q 2
    linear_combination h2 + s * hheight

/-- The part of the tube between the planes is compact. -/
theorem isCompact_tunnelCore : IsCompact tunnelCore := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset ?_ ?_
  · have hχ := Real.smoothTransition.continuous
    have h1 : IsClosed tunnelModel := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {q : EuclideanSpace ℝ (Fin 3) | |q 2| ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  · rintro q ⟨-, hz, hr⟩
    rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg q), ← abs_two, ← sq_le_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_abs (q 2), abs_nonneg (q 2)]

/-- **The spine of a rounded tube**: in any chart, the part of the tube between the two planes
retracts to its intersection with the planes and the axis. -/
theorem isRetract_tunnelCore {M : Type*} [TopologicalSpace M] [T2Space M]
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Continuous φ) (hinj : Function.Injective φ) :
    IsRetract (φ '' {q ∈ tunnelCore | |q 2| = 1 ∨ q 0 = 0 ∧ q 1 = 0}) (φ '' tunnelCore) := by
  refine isRetract_image (H := tunnelDeformation) hφ isCompact_tunnelCore
    (image_mono (sep_subset _ _)) (continuousOn_tunnelDeformation.mono fun p hp =>
      ⟨mem_univ _, hp.2.2.1⟩) (fun s hs q hq => mem_image_of_mem φ (tunnelDeformation_mem hs hq))
    (fun q hq => ⟨congrArg φ ?_, mem_image_of_mem φ
      ⟨tunnelDeformation_mem ⟨zero_le_one, le_rfl⟩ hq, tunnelDeformation_one q⟩⟩)
    (fun s hs q hq h => ?_) fun s hs q hq q' hq' h => by rw [hinj h]
  · ext i
    fin_cases i <;> simp [tunnelDeformation]
  · obtain ⟨q', hq', he⟩ := h
    obtain rfl := hinj he
    rw [tunnelDeformation_eq s hq.2.1 hq'.2]

end Checks.Spine
