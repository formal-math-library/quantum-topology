/-
Any two crossing charts at a point have the same quarters up to the two reflections of the axes.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# The quarters of crossing charts

The change of coordinates of two crossing charts at one point maps a small disc to a neighbourhood
of the centre and keeps the two axes, so near the centre the signs of the two coordinates are kept
or reversed.  Hence the values of a function that is constant on the regions, read at the middles
of the four quarters, are permuted by a reflection or half turn: their alternating sum is kept up
to a sign, and exactly when both charts are positive for the complex orientation.

## Main results

* `FloerAnalysis.CornerChart.exists_signs`: the signs of the change of coordinates.
* `FloerAnalysis.CornerChart.exists_quarterFlip`: the permutation of the values at the quarters.
* `FloerAnalysis.CornerChart.alternatingSum_eq_or_neg`: chart independence of periodicity.
* `FloerAnalysis.CornerChart.alternatingSum_eq_of_isStraightening`: positive charts give one sum.
-/

noncomputable section

namespace FloerAnalysis

namespace CornerChart

open Set Metric Filter Topology Manifold3 HeegaardFloer
open scoped ContDiff

variable {S : Type*} [TopologicalSpace S] {A B : Set S} {p : S}

/-- A chart of a surface as a chart of the whole surface taken as a subset of itself. -/
def onUniv (Ψ : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph (univ : Set S) ℂ :=
  (Homeomorph.Set.univ S).toOpenPartialHomeomorph.trans Ψ

/-- Its inverse is that of the chart. -/
theorem onUniv_symm_apply (Ψ : OpenPartialHomeomorph S ℂ) (z : ℂ) :
    ((onUniv Ψ).symm z : S) = Ψ.symm z := rfl

/-- A chart onto the unit disc in which two sets are the two axes is a crossing chart. -/
theorem isCrossingChart_onUniv {Ψ : OpenPartialHomeomorph S ℂ} (ht : Ψ.target = ball 0 1)
    (hp : p ∈ Ψ.source) (h0 : Ψ p = 0)
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0)) :
    IsCrossingChart univ A B p (onUniv Ψ) := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · simp [onUniv, ht]
  · rw [onUniv_symm_apply, ← h0, Ψ.left_inv hp]
  · have hzt : z ∈ Ψ.target := ht ▸ hz
    simp only [onUniv_symm_apply]
    have h := hax _ (Ψ.map_target hzt)
    rwa [Ψ.right_inv hzt] at h

variable {c c' : OpenPartialHomeomorph (univ : Set S) ℂ}

/-- A continuous function without zeros on a preconnected set has one sign there. -/
theorem mul_pos_of_isPreconnected {G : Set ℂ} (hG : IsPreconnected G) {f : ℂ → ℝ}
    (hf : ContinuousOn f G) (h0 : ∀ z ∈ G, f z ≠ 0) {z w : ℂ} (hz : z ∈ G) (hw : w ∈ G) :
    0 < f z * f w := by
  rcases lt_or_gt_of_ne (h0 z hz) with hl | hl <;> rcases lt_or_gt_of_ne (h0 w hw) with hl' | hl'
  · exact mul_pos_of_neg_of_neg hl hl'
  · obtain ⟨x, hx, hx'⟩ := hG.intermediate_value hz hw hf ⟨hl.le, hl'.le⟩
    exact absurd hx' (h0 x hx)
  · obtain ⟨x, hx, hx'⟩ := hG.intermediate_value hw hz hf ⟨hl'.le, hl.le⟩
    exact absurd hx' (h0 x hx)
  · exact mul_pos hl hl'

/-- An injective open map of a disc about `0` that keeps a line through `0` keeps or exchanges
the two sides: the coordinate `L` transversal to the line keeps or reverses its sign. -/
theorem exists_sign_of_axis {T : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hT : ContinuousOn T (ball 0 r))
    (hopen : T '' ball 0 r ∈ 𝓝 0) (L : ℂ →L[ℝ] ℝ) {v : ℂ} (hv : L v = 1)
    (hL : ∀ z ∈ ball (0 : ℂ) r, L (T z) = 0 ↔ L z = 0) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ z ∈ ball (0 : ℂ) r, L z ≠ 0 → 0 < (e : ℝ) * (L z * L (T z)) := by
  have hside : ∀ s : ℝ, IsPreconnected (ball (0 : ℂ) r ∩ {z | 0 < s * L z}) := fun s =>
    ((convex_ball 0 r).inter (convex_halfSpace_gt (s • L).toLinearMap.isLinear 0)).isPreconnected
  have hne : ∀ s : ℝ, ∀ z ∈ ball (0 : ℂ) r ∩ {z | 0 < s * L z}, L (T z) ≠ 0 := fun s z hz h => by
    have := (hL z hz.1).1 h
    simp [this] at hz
  have hc : ∀ s : ℝ, ContinuousOn (fun z => L (T z)) (ball (0 : ℂ) r ∩ {z | 0 < s * L z}) :=
    fun s => L.continuous.comp_continuousOn (hT.mono inter_subset_left)
  have hsmall : ∀ {ρ : ℝ}, 0 < ρ → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∃ z ∈ ball (0 : ℂ) ρ, 0 < s * L z := by
    intro ρ hρ s hs
    set t : ℝ := ρ / (2 * (‖v‖ + 1)) with ht
    have hv1 : 0 < ‖v‖ + 1 := by positivity
    have htpos : 0 < t := by positivity
    refine ⟨(s * t) • v, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos htpos]
      rw [show |s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul, ht, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    · rw [map_smul, hv, smul_eq_mul, mul_one]
      rcases hs with rfl | rfl <;> simpa using htpos
  obtain ⟨zp, hzp, hzp'⟩ := hsmall hr 1 (Or.inl rfl)
  obtain ⟨zm, hzm, hzm'⟩ := hsmall hr (-1) (Or.inr rfl)
  have hp1 := fun z hz => mul_pos_of_isPreconnected (hside 1) (hc 1) (hne 1) (z := z) hz
    (w := zp) ⟨hzp, hzp'⟩
  have hm1 := fun z hz => mul_pos_of_isPreconnected (hside (-1)) (hc (-1)) (hne (-1)) (z := z) hz
    (w := zm) ⟨hzm, hzm'⟩
  -- the two sides go to different sides
  have hopp : L (T zp) * L (T zm) < 0 := by
    by_contra hge
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 hopen
    obtain ⟨s, hs, hsneg⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * L (T zp) < 0 := by
      rcases lt_or_gt_of_ne (hne 1 zp ⟨hzp, hzp'⟩) with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    obtain ⟨y, hy, hy'⟩ := hsmall hρ s hs
    obtain ⟨z, hz, rfl⟩ := hρs hy
    have hz0 : L z ≠ 0 := fun h => by simp [(hL z hz).2 h] at hy'
    rcases lt_or_gt_of_ne hz0 with h | h
    · have h1 := hm1 z ⟨hz, by simpa using h⟩
      have h2 := mul_pos hy' h1
      nlinarith [not_lt.1 hge, sq_nonneg (L (T z)), mul_pos_iff.1 h1]
    · have h1 := hp1 z ⟨hz, by simpa using h⟩
      nlinarith [sq_nonneg (L (T z)), mul_pos_iff.1 h1]
  obtain ⟨e, he, hep⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ 0 < (e : ℝ) * L (T zp) := by
    rcases lt_or_gt_of_ne (hne 1 zp ⟨hzp, hzp'⟩) with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  refine ⟨e, he, fun z hz hz0 => ?_⟩
  rcases lt_or_gt_of_ne hz0 with h | h
  · have h1 := hm1 z ⟨hz, by simpa using h⟩
    rcases he with rfl | rfl <;> simp at hep ⊢ <;>
      rcases mul_pos_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> nlinarith
  · have h1 := hp1 z ⟨hz, by simpa using h⟩
    rcases he with rfl | rfl <;> simp at hep ⊢ <;>
      rcases mul_pos_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> nlinarith

/-- Near the centre the change between two crossing charts at one point keeps or reverses the
signs of the two coordinates. -/
theorem exists_signs (hc : IsCrossingChart univ A B p c) (hc' : IsCrossingChart univ A B p c') :
    ∃ (r : ℝ) (e₁ e₂ : ℤ), 0 < r ∧ r ≤ 1 ∧ (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧
      ∀ z ∈ ball (0 : ℂ) r, c.symm z ∈ c'.source ∧
        (z.re ≠ 0 → 0 < (e₁ : ℝ) * (z.re * (c' (c.symm z)).re)) ∧
        (z.im ≠ 0 → 0 < (e₂ : ℝ) * (z.im * (c' (c.symm z)).im)) := by
  have h0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have h0' : (0 : ℂ) ∈ c'.target := by rw [hc'.1]; simp
  have hpp : c.symm 0 = c'.symm 0 := Subtype.ext (hc.2.1.trans hc'.2.1.symm)
  have hsrc : c.symm 0 ∈ c'.source := hpp ▸ c'.map_target h0'
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1
    ((c.continuousAt_symm h0).preimage_mem_nhds (c'.open_source.mem_nhds hsrc))
  set r := min ε 1 with hr
  have hr0 : 0 < r := lt_min hε one_pos
  have hr1 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have hmem : ∀ z ∈ ball (0 : ℂ) r, c.symm z ∈ c'.source := fun z hz =>
    hεs (ball_subset_ball (min_le_left _ _) hz)
  set U : Set ℂ := ball 0 r with hU
  set T : ℂ → ℂ := fun z => c' (c.symm z) with hT
  have hTc : ContinuousOn T U :=
    c'.continuousOn.comp (c.continuousOn_symm.mono (by rw [hc.1]; exact hr1)) hmem
  have hT0 : T 0 = 0 := by
    simp only [hT, hpp]
    exact c'.right_inv h0'
  have hopen : T '' U ∈ 𝓝 0 := by
    have h1 : IsOpen (c.symm '' U) :=
      c.isOpen_image_symm_of_subset_target isOpen_ball (by rw [hc.1]; exact hr1)
    have h2 : IsOpen (c' '' (c.symm '' U)) :=
      c'.isOpen_image_of_subset_source h1 (by rintro _ ⟨z, hz, rfl⟩; exact hmem z hz)
    rw [image_image] at h2
    exact h2.mem_nhds ⟨0, mem_ball_self hr0, hT0⟩
  have hax : ∀ z ∈ U, (T z).im = 0 ∧ True ↔ z.im = 0 := by
    intro z hz
    have hTm : T z ∈ ball (0 : ℂ) 1 := hc'.1 ▸ c'.map_source (hmem z hz)
    have hb := hc'.2.2 _ hTm
    rw [show c'.symm (T z) = c.symm z from c'.left_inv (hmem z hz)] at hb
    simp only [and_true, ← hb.1, (hc.2.2 z (hr1 hz)).1]
  have hax' : ∀ z ∈ U, (T z).re = 0 ↔ z.re = 0 := by
    intro z hz
    have hTm : T z ∈ ball (0 : ℂ) 1 := hc'.1 ▸ c'.map_source (hmem z hz)
    have hb := hc'.2.2 _ hTm
    rw [show c'.symm (T z) = c.symm z from c'.left_inv (hmem z hz)] at hb
    simp only [← hb.2, (hc.2.2 z (hr1 hz)).2]
  obtain ⟨e₁, he₁, h₁⟩ := exists_sign_of_axis hr0 hTc hopen Complex.reCLM (v := 1) (by simp) hax'
  obtain ⟨e₂, he₂, h₂⟩ := exists_sign_of_axis hr0 hTc hopen Complex.imCLM (v := Complex.I)
    (by simp) fun z hz => by simpa using hax z hz
  exact ⟨r, e₁, e₂, hr0, min_le_right _ _, he₁, he₂, fun z hz => ⟨hmem z hz, h₁ z hz, h₂ z hz⟩⟩

/-- The quarter to which the quarter `j` goes when the coordinates are multiplied by the signs
`e₁`, `e₂`. -/
def quarterFlip (e₁ e₂ : ℤ) (j : ZMod 4) : ZMod 4 :=
  if e₁ = e₂ then (if e₁ = 1 then j else j + 2) else (if e₁ = 1 then 3 - j else 1 - j)

/-- Signed coordinates of a quarter lie in the flipped quarter. -/
theorem mem_sector_quarterFlip {e₁ e₂ : ℤ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    {j : ZMod 4} {z w : ℂ} (hz : z ∈ sector j) (hw : ‖w‖ < 1)
    (hre : 0 < (e₁ : ℝ) * (z.re * w.re)) (him : 0 < (e₂ : ℝ) * (z.im * w.im)) :
    w ∈ sector (quarterFlip e₁ e₂ j) := by
  obtain ⟨-, hzr, hzi⟩ := (mem_sector_iff j z).1 hz
  have key : ∀ j : ZMod 4, ((-1 : ℤ) ^ (((quarterFlip e₁ e₂ j).val + 1) / 2) =
      e₁ * (-1) ^ ((j.val + 1) / 2)) ∧
      ((-1 : ℤ) ^ ((quarterFlip e₁ e₂ j).val / 2) = e₂ * (-1) ^ (j.val / 2)) := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide
  obtain ⟨k₁, k₂⟩ := key j
  have k₁' := congrArg (fun n : ℤ => (n : ℝ)) k₁
  have k₂' := congrArg (fun n : ℤ => (n : ℝ)) k₂
  push_cast at k₁' k₂'
  have mul3 : ∀ {e s x y : ℝ}, 0 < e * (x * y) → 0 < s * x → 0 < e * s * y := fun {e s x y} h h' =>
    pos_of_mul_pos_right (by nlinarith [mul_pos h h']) (mul_self_nonneg x)
  rw [mem_sector_iff]
  refine ⟨hw, ?_, ?_⟩
  · rw [k₁']
    exact mul3 hre hzr
  · rw [k₂']
    exact mul3 him hzi

/-- The middle of a quarter lies in it. -/
theorem middle_mem_sector (j : ZMod 4) :
    (1 + Complex.I) / 2 * Complex.I ^ j.val ∈ sector j := by
  have hn : ∀ z : ℂ, z.re * z.re + z.im * z.im = 1 / 2 → ‖z‖ < 1 := fun z hz => by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_lt' one_pos, hz]
    norm_num
  rw [mem_sector_iff]
  refine ⟨hn _ ?_, ?_, ?_⟩ <;> rcases quarter_cases j with rfl | rfl | rfl | rfl <;>
    norm_num [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ]

variable {f : S → ℤ} (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)

include hf in
/-- A function that is constant on the regions is constant on a quarter. -/
theorem apply_eq_quadrantPoint (hc : IsCrossingChart univ A B p c) {j : ZMod 4} {z : ℂ}
    (hz : z ∈ sector j) : f (c.symm z : S) = f (quadrantPoint c j) := by
  have hm : (quadrantPoint c j) ∈ cornerSet c j := ⟨_, middle_mem_sector j, rfl⟩
  have hsub := hc.cornerSet_subset j
  rw [← compl_eq_univ_sdiff] at hsub
  exact hf _ (hsub hm) _
    ((hc.isPreconnected_cornerSet j).subset_connectedComponentIn hm hsub ⟨z, hz, rfl⟩)

include hf in
/-- A function that is constant on the regions has the same values at the middles of the quarters
of two crossing charts at one point, up to the reflection of the signs of the change of
coordinates. -/
theorem apply_quadrantPoint_eq (hc : IsCrossingChart univ A B p c)
    (hc' : IsCrossingChart univ A B p c') {r : ℝ} {e₁ e₂ : ℤ} (hr : 0 < r)
    (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    (hT : ∀ z ∈ ball (0 : ℂ) r, c.symm z ∈ c'.source ∧
        (z.re ≠ 0 → 0 < (e₁ : ℝ) * (z.re * (c' (c.symm z)).re)) ∧
        (z.im ≠ 0 → 0 < (e₂ : ℝ) * (z.im * (c' (c.symm z)).im))) (j : ZMod 4) :
    f (quadrantPoint c j) = f (quadrantPoint c' (quarterFlip e₁ e₂ j)) := by
  obtain ⟨z, hzj, hzr⟩ := exists_mem_sector_inter_ball j hr
  obtain ⟨hs, hre, him⟩ := hT z hzr
  have hw : ‖c' (c.symm z)‖ < 1 := mem_ball_zero_iff.1 (hc'.1 ▸ c'.map_source hs)
  rw [← apply_eq_quadrantPoint hf hc hzj, ← apply_eq_quadrantPoint hf hc'
    (mem_sector_quarterFlip h₁ h₂ hzj hw (hre (re_ne_zero_of_mem_sector hzj))
      (him (im_ne_zero_of_mem_sector hzj))), c'.left_inv hs]

include hf in
/-- **The quarters are independent of the chart**: at the middles of the quarters of two crossing
charts at one point a function that is constant on the regions takes the same values, up to a
reflection of the axes or a half turn. -/
theorem exists_quarterFlip (hc : IsCrossingChart univ A B p c)
    (hc' : IsCrossingChart univ A B p c') :
    ∃ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧
      ∀ j, f (quadrantPoint c j) = f (quadrantPoint c' (quarterFlip e₁ e₂ j)) := by
  obtain ⟨r, e₁, e₂, hr, -, h₁, h₂, hT⟩ := exists_signs hc hc'
  exact ⟨e₁, e₂, h₁, h₂, apply_quadrantPoint_eq hf hc hc' hr h₁ h₂ hT⟩

/-- The alternating sum of the values at the middles of the four quarters. -/
def alternatingSum (f : S → ℤ) (c : OpenPartialHomeomorph (univ : Set S) ℂ) : ℤ :=
  f (quadrantPoint c 0) - f (quadrantPoint c 1) + f (quadrantPoint c 2) -
    f (quadrantPoint c 3)

omit [TopologicalSpace S] in
/-- The alternating sum of values permuted by signs is multiplied by both signs. -/
theorem alternate_quarterFlip {e₁ e₂ : ℤ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    (g : ZMod 4 → ℤ) :
    g (quarterFlip e₁ e₂ 0) - g (quarterFlip e₁ e₂ 1) + g (quarterFlip e₁ e₂ 2) -
      g (quarterFlip e₁ e₂ 3) = e₁ * e₂ * (g 0 - g 1 + g 2 - g 3) := by
  have key : (∀ j, quarterFlip 1 1 j = j) ∧ (∀ j, quarterFlip (-1) (-1) j = j + 2) ∧
      (∀ j, quarterFlip 1 (-1) j = 3 - j) ∧ ∀ j, quarterFlip (-1) 1 j = 1 - j := by decide
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    simp only [key.1, key.2.1, key.2.2.1, key.2.2.2]
  · ring
  · simp only [show (3 - 0 : ZMod 4) = 3 from rfl, show (3 - 1 : ZMod 4) = 2 from rfl,
      show (3 - 2 : ZMod 4) = 1 from rfl, show (3 - 3 : ZMod 4) = 0 from rfl]
    ring
  · simp only [show (1 - 0 : ZMod 4) = 1 from rfl, show (1 - 1 : ZMod 4) = 0 from rfl,
      show (1 - 2 : ZMod 4) = 3 from rfl, show (1 - 3 : ZMod 4) = 2 from rfl]
    ring
  · simp only [show (0 + 2 : ZMod 4) = 2 from rfl, show (1 + 2 : ZMod 4) = 3 from rfl,
      show (2 + 2 : ZMod 4) = 0 from rfl, show (3 + 2 : ZMod 4) = 1 from rfl]
    ring

include hf in
/-- Up to sign the alternating sum does not depend on the crossing chart. -/
theorem alternatingSum_eq_or_neg (hc : IsCrossingChart univ A B p c)
    (hc' : IsCrossingChart univ A B p c') :
    alternatingSum f c = alternatingSum f c' ∨ alternatingSum f c = -alternatingSum f c' := by
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := exists_quarterFlip hf hc hc'
  simp only [alternatingSum, h]
  rw [alternate_quarterFlip h₁ h₂ fun j => f (quadrantPoint c' j)]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp

variable [ChartedSpace ℂ S] {Ψ Ψ' : OpenPartialHomeomorph S ℂ}

include hf in
/-- Two positive crossing charts at one point give the same alternating sum. -/
theorem alternatingSum_eq_of_isStraightening {n n' : ℕ∞} (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hΨ : IsStraightening n p Ψ) (hΨ' : IsStraightening n' p Ψ')
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0))
    (hax' : ∀ x ∈ Ψ'.source, (x ∈ A ↔ (Ψ' x).im = 0) ∧ (x ∈ B ↔ (Ψ' x).re = 0)) :
    alternatingSum f (onUniv Ψ) = alternatingSum f (onUniv Ψ') := by
  have hc := isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hc' := isCrossingChart_onUniv hΨ'.target_eq hΨ'.mem_source hΨ'.map_self hax'
  obtain ⟨r, e₁, e₂, hr, hr1, h₁, h₂, hT⟩ := exists_signs hc hc'
  -- the derivatives of the two charts in the chart at the point
  set φ := chartAt ℂ p
  set F := φ ∘ Ψ.symm with hF
  set F' := φ ∘ Ψ'.symm with hF'
  have hcast : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hcast' : (n' : ℕ∞ω) ≠ 0 := by exact_mod_cast hn'
  have hd : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    ((hΨ.contDiffOn.differentiableOn hcast).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
  have hd' : HasFDerivAt F' (fderiv ℝ F' 0) 0 :=
    ((hΨ'.contDiffOn.differentiableOn hcast').differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
  set T : ℂ → ℂ := fun z => onUniv Ψ' ((onUniv Ψ).symm z) with hTdef
  have hTeq : ∀ z, T z = Ψ' (Ψ.symm z) := fun z => rfl
  have hs0 : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hT0 : T 0 = 0 := by rw [hTeq, hs0, hΨ'.map_self]
  -- `T` is differentiable at the centre, with a positive determinant
  set E' := (fderiv ℝ F' 0).toContinuousLinearEquivOfDetNeZero
    (hΨ'.det_pos 0 (mem_ball_self one_pos)).ne'
  set M : ℂ →L[ℝ] ℂ := (E'.symm : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F 0) with hM
  have hTd : HasFDerivAt T M 0 := by
    have hinv : HasFDerivAt (Ψ' ∘ φ.symm) (E'.symm : ℂ →L[ℝ] ℂ) (φ p) := by
      have hFinv : ∀ᶠ z in 𝓝 (φ p), F' ((Ψ' ∘ φ.symm) z) = z := by
        have hs : ∀ᶠ z in 𝓝 (φ p), z ∈ φ.target ∧ φ.symm z ∈ Ψ'.source := by
          refine (φ.open_target.eventually_mem (φ.map_source (mem_chart_source ℂ p))).and ?_
          exact (φ.continuousAt_symm (φ.map_source (mem_chart_source ℂ p))).preimage_mem_nhds
            (Ψ'.open_source.mem_nhds (by
              rw [φ.left_inv (mem_chart_source ℂ p)]; exact hΨ'.mem_source))
        filter_upwards [hs] with z hz
        simp only [hF', Function.comp_apply]
        rw [Ψ'.left_inv hz.2, φ.right_inv hz.1]
      have hat : (Ψ' ∘ φ.symm) (φ p) = 0 := by
        simp only [Function.comp_apply, φ.left_inv (mem_chart_source ℂ p), hΨ'.map_self]
      refine HasFDerivAt.of_local_left_inverse (f := F') ?_ ?_ hFinv
      · exact (Ψ'.continuousAt hΨ'.mem_source).comp_of_eq
          (φ.continuousAt_symm (φ.map_source (mem_chart_source ℂ p)))
          (φ.left_inv (mem_chart_source ℂ p))
      · rw [hat]
        exact hd'.congr_fderiv (by ext; simp [E'])
    have hF0 : F 0 = φ p := by
      simp only [hF, Function.comp_apply, hs0]
    refine ((hF0 ▸ hinv).comp (0 : ℂ) hd).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    simp only [hTeq, hF, Function.comp_apply]
    rw [φ.left_inv (hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hz)))]
  have hMdet : 0 < M.det := by
    show 0 < LinearMap.det ((E'.toLinearEquiv.symm : ℂ →ₗ[ℝ] ℂ) ∘ₗ (fderiv ℝ F 0 : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp, LinearEquiv.det_coe_symm]
    refine mul_pos (inv_pos.2 ?_) (hΨ.det_pos 0 (mem_ball_self one_pos))
    exact hΨ'.det_pos 0 (mem_ball_self one_pos)
  -- along each axis the transition is that axis, scaled by the sign
  have hdir : ∀ v : ℂ, HasDerivAt (fun t : ℝ => T (t • v)) (M v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact hTd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hsign : ∀ (L : ℂ →L[ℝ] ℝ) (v : ℂ) (e : ℤ), L v = 1 →
      (∀ z ∈ ball (0 : ℂ) r, L z ≠ 0 → 0 < (e : ℝ) * (L z * L (T z))) →
      0 ≤ (e : ℝ) * L (M v) := by
    intro L v e hLv hpos
    have hd1 : HasDerivAt (fun t : ℝ => (e : ℝ) * L (T (t • v))) ((e : ℝ) * L (M v)) 0 :=
      (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdir v)).const_mul _
    have h := hd1.tendsto_slope_zero_right
    refine ge_of_tendsto h ?_
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ ball (0 : ℂ) r := by
      have hc : Continuous fun t : ℝ => t • v := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by simpa using hr)))
    filter_upwards [hsm, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have hLt : L (t • v) = t := by rw [map_smul, hLv, smul_eq_mul, mul_one]
    have := hpos _ ht (by rw [hLt]; exact ht0.ne')
    rw [hLt] at this
    simp only [zero_add, zero_smul, hT0, map_zero, mul_zero, sub_zero, smul_eq_mul]
    rw [mul_comm t, ← mul_assoc, mul_comm] at this
    exact mul_nonneg (inv_nonneg.2 ht0.le) (nonneg_of_mul_nonneg_right this.le ht0)
  have hre : 0 ≤ (e₁ : ℝ) * (M 1).re :=
    hsign Complex.reCLM 1 e₁ (by simp) fun z hz => (hT z hz).2.1
  have him : 0 ≤ (e₂ : ℝ) * (M Complex.I).im :=
    hsign Complex.imCLM Complex.I e₂ (by simp) fun z hz => (hT z hz).2.2
  have hM1 : (M 1).im = 0 := by
    have hzero : ∀ᶠ t : ℝ in 𝓝 0, (T (t • (1 : ℂ))).im = 0 := by
      have hlin : Continuous fun t : ℝ => t • (1 : ℂ) := by fun_prop
      filter_upwards [hlin.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (show (0 : ℝ) • (1 : ℂ) ∈ ball (0 : ℂ) r by simpa using hr))]
        with t ht
      have hm := (hT _ ht).1
      have hb := hc'.2.2 _ (hc'.1 ▸ (onUniv Ψ').map_source hm)
      rw [(onUniv Ψ').left_inv hm] at hb
      exact hb.1.1 ((hc.2.2 _ (ball_subset_ball hr1 ht)).1.2 (by simp))
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdir 1)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hdet2 : M.det = (M 1).re * (M Complex.I).im - (M Complex.I).re * (M 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [hdet2, hM1, mul_zero, sub_zero] at hMdet
  have he : e₁ * e₂ = 1 := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp at hre him ⊢ <;>
      nlinarith
  have h := apply_quadrantPoint_eq hf hc hc' hr h₁ h₂ hT
  simp only [alternatingSum, h]
  rw [alternate_quarterFlip h₁ h₂ fun j => f (quadrantPoint (onUniv Ψ') j), he, one_mul]

end CornerChart

end FloerAnalysis
