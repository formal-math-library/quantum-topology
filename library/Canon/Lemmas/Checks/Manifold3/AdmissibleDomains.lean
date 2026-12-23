/-
Admissible diagrams in terms of generators and domains.
-/
import Canon.Lemmas.Manifold3.CrossingChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Admissible diagrams in terms of generators and domains

Sarkar and Wang (p. 3) define admissibility with the generators of the Heegaard Floer complex: a
domain from the generator `x` to the generator `y` is a 2-chain `φ`, an integer for every region,
with `∂(∂φ|_α) = y - x`, and a diagram is admissible if for every generator `x` the only positive
domain from `x` to `x` that avoids the basepoints is zero.  `Manifold3.IsAdmissibleDiagram` speaks
of periodic domains instead, with a condition on the four quarters of every crossing chart.

This file writes down the 2-chains, the boundary of their `α`-part and the domains of the source
and shows that the two definitions agree for every diagram that has a generator; for a diagram
without generators the sentence of the source is empty and `Manifold3.IsAdmissibleDiagram` asks for
the same condition on the periodic domains.  On the way the condition at a crossing is seen not to
depend on the crossing chart.

## Main results

* `Checks.AdmissibleDomains.sum_eq_zero_of_isCrossingChart`: one crossing chart is enough.
* `Checks.AdmissibleDomains.isAdmissibleDiagram_iff`: the definition of the source.
-/

open Set Topology HeegaardFloer Manifold3

namespace Checks.AdmissibleDomains

variable {M : Type*} [TopologicalSpace M] {S A B : Set M}

/-! ### The quarters of two crossing charts -/

/-- On the quarters of the unit disc the product of the two coordinates is positive and negative
in turn. -/
theorem sign_of_mem_sector {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) :
    0 < (-1 : ℝ) ^ j.val * (z.re * z.im) := by
  obtain ⟨-, h1, h2⟩ := (mem_sector_iff j z).1 hz
  have h := mul_pos h1 h2
  have e : (j.val + 1) / 2 + j.val / 2 = j.val := by omega
  calc (0 : ℝ) < _ := h
    _ = (-1) ^ ((j.val + 1) / 2 + j.val / 2) * (z.re * z.im) := by rw [pow_add]; ring
    _ = _ := by rw [e]

/-- Close to a point of the axes other than the origin there are points with both signs of the
product of the coordinates. -/
theorem exists_mul_neg {w : ℂ} (hw : w ≠ 0) (h : w.re * w.im = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u ∈ Metric.ball w ρ, ∃ v ∈ Metric.ball w ρ, (u.re * u.im) * (v.re * v.im) < 0 := by
  have hn : ∀ v : ℂ, ‖v‖ = ρ / 2 → w + v ∈ Metric.ball w ρ := fun v hv => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
    linarith
  rcases mul_eq_zero.1 h with h0 | h0
  · have h1 : w.im ≠ 0 := fun h1 => hw (Complex.ext h0 h1)
    refine ⟨_, hn ((ρ / 2 : ℝ) : ℂ) ?_, _, hn (-((ρ / 2 : ℝ) : ℂ)) ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, h0]
      have := pow_pos hρ 2
      have := sq_pos_of_ne_zero h1
      have h2 : 0 < ρ ^ 2 * w.im ^ 2 := by positivity
      nlinarith
  · have h1 : w.re ≠ 0 := fun h1 => hw (Complex.ext h1 h0)
    refine ⟨_, hn (((ρ / 2 : ℝ) : ℂ) * Complex.I) ?_, _,
      hn (-(((ρ / 2 : ℝ) : ℂ) * Complex.I)) ?_, ?_⟩
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    · simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, h0]
      have h2 : 0 < ρ ^ 2 * w.re ^ 2 := by positivity
      nlinarith

/-- The quarters of two crossing charts at one point correspond by a bijection that keeps or
reverses the signs which alternate around the point. -/
theorem exists_quarter_bijection {p : M} {c c' : OpenPartialHomeomorph S ℂ}
    (hc : IsCrossingChart S A B p c) (hc' : IsCrossingChart S A B p c') :
    ∃ (σ : ZMod 4 → ZMod 4) (ε : ℤ), Function.Bijective σ ∧
      (∀ j, (cornerSet c j ∩ cornerSet c' (σ j)).Nonempty) ∧
      ∀ j, (-1 : ℤ) ^ (σ j).val = ε * (-1) ^ j.val := by
  -- the change of charts near the origin
  let τ := c.symm.trans c'
  have hpp : c.symm 0 = c'.symm 0 := Subtype.ext (hc.2.1.trans hc'.2.1.symm)
  have h0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have h0' : (0 : ℂ) ∈ c'.target := by rw [hc'.1]; simp
  have hτ0 : (0 : ℂ) ∈ τ.source := ⟨h0, by
    show c.symm 0 ∈ c'.source
    rw [hpp]
    exact c'.map_target h0'⟩
  have hτz : τ 0 = 0 := by
    show c' (c.symm 0) = 0
    rw [hpp, c'.right_inv h0']
  have hball : ∀ z ∈ τ.source, z ∈ Metric.ball (0 : ℂ) 1 ∧ τ z ∈ Metric.ball (0 : ℂ) 1 :=
    fun z hz => ⟨hc.1 ▸ hz.1, hc'.1 ▸ c'.map_source hz.2⟩
  have hsymm : ∀ z ∈ τ.source, c'.symm (τ z) = c.symm z := fun z hz => c'.left_inv hz.2
  have him : ∀ z ∈ τ.source, ((τ z).im = 0 ↔ z.im = 0) := fun z hz => by
    rw [← (hc'.2.2 _ (hball z hz).2).1, hsymm z hz, (hc.2.2 z (hball z hz).1).1]
  have hre : ∀ z ∈ τ.source, ((τ z).re = 0 ↔ z.re = 0) := fun z hz => by
    rw [← (hc'.2.2 _ (hball z hz).2).2, hsymm z hz, (hc.2.2 z (hball z hz).1).2]
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 τ.open_source 0 hτ0
  have hopen : ∀ z ∈ τ.source, ∀ s > 0, ∃ ρ > 0, ∀ w ∈ Metric.ball (τ z) ρ,
      ∃ z' ∈ Metric.ball z s ∩ τ.source, τ z' = w := by
    intro z hz s hs
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (τ.isOpen_image_of_subset_source
      (Metric.isOpen_ball.inter τ.open_source) inter_subset_right) (τ z)
      ⟨z, ⟨Metric.mem_ball_self hs, hz⟩, rfl⟩
    exact ⟨ρ, hρ, fun w hw => h hw⟩
  -- a small quarter goes into one quarter
  have hσ : ∀ j : ZMod 4, ∃ k, ∀ z ∈ sector j ∩ Metric.ball 0 r, τ z ∈ sector k := by
    intro j
    obtain ⟨z₀, hz₀⟩ := exists_mem_sector_inter_ball j hr
    have hre' : ∀ z ∈ sector j ∩ Metric.ball 0 r, (τ z).re ≠ 0 := fun z hz => by
      rw [ne_eq, hre _ (hrs hz.2)]
      exact re_ne_zero_of_mem_sector hz.1
    have him' : ∀ z ∈ sector j ∩ Metric.ball 0 r, (τ z).im ≠ 0 := fun z hz => by
      rw [ne_eq, him _ (hrs hz.2)]
      exact im_ne_zero_of_mem_sector hz.1
    obtain ⟨k, hk⟩ := exists_mem_sector (mem_ball_zero_iff.1 (hball z₀ (hrs hz₀.2)).2)
      (hre' z₀ hz₀) (him' z₀ hz₀)
    refine ⟨k, fun z hz => subset_sector_of_isPreconnected
      (G := τ '' (sector j ∩ Metric.ball 0 r)) ?_ ?_ ?_ ?_ ⟨z₀, hz₀, rfl⟩ hk ⟨z, hz, rfl⟩⟩
    · exact ((convex_sector j).inter (convex_ball 0 r)).isPreconnected.image _
        (τ.continuousOn.mono fun z hz => hrs hz.2)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hball z (hrs hz.2)).2
    · rintro _ ⟨z, hz, rfl⟩
      exact hre' z hz
    · rintro _ ⟨z, hz, rfl⟩
      exact him' z hz
  choose σ hσ using hσ
  have hsurj : Function.Surjective σ := by
    intro k
    obtain ⟨ρ, hρ, h⟩ := hopen 0 hτ0 r hr
    rw [hτz] at h
    obtain ⟨w, hw⟩ := exists_mem_sector_inter_ball k hρ
    obtain ⟨z, hz, rfl⟩ := h w hw.2
    obtain ⟨j, hj⟩ := exists_mem_sector (mem_ball_zero_iff.1 (hball z hz.2).1)
      (fun h => re_ne_zero_of_mem_sector hw.1 ((hre z hz.2).2 h))
      (fun h => im_ne_zero_of_mem_sector hw.1 ((him z hz.2).2 h))
    exact ⟨j, sector_eq_of_mem (hσ j z ⟨hj, hz.1⟩) hw.1⟩
  -- two quarters on the two sides of a half axis go to quarters of opposite signs
  have hflip : ∀ (a b : ZMod 4) (z₀ : ℂ), z₀ ≠ 0 → z₀.re * z₀.im = 0 → ‖z₀‖ = r / 2 →
      (∀ z ∈ Metric.ball z₀ (r / 2), ‖z‖ < 1 → z.re ≠ 0 → z.im ≠ 0 → z ∈ sector a ∨ z ∈ sector b) →
      (-1 : ℤ) ^ (σ a).val = -(-1) ^ (σ b).val := by
    intro a b z₀ hz₀ hax hn hab
    have hz₀s : z₀ ∈ τ.source := hrs (mem_ball_zero_iff.2 (by rw [hn]; linarith))
    obtain ⟨ρ, hρ, hopen'⟩ := hopen z₀ hz₀s (r / 2) (by linarith)
    obtain ⟨_, hu, _, hv, huv⟩ := exists_mul_neg (w := τ z₀)
      (fun h => hz₀ (τ.injOn hz₀s hτ0 (h.trans hτz.symm)))
      (by rw [mul_eq_zero, hre z₀ hz₀s, him z₀ hz₀s, ← mul_eq_zero, hax]) hρ
    obtain ⟨u, ⟨hur, hus⟩, rfl⟩ := hopen' _ hu
    obtain ⟨v, ⟨hvr, hvs⟩, rfl⟩ := hopen' _ hv
    have key : ∀ z ∈ Metric.ball z₀ (r / 2), z ∈ τ.source → (τ z).re * (τ z).im ≠ 0 →
        τ z ∈ sector (σ a) ∨ τ z ∈ sector (σ b) := by
      intro z hz hzs hne
      have hzr : z ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff]
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
          _ < r / 2 + r / 2 := by
            rw [hn]
            exact add_lt_add_right (mem_ball_iff_norm.1 hz) _
          _ = r := by ring
      exact (hab z hz (mem_ball_zero_iff.1 (hball z hzs).1)
        (fun h => hne (by rw [(hre z hzs).2 h, zero_mul]))
        (fun h => hne (by rw [(him z hzs).2 h, mul_zero]))).imp
          (fun h => hσ a z ⟨h, hzr⟩) fun h => hσ b z ⟨h, hzr⟩
    have hu0 : (τ u).re * (τ u).im ≠ 0 := fun h => by rw [h, zero_mul] at huv; exact huv.false
    have hv0 : (τ v).re * (τ v).im ≠ 0 := fun h => by rw [h, mul_zero] at huv; exact huv.false
    have hval : ∀ n : ℕ, ((-1 : ℝ) ^ n = 1 ∧ (-1 : ℤ) ^ n = 1) ∨
        ((-1 : ℝ) ^ n = -1 ∧ (-1 : ℤ) ^ n = -1) := fun n => by
      rcases Nat.even_or_odd n with h | h
      · exact Or.inl ⟨h.neg_one_pow, h.neg_one_pow⟩
      · exact Or.inr ⟨h.neg_one_pow, h.neg_one_pow⟩
    rcases key u hur hus hu0 with h1 | h1 <;> rcases key v hvr hvs hv0 with h2 | h2 <;>
      have h1 := sign_of_mem_sector h1 <;> have h2 := sign_of_mem_sector h2 <;>
      rcases hval (σ a).val with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases hval (σ b).val with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
      simp only [ha, ha', hb, hb'] at h1 h2 ⊢ <;> nlinarith
  have hI : ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ = r / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hne : ∀ z : ℂ, ‖z‖ = r / 2 → z ≠ 0 := fun z hz h => by
    rw [h, norm_zero] at hz
    linarith
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have h01 := hflip 0 1 (((r / 2 : ℝ) : ℂ) * Complex.I) (hne _ hI) (by simp) hI
    fun z hz hz1 hr' hi' => by
      have h := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
      have h2 : 0 < z.im := by
        simp at h
        linarith [(abs_lt.1 h).1]
      rcases lt_or_gt_of_ne hr' with h3 | h3
      · exact Or.inr ((mem_sector_iff 1 z).2 ⟨hz1, by simpa [v1] using h3, by simpa [v1] using h2⟩)
      · exact Or.inl ((mem_sector_iff 0 z).2 ⟨hz1, by simpa using h3, by simpa using h2⟩)
  have hR : ‖-((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h12 := hflip 1 2 (-((r / 2 : ℝ) : ℂ)) (hne _ hR) (by simp) hR
    fun z hz hz1 hr' hi' => by
      have h := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
      have h2 : z.re < 0 := by
        simp at h
        linarith [(abs_lt.1 h).2]
      rcases lt_or_gt_of_ne hi' with h3 | h3
      · exact Or.inr ((mem_sector_iff 2 z).2 ⟨hz1, by simpa [v2] using h2, by simpa [v2] using h3⟩)
      · exact Or.inl ((mem_sector_iff 1 z).2 ⟨hz1, by simpa [v1] using h2, by simpa [v1] using h3⟩)
  have hI' : ‖-(((r / 2 : ℝ) : ℂ) * Complex.I)‖ = r / 2 := by rw [norm_neg, hI]
  have h23 := hflip 2 3 (-(((r / 2 : ℝ) : ℂ) * Complex.I)) (hne _ hI') (by simp) hI'
    fun z hz hz1 hr' hi' => by
      have h := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
      have h2 : z.im < 0 := by
        simp at h
        linarith [(abs_lt.1 h).2]
      rcases lt_or_gt_of_ne hr' with h3 | h3
      · exact Or.inl ((mem_sector_iff 2 z).2 ⟨hz1, by simpa [v2] using h3, by simpa [v2] using h2⟩)
      · exact Or.inr ((mem_sector_iff 3 z).2 ⟨hz1, by simpa [v3] using h3, by simpa [v3] using h2⟩)
  refine ⟨σ, (-1) ^ (σ 0).val, ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, fun j => ?_,
    fun j => ?_⟩
  · obtain ⟨z, hz⟩ := exists_mem_sector_inter_ball j hr
    exact ⟨c.symm z, ⟨z, hz.1, rfl⟩, τ z, hσ j z hz, congrArg Subtype.val (hsymm z (hrs hz.2))⟩
  · rcases quarter_cases j with rfl | rfl | rfl | rfl
    · simp
    · rw [h01, v1]
      ring
    · rw [h01, h12, v2]
      ring
    · rw [h01, h12, h23, v3]
      ring

/-- **One crossing chart is enough.**  If a function that is constant on the regions has
alternating sum zero over the quarters of one crossing chart at `p`, it has so for every crossing
chart at `p`. -/
theorem sum_eq_zero_of_isCrossingChart {φ : M → ℤ}
    (hφ : ∀ x ∈ S \ (A ∪ B), ∀ y ∈ connectedComponentIn (S \ (A ∪ B)) x, φ y = φ x) {p : M}
    {c c' : OpenPartialHomeomorph S ℂ} (hc : IsCrossingChart S A B p c)
    (hc' : IsCrossingChart S A B p c') {q q' : ZMod 4 → M} (hq : ∀ j, q j ∈ cornerSet c j)
    (hq' : ∀ j, q' j ∈ cornerSet c' j) (h : ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0) :
    ∑ j : ZMod 4, (-1) ^ j.val * φ (q' j) = 0 := by
  obtain ⟨σ, ε, hσ, hne, hε⟩ := exists_quarter_bijection hc hc'
  have hconst : ∀ {d : OpenPartialHomeomorph S ℂ}, IsCrossingChart S A B p d → ∀ {j : ZMod 4},
      ∀ x ∈ cornerSet d j, ∀ y ∈ cornerSet d j, φ y = φ x := fun hd j x hx y hy =>
    hφ x (hd.cornerSet_subset j hx) y ((hd.isPreconnected_cornerSet j).subset_connectedComponentIn
      hx (hd.cornerSet_subset j) hy)
  have hqq : ∀ j, φ (q' (σ j)) = φ (q j) := fun j => by
    obtain ⟨x, hx, hx'⟩ := hne j
    rw [hconst hc' x hx' _ (hq' (σ j)), hconst hc _ (hq j) x hx]
  rw [← (Equiv.ofBijective σ hσ).sum_comp]
  calc ∑ j, (-1) ^ (σ j).val * φ (q' (σ j)) = ε * ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hε, hqq, mul_assoc]
    _ = 0 := by rw [h, mul_zero]

/-! ### The domains of the source -/

/-- The regions: the connected components of the surface without the circles. -/
def Region (S A B : Set M) : Type _ :=
  {R : Set M // ∃ y ∈ S \ (A ∪ B), R = connectedComponentIn (S \ (A ∪ B)) y}

open Classical in
/-- The coefficient of a 2-chain at the point `p`, that of the region containing `p`. -/
noncomputable def coefficient (φ : Region S A B → ℤ) (p : M) : ℤ :=
  if h : p ∈ S \ (A ∪ B) then φ ⟨connectedComponentIn (S \ (A ∪ B)) p, p, h, rfl⟩ else 0

/-- The coefficient in `∂φ|_α` of the arc of a lower circle that runs in the crossing chart `c`
from left to right along the real axis through `x`: the coefficient of the region above the arc
minus that of the region below it. -/
noncomputable def arcCoefficient (φ : Region S A B → ℤ) (c : OpenPartialHomeomorph S ℂ)
    (x : ℝ) : ℤ :=
  coefficient φ (c.symm ⟨x, 1 / 2⟩) - coefficient φ (c.symm ⟨x, -1 / 2⟩)

open Classical in
/-- The 2-chain `φ` is a domain from `x` to `y`, that is, `∂(∂φ|_α) = y - x`.  In the crossing
chart `c p` one arc of a lower circle arrives at the crossing `p` from the left and the next one
leaves it to the right. -/
def IsDomain (c : M → OpenPartialHomeomorph S ℂ) (x y : Finset M) (φ : Region S A B → ℤ) : Prop :=
  ∀ p ∈ A ∩ B, arcCoefficient φ (c p) (-1 / 2) - arcCoefficient φ (c p) (1 / 2) =
    (if p ∈ y then 1 else 0) - if p ∈ x then 1 else 0

/-- A generator: as many points as there are lower circles, such that every lower circle and every
upper circle contains one of them. -/
def IsGenerator {n : ℕ} (α β : Fin n → Circle → M) (x : Finset M) : Prop :=
  x.card = n ∧ (∀ i, ∃ p ∈ x, p ∈ range (α i)) ∧ ∀ j, ∃ p ∈ x, p ∈ range (β j)

/-- One point in each quarter of the unit disc. -/
noncomputable def quarterPoint (j : ZMod 4) : ℂ :=
  ![⟨1 / 2, 1 / 2⟩, ⟨-1 / 2, 1 / 2⟩, ⟨-1 / 2, -1 / 2⟩, ⟨1 / 2, -1 / 2⟩] j

/-- The points `quarterPoint j` lie in the quarters. -/
theorem quarterPoint_mem (j : ZMod 4) : quarterPoint j ∈ sector j := by
  have hn : ∀ a b : ℝ, a ^ 2 = 1 / 4 → b ^ 2 = 1 / 4 → ‖(⟨a, b⟩ : ℂ)‖ < 1 := by
    intro a b ha hb
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_lt' (by norm_num)]
    nlinarith
  rw [mem_sector_iff]
  fin_cases j <;> refine ⟨hn _ _ (by norm_num) (by norm_num), ?_, ?_⟩ <;>
    norm_num [quarterPoint, ZMod.val]

/-- The end points of `∂φ|_α` at a crossing, read in the four quarters. -/
theorem arcCoefficient_sub (φ : Region S A B → ℤ) (c : OpenPartialHomeomorph S ℂ) :
    arcCoefficient φ c (-1 / 2) - arcCoefficient φ c (1 / 2) =
      -∑ j : ZMod 4, (-1) ^ j.val * coefficient φ (c.symm (quarterPoint j)) := by
  have h4 : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  rw [h4, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  show coefficient φ (c.symm (quarterPoint 1)) - coefficient φ (c.symm (quarterPoint 2)) -
    (coefficient φ (c.symm (quarterPoint 0)) - coefficient φ (c.symm (quarterPoint 3))) = _
  ring

/-- The coefficient is the same at all points of a region. -/
theorem coefficient_eq (φ : Region S A B → ℤ) {x y : M} (hx : x ∈ S \ (A ∪ B))
    (hy : y ∈ connectedComponentIn (S \ (A ∪ B)) x) : coefficient φ y = coefficient φ x := by
  rw [coefficient, coefficient, dif_pos hx, dif_pos (connectedComponentIn_subset _ _ hy)]
  exact congrArg φ (Subtype.ext (connectedComponentIn_eq hy).symm)

/-- **Admissibility in the words of the source.**  Let `c` choose a positively oriented crossing
chart at every crossing of a diagram that has a generator.  The diagram is admissible exactly when
for every generator `x` every positive domain from `x` to `x` that avoids the basepoints is zero. -/
theorem isAdmissibleDiagram_iff {n : ℕ} {α β : Fin n → Circle → M} {b : Set M}
    {c : M → OpenPartialHomeomorph S ℂ} (hc : ∀ p ∈ circleSet α ∩ circleSet β,
      IsCrossingChart S (circleSet α) (circleSet β) p (c p)) (hgen : ∃ x, IsGenerator α β x) :
    IsAdmissibleDiagram S α β b ↔
      ∀ x, IsGenerator α β x → ∀ φ : Region S (circleSet α) (circleSet β) → ℤ,
        IsDomain c x x φ → (∀ w ∈ b, coefficient φ w = 0) →
          (∀ p ∈ S \ (circleSet α ∪ circleSet β), 0 ≤ coefficient φ p) → φ = 0 := by
  constructor
  · intro h x _ φ hφ hb hpos
    have hper : IsPeriodicDomain S (circleSet α) (circleSet β) b (coefficient φ) := by
      refine ⟨fun x hx y hy => coefficient_eq φ hx hy, hb, fun p hp c' hc' q hq => ?_⟩
      refine sum_eq_zero_of_isCrossingChart (fun x hx y hy => coefficient_eq φ hx hy) (hc p hp) hc'
        (q := fun j => (c p).symm (quarterPoint j)) (fun j => ⟨_, quarterPoint_mem j, rfl⟩) hq ?_
      have h1 := hφ p hp
      rw [arcCoefficient_sub, sub_self, neg_eq_zero] at h1
      exact h1
    funext ⟨R, y, hy, hR⟩
    subst hR
    have h1 := h _ hper hpos y hy
    rwa [coefficient, dif_pos hy] at h1
  · intro h f hf hpos y hy
    obtain ⟨x, hx⟩ := hgen
    let φ : Region S (circleSet α) (circleSet β) → ℤ := fun R => f R.2.choose
    have hφ : ∀ p ∈ S \ (circleSet α ∪ circleSet β), coefficient φ p = f p := fun p hp => by
      rw [coefficient, dif_pos hp]
      have hR : ∃ y ∈ S \ (circleSet α ∪ circleSet β),
          connectedComponentIn (S \ (circleSet α ∪ circleSet β)) p =
            connectedComponentIn (S \ (circleSet α ∪ circleSet β)) y := ⟨p, hp, rfl⟩
      exact (hf.1 _ hR.choose_spec.1 p (hR.choose_spec.2 ▸ mem_connectedComponentIn hp)).symm
    have h0 : φ = 0 := by
      refine h x hx φ (fun p hp => ?_) (fun w hw => ?_) fun p hp => (hφ p hp).symm ▸ hpos p hp
      · rw [arcCoefficient_sub, sub_self, neg_eq_zero]
        have h1 := hf.2.2 p hp _ (hc p hp) (fun j => (c p).symm (quarterPoint j))
          fun j => ⟨_, quarterPoint_mem j, rfl⟩
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ _ ((hc p hp).cornerSet_subset j ⟨_, quarterPoint_mem j, rfl⟩)]
      · by_cases hw' : w ∈ S \ (circleSet α ∪ circleSet β)
        · rw [hφ w hw', hf.2.1 w hw]
        · exact dif_neg hw'
    rw [← hφ y hy, h0, coefficient, dif_pos hy]
    rfl

end Checks.AdmissibleDomains
