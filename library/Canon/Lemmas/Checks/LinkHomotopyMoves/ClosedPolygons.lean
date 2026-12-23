/-
Closed polygonal curves, and displacements of them.
-/
import Canon.Knot.OrderedLinkAmbient
import Canon.Lemmas.Checks.LinkHomotopyMoves.SmallIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Families of closed polygons

A family of closed curves of period `2π` is polygonal if each curve runs along a straight ray to
either side of every parameter.  If such curves are disjoint and without double points, then every
polygonal displacement changes slowly along them.  So a straight motion through polygonal links is
an ambient isotopy.

## Main definitions and results

* `Checks.LinkHomotopyMoves.ArePolygons`, `Checks.LinkHomotopyMoves.AreDisjointCircles`
* `Checks.LinkHomotopyMoves.ArePolygons.exists_norm_sub_le`: displacements change slowly.
-/

open Set Filter Real
open scoped Topology NNReal

namespace Checks.LinkHomotopyMoves

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The curves have period `2π` and run, near every parameter, along a straight ray to either
side. -/
structure ArePolygons (γ : ι → ℝ → E) : Prop where
  periodic : ∀ i, Function.Periodic (γ i) (2 * π)
  rays : ∀ i θ, ∃ a b : E, ∀ᶠ s in 𝓝[≥] (0 : ℝ),
    γ i (θ + s) = γ i θ + s • a ∧ γ i (θ - s) = γ i θ + s • b

/-- The curves of period `2π` are disjoint and have no double points. -/
def AreDisjointCircles {M : Type*} (γ : ι → ℝ → M) : Prop :=
  ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)

/-- Numbers that differ by a multiple of the period, but by less than the period, are equal. -/
theorem eq_of_sub_eq_int_mul {s t : ℝ} {k : ℤ} (h : s - t = k * (2 * π)) (hst : |s - t| < 2 * π) :
    s = t := by
  rw [h, abs_mul, abs_of_pos Real.two_pi_pos] at hst
  have h1 : |(k : ℝ)| < 1 := by
    by_contra h1
    nlinarith [Real.two_pi_pos]
  have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [this, Int.cast_zero, zero_mul] at h
  linarith

/-- Every parameter is one of the first period up to a multiple of the period. -/
theorem exists_mem_period (x : ℝ) : ∃ y ∈ Icc (0 : ℝ) (2 * π), ∃ k : ℤ, x = y + k * (2 * π) := by
  have hpi := Real.two_pi_pos
  refine ⟨Int.fract (x / (2 * π)) * (2 * π), ⟨by positivity,
    mul_le_of_le_one_left hpi.le (Int.fract_lt_one _).le⟩, ⌊x / (2 * π)⌋, ?_⟩
  rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hpi.ne']

/-- A link has no double points near a parameter. -/
theorem AreDisjointCircles.exists_injective {M : Type*} {γ : ι → ℝ → M}
    (hs : AreDisjointCircles γ) (i : ι) (θ : ℝ) :
    ∃ ε > 0, ∀ s t, |s - θ| < ε → |t - θ| < ε → γ i s = γ i t → s = t := by
  refine ⟨π, Real.pi_pos, fun s t h h' e => ?_⟩
  obtain ⟨k, hk⟩ := (hs i i s t e).2
  refine eq_of_sub_eq_int_mul hk ?_
  rw [abs_lt] at *
  exact ⟨by linarith, by linarith⟩

/-- A property of small nonnegative numbers holds up to some positive bound. -/
theorem exists_forall_of_eventually {p : ℝ → Prop} (h : ∀ᶠ s in 𝓝[≥] (0 : ℝ), p s) :
    ∃ ε > 0, ∀ s, 0 ≤ s → s < ε → p s := by
  obtain ⟨ε, hε, h⟩ := (mem_nhdsGE_iff_exists_Ico_subset (a := (0 : ℝ))).1 h
  exact ⟨ε, hε, fun s h0 h1 => h ⟨h0, h1⟩⟩

namespace ArePolygons

variable {γ γ' : ι → ℝ → E}

/-- Polygonal curves are continuous. -/
theorem continuous (hγ : ArePolygons γ) (i : ι) : Continuous (γ i) := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  obtain ⟨a, b, h⟩ := hγ.rays i θ
  obtain ⟨ε, hε, h⟩ := exists_forall_of_eventually h
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨C, hC, ha, hb⟩ : ∃ C > 0, ‖a‖ ≤ C ∧ ‖b‖ ≤ C :=
    ⟨‖a‖ + ‖b‖ + 1, by positivity, by linarith [norm_nonneg b], by linarith [norm_nonneg a]⟩
  refine ⟨min ε (δ / C), by positivity, fun {t} ht => ?_⟩
  rw [Real.dist_eq] at ht
  have h1 := ht.trans_le (min_le_left _ _)
  have h2 := (lt_div_iff₀ hC).1 (ht.trans_le (min_le_right _ _))
  rcases le_total θ t with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle)] at h1 h2
    have := (h (t - θ) (sub_nonneg.2 hle) h1).1
    rw [add_sub_cancel] at this
    rw [this, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 hle)]
    exact (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hle)).trans_lt h2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at h1 h2
    have := (h (θ - t) (sub_nonneg.2 hle) h1).2
    rw [sub_sub_cancel] at this
    rw [this, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 hle)]
    exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hle)).trans_lt h2

/-- Sums of polygonal curves are polygonal. -/
theorem add (hγ : ArePolygons γ) (hγ' : ArePolygons γ') :
    ArePolygons fun i θ => γ i θ + γ' i θ where
  periodic i θ := by simp only [hγ.periodic i θ, hγ'.periodic i θ]
  rays i θ := by
    obtain ⟨a, b, h⟩ := hγ.rays i θ
    obtain ⟨a', b', h'⟩ := hγ'.rays i θ
    refine ⟨a + a', b + b', ?_⟩
    filter_upwards [h, h'] with s h h'
    constructor
    · rw [h.1, h'.1]; module
    · rw [h.2, h'.2]; module

/-- A linear map carries polygonal curves to polygonal curves. -/
theorem map (hγ : ArePolygons γ) (A : E →ₗ[ℝ] F) : ArePolygons fun i θ => A (γ i θ) where
  periodic i θ := by simp only [hγ.periodic i θ]
  rays i θ := by
    obtain ⟨a, b, h⟩ := hγ.rays i θ
    refine ⟨A a, A b, ?_⟩
    filter_upwards [h] with s h
    constructor
    · rw [h.1, map_add, map_smul]
    · rw [h.2, map_add, map_smul]

/-- Multiples of polygonal curves are polygonal. -/
theorem smul (hγ : ArePolygons γ) (c : ℝ) : ArePolygons fun i θ => c • γ i θ :=
  hγ.map (c • LinearMap.id)

/-- Differences of polygonal curves are polygonal. -/
theorem sub (hγ : ArePolygons γ) (hγ' : ArePolygons γ') :
    ArePolygons fun i θ => γ i θ - γ' i θ := by
  simpa [sub_eq_add_neg] using hγ.add (hγ'.smul (-1))

/-- Near a parameter where a polygonal curve has no double points, every polygonal displacement
changes slowly along it. -/
theorem exists_local_bound (hγ : ArePolygons γ) {G : ι → ℝ → F} (hG : ArePolygons G) {i : ι} {θ : ℝ}
    (hs : ∃ ε > 0, ∀ s t, |s - θ| < ε → |t - θ| < ε → γ i s = γ i t → s = t) :
    ∃ C, 0 ≤ C ∧ ∃ ε > 0, ∀ s t, |s - θ| < ε → |t - θ| < ε →
      ‖G i s - G i t‖ ≤ C * ‖γ i s - γ i t‖ := by
  obtain ⟨ε₀, hε₀, hs⟩ := hs
  obtain ⟨a, b, h⟩ := hγ.rays i θ
  obtain ⟨A, B, h'⟩ := hG.rays i θ
  obtain ⟨ε, hε, h⟩ := exists_forall_of_eventually (h.and h')
  -- the two rays make an angle
  obtain ⟨η, hη, hηε, hηs⟩ : ∃ η > 0, η < ε ∧ η < ε₀ :=
    ⟨min ε ε₀ / 2, by positivity, by linarith [min_le_left ε ε₀, lt_min hε hε₀],
      by linarith [min_le_right ε ε₀, lt_min hε hε₀]⟩
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • a - u • b ≠ 0 := fun u hu h0 => by
    have g1 : 0 ≤ η * (1 - u) := mul_nonneg hη.le (by linarith [hu.2])
    have g2 : 0 ≤ η * u := mul_nonneg hη.le hu.1
    have h1 := (h (η * (1 - u)) g1 (by linarith)).1.1
    have h2 := (h (η * u) g2 (by linarith)).1.2
    have := hs (θ + η * (1 - u)) (θ - η * u)
      (by rw [add_sub_cancel_left, abs_of_nonneg g1]; linarith)
      (by rw [abs_sub_comm, sub_sub_cancel, abs_of_nonneg g2]; linarith)
      (by rw [h1, h2, mul_smul, mul_smul, sub_eq_zero.1 h0])
    linarith
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) (f := fun u : ℝ => ‖(1 - u) • a - u • b‖) (by fun_prop)
  obtain ⟨c, hc, hcmin⟩ : ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) 1, c ≤ ‖(1 - u) • a - u • b‖ :=
    ⟨_, norm_pos_iff.2 (hne u₀ hu₀), fun u hu => hmin hu⟩
  have hangle : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → c * (p + q) ≤ ‖p • a - q • b‖ := fun p q hp hq => by
    rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · have := hcmin (q / (p + q)) ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
      have e : p • a - q • b = (p + q) • ((1 - q / (p + q)) • a - (q / (p + q)) • b) := by
        rw [smul_sub, smul_smul, smul_smul]
        congr 2 <;> field_simp
        ring
      rw [e, norm_smul, Real.norm_of_nonneg h0.le, mul_comm]
      exact mul_le_mul_of_nonneg_left this h0.le
  have ha : c ≤ ‖a‖ := by simpa using hangle 1 0 zero_le_one le_rfl
  have hb : c ≤ ‖b‖ := by simpa using hangle 0 1 le_rfl zero_le_one
  refine ⟨(‖A‖ + ‖B‖) / c, by positivity, ε, hε, fun s t hs ht => ?_⟩
  have hA := norm_nonneg A
  have hB := norm_nonneg B
  -- the value at a parameter to the right or to the left
  have hright : ∀ s, θ ≤ s → |s - θ| < ε →
      γ i s = γ i θ + (s - θ) • a ∧ G i s = G i θ + (s - θ) • A := fun s hle hs => by
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at hs
    have := h (s - θ) (sub_nonneg.2 hle) hs
    rw [add_sub_cancel] at this
    exact ⟨this.1.1, this.2.1⟩
  have hleft : ∀ s, s ≤ θ → |s - θ| < ε →
      γ i s = γ i θ + (θ - s) • b ∧ G i s = G i θ + (θ - s) • B := fun s hle hs => by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hs
    have := h (θ - s) (sub_nonneg.2 hle) hs
    rw [sub_sub_cancel] at this
    exact ⟨this.1.2, this.2.2⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have hmix : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      ‖p • A - q • B‖ * c ≤ (‖A‖ + ‖B‖) * ‖p • a - q • b‖ := fun p q hp hq => by
    have h1 : ‖p • A - q • B‖ ≤ (‖A‖ + ‖B‖) * (p + q) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
      nlinarith
    calc ‖p • A - q • B‖ * c ≤ (‖A‖ + ‖B‖) * (p + q) * c := mul_le_mul_of_nonneg_right h1 hc.le
      _ = (‖A‖ + ‖B‖) * (c * (p + q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hangle p q hp hq) (by positivity)
  rcases le_total θ s with h1 | h1 <;> rcases le_total θ t with h2 | h2
  · rw [(hright s h1 hs).1, (hright s h1 hs).2, (hright t h2 ht).1, (hright t h2 ht).2,
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul, norm_smul,
      norm_smul]
    have := norm_nonneg (s - θ - (t - θ))
    nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg this hA), mul_nonneg this hB,
      mul_nonneg (mul_nonneg this hB) (norm_nonneg a)]
  · rw [(hright s h1 hs).1, (hright s h1 hs).2, (hleft t h2 ht).1, (hleft t h2 ht).2,
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    exact hmix _ _ (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  · rw [(hleft s h1 hs).1, (hleft s h1 hs).2, (hright t h2 ht).1, (hright t h2 ht).2,
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, norm_sub_rev, norm_sub_rev (_ • b)]
    exact hmix _ _ (sub_nonneg.2 h2) (sub_nonneg.2 h1)
  · rw [(hleft s h1 hs).1, (hleft s h1 hs).2, (hleft t h2 ht).1, (hleft t h2 ht).2,
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul, norm_smul,
      norm_smul]
    have := norm_nonneg (θ - s - (θ - t))
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg this hB), mul_nonneg this hA,
      mul_nonneg (mul_nonneg this hA) (norm_nonneg b)]

/-- **Polygonal displacements change slowly.**  Along a polygonal link, every polygonal
displacement has a Lipschitz constant with respect to the distance in space. -/
theorem exists_norm_sub_le [Finite ι] (hγ : ArePolygons γ) (hs : AreDisjointCircles γ)
    {G : ι → ℝ → F} (hG : ArePolygons G) :
    ∃ C, 0 ≤ C ∧ ∀ i j s t, ‖G i s - G j t‖ ≤ C * ‖γ i s - γ j t‖ := by
  have hpair : ∀ i j, ∃ C, 0 ≤ C ∧ ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
      ‖G i p.1 - G j p.2‖ ≤ C * ‖γ i p.1 - γ j p.2‖ := fun i j => by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun S => ∃ C, 0 ≤ C ∧ ∀ p ∈ S, ‖G i p.1 - G j p.2‖ ≤ C * ‖γ i p.1 - γ j p.2‖)
      ⟨0, le_rfl, fun p hp => hp.elim⟩
      (fun S T hST ⟨C, hC, h⟩ => ⟨C, hC, fun p hp => h p (hST hp)⟩)
      (fun S T ⟨C, hC, h⟩ ⟨C', hC', h'⟩ => ⟨C + C', add_nonneg hC hC', fun p hp => ?_⟩)
      (fun p hp => ?_)
    · have hn := norm_nonneg (γ i p.1 - γ j p.2)
      rcases hp with hp | hp
      · exact (h p hp).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
      · exact (h' p hp).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
    · by_cases he : γ i p.1 = γ j p.2
      · obtain ⟨rfl, k, hk⟩ := hs i j _ _ he
        obtain ⟨C, hC, ε, hε, h⟩ := exists_local_bound hγ hG (hs.exists_injective i p.1)
        refine ⟨{q | |q.1 - p.1| < ε ∧ |q.2 + k * (2 * π) - p.1| < ε},
          mem_nhdsWithin_of_mem_nhds ?_, C, hC, fun q hq => ?_⟩
        · have o1 : IsOpen {q : ℝ × ℝ | |q.1 - p.1| < ε} := isOpen_lt (by fun_prop) (by fun_prop)
          have o2 : IsOpen {q : ℝ × ℝ | |q.2 + k * (2 * π) - p.1| < ε} :=
            isOpen_lt (by fun_prop) (by fun_prop)
          have : p.2 + k * (2 * π) - p.1 = 0 := by linarith
          exact (o1.inter o2).mem_nhds (by simpa [this] using hε)
        · have := h _ _ hq.1 hq.2
          rwa [(hG.periodic i).int_mul k q.2, (hγ.periodic i).int_mul k q.2] at this
      · have hd : 0 < ‖γ i p.1 - γ j p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 he)
        have c1 := hγ.continuous i
        have c2 := hγ.continuous j
        have c3 := hG.continuous i
        have c4 := hG.continuous j
        refine ⟨{q | ‖γ i p.1 - γ j p.2‖ / 2 < ‖γ i q.1 - γ j q.2‖ ∧
            ‖G i q.1 - G j q.2‖ < ‖G i p.1 - G j p.2‖ + 1},
          mem_nhdsWithin_of_mem_nhds ?_,
          (‖G i p.1 - G j p.2‖ + 1) / (‖γ i p.1 - γ j p.2‖ / 2), by positivity, fun q hq => ?_⟩
        · have o1 : IsOpen {q : ℝ × ℝ | ‖γ i p.1 - γ j p.2‖ / 2 < ‖γ i q.1 - γ j q.2‖} :=
            isOpen_lt (by fun_prop) (by fun_prop)
          have o2 : IsOpen {q : ℝ × ℝ | ‖G i q.1 - G j q.2‖ < ‖G i p.1 - G j p.2‖ + 1} :=
            isOpen_lt (by fun_prop) (by fun_prop)
          exact (o1.inter o2).mem_nhds ⟨half_lt_self hd, lt_add_one ‖G i p.1 - G j p.2‖⟩
        · refine hq.2.le.trans ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hq.1.le (by positivity)
  choose C hC h using hpair
  cases nonempty_fintype ι
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,
    fun i j s t => ?_⟩
  have hle : C i j ≤ ∑ i, ∑ j, C i j :=
    (Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i))
  -- both parameters are moved into one period
  obtain ⟨s', hs', k, rfl⟩ := exists_mem_period s
  obtain ⟨t', ht', l, rfl⟩ := exists_mem_period t
  rw [(hγ.periodic i).int_mul, (hG.periodic i).int_mul, (hγ.periodic j).int_mul,
    (hG.periodic j).int_mul]
  exact (h i j (s', t') ⟨hs', ht'⟩).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end ArePolygons

/-! ### Straight motions -/

/-- An ambient isotopy carries each point of the curves `γ` to the point of `γ'` with the same
parameter. -/
def IsCarried {M : Type*} [TopologicalSpace M] (γ γ' : ι → ℝ → M) : Prop :=
  ∃ k : M ≃ₜ M, (Homeomorph.refl M).IsotopicB k ∧ ∀ i θ, k (γ i θ) = γ' i θ

namespace IsCarried

variable {M : Type*} [TopologicalSpace M] {γ γ' γ'' : ι → ℝ → M}

/-- The relation is symmetric. -/
theorem symm (h : IsCarried γ γ') : IsCarried γ' γ := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k.symm, isotopicB_symm hk, fun i θ => by rw [← h, Homeomorph.symm_apply_apply]⟩

/-- The relation is transitive. -/
theorem trans (h : IsCarried γ γ') (h' : IsCarried γ' γ'') : IsCarried γ γ'' := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨k', hk', h'⟩ := h'
  exact ⟨k.trans k', hk.trans_homeomorph hk', fun i θ => by
    rw [Homeomorph.trans_apply, h, h']⟩

/-- The links are ambient isotopic. -/
theorem orderedLinkAmbientIsotopic {m : ℕ} {γ γ' : Fin m → ℝ → M} (h : IsCarried γ γ') :
    Knot.OrderedLinkAmbientIsotopic γ γ' := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, fun _ => OrderIso.refl ℝ, hk, fun _ _ => rfl, h⟩

end IsCarried

variable [FiniteDimensional ℝ E] [Finite ι]

/-- **Small motions.**  A small multiple of a polygonal displacement of a polygonal link is an
ambient isotopy. -/
theorem exists_isCarried_add_smul {γ G : ι → ℝ → E} (hγ : ArePolygons γ)
    (hs : AreDisjointCircles γ) (hG : ArePolygons G) :
    ∃ ε > 0, ∀ τ : ℝ, |τ| < ε → IsCarried γ fun i θ => γ i θ + τ • G i θ := by
  obtain ⟨C, hC, h⟩ := hγ.exists_norm_sub_le hs hG
  refine ⟨1 / (lipschitzExtensionConstant E * C + 1), by positivity, fun τ hτ => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hτ
  obtain ⟨k, hk, hkx⟩ := exists_isotopic_of_slow (X := ι × ℝ) (f := fun x => γ x.1 x.2)
    (g := fun x => γ x.1 x.2 + τ • G x.1 x.2) (ε := ⟨|τ| * C, by positivity⟩) (by
      rw [← NNReal.coe_lt_coe]
      show (lipschitzExtensionConstant E : ℝ) * (|τ| * C) < 1
      nlinarith [abs_nonneg τ]) fun x y => by
      rw [add_sub_cancel_left, add_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs]
      show _ ≤ |τ| * C * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h _ _ _ _) (abs_nonneg τ)
  exact ⟨k, hk, fun i θ => hkx (i, θ)⟩

/-- **Straight motions.**  If the curves stay a link while they move with constant velocity along
a polygonal displacement, then an ambient isotopy makes the move. -/
theorem isCarried_add {γ G : ι → ℝ → E} (hγ : ArePolygons γ) (hG : ArePolygons G)
    (hs : ∀ τ ∈ Icc (0 : ℝ) 1, AreDisjointCircles fun i θ => γ i θ + τ • G i θ) :
    IsCarried γ fun i θ => γ i θ + G i θ := by
  have key := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂
    (fun τ τ' => IsCarried (fun i θ => γ i θ + τ • G i θ) fun i θ => γ i θ + τ' • G i θ)
    (fun τ hτ => ?_) (fun _ _ _ _ _ _ => IsCarried.trans) (fun _ _ _ _ => IsCarried.symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · simpa using key
  · obtain ⟨ε, hε, h⟩ := exists_isCarried_add_smul (hγ.add (hG.smul τ)) (hs τ hτ) hG
    refine mem_nhdsWithin_of_mem_nhds (Metric.mem_nhds_iff.2 ⟨ε, hε, fun τ' hτ' => ?_⟩)
    have e : (fun i θ => γ i θ + τ' • G i θ) =
        fun i θ => γ i θ + τ • G i θ + (τ' - τ) • G i θ := by
      funext i θ
      module
    show IsCarried (fun i θ => γ i θ + τ • G i θ) fun i θ => γ i θ + τ' • G i θ
    rw [e]
    exact h (τ' - τ) hτ'

end Checks.LinkHomotopyMoves
