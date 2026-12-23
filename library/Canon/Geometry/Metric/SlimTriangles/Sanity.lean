/-
Tests for slim triangles.
-/
import Canon.Geometry.Metric.SlimTriangles
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for geodesic spaces with slim triangles

The line is `0`-hyperbolic, the circle of length `4` is `δ`-hyperbolic exactly for `δ ≥ 1`, the
Euclidean plane is `δ`-hyperbolic for no `δ`, and two points at distance one are not a geodesic
space.
-/

namespace EMetric.SlimTrianglesSanity

open Set

/-- In a geodesic the distances are the differences of the parameters. -/
theorem dist_of_isGeodesic {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {L : ℝ} {x y : X}
    (h : IsGeodesic γ L x y) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    dist (γ s) (γ t) = |s - t| := by
  rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _), ← edist_dist]
  exact h.2.2.2 s hs t ht

theorem continuousOn_of_isGeodesic {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {L : ℝ} {x y : X}
    (h : IsGeodesic γ L x y) : ContinuousOn γ (Icc 0 L) :=
  Metric.continuousOn_iff.2 fun t ht ε hε => ⟨ε, hε, fun s hs hd => by
    rw [dist_of_isGeodesic h hs ht]
    rwa [Real.dist_eq] at hd⟩

/-- The real line is `0`-hyperbolic. -/
theorem isSlimHyperbolic_real : IsSlimHyperbolic ℝ 0 := by
  refine ⟨fun x y => ?_, fun x y z α β γ a b c hα hβ hγ s hs => ?_⟩
  · rcases le_total x y with h | h
    · refine ⟨fun t => x + t, y - x, by linarith, by simp, by simp, fun s _ t _ => ?_⟩
      rw [edist_dist, Real.dist_eq]
      ring_nf
    · refine ⟨fun t => x - t, x - y, by linarith, by simp, by simp, fun s _ t _ => ?_⟩
      rw [edist_dist, Real.dist_eq, show x - s - (x - t) = -(s - t) by ring, abs_neg]
  · have h1 : dist x (α s) = s := by
      have h := dist_of_isGeodesic hα (left_mem_Icc.2 hα.1) hs
      rw [hα.2.1] at h
      rw [h, zero_sub, abs_neg, abs_of_nonneg hs.1]
    have h2 : dist (α s) y = a - s := by
      have h := dist_of_isGeodesic hα hs (right_mem_Icc.2 hα.1)
      rw [hα.2.2.1] at h
      rw [h, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
    have h3 : dist x y = a := by
      have h := dist_of_isGeodesic hα (left_mem_Icc.2 hα.1) (right_mem_Icc.2 hα.1)
      rw [hα.2.1, hα.2.2.1] at h
      rw [h, zero_sub, abs_neg, abs_of_nonneg hα.1]
    have hmem : α s ∈ uIcc x y := by
      rw [Real.dist_eq] at h1 h2 h3
      rw [mem_uIcc]
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith : x - y ≤ 0)] at h3
        left
        constructor <;> cases abs_cases (x - α s) <;> cases abs_cases (α s - y) <;> linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)] at h3
        right
        constructor <;> cases abs_cases (x - α s) <;> cases abs_cases (α s - y) <;> linarith
    have hsplit : α s ∈ uIcc y z ∪ uIcc z x := by
      rcases le_total (α s) z with h | h <;>
        rcases mem_uIcc.1 hmem with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact Or.inr (mem_uIcc.2 (Or.inr ⟨hl, h⟩))
      · exact Or.inl (mem_uIcc.2 (Or.inl ⟨hl, h⟩))
      · exact Or.inl (mem_uIcc.2 (Or.inr ⟨h, hr⟩))
      · exact Or.inr (mem_uIcc.2 (Or.inl ⟨h, hr⟩))
    have cover : ∀ (η : ℝ → ℝ) (L p q : ℝ), IsGeodesic η L p q → α s ∈ uIcc p q →
        α s ∈ η '' Icc 0 L := fun η L p q hη h => by
      have := intermediate_value_uIcc (a := (0 : ℝ)) (b := L) (f := η)
        (by rw [uIcc_of_le hη.1]; exact continuousOn_of_isGeodesic hη)
      rw [hη.2.1, hη.2.2.1, uIcc_of_le hη.1] at this
      exact this h
    refine ⟨α s, ?_, by simp⟩
    rcases hsplit with h | h
    · exact Or.inl (cover β b y z hβ h)
    · exact Or.inr (cover γ c z x hγ h)

/-- The Euclidean plane is not `δ`-hyperbolic for any `δ`. -/
theorem not_isSlimHyperbolic_plane (δ : ℝ) : ¬ IsSlimHyperbolic ℂ δ := by
  rintro ⟨-, h⟩
  obtain ⟨m, hm, hδm⟩ : ∃ m : ℝ, 0 < m ∧ δ < m :=
    ⟨max δ 0 + 1, by positivity, lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)⟩
  have seg : ∀ x u : ℂ, ‖u‖ = 1 → ∀ L : ℝ, 0 ≤ L →
      IsGeodesic (fun t : ℝ => x + (t : ℂ) * u) L x (x + (L : ℂ) * u) := fun x u hu L hL => by
    refine ⟨hL, by simp, rfl, fun s _ t _ => ?_⟩
    rw [edist_dist, dist_eq_norm, show x + (s : ℂ) * u - (x + (t : ℂ) * u) = ((s - t : ℝ) : ℂ) * u by
      push_cast; ring, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
  let u : ℂ := ⟨-3 / 5, 4 / 5⟩
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show (-3 / 5 : ℝ) * (-3 / 5) + 4 / 5 * (4 / 5) = 1 by
      norm_num, Real.sqrt_one]
  have hα := seg ((6 * m : ℝ) : ℂ) u hu (10 * m) (by positivity)
  have hy : ((6 * m : ℝ) : ℂ) + ((10 * m : ℝ) : ℂ) * u = ((8 * m : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [u] <;> ring
  rw [hy] at hα
  have hβ := seg (((8 * m : ℝ) : ℂ) * Complex.I) (-Complex.I) (by simp) (8 * m) (by positivity)
  rw [show ((8 * m : ℝ) : ℂ) * Complex.I + ((8 * m : ℝ) : ℂ) * -Complex.I = 0 by ring] at hβ
  have hγ := seg 0 1 (by simp) (6 * m) (by positivity)
  rw [show (0 : ℂ) + ((6 * m : ℝ) : ℂ) * 1 = ((6 * m : ℝ) : ℂ) by ring] at hγ
  obtain ⟨q, hq, hd⟩ := h _ _ _ _ _ _ _ _ _ hα hβ hγ (5 * m)
    ⟨by positivity, by linarith⟩
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff'] at hd
  have hd' : dist (((6 * m : ℝ) : ℂ) + ((5 * m : ℝ) : ℂ) * u) q < m := by
    rcases hd with hd | hd <;> linarith
  rw [dist_eq_norm] at hd'
  rcases hq with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · have := (Complex.abs_re_le_norm _).trans_lt hd'
    simp [u, abs_lt] at this
    linarith
  · have := (Complex.abs_im_le_norm _).trans_lt hd'
    simp [u, abs_of_pos hm] at this
    norm_num at this
    linarith

/-- Two points at distance one are not a geodesic space. -/
theorem not_isSlimHyperbolic_pair (δ : ℝ) :
    ¬ IsSlimHyperbolic ↥({0, 1} : Set ℝ) δ := by
  rintro ⟨h, -⟩
  obtain ⟨γ, L, hγ⟩ := h ⟨0, by simp⟩ ⟨1, by simp⟩
  have hL : L = 1 := by
    have h := dist_of_isGeodesic hγ (left_mem_Icc.2 hγ.1) (right_mem_Icc.2 hγ.1)
    rw [hγ.2.1, hγ.2.2.1, Subtype.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg, abs_neg,
      abs_one, abs_of_nonneg hγ.1] at h
    exact h.symm
  subst hL
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 := dist_of_isGeodesic hγ hm (left_mem_Icc.2 hγ.1)
  rw [hγ.2.1, Subtype.dist_eq, Real.dist_eq] at h0
  norm_num at h0
  rcases (γ (1 / 2)).2 with h | h
  · rw [h] at h0
    norm_num at h0
  · rw [mem_singleton_iff] at h
    rw [h] at h0
    norm_num at h0

/-- An arc of length at most half the circle of length `4`, run in either sense, is a geodesic. -/
theorem isGeodesic_arc (x : AddCircle (4 : ℝ)) {σ L : ℝ} (hσ : |σ| = 1) (h0 : 0 ≤ L) (h2 : L ≤ 2) :
    IsGeodesic (fun t : ℝ => x + (↑(σ * t) : AddCircle (4 : ℝ))) L x (x + ↑(σ * L)) := by
  refine ⟨h0, by simp, rfl, fun s hs t ht => ?_⟩
  have h : ‖((σ * s - σ * t : ℝ) : AddCircle (4 : ℝ))‖ = |σ * s - σ * t| := by
    rw [AddCircle.norm_coe_eq_abs_iff _ (by norm_num)]
    rw [← mul_sub, abs_mul, hσ, one_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  rw [edist_dist, dist_add_left, dist_eq_norm, ← AddCircle.coe_sub, h, ← mul_sub, abs_mul, hσ,
    one_mul]

/-- A space in which any two points are joined by a geodesic of length at most `2 * D` is
`D`-hyperbolic: every point of a side is within `D` of one of its ends. -/
theorem isSlimHyperbolic_of_bounded {X : Type*} [PseudoMetricSpace X] {D : ℝ}
    (hD : ∀ x y : X, dist x y ≤ 2 * D)
    (hX : ∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y) : IsSlimHyperbolic X D := by
  refine ⟨hX, fun x y z α β γ a b c hα hβ hγ s hs => ?_⟩
  have ha : a ≤ 2 * D := by
    have h := hα.2.2.2 0 (left_mem_Icc.2 hα.1) a (right_mem_Icc.2 hα.1)
    rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _), hα.2.1, hα.2.2.1,
      zero_sub, abs_neg, abs_of_nonneg hα.1] at h
    exact h ▸ hD x y
  rcases le_total s (a / 2) with h | h
  · refine ⟨x, Or.inr ⟨c, right_mem_Icc.2 hγ.1, hγ.2.2.1⟩, ?_⟩
    have h' := hα.2.2.2 s hs 0 (left_mem_Icc.2 hα.1)
    rw [hα.2.1] at h'
    rw [h', sub_zero, abs_of_nonneg hs.1]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine ⟨y, Or.inl ⟨0, left_mem_Icc.2 hβ.1, hβ.2.1⟩, ?_⟩
    have h' := hα.2.2.2 s hs a (right_mem_Icc.2 hα.1)
    rw [hα.2.2.1] at h'
    rw [h', abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The circle of length `4` is `δ`-hyperbolic exactly for `δ ≥ 1`, a quarter of its length. -/
theorem isSlimHyperbolic_circle_iff (δ : ℝ) :
    IsSlimHyperbolic (AddCircle (4 : ℝ)) δ ↔ 1 ≤ δ := by
  have hgeo : ∀ x y : AddCircle (4 : ℝ), ∃ (γ : ℝ → AddCircle (4 : ℝ)) (L : ℝ),
      IsGeodesic γ L x y := by
    intro x y
    obtain ⟨r, hr, hrv⟩ : ∃ r : ℝ, |r| ≤ 2 ∧ (r : AddCircle (4 : ℝ)) = y - x := by
      have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
      refine ⟨(AddCircle.equivIco 4 (-2) (y - x) : ℝ), ?_,
        (AddCircle.equivIco 4 (-2)).symm_apply_apply (y - x)⟩
      have := (AddCircle.equivIco 4 (-2 : ℝ) (y - x)).2
      rw [mem_Ico] at this
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    obtain ⟨σ, hσ, he⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * |r| = r := by
      rcases le_total 0 r with h | h
      · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
    have := isGeodesic_arc x hσ (abs_nonneg r) hr
    rw [he, hrv, add_sub_cancel] at this
    exact ⟨_, _, this⟩
  constructor
  · rintro ⟨-, h⟩
    have hα := isGeodesic_arc 0 (σ := 1) abs_one (L := 2) (by norm_num) le_rfl
    have hγ := isGeodesic_arc ((2 : ℝ) : AddCircle (4 : ℝ)) (σ := 1) abs_one (L := 2)
      (by norm_num) le_rfl
    have h4 : ((2 : ℝ) : AddCircle (4 : ℝ)) + ↑((1 : ℝ) * 2) = 0 := by
      rw [← AddCircle.coe_add]
      norm_num
    rw [h4] at hγ
    have e1 : (0 : AddCircle (4 : ℝ)) + ↑((1 : ℝ) * 2) = ↑(2 : ℝ) := by simp
    rw [e1] at hα
    have hβ := isGeodesic_arc ((2 : ℝ) : AddCircle (4 : ℝ)) (σ := 1) abs_one (L := 0) le_rfl
      (by norm_num)
    simp only [mul_zero, QuotientAddGroup.mk_zero, add_zero] at hβ
    obtain ⟨q, hq, hd⟩ := h _ _ _ _ _ _ _ _ _ hα hβ hγ 1 ⟨zero_le_one, by norm_num⟩
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (1 : ℝ) 3, q = (↑(1 + u) : AddCircle (4 : ℝ)) := by
      rcases hq with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
        exact ⟨1, ⟨le_rfl, by norm_num⟩, by norm_num⟩
      · refine ⟨1 + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        simp only [one_mul]
        rw [← AddCircle.coe_add]
        ring_nf
    simp only [one_mul, zero_add] at hd
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff', dist_comm, dist_eq_norm, ← AddCircle.coe_sub,
      add_sub_cancel_left] at hd
    have h1 : (1 : ℝ) ≤ ‖(u : AddCircle (4 : ℝ))‖ := by
      rcases le_total u 2 with h2 | h2
      · rw [(AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).2 (by
          rw [abs_le]; constructor <;> linarith [hu.1, abs_of_pos (by norm_num : (0:ℝ) < 4)]),
          abs_of_nonneg (by linarith [hu.1])]
        exact hu.1
      · rw [show (u : AddCircle (4 : ℝ)) = ((u - 4 : ℝ) : AddCircle (4 : ℝ)) by
          rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero],
          (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).2 (by
          rw [abs_le]; constructor <;> linarith [hu.2, abs_of_pos (by norm_num : (0:ℝ) < 4)]),
          abs_of_nonpos (by linarith [hu.2])]
        linarith [hu.2]
    rcases hd with hd | hd <;> linarith
  · intro hδ
    refine isSlimHyperbolic_of_bounded (fun x y => ?_) hgeo
    rw [dist_eq_norm]
    have := AddCircle.norm_le_half_period (4 : ℝ) (x := x - y) (by norm_num)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4)] at this
    linarith

/-- In a metric space the predicate is the source's: any two points are joined by an isometric
image of an interval, and each side of a triangle lies in the closed `δ`-neighbourhood of the
other two. -/
theorem isSlimHyperbolic_iff_dist {X : Type*} [MetricSpace X] {δ : ℝ} (hδ : 0 ≤ δ) :
    IsSlimHyperbolic X δ ↔
      (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
        ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|) ∧
      ∀ (x y z : X) (α β γ : ℝ → X) (a b c : ℝ),
        IsGeodesic α a x y → IsGeodesic β b y z → IsGeodesic γ c z x →
          α '' Icc 0 a ⊆ {p | Metric.infDist p (β '' Icc 0 b ∪ γ '' Icc 0 c) ≤ δ} := by
  have hd : ∀ p q : X, edist p q ≤ ENNReal.ofReal δ ↔ dist p q ≤ δ := fun p q => by
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hδ]
  refine and_congr (forall_congr' fun x => forall_congr' fun y => ⟨?_, ?_⟩) ?_
  · rintro ⟨γ, L, hγ⟩
    have hL : dist x y = L := by
      have h := dist_of_isGeodesic hγ (left_mem_Icc.2 hγ.1) (right_mem_Icc.2 hγ.1)
      rwa [hγ.2.1, hγ.2.2.1, zero_sub, abs_neg, abs_of_nonneg hγ.1] at h
    exact ⟨γ, hγ.2.1, hL ▸ hγ.2.2.1, fun s hs t ht =>
      dist_of_isGeodesic hγ (hL ▸ hs) (hL ▸ ht)⟩
  · rintro ⟨γ, h0, h1, h⟩
    exact ⟨γ, dist x y, dist_nonneg, h0, h1, fun s hs t ht => by rw [edist_dist, h s hs t ht]⟩
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => forall_congr' fun α =>
    forall_congr' fun β => forall_congr' fun γ => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun hα => forall_congr' fun hβ => forall_congr' fun hγ => ?_
  have hK : IsCompact (β '' Icc 0 b ∪ γ '' Icc 0 c) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_of_isGeodesic hβ)).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_of_isGeodesic hγ))
  have hne : (β '' Icc 0 b ∪ γ '' Icc 0 c).Nonempty :=
    ⟨β 0, Or.inl (mem_image_of_mem β (left_mem_Icc.2 hβ.1))⟩
  constructor
  · rintro h _ ⟨s, hs, rfl⟩
    obtain ⟨q, hq, hsq⟩ := h s hs
    exact (Metric.infDist_le_dist_of_mem hq).trans ((hd _ _).1 hsq)
  · intro h s hs
    obtain ⟨q, hq, he⟩ := hK.exists_infDist_eq_dist hne (α s)
    have := h (mem_image_of_mem α hs)
    exact ⟨q, hq, (hd _ _).2 (he ▸ this)⟩

end EMetric.SlimTrianglesSanity
