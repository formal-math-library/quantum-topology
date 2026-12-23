/-
Forms smooth on the blown-up pairs of points over a set of pairs.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Analysis.PuncturedSpaceForms
import Mathlib.Analysis.Convex.Join

/-!
# Smoothness on part of the blown-up two-point space

A form on pairs of points is smooth on the blown-up two-point space over an open set `O` of pairs
if it is smooth at the pairs of distinct points in `O` and, in the coordinates of nearby pairs,
extends smoothly to vanishing scales over `O`.  This is local in `O` and stable under linear
combinations, products with smooth functions and the exterior derivative.

## Main definitions

* `BVBFV.IsSmoothOnTwoPointsIn`: the notion.
* `BVBFV.VanishesOnParts`: zero pull-back where the first point is in the first part of the
  boundary or the second in the second.

## Main results

* `BVBFV.isSmoothOnTwoPointsIn_univ_iff`: on all pairs it is `BVBFV.IsSmoothOnTwoPoints`.
* `BVBFV.isSmoothOnTwoPointsIn_of_local`: locality.
* `BVBFV.IsSmoothOnTwoPointsIn.extDeriv`, `BVBFV.VanishesOnParts.extDeriv`: the derivative.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The coordinates of nearby pairs in the half space, all scales allowed. -/
def nearbyScales (n : ℕ) : Set (NearbyPair n) :=
  {c | 0 ≤ c.2.1 ∧ 0 ≤ c.2.2.2.1 ∧ c.2.2.2.2 ≠ 0 ∧ 0 ≤ c.2.2.1 0 ∧
    0 ≤ (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0 ∧ (0 < c.2.2.1 0 ∨ 0 < c.2.2.2.1)}

variable {n : ℕ}

/-- Both points with coordinates in `nearbyScales` lie in the half space. -/
theorem nearbyPairMap_mem_range {c : NearbyPair n} (hc : c ∈ nearbyScales n) :
    (nearbyPairMap c).1 ∈ range (𝓡∂ (n + 1)) ∧ (nearbyPairMap c).2 ∈ range (𝓡∂ (n + 1)) := by
  obtain ⟨ht, -, -, hp, hq, -⟩ := hc
  rw [range_modelWithCornersEuclideanHalfSpace]
  constructor
  · show 0 ≤ (_ + c.2.1 • c.2.2.1) 0
    simpa using mul_nonneg ht hp
  · show 0 ≤ (_ + c.2.1 • (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2)) 0
    simpa [mul_add] using mul_nonneg ht hq

/-- The inequality by which the second height stays nonnegative along a short step. -/
theorem secondHeight_step_nonneg {p r w s vp vr vw ρ : ℝ} (hq : 0 ≤ p + r * w) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hρ : ρ ≤ 1 / 2) (hρr : ρ * r ≤ 1 / 2)
    (hvp : 2 * |w| + 5 / 2 ≤ vp) (hvr : |vr - 1| ≤ ρ) (hvw : |vw| ≤ ρ) :
    0 ≤ p + s * vp + (r + s * vr) * (w + s * vw) := by
  rw [abs_le] at hvr hvw
  rw [show p + s * vp + (r + s * vr) * (w + s * vw) =
    p + r * w + s * (vp + r * vw + vr * w + s * vr * vw) by ring]
  refine add_nonneg hq (mul_nonneg hs ?_)
  have h1 : -(1 / 2) ≤ r * vw := by nlinarith
  have h2 : -(3 / 2 * |w|) ≤ vr * w := by
    rcases abs_cases w with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  have h3 : -(3 / 4) ≤ s * vr * vw := by
    have a1 : 0 ≤ s * vr := mul_nonneg hs (by linarith)
    have a2 : s * vr ≤ 3 / 2 := by nlinarith
    nlinarith
  linarith [abs_nonneg w]

/-- The zeroth coordinate after a step. -/
theorem add_smul_apply_zero (x v : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) :
    (x + s • v) 0 = x 0 + s * v 0 := rfl

/-- Every coordinate in `nearbyScales` lies in a convex part of it with interior points. -/
theorem exists_convex_subset_nearbyScales {c : NearbyPair n} (hc : c ∈ nearbyScales n) :
    ∃ S ⊆ nearbyScales n, Convex ℝ S ∧ c ∈ S ∧ (interior S).Nonempty := by
  obtain ⟨h, t, p, r, w⟩ := c
  obtain ⟨ht, hr, hw, hp, hq, hor⟩ := hc
  dsimp only at ht hr hw hp hor
  replace hq : 0 ≤ p 0 + r * w 0 := hq
  set K : ℝ := 2 * |w 0| + 3 with hK
  set v₀ : NearbyPair n := (0, 1, K • EuclideanSpace.single 0 1, 1, 0) with hv₀
  obtain ⟨ρ, hρ, hρ2, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ρ * r ≤ 1 / 2 := by
    refine ⟨1 / (2 * (1 + r)), by positivity, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      linarith
  obtain ⟨δ, hδ, hδ1, hδw⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ‖w‖ :=
    ⟨min 1 ‖w‖, lt_min one_pos (norm_pos_iff.2 hw), min_le_left _ _, min_le_right _ _⟩
  set c : NearbyPair n := (h, t, p, r, w)
  set B : Set (NearbyPair n) := Metric.ball (c + δ • v₀) (δ * ρ)
  have hB : (c + δ • v₀) ∈ B := Metric.mem_ball_self (mul_pos hδ hρ)
  have hcS : c ∈ convexJoin ℝ ({c} : Set (NearbyPair n)) B :=
    subset_convexJoin_left (s := ({c} : Set (NearbyPair n))) ⟨_, hB⟩ (mem_singleton c)
  have hconv : Convex ℝ (convexJoin ℝ ({c} : Set (NearbyPair n)) B) :=
    (convex_singleton (𝕜 := ℝ) c).convexJoin (convex_ball _ _)
  have hint : (interior (convexJoin ℝ ({c} : Set (NearbyPair n)) B)).Nonempty :=
    ⟨c + δ • v₀, interior_maximal (subset_convexJoin_right (singleton_nonempty c))
      Metric.isOpen_ball hB⟩
  refine ⟨_, fun x hx => ?_, hconv, hcS, hint⟩
  obtain ⟨d, hd, y, hy, hx⟩ := mem_convexJoin.1 hx
  rw [mem_singleton_iff.1 hd, segment_eq_image'] at hx
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hx
  obtain ⟨v, hv, hyv⟩ : ∃ v : NearbyPair n, ‖v - v₀‖ ≤ ρ ∧ y - c = δ • v := by
    refine ⟨δ⁻¹ • (y - c), ?_, by rw [smul_inv_smul₀ hδ.ne']⟩
    rw [show δ⁻¹ • (y - c) - v₀ = δ⁻¹ • (y - (c + δ • v₀)) by
      rw [← sub_sub, smul_sub δ⁻¹ (y - c), inv_smul_smul₀ hδ.ne'], norm_smul, norm_inv,
      Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ]
    exact (mem_ball_iff_norm.1 hy).le
  show c + a • (y - c) ∈ nearbyScales n
  rw [hyv, smul_smul]
  obtain ⟨u, vt, vp, vr, vw⟩ := v
  simp only [hv₀, Prod.mk_sub_mk, Prod.norm_mk, max_le_iff, sub_zero, Real.norm_eq_abs] at hv
  obtain ⟨-, hv1, hv2, hv3, hv4⟩ := hv
  have hvp : 2 * |w 0| + 5 / 2 ≤ vp 0 := by
    have e := (PiLp.norm_apply_le (vp - K • EuclideanSpace.single 0 1) 0).trans hv2
    simp [abs_le] at e
    linarith [e.1]
  have hvw : |vw 0| ≤ ρ := (PiLp.norm_apply_le vw 0).trans hv4
  rw [abs_le] at hv1
  have hs0 : 0 ≤ a * δ := mul_nonneg ha0 hδ.le
  have hsδ : a * δ ≤ δ := mul_le_of_le_one_left hδ.le ha1
  have hvp0 : 0 ≤ vp 0 := by linarith [abs_nonneg (w 0)]
  have hvr0 : 0 < vr := by linarith [(abs_le.1 hv3).1]
  refine ⟨add_nonneg ht (mul_nonneg hs0 (by linarith)),
    add_nonneg hr (mul_nonneg hs0 hvr0.le), fun h0 => ?_, ?_, ?_, ?_⟩
  · have h1 : ‖w‖ ≤ a * δ * ρ := by
      rw [eq_neg_of_add_eq_zero_left (show w + (a * δ) • vw = 0 from h0), norm_neg, norm_smul,
        Real.norm_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left hv4 hs0
    nlinarith [norm_pos_iff.2 hw]
  · show 0 ≤ (p + (a * δ) • vp) 0
    rw [add_smul_apply_zero]
    exact add_nonneg hp (mul_nonneg hs0 hvp0)
  · show 0 ≤ (p + (a * δ) • vp) 0 + (r + a * δ * vr) * (w + (a * δ) • vw) 0
    rw [add_smul_apply_zero, add_smul_apply_zero]
    exact secondHeight_step_nonneg hq hr hs0 (hsδ.trans hδ1) hρ2 hρr hvp hv3 hvw
  · rcases hor with h0 | h0
    · left
      show 0 < (p + (a * δ) • vp) 0
      rw [add_smul_apply_zero]
      exact add_pos_of_pos_of_nonneg h0 (mul_nonneg hs0 hvp0)
    · right
      show 0 < r + a * δ * vr
      exact add_pos_of_pos_of_nonneg h0 (mul_nonneg hs0 hvr0.le)

/-- Derivatives within `nearbyScales` are unique. -/
theorem uniqueDiffOn_nearbyScales : UniqueDiffOn ℝ (nearbyScales n) := fun c hc => by
  obtain ⟨S, hS, hconv, hcS, hne⟩ := exists_convex_subset_nearbyScales hc
  exact (uniqueDiffOn_convex hconv hne c hcS).mono hS

/-- Every coordinate in `nearbyScales` is a limit of interior ones. -/
theorem nearbyScales_subset_closure_interior :
    nearbyScales n ⊆ closure (interior (nearbyScales n)) := fun c hc => by
  obtain ⟨S, hS, hconv, hcS, hne⟩ := exists_convex_subset_nearbyScales hc
  exact closure_mono (interior_mono hS)
    ((hconv.closure_interior_eq_closure_of_nonempty_interior hne).symm ▸ subset_closure hcS)

variable (P : PolarisedManifold n)

/-- The pair of points with given coordinates of nearby pairs in the chart at `x₀`. -/
def nearbyPoints (x₀ : P.M) (c : NearbyPair n) : P.M × P.M :=
  ((extChartAt (𝓡∂ (n + 1)) x₀).symm (nearbyPairMap c).1,
    (extChartAt (𝓡∂ (n + 1)) x₀).symm (nearbyPairMap c).2)

/-- The coordinates of the blown-up pairs over `O` in the chart at `x₀`. -/
def regionDomain (O : Set (P.M × P.M)) (x₀ : P.M) : Set (NearbyPair n) :=
  nearbyPairDomain P x₀ ∩ nearbyPoints P x₀ ⁻¹' O

/-- The form `η` is smooth on the blown-up pairs over `O`. -/
def IsSmoothOnTwoPointsIn {q : ℕ} (O : Set (P.M × P.M)) (η : P.PairForm q) : Prop :=
  Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (O ∩ {z | z.1 ≠ z.2}) η ∧
  ∀ x₀ : P.M, ∃ F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ,
    ContDiffOn ℝ ∞ F (regionDomain P O x₀) ∧
      ∀ c ∈ regionDomain P O x₀, 0 < c.2.1 → 0 < c.2.2.2.1 → F c = nearbyReading P x₀ η c

/-- The form `η` pulls back to zero at the pairs in `O` of distinct points with the first in the
first part of the boundary or the second in the second. -/
def VanishesOnParts {q : ℕ} (O : Set (P.M × P.M)) (η : P.PairForm q) : Prop :=
  (∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y → (P.incl z, y) ∈ O →
    Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) η (z, y) = 0) ∧
  ∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z → (x, P.incl z) ∈ O →
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) η (x, z) = 0

variable {P} {q : ℕ} {O O' : Set (P.M × P.M)} {η η' : P.PairForm q}

/-- The pair lies over the product chart with the given coordinates. -/
theorem extChartAt_prod_symm_nearbyPairMap (x₀ : P.M) (c : NearbyPair n) :
    (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm (nearbyPairMap c) =
      nearbyPoints P x₀ c := by
  rw [extChartAt_prod]
  rfl

/-- The coordinates of the domain lie in the product chart. -/
theorem nearbyPairMap_mem_target {x₀ : P.M} {c : NearbyPair n}
    (hc : c ∈ nearbyPairDomain P x₀) :
    nearbyPairMap c ∈
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).target := by
  rw [extChartAt_prod]
  exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩

/-- The pair is continuous on the domain. -/
theorem continuousOn_nearbyPoints (x₀ : P.M) :
    ContinuousOn (nearbyPoints P x₀) (nearbyPairDomain P x₀) := by
  have hn := (contDiff_nearbyPairMap (n := n)).continuous
  exact ((continuousOn_extChartAt_symm x₀).comp (continuous_fst.comp hn).continuousOn
    fun c hc => hc.2.2.2.2.2.2.1).prodMk
    ((continuousOn_extChartAt_symm x₀).comp (continuous_snd.comp hn).continuousOn
      fun c hc => hc.2.2.2.2.2.2.2)

/-- At positive scales the points are distinct. -/
theorem nearbyPoints_fst_ne_snd {x₀ : P.M} {c : NearbyPair n} (hc : c ∈ nearbyPairDomain P x₀)
    (ht : 0 < c.2.1) (hr : 0 < c.2.2.2.1) :
    (nearbyPoints P x₀ c).1 ≠ (nearbyPoints P x₀ c).2 := by
  intro h
  have h' := (extChartAt (𝓡∂ (n + 1)) x₀).symm.injOn hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 h
  rw [nearbyPairMap_sub, add_eq_left, smul_eq_zero, neg_eq_zero] at h'
  exact hc.2.2.1 (h'.resolve_left (mul_pos ht hr).ne')

/-- Over an open set the domain is open in `nearbyScales`. -/
theorem exists_isOpen_regionDomain_eq (hO : IsOpen O) (x₀ : P.M) :
    ∃ U, IsOpen U ∧ regionDomain P O x₀ = nearbyScales n ∩ U := by
  have hD : nearbyPairDomain P x₀ ⊆ nearbyScales n := fun c ⟨a, b, d, e, f, g, _, _⟩ =>
    ⟨a, b, d, e, f, g⟩
  have hloc : ∀ c ∈ regionDomain P O x₀, regionDomain P O x₀ ∈ 𝓝[nearbyScales n] c := by
    rintro c ⟨hc, hcO⟩
    have hn : Continuous (nearbyPairMap (n := n)) := contDiff_nearbyPairMap.continuous
    have h1 : ∀ᶠ d in 𝓝[nearbyScales n] c,
        (nearbyPairMap d).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target :=
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.comp hn).tendsto c).mono_left
        nhdsWithin_le_nhds, eventually_of_mem self_mem_nhdsWithin fun d hd =>
          (nearbyPairMap_mem_range hd).1⟩).eventually
        (extChartAt_target_mem_nhdsWithin_of_mem hc.2.2.2.2.2.2.1)
    have h2 : ∀ᶠ d in 𝓝[nearbyScales n] c,
        (nearbyPairMap d).2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target :=
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_snd.comp hn).tendsto c).mono_left
        nhdsWithin_le_nhds, eventually_of_mem self_mem_nhdsWithin fun d hd =>
          (nearbyPairMap_mem_range hd).2⟩).eventually
        (extChartAt_target_mem_nhdsWithin_of_mem hc.2.2.2.2.2.2.2)
    have hmem : nearbyPairDomain P x₀ ∈ 𝓝[nearbyScales n] c := by
      filter_upwards [h1, h2, self_mem_nhdsWithin] with d e1 e2 hd
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, e1, e2⟩
    refine inter_mem hmem (nhdsWithin_le_of_mem hmem ?_)
    exact (continuousOn_nearbyPoints x₀ c hc).preimage_mem_nhdsWithin (hO.mem_nhds hcO)
  refine ⟨interior (regionDomain P O x₀ ∪ (nearbyScales n)ᶜ), isOpen_interior, ?_⟩
  refine Subset.antisymm (fun c hc => ⟨hD hc.1, mem_interior_iff_mem_nhds.2 ?_⟩) ?_
  · obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hloc c hc)
    refine mem_of_superset hV fun d hd => ?_
    by_cases hdS : d ∈ nearbyScales n
    · exact Or.inl (hsub ⟨hd, hdS⟩)
    · exact Or.inr hdS
  · rintro c ⟨hcS, hcU⟩
    exact (interior_subset hcU).resolve_right fun h => h hcS

/-- Derivatives within the domain are unique. -/
theorem uniqueDiffOn_regionDomain (hO : IsOpen O) (x₀ : P.M) :
    UniqueDiffOn ℝ (regionDomain P O x₀) := by
  obtain ⟨U, hU, h⟩ := exists_isOpen_regionDomain_eq hO x₀
  rw [h]
  exact uniqueDiffOn_nearbyScales.inter hU

/-- A point of the domain is a limit of interior ones. -/
theorem regionDomain_subset_closure_interior (hO : IsOpen O) (x₀ : P.M) :
    regionDomain P O x₀ ⊆ closure (interior (regionDomain P O x₀)) := by
  obtain ⟨U, hU, h⟩ := exists_isOpen_regionDomain_eq hO x₀
  rw [h, interior_inter, hU.interior_eq]
  intro c hc
  rw [inter_comm]
  exact hU.inter_closure ⟨hc.2, nearbyScales_subset_closure_interior hc.1⟩

/-- On all pairs the notion is smoothness on the blown-up two-point space. -/
theorem isSmoothOnTwoPointsIn_univ_iff :
    IsSmoothOnTwoPointsIn P univ η ↔ IsSmoothOnTwoPoints P η := by
  have hdom : ∀ x₀, regionDomain P univ x₀ = nearbyPairDomain P x₀ := fun x₀ => by
    simp [regionDomain]
  constructor
  · intro h
    refine ⟨fun x₀ z hz => ?_, fun x₀ => ?_⟩
    · exact (Manifold.contDiffWithinAt_formInChart x₀ hz.1 (h.1 _ ⟨mem_univ _, hz.2⟩)).mono
        (inter_subset_left.trans (extChartAt_target_subset_range x₀))
    · obtain ⟨F, hF, hFe⟩ := h.2 x₀
      rw [hdom] at hF hFe
      exact ⟨F, hF, hFe⟩
  · intro h
    refine ⟨fun z hz => h.contDiffWithinAt z hz.2, fun x₀ => ?_⟩
    obtain ⟨F, hF, hFe⟩ := h.2 x₀
    exact ⟨F, hF.mono inter_subset_left, fun c hc => hFe c hc.1⟩

/-- Restriction to a smaller set. -/
theorem IsSmoothOnTwoPointsIn.mono (h : IsSmoothOnTwoPointsIn P O η) (hsub : O' ⊆ O) :
    IsSmoothOnTwoPointsIn P O' η := by
  refine ⟨h.1.mono (inter_subset_inter_left _ hsub), fun x₀ => ?_⟩
  obtain ⟨F, hF, hFe⟩ := h.2 x₀
  have hd : regionDomain P O' x₀ ⊆ regionDomain P O x₀ :=
    inter_subset_inter_right _ (preimage_mono hsub)
  exact ⟨F, hF.mono hd, fun c hc => hFe c (hd hc)⟩

/-- The pairs of distinct points in an open set form an open set. -/
theorem isOpen_inter_offDiagonal (hO : IsOpen O) : IsOpen (O ∩ {z | z.1 ≠ z.2}) :=
  hO.inter isClosed_diagonal.isOpen_compl

/-- Forms agreeing at the pairs of distinct points in `O`. -/
theorem IsSmoothOnTwoPointsIn.congr (hO : IsOpen O) (h : IsSmoothOnTwoPointsIn P O η)
    (he : ∀ z ∈ O, z.1 ≠ z.2 → η' z = η z) : IsSmoothOnTwoPointsIn P O η' := by
  refine ⟨h.1.congr (isOpen_inter_offDiagonal hO) fun z hz => he z hz.1 hz.2, fun x₀ => ?_⟩
  obtain ⟨F, hF, hFe⟩ := h.2 x₀
  refine ⟨F, hF, fun c hc ht hr => (hFe c hc ht hr).trans ?_⟩
  ext v
  have e : η' ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm (nearbyPairMap c)) =
      η ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm (nearbyPairMap c)) := by
    rw [extChartAt_prod_symm_nearbyPairMap]
    exact he _ hc.2 (nearbyPoints_fst_ne_snd hc.1 ht hr)
  simp only [nearbyReading, Manifold.formInChartB, e]

/-- The reading of a sum. -/
theorem nearbyReading_add (x₀ : P.M) (η η' : P.PairForm q) (c : NearbyPair n) :
    nearbyReading P x₀ (η + η') c = nearbyReading P x₀ η c + nearbyReading P x₀ η' c := by
  simp only [nearbyReading, Manifold.formInChart_add, Pi.add_apply]
  rfl

/-- The reading of a multiple. -/
theorem nearbyReading_smul (x₀ : P.M) (a : ℝ) (η : P.PairForm q) (c : NearbyPair n) :
    nearbyReading P x₀ (a • η) c = a • nearbyReading P x₀ η c := by
  simp only [nearbyReading, Manifold.formInChart_smul, Pi.smul_apply]
  rfl

/-- Sums. -/
theorem IsSmoothOnTwoPointsIn.add (h : IsSmoothOnTwoPointsIn P O η)
    (h' : IsSmoothOnTwoPointsIn P O η') : IsSmoothOnTwoPointsIn P O (η + η') := by
  refine ⟨h.1.add h'.1, fun x₀ => ?_⟩
  obtain ⟨F, hF, hFe⟩ := h.2 x₀
  obtain ⟨F', hF', hFe'⟩ := h'.2 x₀
  exact ⟨F + F', hF.add hF', fun c hc ht hr => by
    rw [Pi.add_apply, hFe c hc ht hr, hFe' c hc ht hr, nearbyReading_add]⟩

/-- Multiples. -/
theorem IsSmoothOnTwoPointsIn.smul (a : ℝ) (h : IsSmoothOnTwoPointsIn P O η) :
    IsSmoothOnTwoPointsIn P O (a • η) := by
  refine ⟨h.1.smul a, fun x₀ => ?_⟩
  obtain ⟨F, hF, hFe⟩ := h.2 x₀
  exact ⟨a • F, hF.const_smul a, fun c hc ht hr => by
    rw [Pi.smul_apply, hFe c hc ht hr, nearbyReading_smul]⟩

/-- Differences. -/
theorem IsSmoothOnTwoPointsIn.sub (h : IsSmoothOnTwoPointsIn P O η)
    (h' : IsSmoothOnTwoPointsIn P O η') : IsSmoothOnTwoPointsIn P O (η - η') := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ η']
  exact h.add (h'.smul (-1))

/-- A form smooth at every pair of `O` is smooth on the blown-up pairs over `O`. -/
theorem isSmoothOnTwoPointsIn_of_isSmoothFormOn
    (h : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O η) :
    IsSmoothOnTwoPointsIn P O η := by
  refine ⟨h.mono inter_subset_left, fun x₀ => ⟨nearbyReading P x₀ η, fun c hc => ?_,
    fun c _ _ _ => rfl⟩⟩
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hz := Manifold.contDiffWithinAt_formInChart (I := II) (η := η) (x₀, x₀)
    (nearbyPairMap_mem_target hc.1)
    (h _ (by rw [extChartAt_prod_symm_nearbyPairMap]; exact hc.2))
  exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt
    ((hz.comp c contDiff_nearbyPairMap.contDiffWithinAt fun d hd =>
      extChartAt_target_subset_range _ (nearbyPairMap_mem_target hd.1)).prodMk
      (contDiff_nearbyPairMap.fderiv_right (by simp)).contDiffWithinAt)

/-- Products with smooth functions. -/
theorem IsSmoothOnTwoPointsIn.fun_smul (h : IsSmoothOnTwoPointsIn P O η) {f : P.M × P.M → ℝ}
    (hf : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ f) :
    IsSmoothOnTwoPointsIn P O (fun z => f z • η z) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  refine ⟨fun z hz => ?_, fun x₀ => ?_⟩
  · have h2 : ContDiffWithinAt ℝ ∞ (fun z' => f ((extChartAt II z).symm z')) (range II)
        (extChartAt II z z) := by
      have := (contMDiffAt_iff.1 (hf z)).2
      simpa [Function.comp_def, chartAt_self_eq] using this
    exact (h2.smul (h.1 z hz)).congr (fun z' _ => rfl) rfl
  · obtain ⟨F, hF, hFe⟩ := h.2 x₀
    refine ⟨fun c => f (nearbyPoints P x₀ c) • F c,
      ContDiffOn.smul (f := fun c => f (nearbyPoints P x₀ c)) ?_ hF, fun c hc ht hr => ?_⟩
    · have h1 : ContDiffOn ℝ ∞ (fun z => f ((extChartAt II (x₀, x₀)).symm z))
          (extChartAt II (x₀, x₀)).target :=
        (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (x₀, x₀))).contDiffOn
      refine (h1.comp contDiff_nearbyPairMap.contDiffOn fun c hc =>
        nearbyPairMap_mem_target hc.1).congr fun c _ => ?_
      rw [Function.comp_apply, extChartAt_prod_symm_nearbyPairMap]
    · show f (nearbyPoints P x₀ c) • F c = _
      rw [hFe c hc ht hr, ← extChartAt_prod_symm_nearbyPairMap]
      rfl

/-- Local extensions of the reading in one chart give one extension. -/
theorem exists_extension_of_local (x₀ : P.M)
    (h : ∀ c ∈ regionDomain P O x₀, ∃ U, IsOpen U ∧ c ∈ U ∧
      ∃ L : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ L (U ∩ regionDomain P O x₀) ∧
        ∀ d ∈ U ∩ regionDomain P O x₀, 0 < d.2.1 → 0 < d.2.2.2.1 →
          L d = nearbyReading P x₀ η d)
    (hO : IsOpen O) :
    ∃ F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ F (regionDomain P O x₀) ∧
        ∀ c ∈ regionDomain P O x₀, 0 < c.2.1 → 0 < c.2.2.2.1 →
          F c = nearbyReading P x₀ η c := by
  set D := regionDomain P O x₀
  refine ⟨fun c => limUnder (𝓝[>] (0 : ℝ)) fun ε => nearbyReading P x₀ η (scalesUp c ε),
    fun c hc => ?_, fun c hc ht hr => ?_⟩
  all_goals
    obtain ⟨U, hU, hcU, L, hL, hLe⟩ := h c hc
    have hlim : ∀ d ∈ U ∩ D,
        limUnder (𝓝[>] (0 : ℝ)) (fun ε => nearbyReading P x₀ η (scalesUp d ε)) = L d := by
      intro d hd
      obtain ⟨hT, hpos⟩ := eventually_scalesUp P x₀ hd.2.1
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), scalesUp d ε ∈ U ∩ D :=
        hT.eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hd.1))
          (inter_mem self_mem_nhdsWithin
            ((continuousOn_nearbyPoints x₀ d hd.2.1).preimage_mem_nhdsWithin
              (hO.mem_nhds hd.2.2))))
      have hLd : Tendsto (fun ε => L (scalesUp d ε)) (𝓝[>] 0) (𝓝 (L d)) :=
        (hL.continuousOn d hd).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hT.mono_right nhdsWithin_le_nhds, hev⟩)
      refine (hLd.congr' ?_).limUnder_eq
      filter_upwards [hev, hpos] with ε hε hε'
      exact hLe _ hε hε'.1 hε'.2
  · exact ((hL.congr hlim) c ⟨hcU, hc⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hcU)) self_mem_nhdsWithin)
  · exact (hlim c ⟨hcU, hc⟩).trans (hLe c ⟨hcU, hc⟩ ht hr)

/-- **Locality.** -/
theorem isSmoothOnTwoPointsIn_of_local (hO : IsOpen O)
    (h : ∀ z ∈ O, ∃ O', IsOpen O' ∧ z ∈ O' ∧ IsSmoothOnTwoPointsIn P O' η) :
    IsSmoothOnTwoPointsIn P O η := by
  refine ⟨fun z hz => ?_, fun x₀ => exists_extension_of_local x₀ (fun c hc => ?_) hO⟩
  · obtain ⟨O', -, hz', hη⟩ := h z hz.1
    exact hη.1 z ⟨hz', hz.2⟩
  · obtain ⟨O', hO', hcO', hη⟩ := h _ hc.2
    obtain ⟨L, hL, hLe⟩ := hη.2 x₀
    obtain ⟨V, hV, hVeq⟩ := exists_isOpen_regionDomain_eq hO' x₀
    have hcV : c ∈ regionDomain P O' x₀ := ⟨hc.1, hcO'⟩
    rw [hVeq] at hcV
    have hsub : V ∩ regionDomain P O x₀ ⊆ regionDomain P O' x₀ := by
      rintro d ⟨hd, hd'⟩
      rw [hVeq]
      exact ⟨⟨hd'.1.1, hd'.1.2.1, hd'.1.2.2.1, hd'.1.2.2.2.1, hd'.1.2.2.2.2.1,
        hd'.1.2.2.2.2.2.1⟩, hd⟩
    exact ⟨V, hV, hcV.2, L, hL.mono hsub, fun d hd => hLe d (hsub hd)⟩

/-- Extension by zero of a cut-off. -/
theorem IsSmoothOnTwoPointsIn.fun_smul_of_tsupport (hO : IsOpen O)
    (h : IsSmoothOnTwoPointsIn P O η) {f : P.M × P.M → ℝ}
    (hf : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ f) (hfO : tsupport f ⊆ O) :
    IsSmoothOnTwoPointsIn P univ (fun z => f z • η z) := by
  refine isSmoothOnTwoPointsIn_of_local isOpen_univ fun z _ => ?_
  by_cases hz : z ∈ O
  · exact ⟨O, hO, hz, h.fun_smul hf⟩
  · refine ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl, fun h' => hz (hfO h'), ?_⟩
    refine (isSmoothOnTwoPointsIn_of_isSmoothFormOn (η := (0 : P.PairForm q))
      Manifold.isSmoothFormOn_zero).congr (isClosed_tsupport f).isOpen_compl fun z' hz' _ => ?_
    ext v
    show f z' • η z' v = 0
    rw [image_eq_zero_of_notMem_tsupport hz', zero_smul]

/-- **The exterior derivative.** -/
theorem IsSmoothOnTwoPointsIn.extDeriv (hO : IsOpen O) (h : IsSmoothOnTwoPointsIn P O η) :
    IsSmoothOnTwoPointsIn P O
      (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  refine ⟨h.1.extDeriv (isOpen_inter_offDiagonal hO), fun x₀ => ?_⟩
  obtain ⟨F, hF, hFe⟩ := h.2 x₀
  set D := regionDomain P O x₀
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_regionDomain hO x₀
  refine ⟨extDerivWithin F D,
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (NearbyPair n) ℝ).contDiff.comp_contDiffOn
      (hF.fderivWithin hu (by simp)), fun c hc ht hr => ?_⟩
  have hn : ∀ d : NearbyPair n, d ∈ D →
      fderivWithin ℝ nearbyPairMap D d = fderiv ℝ nearbyPairMap d := fun d hd =>
    ((contDiff_nearbyPairMap (n := n)).differentiable (by simp) d).fderivWithin (hu d hd)
  have hzt := nearbyPairMap_mem_target hc.1
  have hsymm := extChartAt_prod_symm_nearbyPairMap (P := P) x₀ c
  have hmem : (extChartAt II (x₀, x₀)).symm (nearbyPairMap c) ∈ O ∩ {z | z.1 ≠ z.2} := by
    rw [hsymm]
    exact ⟨hc.2, nearbyPoints_fst_ne_snd hc.1 ht hr⟩
  have hd := (h.1 _ hmem).differentiableWithinAt (by simp)
  have hdc : DifferentiableWithinAt ℝ (Manifold.formInChartB II (x₀, x₀) η) (range II)
      (nearbyPairMap c) :=
    (Manifold.contDiffWithinAt_formInChart (x₀, x₀) hzt (h.1 _ hmem)).differentiableWithinAt
      (by simp)
  have hev : F =ᶠ[𝓝[D] c] fun d => (Manifold.formInChartB II (x₀, x₀) η
      (nearbyPairMap d)).compContinuousLinearMap (fderivWithin ℝ nearbyPairMap D d) := by
    have hpos : ∀ᶠ d in 𝓝[D] c, 0 < d.2.1 ∧ 0 < d.2.2.2.1 :=
      mem_nhdsWithin_of_mem_nhds (((isOpen_lt continuous_const
        (continuous_snd.fst : Continuous fun d : NearbyPair n => d.2.1)).inter
        (isOpen_lt continuous_const
          (continuous_snd.snd.snd.fst : Continuous fun d : NearbyPair n => d.2.2.2.1))).mem_nhds
        ⟨ht, hr⟩)
    filter_upwards [hpos, self_mem_nhdsWithin] with d hd' hdD
    rw [hn d hdD]
    exact hFe d hdD hd'.1 hd'.2
  rw [hev.extDerivWithin_eq_of_mem hc,
    extDerivWithin_pullback (t := range II) hdc contDiff_nearbyPairMap.contDiffWithinAt
      PuncturedSpaceForms.two_le_top hu (regionDomain_subset_closure_interior hO x₀ hc) hc
      (fun d hd => extChartAt_target_subset_range _ (nearbyPairMap_mem_target hd.1)), hn c hc,
    nearbyReading, Manifold.formInChart_extDeriv_of_differentiableWithinAt (x₀, x₀) hzt hd]

section Parts

/-- Restriction. -/
theorem VanishesOnParts.mono (h : VanishesOnParts P O η) (hsub : O' ⊆ O) :
    VanishesOnParts P O' η :=
  ⟨fun z hz y hne hm => h.1 z hz y hne (hsub hm), fun z hz x hne hm => h.2 z hz x hne (hsub hm)⟩

/-- Forms agreeing at the pairs of distinct points in `O`. -/
theorem VanishesOnParts.congr (h : VanishesOnParts P O η)
    (he : ∀ z ∈ O, z.1 ≠ z.2 → η' z = η z) : VanishesOnParts P O η' := by
  constructor
  · intro z hz y hne hm
    rw [← h.1 z hz y hne hm]
    ext v
    simp only [Manifold.pullback_apply, Prod.map_apply, id_eq, he _ hm hne]
  · intro z hz x hne hm
    rw [← h.2 z hz x hne hm]
    ext v
    simp only [Manifold.pullback_apply, Prod.map_apply, id_eq, he _ hm hne]

/-- Sums. -/
theorem VanishesOnParts.add (h : VanishesOnParts P O η) (h' : VanishesOnParts P O η') :
    VanishesOnParts P O (η + η') := by
  constructor
  · intro z hz y hne hm
    rw [Manifold.pullback_add, Pi.add_apply, h.1 z hz y hne hm, h'.1 z hz y hne hm, add_zero]
  · intro z hz x hne hm
    rw [Manifold.pullback_add, Pi.add_apply, h.2 z hz x hne hm, h'.2 z hz x hne hm, add_zero]

/-- Multiples. -/
theorem VanishesOnParts.smul (a : ℝ) (h : VanishesOnParts P O η) :
    VanishesOnParts P O (a • η) := by
  constructor
  · intro z hz y hne hm
    rw [Manifold.pullback_smul, Pi.smul_apply, h.1 z hz y hne hm, smul_zero]
  · intro z hz x hne hm
    rw [Manifold.pullback_smul, Pi.smul_apply, h.2 z hz x hne hm, smul_zero]

/-- Differences. -/
theorem VanishesOnParts.sub (h : VanishesOnParts P O η) (h' : VanishesOnParts P O η') :
    VanishesOnParts P O (η - η') := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ η']
  exact h.add (h'.smul (-1))

/-- Products with functions. -/
theorem VanishesOnParts.fun_smul (h : VanishesOnParts P O η) (f : P.M × P.M → ℝ) :
    VanishesOnParts P O (fun z => f z • η z) := by
  constructor
  · intro z hz y hne hm
    ext v
    have := DFunLike.congr_fun (h.1 z hz y hne hm) v
    simp only [Manifold.pullback_apply] at this ⊢
    exact (congrArg (f _ • ·) this).trans (smul_zero _)
  · intro z hz x hne hm
    ext v
    have := DFunLike.congr_fun (h.2 z hz x hne hm) v
    simp only [Manifold.pullback_apply] at this ⊢
    exact (congrArg (f _ • ·) this).trans (smul_zero _)

/-- A pull-back that is zero near a point has zero derivative there. -/
theorem pullback_extDeriv_eq_zero {X : Type*} [TopologicalSpace X] {EX : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
    {J : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [IsManifold J ∞ X] {j : X → P.M × P.M}
    (hj : ContMDiff J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ j) {x : X}
    (hη : ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (j x) η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (j x) (j x)))
    (h0 : ∀ᶠ x' in 𝓝 x,
      Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j η x' = 0) :
    Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j
      (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) x = 0 := by
  rw [← Manifold.extDeriv_pullback_apply (Eventually.of_forall fun x' => hj x')
    (hη.differentiableWithinAt (by simp)),
    Manifold.extDeriv_congr_of_eventuallyEq (η' := 0) h0]
  have h := congrFun (Manifold.extDeriv_smul (I := J) (0 : ℝ)
    (0 : (x' : X) → TangentSpace J x' [⋀^Fin q]→L[ℝ] ℝ)) x
  simpa using h

/-- **The derivative keeps the vanishing.** -/
theorem VanishesOnParts.extDeriv (hO : IsOpen O) (h : VanishesOnParts P O η)
    (hη : IsSmoothOnTwoPointsIn P O η) :
    VanishesOnParts P O (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) := by
  constructor
  · intro z hz y hne hm
    have hj : ContMDiff ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
        (Prod.map P.incl (id : P.M → P.M)) := P.smooth_incl.prodMap contMDiff_id
    refine pullback_extDeriv_eq_zero (η := η) hj (x := (z, y)) (hη.1 _ ⟨hm, hne⟩) ?_
    filter_upwards [((P.isClopen_aPart.2.preimage continuous_fst).inter
      ((isOpen_inter_offDiagonal hO).preimage hj.continuous)).mem_nhds (x := (z, y))
        ⟨hz, hm, hne⟩] with x hx
    exact h.1 x.1 hx.1 x.2 hx.2.2 hx.2.1
  · intro z hz x hne hm
    have hj : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
        (Prod.map (id : P.M → P.M) P.incl) := contMDiff_id.prodMap P.smooth_incl
    refine pullback_extDeriv_eq_zero (η := η) hj (x := (x, z)) (hη.1 _ ⟨hm, hne⟩) ?_
    filter_upwards [((P.isClopen_aPart.1.isOpen_compl.preimage continuous_snd).inter
      ((isOpen_inter_offDiagonal hO).preimage hj.continuous)).mem_nhds (x := (x, z))
        ⟨hz, hm, hne⟩] with w hw
    exact h.2 w.2 hw.1 w.1 hw.2.2 hw.2.1

end Parts

end BVBFV
