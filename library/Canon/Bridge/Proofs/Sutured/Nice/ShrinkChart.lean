/-
A finger chart in a neighbourhood of its segment.
-/
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions

/-!
# Shrinking the chart of a finger

A chart for a finger can be shrunk into any open set that holds the closed segment across its
strip, keeping the segment, the strip and the two sides.

## Main results

* `Sutured.Nice.exists_shrink`.
-/

noncomputable section

open Set Filter Topology Function Metric Canon.Floer.Heegaard
open Canon.Floer.Heegaard.Examples (E2)
open scoped Manifold ContDiff

namespace Sutured.Nice

/-- An increasing chart of an interval about `[0, 1]` onto the line that fixes `0` and `1`. -/
theorem exists_stretch {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : OpenPartialHomeomorph ℝ ℝ, g.source = Ioo (-δ) (1 + δ) ∧ g.target = univ ∧
      ContDiffOn ℝ ∞ g g.source ∧ ContDiffOn ℝ ∞ g.symm g.target ∧
      (∀ t ∈ g.source, ∃ a, 0 < a ∧ HasDerivAt g a t) ∧ g 0 = 0 ∧ g 1 = 1 ∧
      StrictMonoOn g g.source := by
  set r : ℝ := 1 / 2 + δ
  have hr : 0 < r := by positivity
  set S := intervalStretch r hr
  have hS : ∀ t, S t = Real.tan (Real.pi / 2 * (r⁻¹ * t)) := fun t => by
    show Examples.lineChart 0 (r⁻¹ * t) = _
    rw [Examples.lineChart_apply, Nat.cast_zero, sub_zero]
  have hmem : ∀ {t}, |t| < r → Real.pi / 2 * (r⁻¹ * t) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun {t} ht => by
      have h : |r⁻¹ * t| < 1 := by
        rwa [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_one₀ hr]
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      constructor <;> nlinarith [Real.pi_pos]
  have hhalf : |(1 / 2 : ℝ)| < r := by rw [abs_of_pos one_half_pos]; simp [r, hδ]
  set κ : ℝ := 1 / (2 * S (1 / 2))
  have hpos : 0 < S (1 / 2) :=
    hS _ ▸ Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (hmem hhalf).2
  have hκ : 0 < κ := by positivity
  let A : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ κ hκ.ne').trans (Homeomorph.addRight (1 / 2))
  let g : OpenPartialHomeomorph ℝ ℝ :=
    (Homeomorph.addRight (-1 / 2 : ℝ)).toOpenPartialHomeomorph ≫ₕ (S ≫ₕ A.toOpenPartialHomeomorph)
  have hg : ∀ t, g t = κ * S (t + -1 / 2) + 1 / 2 := fun t => rfl
  have hsrc : g.source = Ioo (-δ) (1 + δ) := by
    ext t
    show (True ∧ t + -1 / 2 ∈ (S ≫ₕ A.toOpenPartialHomeomorph).source) ↔ _
    rw [true_and, OpenPartialHomeomorph.trans_source]
    simp only [Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      S, mem_source_intervalStretch, abs_lt, mem_Ioo, r]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hST : S.target = univ :=
    eq_univ_of_forall fun y => ⟨trivial, trivial⟩
  have hS1 : ContDiffOn ℝ ∞ S S.source :=
    (Examples.contDiffOn_lineChart 0).comp
      (contDiff_const.mul contDiff_id).contDiffOn fun _ h => h.2
  have hS2 : ContDiffOn ℝ ∞ S.symm S.target :=
    (contDiff_const.mul contDiff_id).comp_contDiffOn
      ((Examples.contDiffOn_lineChart_symm 0).mono inter_subset_left)
  refine ⟨g, hsrc, eq_univ_of_forall fun y => ⟨⟨trivial, hST ▸ trivial⟩, trivial⟩, ?_, ?_,
    fun t ht => ?_, ?_, ?_, ?_⟩
  · refine ((contDiff_const (c := κ)).contDiffOn.mul ((hS1.comp
      (contDiff_id.add contDiff_const).contDiffOn fun t ht => ?_))).add contDiffOn_const
    exact ht.2.1
  · show ContDiffOn ℝ ∞ (fun y => S.symm (κ⁻¹ * (y + -(1 / 2))) + -(-1 / 2)) _
    refine (ContDiffOn.comp hS2 (contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffOn
      fun y _ => hST ▸ trivial).add contDiffOn_const
  · obtain ⟨a, ha, hd⟩ := Examples.hasDerivAt_lineChart (i := 0) ht.2.1.2
    exact ⟨κ * (a * (r⁻¹ * 1) * 1), by positivity,
      (((hd.comp _ ((hasDerivAt_id _).const_mul r⁻¹)).comp t
        ((hasDerivAt_id t).add_const (-1 / 2))).const_mul κ).add_const (1 / 2)⟩
  · rw [hg, show (0 : ℝ) + -1 / 2 = -(1 / 2) by norm_num, hS, mul_neg, mul_neg, Real.tan_neg,
      ← hS]
    simp only [κ]
    field_simp
    ring
  · rw [hg, show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num]
    simp only [κ]
    field_simp
    ring
  · intro x hx y hy hxy
    rw [hsrc, mem_Ioo] at hx hy
    have hb : ∀ {z : ℝ}, -δ < z → z < 1 + δ → |z + -1 / 2| < r := fun {z} h1 h2 => by
      rw [abs_lt]
      constructor <;> simp only [r] <;> linarith
    rw [hg, hg, hS, hS]
    have := Real.strictMonoOn_tan (hmem (hb hx.1 hx.2)) (hmem (hb hy.1 hy.2))
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith : x + -1 / 2 < y + -1 / 2)
        (inv_pos.2 hr)) (by positivity))
    linarith [mul_lt_mul_of_pos_left this hκ]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- A finger chart shrinks into every open set that holds its closed segment. -/
theorem exists_shrink (c : H.FingerChart o) {U : Set S} (hU : IsOpen U)
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, c.chart.symm !₂[0, y] ∈ U) :
    ∃ c' : H.FingerChart o, c'.chart.source ⊆ U ∧
      (∀ y ∈ ({0, 1} : Set ℝ), c'.chart.symm !₂[0, y] = c.chart.symm !₂[0, y]) ∧
      c'.stripRegion = c.stripRegion ∧
      (∀ (P : Filter ℝ) (p : ℝ → S), Tendsto p P (𝓝 (c.chart.symm !₂[0, 0])) →
        (∀ᶠ w in P, p w ∈ c.chart.source ∧ 0 < c.chart (p w) 1) →
          ∀ᶠ w in P, p w ∈ c'.chart.source ∧ 0 < c'.chart (p w) 1) ∧
      ∀ (P : Filter ℝ) (p : ℝ → S), Tendsto p P (𝓝 (c.chart.symm !₂[0, 1])) →
        (∀ᶠ w in P, p w ∈ c.chart.source ∧ c.chart (p w) 1 < 1) →
          ∀ᶠ w in P, p w ∈ c'.chart.source ∧ c'.chart (p w) 1 < 1 := by
  set K : Set E2 := (fun y => !₂[0, y]) '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKU : K ⊆ c.chart.symm ⁻¹' U := image_subset_iff.2 hseg
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open
    (hU.preimage c.continuous_symm) hKU
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ < ε := ⟨ε / 3, by positivity, by linarith⟩
  obtain ⟨g, hgs, hgt, hg1, hg2, hg3, hg0, hg01, hgm⟩ := exists_stretch hδ
  set f := intervalStretch δ hδ
  have hf0 : f 0 = 0 := by
    show Examples.lineChart 0 (δ⁻¹ * 0) = 0
    simp [Examples.lineChart_apply]
  have hf1 : ContDiffOn ℝ ∞ f f.source :=
    (Examples.contDiffOn_lineChart 0).comp
      (contDiff_const.mul contDiff_id).contDiffOn fun _ h => h.2
  have hf2 : ContDiffOn ℝ ∞ f.symm f.target :=
    (contDiff_const.mul contDiff_id).comp_contDiffOn
      ((Examples.contDiffOn_lineChart_symm 0).mono inter_subset_left)
  have hf3 : ∀ t ∈ f.source, ∃ a, 0 < a ∧ HasDerivAt f a t := fun t ht => by
    obtain ⟨a, ha, hd⟩ := Examples.hasDerivAt_lineChart ht.2
    exact ⟨a * (δ⁻¹ * 1), by positivity, hd.comp t ((hasDerivAt_id t).const_mul δ⁻¹)⟩
  have hft : f.target = univ := eq_univ_of_forall fun y => ⟨trivial, trivial⟩
  set b := Examples.boxChart f g
  have hbt : ∀ v, v ∈ b.target := fun v => ⟨hft ▸ trivial, hgt ▸ trivial⟩
  have hbU : ∀ v ∈ b.source, c.chart.symm v ∈ U := fun v hv => by
    have h0 := mem_source_intervalStretch.1 hv.1
    have h1 : -δ < v 1 ∧ v 1 < 1 + δ := by have := hv.2; rwa [hgs] at this
    refine hεU (mem_thickening_iff.2 ⟨!₂[0, max 0 (min (v 1) 1)],
      ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rfl⟩, ?_⟩)
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hε]
    have e : |v 1 - max 0 (min (v 1) 1)| ≤ δ := by
      rw [abs_le]
      rcases le_total (v 1) 0 with h | h <;> rcases le_total (v 1) 1 with h' | h' <;>
        simp [h, h'] <;> first | linarith | (constructor <;> linarith)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero, sq_abs]
    nlinarith [abs_lt.1 h0, abs_le.1 e]
  let c' : H.FingerChart o :=
    { chart := c.chart ≫ₕ b
      isPositive := c.isPositive.trans (Examples.isPositiveChart_boxChart hf1 hg1 hf2 hg2 hf3 hg3)
      target_eq := eq_univ_of_forall fun v => ⟨hbt v, c.mem_target _⟩
      base_notMem := fun l hl => c.base_notMem l hl.1
      alpha_iff := fun z hz => by
        rw [c.alpha_iff z hz.1]
        show c.chart z 1 = 1 ↔ g (c.chart z 1) = 1
        refine ⟨fun h => by rw [h, hg01], fun h => g.injOn hz.2.2 ?_ (h.trans hg01.symm)⟩
        rw [hgs]; constructor <;> linarith
      beta_iff := fun z hz => by
        rw [c.beta_iff z hz.1]
        show c.chart z 1 = 0 ↔ g (c.chart z 1) = 0
        refine ⟨fun h => by rw [h, hg0], fun h => g.injOn hz.2.2 ?_ (h.trans hg0.symm)⟩
        rw [hgs]; constructor <;> linarith }
  have hsymm : ∀ v, c'.chart.symm v = c.chart.symm (b.symm v) := fun v => rfl
  have hseg' : ∀ y ∈ ({0, 1} : Set ℝ), c'.chart.symm !₂[0, y] = c.chart.symm !₂[0, y] := by
    intro y hy
    rw [hsymm]
    congr 1
    have hsm : (!₂[0, y] : E2) ∈ b.source := by
      refine ⟨mem_source_intervalStretch.2 (by simpa using hδ), ?_⟩
      rcases hy with rfl | rfl <;> rw [hgs] <;> simp <;> constructor <;> linarith
    have hb : b !₂[0, y] = !₂[0, y] := by
      rw [Examples.boxChart_apply]
      rcases hy with rfl | rfl <;> simp [hf0, hg0, hg01]
    conv_lhs => rw [← hb]
    exact b.left_inv hsm
  refine ⟨c', fun z hz => ?_, hseg', ?_, fun P p hp hev => ?_, fun P p hp hev => ?_⟩
  · rw [← c.chart.left_inv hz.1]
    exact hbU _ hz.2
  · refine CurveSystem.eq_of_mem_regionSet (c'.symm_mem_stripRegion (v := !₂[0, 1 / 2])
      (by norm_num)) ?_
    rw [hsymm]
    refine c.symm_mem_stripRegion ⟨?_, ?_⟩ <;> show _ < _
    · show 0 < g.symm (1 / 2)
      by_contra! hle
      have h1 := hgm.monotoneOn (g.map_target (hgt ▸ trivial : (1 / 2 : ℝ) ∈ g.target))
        (by rw [hgs]; constructor <;> linarith) hle
      rw [g.right_inv (hgt ▸ trivial), hg0] at h1
      norm_num at h1
    · show g.symm (1 / 2) < 1
      by_contra! hle
      have h1 := hgm.monotoneOn (by rw [hgs]; constructor <;> linarith)
        (g.map_target (hgt ▸ trivial : (1 / 2 : ℝ) ∈ g.target)) hle
      rw [g.right_inv (hgt ▸ trivial), hg01] at h1
      norm_num at h1
  · have hz : c.chart.symm !₂[0, 0] ∈ c'.chart.source := by
      rw [← hseg' 0 (Or.inl rfl)]
      exact c'.symm_mem_source _
    filter_upwards [hp.eventually (c'.chart.open_source.mem_nhds hz), hev] with w hw h
    refine ⟨hw, ?_⟩
    show 0 < g (c.chart (p w) 1)
    rw [← hg0]
    exact hgm (by rw [hgs]; constructor <;> linarith) hw.2.2 h.2
  · have hz : c.chart.symm !₂[0, 1] ∈ c'.chart.source := by
      rw [← hseg' 1 (Or.inr rfl)]
      exact c'.symm_mem_source _
    filter_upwards [hp.eventually (c'.chart.open_source.mem_nhds hz), hev] with w hw h
    refine ⟨hw, ?_⟩
    show g (c.chart (p w) 1) < 1
    rw [← hg01]
    exact hgm hw.2.2 (by rw [hgs]; constructor <;> linarith) h.2

end Sutured.Nice
