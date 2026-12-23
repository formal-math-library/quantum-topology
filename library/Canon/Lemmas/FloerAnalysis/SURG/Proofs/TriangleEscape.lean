/-
Regions of a lower and a thin family reach outside the thin bands and the thin cross.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegionsMeet
import Canon.Lemmas.FloerAnalysis.SURG.TriangleProfiles
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.TriangleStrands

/-!
# Escape from the thin sets

Next to a core, the meridian or the longitude the lower circles are strands of bounded slope over
the height and a thin family is a flat graph; in a square about the crossing of the two axes there
is no lower circle and the thin family is a line or the falling middle curve.  So for a small
width every component off the lower circles and one thin family reaches outside the thin bands
and the thin cross.

## Main results

* `FloerAnalysis.Surgery.exists_hasStrands_periodic`: strands in periodic coordinates.
* `FloerAnalysis.Surgery.exists_corner_of_falling`: the cells of a falling graph in a square reach
  its corners.
* `FloerAnalysis.Surgery.TriangleFrame.exists_escape_of_local`,
  `FloerAnalysis.Surgery.TriangleFrame.exists_escape`: the escape.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery

/-- **Strands in periodic coordinates.**  A family that crosses the axis of periodic coordinates is
near it, uniformly in the position, a graph over the height. -/
theorem exists_hasStrands_periodic {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {G : ℝ × ℝ → S} {ρ : ℝ} (hρ : 0 < ρ)
    (hper : ∀ (x : ℝ × ℝ) (m : ℤ), G (x.1 + m, x.2) = G x)
    (hloc : ∀ x : ℝ × ℝ, |x.2| ≤ ρ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x)
    (hinj : ∀ x y : ℝ × ℝ, |x.2| ≤ ρ → |y.2| ≤ ρ → G x = G y →
      x.2 = y.2 ∧ ∃ m : ℤ, x.1 - y.1 = m)
    {a : Fin d → Circle → S} (ha : IsCurveFamily a) {b : Circle → S}
    (hb1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b (Circle.exp θ))
    (hb : ∀ s : ℝ, b (Circle.exp s) = G (s / (2 * π), 0))
    (hab : ∀ k u v, a k u = b v → (conj (velocity (a k) u) * velocity b v).im ≠ 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, ∀ u, HS.HasStrands G (circleSet a) q.1 q.2 u := by
  obtain ⟨⟨r, L⟩, hstr, hr, hL⟩ := ((HS.eventually_hasStrands (isBand_bend hρ hper hloc hinj) ha
    hb1 (fun s => by simp only [Real.sin_zero, mul_zero, hb]) hab).and
    (prod_mem_prod (Ioo_mem_nhdsGT one_pos) (eventually_ge_atTop (0 : ℝ)))).exists
  simp only [mem_Ioo, mem_ofPred_eq] at hstr hr hL
  have h2π := Real.two_pi_pos
  have harc : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
      |Real.arcsin x - Real.arcsin y| ≤ 2 * |x - y| := fun {x y} hx hy => by
    refine (convex_Icc (-(1 / 2) : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.arcsin) (f' := fun z => 1 / √(1 - z ^ 2))
      (fun z hz => (Real.hasDerivAt_arcsin (by linarith [hz.1]) (by linarith [hz.2])).hasDerivWithinAt)
      (fun z hz => ?_) (abs_le.1 hy) (abs_le.1 hx)
    have hsq : 1 / 2 ≤ √(1 - z ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [hz.1, hz.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    linarith
  filter_upwards [prod_mem_prod
    (Ioo_mem_nhdsGT (show 0 < min (ρ * r / 2) (r / (2 * π)) by have := hr.1; positivity))
    (eventually_ge_atTop (L / (π * ρ)))] with q ⟨hq, hqL⟩ u
  obtain ⟨hq1, hq2⟩ := hq
  rw [lt_min_iff] at hq2
  obtain ⟨σ, hσ, hgr⟩ := hstr (u * (2 * π))
  have hfrac : ∀ {t : ℝ}, |t| < q.1 → |t / ρ| ≤ 1 / 2 ∧ |Real.arcsin (t / ρ)| < r := fun {t} ht => by
    have h1 : |t / ρ| < r / 2 := by
      rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ]
      nlinarith [hq2.1]
    have h2 : |t / ρ| ≤ 1 / 2 := by linarith [hr.2]
    refine ⟨h2, ?_⟩
    have := harc h2 (y := 0) (by norm_num)
    rw [Real.arcsin_zero, sub_zero, sub_zero] at this
    linarith
  refine ⟨fun t => σ (Real.arcsin (t / ρ)) / (2 * π), fun t t' ht ht' => ?_, fun p hp₁ hp₂ => ?_⟩
  · rw [div_sub_div_same, abs_div, abs_of_pos h2π, div_le_iff₀ h2π]
    refine ((hσ _ _ (hfrac ht).2 (hfrac ht').2).trans
      (mul_le_mul_of_nonneg_left (harc (hfrac ht).1 (hfrac ht').1) hL)).trans ?_
    rw [div_sub_div_same, abs_div, abs_of_pos hρ]
    have : L / (π * ρ) * |t - t'| ≤ q.2 * |t - t'| :=
      mul_le_mul_of_nonneg_right hqL (abs_nonneg _)
    calc L * (2 * (|t - t'| / ρ)) = L / (π * ρ) * |t - t'| * (2 * π) := by
          field_simp
      _ ≤ q.2 * |t - t'| * (2 * π) := mul_le_mul_of_nonneg_right this h2π.le
  · have hbox : |(p.1 * (2 * π), Real.arcsin (p.2 / ρ)).1 - u * (2 * π)| < r := by
      show |p.1 * (2 * π) - u * (2 * π)| < r
      rw [← sub_mul, abs_mul, abs_of_pos h2π, ← lt_div_iff₀ h2π]
      linarith [hq2.2]
    have := hgr (p.1 * (2 * π), Real.arcsin (p.2 / ρ)) hbox (hfrac hp₂).2
    simp only [mul_div_cancel_right₀ _ h2π.ne'] at this
    rw [Real.sin_arcsin (by linarith [(abs_le.1 (hfrac hp₂).1).1])
      (by linarith [(abs_le.1 (hfrac hp₂).1).2]), mul_div_cancel₀ _ hρ.ne'] at this
    rw [this, eq_div_iff h2π.ne']

/-- **The cells of a falling graph in a square reach its corners.**  Between the translates by
integers of a falling continuous graph, over a square on whose two upper corners the height above
the graph is in `(-1, 1)` and on whose lower left corner above `-2`, a point off the translates is
joined inside the square to a corner. -/
theorem exists_corner_of_falling {d : ℝ → ℝ} (hd : Continuous d) (hanti : Antitone d) {b : ℝ}
    (hb : 0 < b) (hne : b - d b < 1) (hnw : -1 < b - d (-b)) (hnw' : b - d (-b) < 0)
    (hsw : -2 < -b - d (-b)) {x : ℝ × ℝ} (hx : |x.1| ≤ b ∧ |x.2| ≤ b)
    (hoff : ∀ n : ℤ, x.2 ≠ d x.1 + n) :
    ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∀ z ∈ C, |z.1| ≤ b ∧ |z.2| ≤ b) ∧
      (∃ y ∈ C, |y.1| = b ∧ |y.2| = b) ∧ ∀ z ∈ C, ∀ n : ℤ, z.2 ≠ d z.1 + n := by
  obtain ⟨hx1, hx2⟩ := hx
  have hu := abs_le.1 hx1
  have hv := abs_le.1 hx2
  have hint : ∀ {a : ℝ} {k : ℤ}, (k : ℝ) < a → a < k + 1 → ∀ n : ℤ, a ≠ n := fun {a k} h₁ h₂ n e => by
    subst e
    have a' : k < n := by exact_mod_cast h₁
    have b' : n < k + 1 := by exact_mod_cast h₂
    omega
  set τ := x.2 - d x.1 with hτ
  have hτn : ∀ n : ℤ, τ ≠ n := fun n e => hoff n (by linarith)
  have hoffz : ∀ {z : ℝ × ℝ} {k : ℤ}, (k : ℝ) < z.2 - d z.1 → z.2 - d z.1 < k + 1 →
      ∀ n : ℤ, z.2 ≠ d z.1 + n := fun {z k} h₁ h₂ n e => hint h₁ h₂ n (by linarith)
  have hbb : |b| = b ∧ |(-b)| = b := ⟨abs_of_pos hb, by rw [abs_neg, abs_of_pos hb]⟩
  rcases lt_trichotomy τ 0 with hneg | h0 | hpos
  · rcases lt_trichotomy τ (-1) with hlow | h1 | hmid
    · -- below: to the lower left corner
      refine ⟨Icc (-b) x.1 ×ˢ Icc (-b) x.2, isPreconnected_Icc.prod isPreconnected_Icc,
        ⟨⟨hu.1, le_rfl⟩, hv.1, le_rfl⟩, fun z hz => ⟨abs_le.2 ⟨hz.1.1, hz.1.2.trans hu.2⟩,
          abs_le.2 ⟨hz.2.1, hz.2.2.trans hv.2⟩⟩,
        ⟨(-b, -b), ⟨⟨le_rfl, hu.1⟩, le_rfl, hv.1⟩, hbb.2, hbb.2⟩,
        fun z hz => hoffz (k := -2) ?_ ?_⟩
      · push_cast
        linarith [hanti hz.1.1, hz.2.1]
      · push_cast
        linarith [hanti hz.1.2, hz.2.2]
    · exact absurd (by simpa using h1) (hτn (-1))
    · -- between: along the level of the height, then up to the upper left corner
      set g : ℝ → ℝ := fun u => min b (d u + τ) with hg
      have hgu : ∀ u ∈ Icc (-b) x.1, x.2 ≤ g u ∧ g u ≤ b := fun u hu' =>
        ⟨le_min hv.2 (by linarith [hanti hu'.2]), min_le_left _ _⟩
      have hgx : g x.1 = x.2 := by
        simp only [hg, hτ, add_sub_cancel]
        exact min_eq_right hv.2
      have hp : ∀ u ∈ Icc (-b) x.1, -1 < g u - d u ∧ g u - d u < 0 := fun u hu' => by
        refine ⟨?_, by linarith [min_le_right b (d u + τ)]⟩
        have := hanti hu'.1
        rcases min_choice b (d u + τ) with e | e <;> simp only [hg, e] <;> linarith
      have hc : Continuous fun u => (u, g u) :=
        continuous_id.prodMk (continuous_const.min (hd.add continuous_const))
      refine ⟨((fun u => (u, g u)) '' Icc (-b) x.1) ∪ {-b} ×ˢ Icc (g (-b)) b, ?_,
        Or.inl ⟨x.1, ⟨hu.1, le_rfl⟩, Prod.ext rfl hgx⟩, ?_,
        ⟨(-b, b), Or.inr ⟨rfl, (hgu _ ⟨le_rfl, hu.1⟩).2, le_rfl⟩, hbb.2, hbb.1⟩, ?_⟩
      · exact IsPreconnected.union (-b, g (-b)) ⟨-b, ⟨le_rfl, hu.1⟩, rfl⟩
          ⟨rfl, le_rfl, (hgu _ ⟨le_rfl, hu.1⟩).2⟩ (isPreconnected_Icc.image _ hc.continuousOn)
          (isPreconnected_singleton.prod isPreconnected_Icc)
      · rintro z (⟨u, hu', rfl⟩ | ⟨hz1, hz2⟩)
        · exact ⟨abs_le.2 ⟨hu'.1, hu'.2.trans hu.2⟩,
            abs_le.2 ⟨hv.1.trans (hgu u hu').1, (hgu u hu').2⟩⟩
        · rw [mem_singleton_iff] at hz1
          exact ⟨by rw [hz1, hbb.2],
            abs_le.2 ⟨(hv.1.trans (hgu _ ⟨le_rfl, hu.1⟩).1).trans hz2.1, hz2.2⟩⟩
      · rintro z (⟨u, hu', rfl⟩ | ⟨hz1, hz2⟩)
        · exact hoffz (k := -1) (by push_cast; exact (hp u hu').1)
            (by push_cast; linarith [(hp u hu').2])
        · rw [mem_singleton_iff] at hz1
          refine hoffz (k := -1) ?_ ?_ <;> rw [hz1] <;> push_cast
          · linarith [(hp _ ⟨le_rfl, hu.1⟩).1, hz2.1]
          · linarith [hz2.2]
  · exact absurd (by simpa using h0) (hτn 0)
  · -- above: to the upper right corner
    refine ⟨Icc x.1 b ×ˢ Icc x.2 b, isPreconnected_Icc.prod isPreconnected_Icc,
      ⟨⟨le_rfl, hu.2⟩, le_rfl, hv.2⟩, fun z hz => ⟨abs_le.2 ⟨hu.1.trans hz.1.1, hz.1.2⟩,
        abs_le.2 ⟨hv.1.trans hz.2.1, hz.2.2⟩⟩,
      ⟨(b, b), ⟨⟨hu.2, le_rfl⟩, hv.2, le_rfl⟩, hbb.1, hbb.1⟩, fun z hz => hoffz (k := 0) ?_ ?_⟩
    · push_cast
      linarith [hanti hz.1.1, hz.2.1]
    · push_cast
      linarith [hanti hz.1.2, hz.2.2]

/-- A point off the first axis is joined in a square, off the axis, to a corner. -/
theorem exists_corner_of_axis {b : ℝ} (hb : 0 < b) {x : ℝ × ℝ} (hx : |x.1| ≤ b ∧ |x.2| ≤ b)
    (h0 : x.1 ≠ 0) :
    ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∀ z ∈ C, |z.1| ≤ b ∧ |z.2| ≤ b) ∧
      (∃ y ∈ C, |y.1| = b ∧ |y.2| = b) ∧ ∀ z ∈ C, z.1 ≠ 0 := by
  obtain ⟨hu, hv⟩ := hx
  rw [abs_le] at hu hv
  rcases lt_or_gt_of_ne h0 with h | h
  · exact ⟨Icc (-b) x.1 ×ˢ Icc (-b) b, isPreconnected_Icc.prod isPreconnected_Icc,
      ⟨⟨hu.1, le_rfl⟩, hv⟩, fun z hz => ⟨abs_le.2 ⟨hz.1.1, by linarith [hz.1.2]⟩, abs_le.2 hz.2⟩,
      ⟨(-b, b), ⟨⟨le_rfl, hu.1⟩, by linarith, le_rfl⟩, by simp [abs_of_pos hb],
        abs_of_pos hb⟩, fun z hz => (hz.1.2.trans_lt h).ne⟩
  · exact ⟨Icc x.1 b ×ˢ Icc (-b) b, isPreconnected_Icc.prod isPreconnected_Icc,
      ⟨⟨le_rfl, hu.2⟩, hv⟩, fun z hz => ⟨abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩, abs_le.2 hz.2⟩,
      ⟨(b, b), ⟨⟨hu.2, le_rfl⟩, by linarith, le_rfl⟩, abs_of_pos hb,
        abs_of_pos hb⟩, fun z hz => (h.trans_le hz.1.1).ne'⟩

namespace TriangleFrame

/-- The meridian family and the third family on the cross are the two axes. -/
theorem torus_mem_axes_iff {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {z : ℝ × ℝ}
    (hz : z ∈ cross F.radius) :
    (F.torus z ∈ circleSet F.meridianSystem ↔ ∃ m : ℤ, z.1 = m) ∧
    (F.torus z ∈ circleSet (F.longitudeSystem ε) ↔ ∃ m : ℤ, z.2 = m) := by
  rw [circleSet_meridianSystem, circleSet_longitudeSystem]
  constructor <;> constructor
  · rintro (h | ⟨v, hv⟩)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact absurd hs (F.band_ne_torus i _ (by simp) z hz)
    · obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _ (F.meridian_mem_cross v) z hz hv
      simp only at hm
      exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    exact Or.inr ⟨z.2, F.torus_eq_of_sub ⟨-m, by push_cast; linarith⟩ ⟨0, by simp⟩⟩
  · rintro (h | ⟨u, hu⟩)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact absurd hs (F.band_ne_torus i _ (abs_longitudeGraph_lt hε hε' s) z hz)
    · obtain ⟨-, m, hm⟩ := F.torus_injective _ (F.longitude_mem_cross u) z hz hu
      simp only at hm
      exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    exact Or.inr ⟨z.1, F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-m, by push_cast; linarith⟩⟩

/-- **Escape from one family.**  With strands of slope `L` in boxes of half side `r` next to the
cores and the axes, a set that is next to them a flat graph and in the square about the origin
leaves a way to a corner, has with the lower circles only components that reach outside the thin
sets. -/
theorem exists_escape_of_local {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {t : ℕ} (F : TriangleFrame S t) {r L δ ε : ℝ} (hrb : r < F.radius / 4)
    (hL : 1 ≤ L) (hsb : ∀ i s, HS.HasStrands (F.band i) (circleSet F.lower) r L s)
    (hsl : ∀ u, HS.HasStrands F.torus (circleSet F.lower) r L u)
    (hsm : ∀ u, HS.HasStrands (fun z => F.torus (z.2, z.1)) (circleSet F.lower) r L u)
    (hδ : 0 ≤ δ) (hδL : δ * L < 1) (hε : 0 < ε) (hεL : ε * (9 * L) < r) {B : Set S}
    (hBband : ∀ i, ∃ h : ℝ → ℝ, (∀ x y, |h x - h y| ≤ 2 * ε * |x - y|) ∧
      ∀ z : ℝ × ℝ, |z.2| < 1 → (F.band i z ∈ B ↔ z.2 = h z.1))
    (hBlong : ∀ u ∈ Ioo (F.radius / 2) (1 - F.radius / 2), ∃ h : ℝ → ℝ,
      (∀ x, |x - u| < r → |h x - h u| ≤ δ * |x - u|) ∧
      ∀ z : ℝ × ℝ, |z.1 - u| < r → |z.2| < r → (F.torus z ∈ B ↔ z.2 = h z.1))
    (hBmer : ∀ u ∈ Ioo (F.radius / 2) (1 - F.radius / 2), ∃ h : ℝ → ℝ,
      (∀ x, |x - u| < r → |h x - h u| ≤ δ * |x - u|) ∧
      ∀ z : ℝ × ℝ, |z.1 - u| < r → |z.2| < r → (F.torus (z.2, z.1) ∈ B ↔ z.2 = h z.1))
    (hBsq : ∀ x : ℝ × ℝ, |x.1| ≤ F.radius / 2 ∧ |x.2| ≤ F.radius / 2 → F.torus x ∉ B →
      ∃ C, IsPreconnected C ∧ x ∈ C ∧
        (∀ z ∈ C, |z.1| ≤ F.radius / 2 ∧ |z.2| ≤ F.radius / 2) ∧
        (∃ y ∈ C, |y.1| = F.radius / 2 ∧ |y.2| = F.radius / 2) ∧ ∀ z ∈ C, F.torus z ∉ B)
    {p : S} (hp : p ∈ (circleSet F.lower ∪ B)ᶜ) :
    ∃ q ∈ connectedComponentIn (circleSet F.lower ∪ B)ᶜ p,
      q ∉ (⋃ i, F.band i '' {x | |x.2| ≤ 3 * ε}) ∪ F.torus '' cross (2 * ε) := by
  have hR := F.radius_pos
  have hR2 := F.radius_lt
  set b := F.radius / 2 with hbdef
  have hb : 0 < b := half_pos hR
  have hε9 : 9 * ε ≤ ε * (9 * L) := by nlinarith
  have hεb : 4 * ε < b / 2 := by linarith
  have hcont : ∀ x ∈ cross F.radius, ContinuousAt F.torus x := fun x hx =>
    (F.torus_isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt
  -- points outside the thin sets
  have hthin : ∀ z ∈ cross F.radius, z ∉ cross (2 * ε) →
      F.torus z ∉ (⋃ i, F.band i '' {x | |x.2| ≤ 3 * ε}) ∪ F.torus '' cross (2 * ε) := by
    rintro z hz hz' (h | ⟨y, hy, he⟩)
    · obtain ⟨i, x, hx, he⟩ := mem_iUnion.1 h
      exact F.band_ne_torus i x (lt_of_le_of_lt hx (by linarith)) z hz he
    · have hy' : y ∈ cross F.radius := mem_cross.2 ((mem_cross.1 hy).imp
        (fun ⟨m, hm⟩ => ⟨m, by linarith⟩) fun ⟨m, hm⟩ => ⟨m, by linarith⟩)
      obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective y hy' z hz he
      refine hz' (mem_cross.2 ((mem_cross.1 hy).imp ?_ ?_)) <;> rintro ⟨j, hj⟩
      · exact ⟨j - m, by rwa [Int.cast_sub, ← hm, show z.1 - (j - (y.1 - z.1)) = y.1 - j by ring]⟩
      · exact ⟨j - n, by rwa [Int.cast_sub, ← hn, show z.2 - (j - (y.2 - z.2)) = y.2 - j by ring]⟩
  have hfar : ∀ {w : ℝ}, 2 * ε < |w| → |w| + 2 * ε < 1 → ∀ m : ℤ, ¬|w - m| < 2 * ε := by
    intro w h₁ h₂ m hm
    have h3 : |(m : ℝ)| < 1 := by linarith [abs_sub_abs_le_abs_sub (m : ℝ) w, abs_sub_comm w (m : ℝ)]
    rw [abs_lt] at h3
    have a' : (-1 : ℤ) < m := by exact_mod_cast h3.1
    have b' : m < (1 : ℤ) := by exact_mod_cast h3.2
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, sub_zero] at hm
    linarith
  set X := (circleSet F.lower ∪ B)ᶜ
  -- from a square
  have hsquare : ∀ x : ℝ × ℝ, |x.1| ≤ b ∧ |x.2| ≤ b → F.torus x ∈ X →
      ∃ q ∈ connectedComponentIn X (F.torus x),
        q ∉ (⋃ i, F.band i '' {x | |x.2| ≤ 3 * ε}) ∪ F.torus '' cross (2 * ε) := by
    intro x hx hxX
    obtain ⟨C, hC, hxC, hCb, ⟨y, hy, hy1, hy2⟩, hCB⟩ := hBsq x hx fun h => hxX (Or.inr h)
    have hCr : ∀ z ∈ C, z ∈ cross F.radius := fun z hz =>
      mem_cross.2 (Or.inr ⟨0, by simp; linarith [(hCb z hz).2]⟩)
    refine ⟨F.torus y, (hC.image _ fun z hz => (hcont z (hCr z hz)).continuousWithinAt)
      |>.subset_connectedComponentIn ⟨x, hxC, rfl⟩ ?_ ⟨y, hy, rfl⟩,
      hthin y (hCr y hy) fun h => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ (h | h)
      · exact F.lower_avoids z (by linarith [(hCb z hz).1]) (by linarith [(hCb z hz).2]) h
      · exact hCB z hz h
    · rcases mem_cross.1 h with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact hfar (w := y.1) (by linarith) (by linarith) m hm
      · exact hfar (w := y.2) (by linarith) (by linarith) m hm
  -- from a strip next to an axis
  have hstrip : ∀ (e : ℝ × ℝ → ℝ × ℝ), Continuous e → (∀ z r, e z ∈ cross r ↔ z ∈ cross r) →
      (∀ u, HS.HasStrands (fun z => F.torus (e z)) (circleSet F.lower) r L u) →
      (∀ u ∈ Ioo b (1 - b), ∃ h : ℝ → ℝ, (∀ x, |x - u| < r → |h x - h u| ≤ δ * |x - u|) ∧
        ∀ z : ℝ × ℝ, |z.1 - u| < r → |z.2| < r → (F.torus (e z) ∈ B ↔ z.2 = h z.1)) →
      ∀ x : ℝ × ℝ, x.1 ∈ Ioo b (1 - b) → |x.2| < 2 * ε → F.torus (e x) ∈ X →
      ∃ q ∈ connectedComponentIn X (F.torus (e x)),
        q ∉ (⋃ i, F.band i '' {x | |x.2| ≤ 3 * ε}) ∪ F.torus '' cross (2 * ε) := by
    intro e he hecross hs hB x hx1 hx2 hxX
    obtain ⟨h, hlip, hiff⟩ := hB x.1 hx1
    have hbox : ∀ z : ℝ × ℝ, |z.2| < r → e z ∈ cross F.radius := fun z hz =>
      (hecross z _).2 (mem_cross.2 (Or.inr ⟨0, by simp; linarith⟩))
    obtain ⟨q, hq1, hq2, hq3, hq⟩ := HS.exists_edge (G := fun z => F.torus (e z)) (p := x)
      (fun z hz => ((hcont _ (hbox z hz.2)).comp he.continuousAt).continuousWithinAt)
      (hs x.1) hδ hlip hδL hiff (η := 2 * ε) (by linarith) (by linarith)
      (by nlinarith) (by linarith) hx2.le hxX
    refine ⟨_, hq, hthin _ (hbox q (by linarith)) fun hc => ?_⟩
    rw [hecross, mem_cross] at hc
    obtain ⟨hq3a, hq3b⟩ := abs_lt.1 hq3
    rcases hc with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hq0 : 0 < q.1 := by linarith [hx1.1]
      refine hfar (w := q.1) ?_ ?_ m hm <;> rw [abs_of_pos hq0] <;> linarith [hx1.1, hx1.2]
    · exact hfar (w := q.2) hq1 (by linarith) m hm
  by_cases hpth : p ∈ (⋃ i, F.band i '' {x | |x.2| ≤ 3 * ε}) ∪ F.torus '' cross (2 * ε)
  swap
  · exact ⟨p, mem_connectedComponentIn hp, hpth⟩
  rcases hpth with hpb | ⟨x, hx, rfl⟩
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hpb
    obtain ⟨h, hlip, hiff⟩ := hBband i
    have hr1 : r < 1 := by linarith
    have hx3 : |x.2| ≤ 3 * ε := hx
    obtain ⟨q, hq1, hq2, -, hq⟩ := HS.exists_edge (p := x)
      (F.isBand i).contMDiff.continuous.continuousOn (hsb i x.1) (h := h) (M := 2 * ε)
      (by linarith) (fun y _ => hlip y x.1) (by nlinarith)
      (fun q _ hq => hiff q (hq.trans hr1)) (η := 3 * ε) (by linarith) (by linarith)
      (by nlinarith) (by linarith) hx3 hp
    refine ⟨_, hq, ?_⟩
    rintro (h' | ⟨y, hy, he⟩)
    · obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 h'
      have hz1 : |z.2| < 1 := lt_of_le_of_lt hz (by linarith)
      obtain rfl := F.band_disjoint j i z q hz1 (by linarith) he
      rw [mem_ofPred_eq, ((F.isBand j).injective z q hz1 (by linarith) he).1] at hz
      linarith
    · exact F.band_ne_torus i q (by linarith) y (mem_cross.2 ((mem_cross.1 hy).imp
        (fun ⟨m, hm⟩ => ⟨m, by linarith⟩) fun ⟨m, hm⟩ => ⟨m, by linarith⟩)) he.symm
  -- a point of the thin cross, moved next to the origin
  rcases mem_cross.1 hx with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- next to the meridian
    set n := ⌊x.2⌋
    have hfl := Int.floor_le x.2
    have hlt' := Int.lt_floor_add_one x.2
    rcases le_or_gt (x.2 - n) b with hv | hv
    · have e : F.torus x = F.torus (x.1 - m, x.2 - n) :=
        F.torus_eq_of_sub ⟨m, by simp⟩ ⟨n, by simp⟩
      rw [e] at hp ⊢
      exact hsquare _ ⟨by linarith, abs_le.2 ⟨by linarith, hv⟩⟩ hp
    rcases lt_or_ge (x.2 - n) (1 - b) with hv' | hv'
    · have e : F.torus x = F.torus (x.1 - m, x.2 - n) :=
        F.torus_eq_of_sub ⟨m, by simp⟩ ⟨n, by simp⟩
      rw [e] at hp ⊢
      exact hstrip (fun z => (z.2, z.1)) (by fun_prop)
        (fun z r => by simp only [mem_cross, or_comm]) hsm hBmer (x.2 - n, x.1 - m) ⟨hv, hv'⟩ hm hp
    · have e : F.torus x = F.torus (x.1 - m, x.2 - n - 1) :=
        F.torus_eq_of_sub ⟨m, by simp⟩ ⟨n + 1, by push_cast; ring⟩
      rw [e] at hp ⊢
      exact hsquare _ ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩ hp
  · -- next to the longitude
    set n := ⌊x.1⌋
    have hfl := Int.floor_le x.1
    have hlt' := Int.lt_floor_add_one x.1
    rcases le_or_gt (x.1 - n) b with hv | hv
    · have e : F.torus x = F.torus (x.1 - n, x.2 - m) :=
        F.torus_eq_of_sub ⟨n, by simp⟩ ⟨m, by simp⟩
      rw [e] at hp ⊢
      exact hsquare _ ⟨abs_le.2 ⟨by linarith, hv⟩, by linarith⟩ hp
    rcases lt_or_ge (x.1 - n) (1 - b) with hv' | hv'
    · have e : F.torus x = F.torus (x.1 - n, x.2 - m) :=
        F.torus_eq_of_sub ⟨n, by simp⟩ ⟨m, by simp⟩
      rw [e] at hp ⊢
      exact hstrip (fun z => z) continuous_id (fun _ _ => Iff.rfl) hsl hBlong
        (x.1 - n, x.2 - m) ⟨hv, hv'⟩ hm hp
    · have e : F.torus x = F.torus (x.1 - n - 1, x.2 - m) :=
        F.torus_eq_of_sub ⟨n + 1, by push_cast; ring⟩ ⟨m, by simp⟩
      rw [e] at hp ⊢
      exact hsquare _ ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩ hp

/-- Boxes next to the open middle part of an axis lie in the cross and off the integral lines. -/
theorem mem_cross_of_box {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (F : TriangleFrame S t) {r u : ℝ} {z : ℝ × ℝ} (hrb : r < F.radius / 4)
    (hu : u ∈ Ioo (F.radius / 2) (1 - F.radius / 2)) (h₁ : |z.1 - u| < r) (h₂ : |z.2| < r) :
    z ∈ cross F.radius ∧ (z.2, z.1) ∈ cross F.radius ∧
      z.1 ∈ Icc (F.radius / 4) (1 - F.radius / 4) ∧ ∀ j : ℤ, z.1 ≠ j := by
  have hR := F.radius_pos
  obtain ⟨ha', hb'⟩ := abs_lt.1 h₁
  refine ⟨mem_cross.2 (Or.inr ⟨0, by simp; linarith⟩),
    mem_cross.2 (Or.inl ⟨0, by simp; linarith⟩),
    ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun j hj => ?_⟩
  have a' : (0 : ℤ) < j := by
    have : (0 : ℝ) < j := by linarith [hu.1]
    exact_mod_cast this
  have b' : j < (1 : ℤ) := by
    have : (j : ℝ) < 1 := by linarith [hu.2]
    exact_mod_cast this
  omega

/-- Only zero is an integer in the interval of radius one half. -/
theorem exists_intCast_eq_iff {w : ℝ} (hw : |w| < 1 / 2) : (∃ m : ℤ, w = m) ↔ w = 0 :=
  ⟨fun ⟨m, hm⟩ => by
    rw [hm, abs_lt] at hw
    have a' : (-1 : ℤ) < m := by
      have : (-1 : ℝ) < m := by linarith
      exact_mod_cast this
    have b' : m < (1 : ℤ) := by
      have : (m : ℝ) < 1 := by linarith
      exact_mod_cast this
    rw [hm, show m = 0 by omega, Int.cast_zero], fun h => ⟨0, by simpa using h⟩⟩

/-- **Escape.**  For small widths every component off the lower circles and one of the three thin
families reaches outside the thin bands and the thin cross. -/
theorem exists_escape {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {t : ℕ} (F : TriangleFrame S t) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ a : Fin 4, a ≠ 0 →
      ∀ p ∈ (circleSet F.lower ∪ circleSet (F.families hε hε' a))ᶜ,
        ∃ q ∈ connectedComponentIn (circleSet F.lower ∪ circleSet (F.families hε hε' a))ᶜ p,
          q ∉ (⋃ i, F.band i '' {x | |x.2| ≤ 3 * ε}) ∪ F.torus '' cross (2 * ε) := by
  classical
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have hR := F.radius_pos
  have hR2 := F.radius_lt
  set b := F.radius / 2 with hbdef
  have hb : 0 < b := half_pos hR
  have hsmooth : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    (hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  -- the strands next to the cores and the axes
  have hband : ∀ i, ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
      ∀ s, HS.HasStrands (F.band i) (circleSet F.lower) q.1 q.2 s := fun i => by
    refine HS.eventually_hasStrands (F.isBand i) ha (b := F.meridianSystem (Fin.castSucc i))
      (hsmooth (F.isSmoothEmbedding_meridianSystem _)) (fun s => ?_)
      fun k u v h => F.crosses_lower_axes.1 k _ u v h
    simp only [meridianSystem, Fin.snoc_castSucc, graphCircle]
    exact circleDescent_exp ((F.isBand i).periodic_graph (h := 0) fun _ => rfl) s
  have hlat : ∀ {v : ℝ}, |v| ≤ b → ∀ {w : ℝ}, |w| ≤ b → ∀ n : ℤ, v - w = n → v = w := by
    intro v hv w hw n hn
    have h1 : |(n : ℝ)| < 1 := by rw [← hn]; linarith [abs_sub v w, hbdef ▸ hb]
    rw [abs_lt] at h1
    have a' : (-1 : ℤ) < n := by exact_mod_cast h1.1
    have b' : n < (1 : ℤ) := by exact_mod_cast h1.2
    obtain rfl : n = 0 := by omega
    push_cast at hn
    linarith
  have hlong : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
      ∀ u, HS.HasStrands F.torus (circleSet F.lower) q.1 q.2 u := by
    refine exists_hasStrands_periodic hb (fun x m => by simpa using F.torus_periodic x m 0)
      (fun x hx => F.torus_isLocalDiffeomorphAt x
        (mem_cross.2 (Or.inr ⟨0, by simp; linarith⟩)))
      (fun x y hx hy he => ?_) ha (b := F.coreLongitude (Fin.last t))
      (hsmooth (by
        simp only [coreLongitude, Fin.snoc_last]
        exact F.isSmoothEmbedding_longitude))
      (fun s => ?_) fun k u v h => F.crosses_lower_axes.2 k _ u v h
    · obtain ⟨hm, n, hn⟩ := F.torus_injective x (mem_cross.2 (Or.inr ⟨0, by simp; linarith⟩)) y
        (mem_cross.2 (Or.inr ⟨0, by simp; linarith⟩)) he
      exact ⟨hlat hx hy n hn, hm⟩
    · simp only [coreLongitude, Fin.snoc_last, graphCircle]
      exact circleDescent_exp F.periodic_longitude s
  have hmer : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
      ∀ u, HS.HasStrands (fun z => F.torus (z.2, z.1)) (circleSet F.lower) q.1 q.2 u := by
    refine exists_hasStrands_periodic hb (fun x m => by simpa using F.torus_periodic (x.2, x.1) 0 m)
      (fun x hx => ?_) (fun x y hx hy he => ?_) ha (b := F.meridianSystem (Fin.last t))
      (hsmooth (F.isSmoothEmbedding_meridianSystem _))
      (fun s => ?_) fun k u v h => F.crosses_lower_axes.1 k _ u v h
    · exact ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph.isLocalDiffeomorph x).comp _ _
        (F.torus_isLocalDiffeomorphAt _ (mem_cross.2 (Or.inl ⟨0, by simp; linarith⟩)))
    · obtain ⟨⟨m, hm⟩, hn⟩ := F.torus_injective (x.2, x.1)
        (mem_cross.2 (Or.inl ⟨0, by simp; linarith⟩)) (y.2, y.1)
        (mem_cross.2 (Or.inl ⟨0, by simp; linarith⟩)) he
      exact ⟨hlat hx hy m hm, hn⟩
    · simp only [meridianSystem, Fin.snoc_last, graphCircle]
      exact circleDescent_exp F.periodic_meridianChart s
  obtain ⟨⟨r, L⟩, ⟨hsb, hsl, hsm⟩, ⟨hr, hrb⟩, hL⟩ :=
    (((eventually_all.2 hband).and (hlong.and hmer)).and
      (prod_mem_prod (Ioo_mem_nhdsGT (half_pos hb)) (eventually_ge_atTop (1 : ℝ)))).exists
  simp only [mem_ofPred_eq] at hsb hsl hsm hr hrb hL
  -- the middle curve off the corners
  set δ := min (b / 2) (1 / (2 * L)) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hb) (by positivity)
  obtain ⟨ε₁, hε₁, hflat⟩ := diagonalHeight_small (η := 1 / 8) (by norm_num) (by norm_num)
    (r := b / 2) (half_pos hb) (c := 3 / 10) (by norm_num) (by norm_num) hδ
  refine ⟨min ε₁ (r / (9 * L)), lt_min hε₁ (by positivity), fun ε hε hε' hlt => ?_⟩
  obtain ⟨hlt₁, hlt₂⟩ := lt_min_iff.1 hlt
  have hεL : ε * (9 * L) < r := (lt_div_iff₀ (by positivity)).1 hlt₂
  have hε9 : 9 * ε ≤ ε * (9 * L) := by nlinarith
  have hεR : ε ≤ F.radius := by linarith
  have hεb : 4 * ε < b / 2 := by linarith
  set d := middleHeight hε hε'
  have hd : Continuous d := (contDiff_diagonalHeight _ _ hε hε' _).continuous
  have hper : ∀ (u : ℝ) (m : ℤ), d (u + m) = d u - m :=
    diagonalHeight_add_intCast _ _ hε hε' _
  have hdsmall : ∀ u ∈ Icc (b / 2) (1 - b / 2), |d u| < δ ∧ |deriv d u| < δ := fun u hu =>
    (hflat ε hε hε' hlt₁ u hu).2
  have hdlip : ∀ u ∈ Icc (b / 2) (1 - b / 2), ∀ v ∈ Icc (b / 2) (1 - b / 2),
      |d u - d v| ≤ δ * |u - v| := fun u hu v hv =>
    (convex_Icc (b / 2) (1 - b / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (contDiff_diagonalHeight _ _ hε hε' _).differentiable (by simp) z)
      (fun z hz => (hdsmall z hz).2.le) hv hu
  have hδL : δ * L < 1 := by
    have : δ * (2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  have hδb : δ ≤ b / 2 := min_le_left _ _
  have hrb' : r < F.radius / 4 := by linarith
  have hzbox : ∀ {u : ℝ} {z : ℝ × ℝ}, u ∈ Ioo b (1 - b) → |z.1 - u| < r → |z.2| < r →
      z ∈ cross F.radius ∧ (z.2, z.1) ∈ cross F.radius ∧
        z.1 ∈ Icc (b / 2) (1 - b / 2) ∧ ∀ j : ℤ, z.1 ≠ j :=
    fun hu h₁ h₂ => by
      rw [show b / 2 = F.radius / 4 by ring]
      exact F.mem_cross_of_box hrb' hu h₁ h₂
  have hsqc : ∀ {z : ℝ × ℝ}, |z.1| ≤ b ∧ |z.2| ≤ b → z ∈ cross F.radius := fun h =>
    mem_cross.2 (Or.inr ⟨0, by simp; linarith [h.2]⟩)
  have hzero := @exists_intCast_eq_iff
  have hsin : ∀ (c φ : ℝ), 0 ≤ c → c ≤ 2 * ε → ∀ x y : ℝ,
      |c * Real.sin (x - φ) - c * Real.sin (y - φ)| ≤ 2 * ε * |x - y| := fun c φ hc hc' x y => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul hc' (by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x - φ) (y - φ))
      (abs_nonneg _) (by linarith)
  have hhalf : ε < 1 / 2 := by linarith
  intro a ha0
  fin_cases a
  · exact absurd rfl ha0
  · -- the meridian family
    refine fun p hp => F.exists_escape_of_local hrb' hL hsb hsl hsm hδ.le hδL
      hε hεL (B := circleSet F.meridianSystem) (fun i => ⟨fun _ => 0, fun _ _ => by simp; positivity,
      fun z hz => ?_⟩) (fun u hu => ⟨fun _ => r, fun x _ => by simp; positivity,
        fun z h₁ h₂ => ?_⟩) (fun u hu => ⟨fun _ => 0, fun x _ => by simp; positivity,
        fun z h₁ h₂ => ?_⟩) (fun x hx hxB => ?_) hp
    · rw [circleSet_meridianSystem]
      exact F.band_mem_iff i (fun _ => rfl) (fun _ => by simp)
        (range_subset_iff.2 fun v => ⟨_, F.meridian_mem_cross v, rfl⟩) hz
    · obtain ⟨hc, -, -, hint⟩ := hzbox hu h₁ h₂
      rw [(F.torus_mem_axes_iff hε hhalf hc).1]
      exact iff_of_false (fun ⟨j, hj⟩ => hint j hj) (abs_lt.1 h₂).2.ne
    · obtain ⟨-, hc, -, -⟩ := hzbox hu h₁ h₂
      rw [(F.torus_mem_axes_iff hε hhalf hc).1]
      exact hzero (by linarith)
    · obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_corner_of_axis hb hx fun h0 =>
        hxB ((F.torus_mem_axes_iff hε hhalf (hsqc hx)).1.2 ⟨0, by simp [h0]⟩)
      refine ⟨C, h1, h2, h3, h4, fun z hz h => h5 z hz ?_⟩
      exact (hzero (by linarith [(h3 z hz).1])).1
        ((F.torus_mem_axes_iff hε hhalf (hsqc (h3 z hz))).1.1 h)
  · -- the middle family
    refine fun p hp => F.exists_escape_of_local hrb' hL hsb hsl hsm hδ.le hδL
      hε hεL (B := circleSet (F.middleSystem hε hε')) (fun i => ⟨fun s => ε * Real.sin s,
      fun x y => by simpa using hsin ε 0 hε.le (by linarith) x y, fun z hz => ?_⟩)
      (fun u hu => ⟨d, fun x hx => ?_, fun z h₁ h₂ => ?_⟩)
      (fun u hu => ⟨d, fun x hx => ?_, fun z h₁ h₂ => ?_⟩) (fun x hx hxB => ?_) hp
    · rw [circleSet_middleSystem]
      exact F.band_mem_iff i (fun s => by simp) (abs_middleGraph_lt hε (by linarith))
        (range_subset_iff.2 fun u => ⟨_, diagonalHeight_mem_cross _ _ hε hε' (by norm_num)
          (by norm_num) hεR u, rfl⟩) hz
    · exact hdlip x (hzbox (z := (x, 0)) hu hx (by simpa using hr)).2.2.1 u
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · obtain ⟨hc, -, hI, -⟩ := hzbox hu h₁ h₂
      rw [(F.torus_mem_middleSystem_iff hε hε' hεR hc).1]
      refine (small_integer_shift (M := 0) (by linarith) ?_).trans (by simp [d])
      simpa using (hdsmall _ hI).1.trans_le (by linarith)
    · exact hdlip x (hzbox (z := (x, 0)) hu hx (by simpa using hr)).2.2.1 u
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · obtain ⟨-, hc, hI, -⟩ := hzbox hu h₁ h₂
      rw [(F.torus_mem_middleSystem_iff hε hε' hεR hc).2]
      refine (small_integer_shift (M := 0) (by linarith) ?_).trans (by simp [d])
      simpa using (hdsmall _ hI).1.trans_le (by linarith)
    · have hdb := abs_lt.1 (hdsmall b ⟨by linarith, by linarith⟩).1
      have hdb' := abs_lt.1 (hdsmall (1 - b) ⟨by linarith, by linarith⟩).1
      have hdneg : d (-b) = d (1 - b) + 1 := by
        have h := hper (-b) 1
        push_cast at h
        rw [show (1 : ℝ) - b = -b + 1 by ring, h]
        ring
      obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_corner_of_falling hd
        (strictAnti_middleHeight hε hε').antitone hb (by linarith) (by linarith) (by linarith)
        (by linarith) hx
        fun n hn => hxB ((F.torus_mem_middleSystem_iff hε hε' hεR (hsqc hx)).1.2 ⟨n, hn⟩)
      refine ⟨C, h1, h2, h3, h4, fun z hz h => ?_⟩
      obtain ⟨n, hn⟩ := (F.torus_mem_middleSystem_iff hε hε' hεR (hsqc (h3 z hz))).1.1 h
      exact h5 z hz n hn
  · -- the third family
    refine fun p hp => F.exists_escape_of_local hrb' hL hsb hsl hsm hδ.le hδL
      hε hεL (B := circleSet (F.longitudeSystem ε))
      (fun i => ⟨fun s => 2 * ε * Real.sin (s - π / 3), hsin _ _ (by linarith) le_rfl,
        fun z hz => ?_⟩) (fun u hu => ⟨fun _ => 0, fun x _ => by simp; positivity,
        fun z h₁ h₂ => ?_⟩) (fun u hu => ⟨fun _ => r, fun x _ => by simp; positivity,
        fun z h₁ h₂ => ?_⟩) (fun x hx hxB => ?_) hp
    · rw [circleSet_longitudeSystem]
      exact F.band_mem_iff i (fun s => by
          rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi])
        (abs_longitudeGraph_lt hε hhalf)
        (range_subset_iff.2 fun u => ⟨_, F.longitude_mem_cross u, rfl⟩) hz
    · obtain ⟨hc, -, -, -⟩ := hzbox hu h₁ h₂
      rw [(F.torus_mem_axes_iff hε hhalf hc).2]
      exact hzero (by linarith)
    · obtain ⟨-, hc, -, hint⟩ := hzbox hu h₁ h₂
      rw [(F.torus_mem_axes_iff hε hhalf hc).2]
      exact iff_of_false (fun ⟨j, hj⟩ => hint j hj) (abs_lt.1 h₂).2.ne
    · obtain ⟨C, h1, h2, h3, ⟨y, hy, hy1, hy2⟩, h5⟩ := exists_corner_of_axis hb (x := x.swap)
        ⟨hx.2, hx.1⟩ fun h0 => hxB ((F.torus_mem_axes_iff hε hhalf (hsqc hx)).2.2
          ⟨0, by simpa using h0⟩)
      refine ⟨Prod.swap '' C, h1.image _ continuous_swap.continuousOn, ⟨_, h2, Prod.swap_swap x⟩,
        ?_, ⟨_, mem_image_of_mem _ hy, hy2, hy1⟩, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨(h3 z hz).2, (h3 z hz).1⟩
      · rintro _ ⟨z, hz, rfl⟩ h
        exact h5 z hz ((hzero (by linarith [(h3 z hz).1])).1
          ((F.torus_mem_axes_iff hε hhalf (hsqc ⟨(h3 z hz).2, (h3 z hz).1⟩)).2.1 h))

end TriangleFrame

end FloerAnalysis.Surgery
