/-
The shading beside the hole of an annular tangle changes at every string.
-/
import Canon.Lemmas.AnnularIsotopy.Sides
import Canon.Lemmas.AnnularIsotopy.Proofs.SteepPoints
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Beside

/-!
# Counting strings by the shading

Along a horizontal line from the left edge of the annulus to the hole the shading of an annular
tangle changes at every string.  So the number of strings on the left of the hole relates the
shadings that the two boundary rectangles prescribe.

## Main results

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.shade_eq_markShade`
-/

open Set Filter Topology AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- A truth value that changes at finitely many points of the line. -/
theorem eq_shade_ncard {σ : ℝ → Bool} {S : Set ℝ} (hS : S.Finite)
    (h1 : ∀ x ∉ S, ∀ᶠ x' in 𝓝 x, σ x' = σ x)
    (h2 : ∀ x ∈ S, ∃ c, ∀ᶠ x' in 𝓝[≠] x, σ x' = (c ^^ decide (x < x'))) {x₀ x : ℝ}
    (h0 : ∀ s ∈ S, x₀ < s) (hx₀ : x₀ ≤ x) (hx : x ∉ S) :
    σ x = shade (σ x₀) (S ∩ Iio x).ncard := by
  -- between the points of `S` there is no change
  have hconst : ∀ {u v : ℝ}, u ≤ v → (∀ s ∈ S, s ≤ v → s < u) → σ v = σ u := fun {u v} huv h =>
    eq_of_forall_eventually_eq isPreconnected_Icc
      (fun y hy => h1 y fun hyS => absurd hy.1 (not_le.2 (h y hyS hy.2)))
      ⟨huv, le_rfl⟩ ⟨le_rfl, huv⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (S ∩ Iio x).ncard := ⟨_, rfl⟩
  rw [← hn]
  induction n generalizing x with
  | zero =>
    have h3 : S ∩ Iio x = ∅ := (ncard_eq_zero (hS.inter_of_left _)).1 hn.symm
    refine hconst hx₀ fun s hs hsx => absurd h3 (Nonempty.ne_empty ⟨s, hs, ?_⟩)
    exact lt_of_le_of_ne hsx fun h => hx (h ▸ hs)
  | succ n ih =>
    obtain ⟨m, ⟨hm, hmx⟩, hmax⟩ := exists_max_image (S ∩ Iio x) id (hS.inter_of_left _)
      (nonempty_of_ncard_ne_zero (by rw [← hn]; exact n.succ_ne_zero))
    obtain ⟨c, hc⟩ := h2 m hm
    -- a point just before the last change and one just after it
    obtain ⟨y, hyc, hym, hy₀, hy⟩ : ∃ y, σ y = c ∧ y < m ∧ x₀ < y ∧ ∀ s ∈ S, s < m → s < y := by
      have h3 : ∀ᶠ y in 𝓝 m, ∀ s ∈ S, s < m → s < y :=
        (eventually_all_finite hS).2 fun s _ => by
          by_cases hsm : s < m
          · filter_upwards [Ioi_mem_nhds hsm] with y hy _ using hy
          · exact Eventually.of_forall fun y h => absurd h hsm
      have h4 : ∀ᶠ y in 𝓝[<] m, σ y = c ∧ y < m ∧ x₀ < y ∧ ∀ s ∈ S, s < m → s < y := by
        filter_upwards [hc.filter_mono (nhdsWithin_mono m fun y hy => ne_of_lt hy),
          self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (h0 m hm)),
          nhdsWithin_le_nhds h3] with y h4 h5 h6 h7
        exact ⟨by simpa [not_lt.2 (show y < m from h5).le] using h4, h5, h6, h7⟩
      exact h4.exists
    obtain ⟨z, hzc, hmz, hzx⟩ : ∃ z, σ z = !c ∧ m < z ∧ z < x := by
      have h4 : ∀ᶠ z in 𝓝[>] m, σ z = !c ∧ m < z ∧ z < x := by
        filter_upwards [hc.filter_mono (nhdsWithin_mono m fun y hy => ne_of_gt hy),
          self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hmx)] with z h4 h5 h6
        exact ⟨by simpa [show m < z from h5] using h4, h5, h6⟩
      exact h4.exists
    have h3 : S ∩ Iio x = insert m (S ∩ Iio y) := by
      ext s
      constructor
      · rintro ⟨hs, hsx⟩
        rcases (hmax s ⟨hs, hsx⟩).lt_or_eq with h | h
        · exact Or.inr ⟨hs, hy s hs h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hs, hsy⟩)
        · exact ⟨hm, hmx⟩
        · exact ⟨hs, (mem_Iio.1 hsy).trans (hym.trans hmx)⟩
    have hyS : y ∉ S := fun h => lt_irrefl y (hy y h hym)
    have hmS : m ∉ S ∩ Iio y := fun h => lt_asymm hym h.2
    rw [h3, ncard_insert_of_notMem hmS (hS.inter_of_left _)] at hn
    rw [hconst hzx.le fun s hs hsx =>
      (hmax s ⟨hs, lt_of_le_of_ne hsx fun h => hx (h ▸ hs)⟩).trans_lt hmz, hzc, ← hyc,
      ih hy₀.le hyS (by omega)]
    rfl

variable {a b : ShadedObj}

/-- **The strings on the left of the hole.** At a height of the hole at which a tangle is steep, as
many strings pass on the left of the hole as the two prescribed shadings allow. -/
theorem GeometricTangle.shade_eq_markShade (T : GeometricTangle a b) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hT : ∀ p ∈ T.curve, p.im = y → T.IsSteepAt p)
    (hfin : (row T.curve y ∩ Iio 0).Finite) :
    shade (markShade b) (row T.curve y ∩ Iio 0).ncard = markShade a := by
  obtain ⟨s, ⟨hs, hcl⟩, hsa, hsb⟩ := T.shaded
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = a.weight := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((a.weight : ℝ) + 2) * ((b.weight : ℝ) + 1) - 1 / 2 := ⟨_, rfl⟩
  have hj0 : 0 ≤ j := hj ▸ Nat.cast_nonneg _
  have hr0 : 0 < r := by
    have hb0 : (0 : ℝ) ≤ b.weight := Nat.cast_nonneg _
    rw [hr, ← hj]
    nlinarith
  have hA : ∀ {z : ℂ}, _ := fun {z} => mem_annulus' (z := z) hr (hj ▸ rfl : j + 3 / 2 = _)
    (hj ▸ rfl : j + 1 = _)
  have hfr : ∀ {z : ℂ}, _ := fun {z} => mem_frontier_annulus' (z := z) hr
    (hj ▸ rfl : j + 3 / 2 = _) (hj ▸ rfl : j + 1 = _)
  -- the tangle does not meet the left edges of the two rectangles
  have hedge : ∀ z ∈ T.curve, z ∈ frontier (annulus a.weight b.weight) →
      z.re ≠ 0 ∧ z.re ≠ -(1 / 2) := fun z hz hzf => by
    rcases mem_annulusMarks.1 (T.inter_frontier.subset ⟨hz, hzf⟩) with
      ⟨⟨i, h1, -, h3⟩, -⟩ | ⟨⟨i, h1, -, h3⟩, -⟩
    · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
      rw [h3]
      constructor <;> intro h <;> linarith
    · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
      rw [h3, ← hj]
      constructor <;> intro h <;> nlinarith
  have hmem : ∀ x ∈ Icc (-(1 / 2) : ℝ) 0, ∀ t ∈ Icc (-(1 / 2) : ℝ) 1,
      (⟨x, t⟩ : ℂ) ∈ annulus a.weight b.weight := fun x hx t ht =>
    hA.2 ⟨⟨⟨hx.1, hx.2.trans hr0.le⟩, ht.1, by show t ≤ j + 3 / 2; linarith [ht.2]⟩,
      fun h => absurd h.1.1 (not_lt.2 hx.2)⟩
  have hinner : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, t⟩ : ℂ) ∈ annulus a.weight b.weight \ T.curve :=
    fun t ht => ⟨hmem 0 ⟨by norm_num, le_rfl⟩ t ⟨by linarith [ht.1], ht.2⟩, fun h => (hedge _ h
      (hfr.2 (Or.inr ⟨⟨le_rfl, by show (0 : ℝ) ≤ j + 1; linarith⟩, ht, Or.inl rfl⟩))).1 rfl⟩
  have houter : ∀ t ∈ Icc (-(1 / 2) : ℝ) 1,
      (⟨-(1 / 2), t⟩ : ℂ) ∈ annulus a.weight b.weight \ T.curve := fun t ht =>
    ⟨hmem _ ⟨le_rfl, by norm_num⟩ t ht, fun h => (hedge _ h (hfr.2 (Or.inl
      ⟨⟨le_rfl, by show -(1 / 2) ≤ r; linarith⟩, ⟨ht.1, by show t ≤ j + 3 / 2; linarith [ht.2]⟩,
        Or.inl rfl⟩))).2 rfl⟩
  -- the shading on these edges
  have hvert : ∀ x : ℝ, Continuous fun t : ℝ => (⟨x, t⟩ : ℂ) := fun x =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have h0 : s ⟨0, y⟩ = markShade a := by
    rw [← hsa]
    exact (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).constant
      (f := fun t : ℝ => s ⟨0, t⟩) (hs.comp (hvert 0).continuousOn hinner) ⟨hy.1.le, hy.2.le⟩
      ⟨le_rfl, zero_le_one⟩
  have h1 : s ⟨-(1 / 2), y⟩ = markShade b := by
    rw [← hsb, neg_div]
    exact (isPreconnected_Icc (a := (-(1 / 2) : ℝ)) (b := 1)).constant
      (f := fun t : ℝ => s ⟨-(1 / 2), t⟩) (hs.comp (hvert _).continuousOn houter)
      ⟨by linarith [hy.1], hy.2.le⟩ ⟨le_rfl, by norm_num⟩
  -- the shading along the horizontal line
  let m : ℝ → ℝ := fun x => max (-(1 / 2)) (min x 0)
  have hm : Continuous fun x => (⟨m x, y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.max (continuous_id.min continuous_const)).prodMk continuous_const)
  have hmx : ∀ x ∈ Ioo (-(1 / 2) : ℝ) 0, m x = x := fun x hx => by
    simp only [m, min_eq_left hx.2.le, max_eq_right hx.1.le]
  set S := row T.curve y ∩ Iio 0 with hS
  have hSI : ∀ x ∈ S, x ∈ Ioo (-(1 / 2) : ℝ) 0 := fun x hx => by
    have h2 := (hA.1 (T.subset_annulus hx.1)).1
    refine ⟨lt_of_le_of_ne h2.1.1 fun h => ?_, hx.2⟩
    exact (hedge _ hx.1 (hfr.2 (Or.inl ⟨h2.1, h2.2, Or.inl h.symm⟩))).2 h.symm
  have hmaps : MapsTo (fun x => (⟨m x, y⟩ : ℂ)) Sᶜ (annulus a.weight b.weight \ T.curve) := by
    intro x hx
    rcases le_or_gt x (-(1 / 2)) with h | h
    · have h2 : m x = -(1 / 2) := max_eq_left ((min_le_left _ _).trans h)
      simp only [h2]
      exact houter y ⟨by linarith [hy.1], hy.2.le⟩
    · rcases le_or_gt 0 x with h' | h'
      · have h2 : m x = 0 := by simp only [m, min_eq_right h']; norm_num
        simp only [h2]
        exact hinner y ⟨hy.1.le, hy.2.le⟩
      · simp only [hmx x ⟨h, h'⟩]
        exact ⟨hmem x ⟨h.le, h'.le⟩ y ⟨by linarith [hy.1], hy.2.le⟩, fun h2 => hx ⟨h2, h'⟩⟩
  have h2 := eq_shade_ncard (σ := fun x => s ⟨m x, y⟩) hfin (fun x hx => by
      have h3 : ContinuousAt (fun x => s ⟨m x, y⟩) x :=
        (hs.comp hm.continuousOn hmaps).continuousAt (hfin.isClosed.isOpen_compl.mem_nhds hx)
      exact h3.eventually_mem (isOpen_discrete {s ⟨m x, y⟩} |>.mem_nhds rfl)) (fun x hx => by
      have hpm : (⟨x, y⟩ : ℂ) ∉ annulusMarks a.weight b.weight := fun h => by
        rcases mem_annulusMarks.1 h with ⟨-, h3 | h3⟩ | ⟨-, h3 | h3⟩
        · exact hy.1.ne' h3
        · exact hy.2.ne h3
        · linarith [hy.1, show y = -(1 / 2) from h3]
        · linarith [hy.2, show y = a.weight + 3 / 2 from h3]
      have hAx := GeometricTangle.annulus_mem_nhds hx.1 hpm
      obtain ⟨g, hg, hgp, h⟩ := hT _ hx.1 rfl
      have hgx : g y = x := hgp
      obtain ⟨V, hV, hVs⟩ := exists_nhds_shading (T := T.curve) hAx (contDiff_re_sub hg)
        (fun h3 => one_ne_zero ((fderiv_re_sub_one hg _).symm.trans (by rw [h3]; rfl))) (by
          filter_upwards [h, hAx] with z hz hzA
          rw [hz, and_iff_right hzA, sub_eq_zero])
      obtain ⟨c, hc⟩ := hVs s hs (hcl _ hx.1)
      have h3 : Tendsto (fun x' => (⟨x', y⟩ : ℂ)) (𝓝 x) (𝓝 ⟨x, y⟩) :=
        (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousAt
      refine ⟨c, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h3.eventually hV),
        nhdsWithin_le_nhds (h3.eventually h), nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hSI x hx))]
        with x' hne h4 h5 h6
      have h7 := (hc ⟨x', y⟩ ⟨h4, fun h8 => hne ((h5.1 h8).2.trans hgx)⟩).2
      simp only [hmx x' h6, h7, hgx, sub_pos]) (fun x hx => (hSI x hx).1) (by norm_num)
    (fun h => lt_irrefl _ (hSI 0 h).2)
  have h3 : m 0 = 0 := by simp [m]
  have h4 : m (-(1 / 2)) = -(1 / 2) := by simp [m]
  simp only [h3, h4, h0, h1] at h2
  rw [h2, inter_eq_left.2 (inter_subset_right : S ⊆ Iio 0)]

end ComparisonTheorems.AnnularIsotopy
