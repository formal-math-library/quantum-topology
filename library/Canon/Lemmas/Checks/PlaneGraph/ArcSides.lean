/-
The two sides of an arc of the plane.
-/
import Canon.Lemmas.Jordan.ArcFamilyStraightening

/-!
# The two sides of an arc

A function on the complement of an arc and of a closed set that meets the arc at most in its ends,
constant on connected sets, has the same two values near all inner points of the arc.

Route: a homeomorphism of the plane makes the arc an interval of the real axis, and what lies
close above it, or close below it, is connected.

## Main results

* `Checks.PlaneGraph.exists_arc_sides`
-/

open Set Metric Filter Topology Jordan

namespace Checks.PlaneGraph

/-- **The two sides of an arc.** -/
theorem exists_arc_sides {J T : Set ℂ} {a b : ℂ} (hJ : IsArc J a b) (hT : IsClosed T)
    (hJT : J ∩ T ⊆ {a, b}) {Y : Type*} {f : ℂ → Y}
    (hf : ∀ S : Set ℂ, IsPreconnected S → Disjoint S (J ∪ T) → ∀ x ∈ S, ∀ y ∈ S, f x = f y) :
    ∃ w₁ w₂ : Y, ∀ y ∈ J, y ≠ a → y ≠ b →
      (∀ᶠ q in 𝓝[Jᶜ] y, f q = w₁ ∨ f q = w₂) ∧ (∃ᶠ q in 𝓝[Jᶜ] y, f q = w₁) ∧
        ∃ᶠ q in 𝓝[Jᶜ] y, f q = w₂ := by
  obtain ⟨Φ, -, u, v, -, huv, -, ha, hb, hΦJ⟩ :=
    exists_homeomorph_straighten_arcs (k := 1) (fun _ => J) (fun _ => a) (fun _ => b)
      (fun _ => hJ) fun i j hij => absurd (Subsingleton.elim i j) hij
  replace huv := huv 0
  replace ha := ha 0
  replace hb := hb 0
  replace hΦJ := hΦJ 0
  generalize u 0 = u at *
  generalize v 0 = v at *
  -- the distance of a point of the interval to the rest
  set T' : Set ℂ := Φ '' T ∪ {(u : ℂ), (v : ℂ)} with hT'
  have hT'c : IsClosed T' := (Φ.isClosedMap T hT).union (Set.toFinite _).isClosed
  have hT'ne : T'.Nonempty := ⟨u, Or.inr (mem_insert _ _)⟩
  set δ : ℝ → ℝ := fun s => infDist (s : ℂ) T' with hδ
  have hδc : Continuous δ := (continuous_infDist_pt T').comp Complex.continuous_ofReal
  have hδpos : ∀ s ∈ Ioo u v, 0 < δ s := by
    intro s hs
    refine (hT'c.notMem_iff_infDist_pos hT'ne).1 ?_
    rintro (⟨t, ht, hts⟩ | h)
    · have htJ : t ∈ J := by
        have h1 : (s : ℂ) ∈ Φ '' J := by
          rw [hΦJ]
          exact ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
        obtain ⟨t', ht', h2⟩ := h1
        rwa [← Φ.injective (h2.trans hts.symm)]
      rcases hJT ⟨htJ, ht⟩ with rfl | h
      · rw [ha] at hts
        exact hs.1.ne (Complex.ofReal_injective hts)
      · rw [mem_singleton_iff] at h
        rw [h, hb] at hts
        exact hs.2.ne' (Complex.ofReal_injective hts)
    · rcases h with h | h
      · exact hs.1.ne' (Complex.ofReal_injective h)
      · exact hs.2.ne (Complex.ofReal_injective h)
  -- what lies close to the interval on one side of it
  let p : ℝ → ℝ × ℝ → ℂ := fun ε x => (x.1 : ℂ) + ((ε * x.2 * δ x.1 : ℝ) : ℂ) * Complex.I
  have hpc : ∀ ε, Continuous (p ε) := fun ε => by
    have h1 : Continuous fun x : ℝ × ℝ => ((ε * x.2 * δ x.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_snd).mul (hδc.comp continuous_fst))
    exact (Complex.continuous_ofReal.comp continuous_fst).add (h1.mul continuous_const)
  have hside : ∀ ε : ℝ, |ε| = 1 → ∀ x ∈ Ioo u v ×ˢ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo u v ×ˢ Ioo (0 : ℝ) 1,
      f (Φ.symm (p ε x)) = f (Φ.symm (p ε y)) := by
    intro ε hε x hx y hy
    refine hf (Φ.symm '' (p ε '' (Ioo u v ×ˢ Ioo (0 : ℝ) 1))) ?_ ?_ _
      (mem_image_of_mem _ (mem_image_of_mem _ hx)) _ (mem_image_of_mem _ (mem_image_of_mem _ hy))
    · exact (((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hpc ε).continuousOn).image _
        Φ.symm.continuous.continuousOn)
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, rfl⟩ hmem
      simp only at hs ht
      have hδs := hδpos s hs
      have him : (p ε (s, t)).im = ε * t * δ s := by simp [p]
      have hne : ε * t * δ s ≠ 0 := by
        have : ε ≠ 0 := fun h => by simp [h] at hε
        exact mul_ne_zero (mul_ne_zero this ht.1.ne') hδs.ne'
      rcases hmem with h | h
      · have h1 : p ε (s, t) ∈ Φ '' J := ⟨_, h, Φ.apply_symm_apply _⟩
        rw [hΦJ] at h1
        obtain ⟨x, -, hx⟩ := h1
        rw [← him, ← hx] at hne
        exact hne (Complex.ofReal_im x)
      · have h1 : p ε (s, t) ∈ T' := Or.inl ⟨_, h, Φ.apply_symm_apply _⟩
        have h2 : infDist (s : ℂ) T' ≤ dist (s : ℂ) (p ε (s, t)) := infDist_le_dist_of_mem h1
        have h3 : dist (s : ℂ) (p ε (s, t)) = t * δ s := by
          rw [dist_comm, dist_eq_norm]
          simp only [p, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, hε, one_mul, abs_of_pos ht.1,
            abs_of_pos hδs]
        rw [h3] at h2
        change δ s ≤ t * δ s at h2
        nlinarith [ht.2]
  have hmid : ((u + v) / 2, (1 / 2 : ℝ)) ∈ Ioo u v ×ˢ Ioo (0 : ℝ) 1 :=
    ⟨⟨by simp only; linarith, by simp only; linarith⟩, by norm_num, by norm_num⟩
  refine ⟨f (Φ.symm (p 1 ((u + v) / 2, 1 / 2))), f (Φ.symm (p (-1) ((u + v) / 2, 1 / 2))),
    fun y hy hya hyb => ?_⟩
  obtain ⟨s, hs, hsy⟩ : Φ y ∈ ((↑) : ℝ → ℂ) '' Icc u v := hΦJ ▸ mem_image_of_mem Φ hy
  have hs' : s ∈ Ioo u v := by
    refine ⟨lt_of_le_of_ne hs.1 fun h => hya ?_, lt_of_le_of_ne hs.2 fun h => hyb ?_⟩
    · exact Φ.injective (by rw [← hsy, ha, h])
    · exact Φ.injective (by rw [← hsy, hb, h])
  have hδs := hδpos s hs'
  have hsymm : Φ.symm (s : ℂ) = y := by rw [hsy, Φ.symm_apply_apply]
  -- there are points of each side as close as one wishes
  have hfreq : ∀ ε : ℝ, |ε| = 1 →
      ∃ᶠ q in 𝓝[Jᶜ] y, f q = f (Φ.symm (p ε ((u + v) / 2, 1 / 2))) := by
    intro ε hε
    have h1 : Tendsto (fun t : ℝ => Φ.symm (p ε (s, t))) (𝓝[>] 0) (𝓝[Jᶜ] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Continuous fun t : ℝ => Φ.symm (p ε (s, t)) :=
          Φ.symm.continuous.comp ((hpc ε).comp (continuous_const.prodMk continuous_id))
        have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [p, hsymm] using h3
      · filter_upwards [self_mem_nhdsWithin] with t ht hmem
        have h4 : p ε (s, t) ∈ Φ '' J := ⟨_, hmem, Φ.apply_symm_apply _⟩
        rw [hΦJ] at h4
        obtain ⟨x, -, hx⟩ := h4
        have him : (p ε (s, t)).im = ε * t * δ s := by simp [p]
        have hne : ε * t * δ s ≠ 0 := by
          have : ε ≠ 0 := fun h => by simp [h] at hε
          exact mul_ne_zero (mul_ne_zero this (ne_of_gt ht)) hδs.ne'
        rw [← him, ← hx] at hne
        exact hne (Complex.ofReal_im x)
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact hside ε hε _ ⟨hs', ht⟩ _ hmid
  refine ⟨?_, hfreq 1 (by simp), hfreq (-1) (by simp)⟩
  -- close to the point there is nothing else
  have hopen : IsOpen {q : ℂ | q.re ∈ Ioo u v ∧ |q.im| < δ q.re} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) (hδc.comp Complex.continuous_re))
  have hmem : (fun q => Φ q) ⁻¹' {q : ℂ | q.re ∈ Ioo u v ∧ |q.im| < δ q.re} ∈ 𝓝 y := by
    refine (hopen.preimage Φ.continuous).mem_nhds ?_
    change (Φ y).re ∈ Ioo u v ∧ |(Φ y).im| < δ (Φ y).re
    rw [← hsy]
    simpa using ⟨hs', hδs⟩
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with q hq hqJ
  obtain ⟨hq1, hq2⟩ := hq
  have hδq := hδpos _ hq1
  have him : (Φ q).im ≠ 0 := fun h => hqJ <| by
    have h1 : Φ q ∈ Φ '' J := by
      rw [hΦJ]
      exact ⟨(Φ q).re, ⟨hq1.1.le, hq1.2.le⟩, Complex.ext (by simp) (by simp [h])⟩
    exact (Φ.injective.mem_set_image).1 h1
  have hrep : ∀ ε : ℝ, |ε| = 1 → 0 < ε * (Φ q).im →
      f q = f (Φ.symm (p ε ((u + v) / 2, 1 / 2))) := by
    intro ε hε hpos
    have h1 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    have h2 : ε * (Φ q).im = |(Φ q).im| := by
      rw [← abs_of_pos hpos, abs_mul, hε, one_mul]
    have h3 : p ε ((Φ q).re, ε * (Φ q).im / δ (Φ q).re) = Φ q := by
      refine Complex.ext (by simp [p]) ?_
      have : ε * (ε * (Φ q).im / δ (Φ q).re) * δ (Φ q).re = (Φ q).im := by
        field_simp
        rw [sq, h1]
      simpa [p] using this
    have h4 := hside ε hε ((Φ q).re, ε * (Φ q).im / δ (Φ q).re)
      ⟨hq1, div_pos hpos hδq, by rw [h2]; exact (div_lt_one hδq).2 hq2⟩ _ hmid
    rwa [h3, Φ.symm_apply_apply] at h4
  rcases lt_or_gt_of_ne him with h | h
  · exact Or.inr (hrep (-1) (by simp) (by linarith))
  · exact Or.inl (hrep 1 (by simp) (by linarith))

end Checks.PlaneGraph
