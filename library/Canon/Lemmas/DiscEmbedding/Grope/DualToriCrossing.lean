import Canon.Lemmas.DiscEmbedding.Grope.DualToriStage

/-!
# Dual tori from crossing circles

Two framed circles in a surface `X` cross once, with the same normal coordinate, and a disc leaves
the surface along the first: then the normal circle tori of the second are dual to the disc.  This
covers the two circles of a couple in a first stage, whichever of them carries the disc.

## Main results

* `DiscEmbedding.exists_dualTori_of_crossing`: dual tori from a family of such crossings.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **Dual tori from crossing circles.** The disc `i` leaves `X` along the circle `A i`, and the
circles `B i` in `X` meet these only at the point `0` of `B i`, on `A i`; there the coordinates of
`B i` are those of `A i`, with the circle of the one across the other. -/
theorem exists_dualTori_of_crossing [T2Space M] {κ : Type*} [Finite κ] {X : Set M}
    {D : PlumbedDiscs J M κ} (A B : κ → ℂ × ℂ → M) (hA : ∀ i, IsTube J circlePeriods (A i))
    (hB : ∀ i, IsTube J circlePeriods (B i)) {r : ℝ} (hr : 0 < r)
    (hcross : ∀ i j, ∀ a b : ℝ, A j ((a : ℂ), 0) = B i ((b : ℂ), 0) →
      i = j ∧ ∃ n : ℤ, b = n)
    (hchart : ∀ i, ∀ z w : ℂ, |z.re| < r → |z.im| < r → ‖w‖ < r →
      ∃ a : ℂ, B i (z, w) = A i (a, w) ∧ (a.im = 0 ↔ z.re = 0))
    (hline : ∀ i k, i ≠ k → ∀ s s' : ℝ, B i ((s : ℂ), 0) ≠ B k ((s' : ℂ), 0))
    (hflat : ∀ i, ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → (B i (z, w) ∈ X ↔ w = 0))
    (hX : D.AttachedTo X) (hcollar : ∀ i, D.HasCollar i (A i))
    (hfst : ∀ i, ∀ ε₀ > (0 : ℝ), ∃ ε ∈ Ioo 0 ε₀,
      IsNullIn (J.interior M \ X) (circleTorus (B i) ε) (I / 2) 1 0)
    (hsnd : ∀ i, ∀ ε₀ > (0 : ℝ), ∃ ε ∈ Ioo 0 ε₀,
      IsNullIn (J.interior M \ X) (circleTorus (B i) ε) (1 / 2) I 0) :
    Nonempty (DualTori J X D) := by
  classical
  have hlineX : ∀ i (s : ℝ), B i ((s : ℂ), 0) ∈ X := fun i s =>
    (hflat i _ _ (by simpa using hr) (by simpa using hr)).2 rfl
  have hcompact : ∀ i, IsCompact (range fun s : ℝ => B i ((s : ℂ), 0)) := fun i => by
    refine Periodic.compact_of_continuous (c := (1 : ℝ)) (fun s => ?_) one_ne_zero
      ((hB i).contMDiff.continuous.comp (by fun_prop))
    simpa using (hB i).apply_add (mem_circlePeriods.2 ⟨1, rfl⟩) (s : ℂ) 0
  choose dc hdc hcol using hcollar
  -- a point of the rim of a disc is a point of its circle
  have hrim : ∀ j y, ‖y‖ = 1 → ∀ ρ : ℝ, |ρ| < dc j → D.toFun j (((1 - ρ : ℝ) : ℂ) * y, 0) =
      A j (((arg y / (2 * Real.pi) : ℝ) : ℂ), (ρ : ℂ)) := fun j y hy ρ hρ => by
    have h := hcol j (arg y / (2 * Real.pi)) ρ 0 hρ (by simpa using hdc j)
    rw [show (2 * Real.pi * (arg y / (2 * Real.pi)) : ℝ) = arg y by field_simp] at h
    have h' := Complex.norm_mul_exp_arg_mul_I y
    simp [hy] at h'
    rw [h'] at h
    exact h
  have hmeet : ∀ i j (s : ℝ), B i ((s : ℂ), 0) ∈ D.disc j → i = j ∧ ∃ n : ℤ, s = n := by
    rintro i j s ⟨y, hy, he⟩
    have hy1 : ‖y‖ = 1 := (hX j y hy).1 (by
      rw [show D.toFun j (y, 0) = B i ((s : ℂ), 0) from he]; exact hlineX i s)
    have h := hrim j y hy1 0 (by simpa using hdc j)
    simp at h
    refine hcross i j (arg y / (2 * Real.pi)) s (Eq.trans ?_ he)
    push_cast
    exact h.symm
  have hne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i k, i ≠ k → ∀ z w z' w' : ℂ,
      |z.im| < δ → ‖w‖ < δ → |z'.im| < δ → ‖w'‖ < δ → B i (z, w) ≠ B k (z', w') := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    by_cases hik : i = k
    · exact .of_forall fun δ h => absurd hik h
    obtain ⟨U, V, hU, hV, hiU, hkV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hcompact i) (hcompact k) (by
        rw [disjoint_left]
        rintro _ ⟨s, rfl⟩ ⟨s', he⟩
        exact hline i k hik s s' he.symm)
    filter_upwards [(hB i).eventually_mem hU fun s => hiU (mem_range_self s),
      (hB k).eventually_mem hV fun s => hkV (mem_range_self s)] with δ h1 h2 _ z w z' w' hz hw
      hz' hw' he
    exact disjoint_left.1 hUV (h1 z w hz hw) (he ▸ h2 z' w' hz' hw')
  have hclosed : ∀ j ρ, ρ ≤ 1 →
      IsClosed ((fun y => D.toFun j (y, 0)) '' closedBall (0 : ℂ) ρ) := fun j ρ hρ =>
    ((isCompact_closedBall 0 ρ).image_of_continuousOn
      ((D.contMDiffOn j).continuousOn.comp (by fun_prop) fun y hy =>
        ⟨closedBall_subset_ball (hρ.trans_lt one_lt_two) hy,
          by simpa using D.radius_pos⟩)).isClosed
  set r' : ℝ := min r 1 / 2
  have hr' : 0 < r' ∧ r' < r ∧ r' ≤ 1 / 2 := by
    refine ⟨half_pos (lt_min hr one_pos), ?_, ?_⟩ <;>
      simp only [r'] <;> linarith [min_le_left r 1, min_le_right r 1]
  have hdiscs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      B i (z, w) ∈ D.disc j → i = j ∧ (∃ n : ℤ, z.re = n) ∧ w.im = 0 ∧ 0 ≤ w.re := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      set rc : ℝ := 1 - min (dc i) (1 / 2) / 2
      have hrc1 : rc < 1 := by
        simp only [rc]
        linarith [lt_min (hdc i) one_half_pos]
      have hinner : ∀ s : ℝ,
          B i ((s : ℂ), 0) ∈ ((fun y => D.toFun i (y, 0)) '' closedBall (0 : ℂ) rc)ᶜ := by
        rintro s ⟨y, hy, he⟩
        have hy' := mem_closedBall_zero_iff.1 hy
        have hy1 := (hX i y (mem_closedBall_zero_iff.2 (by linarith))).1 (by
          rw [show D.toFun i (y, 0) = B i ((s : ℂ), 0) from he]; exact hlineX i s)
        linarith
      obtain ⟨d, hd, hseg⟩ := (hB i).exists_forall_mem
        (isCompact_Icc.image continuous_ofReal :
          IsCompact ((fun s : ℝ => (s : ℂ)) '' Icc r' (1 - r')))
        (hclosed i 1 le_rfl).isOpen_compl (by
          rintro _ ⟨s, hs, rfl⟩ hm
          obtain ⟨-, n, hn⟩ := hmeet i i s hm
          have h1 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [hr'.1, hs.2]
          have h2 : ((0 : ℤ) : ℝ) < n := by push_cast; linarith [hr'.1, hs.1]
          have h1' : n < 1 := by exact_mod_cast h1
          have h2' : (0 : ℤ) < n := by exact_mod_cast h2
          omega)
      filter_upwards [(hB i).eventually_mem (hclosed i rc hrc1.le).isOpen_compl hinner,
        nhdsWithin_le_nhds (eventually_lt_nhds hd), nhdsWithin_le_nhds (eventually_lt_nhds hr)]
        with δ h1 h2 h3 z w hz hw hm
      obtain ⟨y, hy, he⟩ := hm
      have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
      have hyr : rc < ‖y‖ := not_le.1 fun hle =>
        h1 z w hz hw ⟨y, mem_closedBall_zero_iff.2 hle, he⟩
      obtain ⟨n, hn⟩ : ∃ n : ℤ, |z.re - n| ≤ r' := by
        by_contra hcon
        push Not at hcon
        have hf : Int.fract z.re ∈ Icc r' (1 - r') := by
          constructor
          · have := hcon ⌊z.re⌋
            rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)] at this
            exact this.le
          · have := hcon (⌊z.re⌋ + 1)
            push_cast at this
            rw [abs_of_neg (by linarith [Int.lt_floor_add_one z.re])] at this
            linarith [Int.self_sub_floor z.re]
        have h4 := hseg _ (mem_image_of_mem (fun s : ℝ => (s : ℂ)) hf) (z.im * I) w
          (by simpa using hz.trans h2) (hw.trans h2)
        have h5 := (hB i).apply_add (mem_circlePeriods.2 ⟨⌊z.re⌋, rfl⟩)
          (((Int.fract z.re : ℝ) : ℂ) + z.im * I) w
        rw [show ((Int.fract z.re : ℝ) : ℂ) + z.im * I + (⌊z.re⌋ : ℂ) = z from
          Complex.ext (by simp) (by simp)] at h5
        exact h4 (h5 ▸ ⟨y, hy, he⟩)
      have hper : B i (z, w) = B i (z - n, w) := by
        have := (hB i).apply_add (mem_circlePeriods.2 ⟨n, rfl⟩) (z - n) w
        rwa [sub_add_cancel] at this
      obtain ⟨a, ha, ha'⟩ := hchart i (z - n) w (by simpa using hn.trans_lt hr'.2.1)
        (by simpa using hz.trans h3) (hw.trans h3)
      have hy0 : ‖y‖ ≠ 0 := by
        have : 0 < rc := by
          simp only [rc]
          linarith [min_le_right (dc i) (1 / 2)]
        linarith
      have hρ : |1 - ‖y‖| < dc i := by
        simp only [rc] at hyr
        rw [abs_of_nonneg (by linarith)]
        linarith [min_le_left (dc i) (1 / 2), hdc i]
      have h := hrim i (y / (‖y‖ : ℂ)) (by simp [hy0]) (1 - ‖y‖) hρ
      rw [show ((1 - (1 - ‖y‖) : ℝ) : ℂ) * (y / (‖y‖ : ℂ)) = y by
        rw [sub_sub_cancel, mul_div_cancel₀]
        exact_mod_cast hy0] at h
      obtain ⟨h5, h6⟩ := ((hA i).eq_iff _ _).1
        (ha.symm.trans (hper.symm.trans (he.symm.trans h)))
      dsimp only at h5 h6
      obtain ⟨m, hm⟩ := mem_circlePeriods.1 h6
      have ha0 : a.im = 0 := by
        have h8 := congrArg Complex.im hm
        simp [Complex.div_im] at h8
        linarith
      refine ⟨rfl, ⟨n, ?_⟩, by simp [h5], by simp [h5]; linarith⟩
      have h7 := ha'.1 ha0
      simp at h7
      linarith
    · filter_upwards [(hB i).eventually_mem (hclosed j 1 le_rfl).isOpen_compl fun s hm =>
        hij (hmeet i j s hm).1] with δ h1 z w hz hw hm
      exact absurd hm (h1 z w hz hw)
  have hdmin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r ∧ ∀ i, δ < min (dc i) (1 / 2) :=
    Filter.Eventually.and (nhdsWithin_le_nhds (eventually_lt_nhds hr)) (eventually_all.2 fun i =>
      nhdsWithin_le_nhds (eventually_lt_nhds (lt_min (hdc i) one_half_pos)))
  obtain ⟨δ, ⟨⟨hne', hdisc⟩, hδr, hdm⟩, hδ⟩ :=
    ((hne.and hdiscs).and hdmin |>.and self_mem_nhdsWithin).exists
  refine (exists_dualTori_of_circles B hB hδ hne'
    (fun i z w hz hw => hflat i z w (hz.trans hδr) (hw.trans hδr)) hdisc
    (fun i t ρ ht hρ hρδ => ?_) (fun i => hfst i δ hδ) fun i => hsnd i δ hδ).nonempty
  obtain ⟨a, ha, ha'⟩ := hchart i ((t : ℂ) * I) (ρ : ℂ) (by simpa using hr)
    (by simpa using ht.trans hδr)
    (by rw [norm_real, Real.norm_eq_abs, abs_of_pos hρ]; linarith)
  have haim : a.im = 0 := ha'.2 (by simp)
  have hρc : |ρ| < dc i := by
    rw [abs_of_pos hρ]
    linarith [hdm i, min_le_left (dc i) (1 / 2)]
  refine ⟨((1 - ρ : ℝ) : ℂ) * exp ((2 * Real.pi * a.re : ℝ) * I), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hdm i, min_le_right (dc i) (1 / 2)]
  · dsimp only
    have h := hcol i a.re ρ 0 hρc (by simpa using hdc i)
    rw [h, ha, show a = ((a.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [haim])]
    rfl

end DiscEmbedding
