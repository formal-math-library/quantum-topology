/-
A saddle that is followed by the same saddle upside down.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CrossingWindow
import Canon.Lemmas.BarNatan.DiskCob3.StraightSaddle
import Canon.Lemmas.BarNatan.DiskCob3l.Window
import Canon.Lemmas.BarNatan.Proofs.CircleSaddle

/-!
# A saddle and the same saddle upside down

A saddle that is followed by the same saddle upside down is a tube between two strands.

## Main results

* `BarNatan.DiskCob3.crossingCob_eq_discs`: the saddle between the smoothings of a crossing is the
  cobordism that consists of discs.
* `BarNatan.DiskCob3.SaddleAt.exists_tube`
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

/-- The boundary of two half-spaces with a beam between them. -/
theorem mem_frontier_beam {p q s s' : ℝ} {w : ℂ} {t : ℝ} (hpq : p < q) (hs : s < s') :
    (w, t) ∈ frontier (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc p q) (Icc s s')) ↔
      |w.re| = 2 ∧ ¬(w.im ∈ Ioo p q ∧ t ∈ Ioo s s') ∨
      |w.re| ≤ 2 ∧ (w.im ∈ Icc p q ∧ (t = s ∨ t = s') ∨ (w.im = p ∨ w.im = q) ∧ t ∈ Icc s s') := by
  set V := windowSolid ∅ (Icc (-3) 3 ×ℂ Icc p q) (Icc s s') with hV_def
  have hV : ∀ w t, (w, t) ∈ V ↔ 2 ≤ |w.re| ∨ |w.re| ≤ 3 ∧ w.im ∈ Icc p q ∧ t ∈ Icc s s' := by
    intro w t
    simp only [hV_def, windowSolid, sides, mem_union, mem_prod, Complex.mem_reProdIm, mem_Iic,
      mem_Ici, mem_univ, and_true, mem_empty_iff_false, and_false, or_false, le_abs', abs_le,
      mem_Icc, and_assoc]
  have hVc : IsClosed V := by
    rw [hV_def, windowSolid, prod_empty, union_empty]
    exact (isClosed_sides.prod isClosed_univ).union
      ((isClosed_Icc.reProdIm isClosed_Icc).prod isClosed_Icc)
  have hI : ∀ w t, (w, t) ∈ interior V ↔ 2 < |w.re| ∨ w.im ∈ Ioo p q ∧ t ∈ Ioo s s' := by
    intro w t
    constructor
    · intro h
      by_contra! hcon
      have key : ∀ u : ℝ, ∃ ε > 0, w.im + ε * u ∈ Icc p q ∧ t + ε * u ∈ Icc s s' := by
        intro u
        have hγ : Continuous fun ε : ℝ => ((⟨(1 - ε) * w.re, w.im + ε * u⟩ : ℂ), t + ε * u) :=
          (Complex.equivRealProdCLM.symm.continuous.comp
            (f := fun ε : ℝ => ((1 - ε) * w.re, w.im + ε * u)) (by fun_prop)).prodMk (by fun_prop)
        have h1 := (hγ.tendsto 0).eventually (isOpen_interior.mem_nhds (s := interior V) (by
          simpa using h))
        obtain ⟨ε, hε, hε'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT zero_lt_one)).exists
        refine ⟨ε, hε'.1, ((hV _ _).1 (interior_subset hε)).elim (fun h2 => ?_) fun h2 => h2.2⟩
        have h3 : |(1 - ε) * w.re| = (1 - ε) * |w.re| := by
          rw [abs_mul, abs_of_pos (sub_pos.2 hε'.2)]
        have h2 : 2 ≤ |(1 - ε) * w.re| := h2
        nlinarith [hε'.1, hε'.2, hcon.1]
      obtain ⟨ε, hε, h1, h2⟩ := key 1
      obtain ⟨δ, hδ, h3, h4⟩ := key (-1)
      exact hcon.2 ⟨by linarith [h3.1], by linarith [h1.2]⟩ ⟨by linarith [h4.1], by linarith [h2.2]⟩
    · have hO : IsOpen {x : ℂ × ℝ | 2 < |x.1.re| ∨ x.1.im ∈ Ioo p q ∧ x.2 ∈ Ioo s s'} := by
        have h1 : Continuous fun x : ℂ × ℝ => |x.1.re| := by fun_prop
        have h2 : Continuous fun x : ℂ × ℝ => x.1.im := by fun_prop
        exact (isOpen_lt continuous_const h1).union
          ((isOpen_Ioo.preimage h2).inter (isOpen_Ioo.preimage continuous_snd))
      refine fun h => interior_maximal (fun x hx => (hV x.1 x.2).2 ?_) hO h
      rcases hx with hx | ⟨hx, hx'⟩
      · exact Or.inl hx.le
      · exact (le_total 2 |x.1.re|).imp id fun h => ⟨h.trans (by norm_num),
          Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hx'⟩
  rw [hVc.frontier_eq, Set.mem_sdiff, hV, hI]
  clear hI hVc hV
  simp only [mem_Icc, mem_Ioo]
  grind

/-- A part of the line can be enlarged to a bounded set. -/
theorem exists_squeeze : ∃ σ : ℝ → ℝ, Continuous σ ∧ StrictMono σ ∧ (∀ x, |x| ≤ 3 → σ x = x) ∧
    ∀ x, |σ x| ≤ 5 := by
  let c : ℝ → ℝ := fun x => max (-3) (min x 3)
  have hc : ∀ x, -3 ≤ c x ∧ c x ≤ 3 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  refine ⟨fun x => c x + Real.arctan (x - c x), by fun_prop, fun x y hxy => ?_, fun x hx => ?_,
    fun x => ?_⟩
  · have h1 : c x ≤ c y := max_le_max le_rfl (min_le_min_right _ hxy.le)
    have h2 : x - c x ≤ y - c y := by
      simp only [c]
      grind
    rcases h1.eq_or_lt with h3 | h3
    · exact add_lt_add_of_le_of_lt h1 (Real.arctan_strictMono (by linarith))
    · exact add_lt_add_of_lt_of_le h3 (Real.arctan_strictMono.monotone h2)
  · have h1 : c x = x := by
      simp only [c]
      rw [min_eq_left (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
    change c x + Real.arctan (x - c x) = x
    rw [h1, sub_self, Real.arctan_zero, add_zero]
  · have h1 := Real.arctan_lt_pi_div_two (x - c x)
    have h2 := Real.neg_pi_div_two_lt_arctan (x - c x)
    have h3 := Real.pi_lt_four
    exact abs_le.2 ⟨by linarith [(hc x).1], by linarith [(hc x).2]⟩

theorem crossingLevel_sq (o b : Bool) : crossingLevel o b ^ 2 = 1 := by
  cases o <;> cases b <;> norm_num [crossingLevel]

/-- The saddle between the smoothings of a crossing is a disc. -/
theorem crossingCob_eq_discs (o b : Bool) : crossingCob o b (!b) =
    discs (finite_circlePoints 4) (crossing o b) (crossing o (!b)) := by
  rw [crossingCob, homMk_eq_discs]
  have h := isBallPair_saddle (a := -crossingLevel o b) (by rw [neg_sq, crossingLevel_sq])
  rw [saddle, neg_neg, ← crossingLevel_not] at h
  obtain ⟨e, -⟩ := h
  exact .of_homeomorph e

/-- In the disc with four ends a saddle that is followed by the same saddle upside down is a tube
between two strands. -/
theorem exists_crossing_tube (b : Bool) : ∃ (T : DiskCob3 (circlePoints 4)) (D : Set ℂ)
    (h : AddsDisc (crossing true b) T D) (φ : ℂ → ℂ) (hφ : IsWindow (crossing true b).curve D φ),
    φ ⟨-2, 7 / 4⟩ = -φ ⟨2, 7 / 4⟩ ∧
      crossingCob true b (!b) ≫ reverse (crossingCob true b (!b)) = h.tube hφ := by
  set a := crossingLevel true b with ha_def
  have ha : a ^ 2 = 1 := crossingLevel_sq true b
  obtain ⟨φ₀, hR, h1, h2, hopp, A, hA, B, hB, hAB⟩ :=
    exists_crossingWindow ha (p := 3 / 2) (q := 2) (by norm_num) 5
  obtain ⟨σ, hσ, hσm, hσ3, hσ5⟩ := exists_squeeze
  let ρ : ℂ → ℂ := fun z => ⟨σ z.re, σ z.im⟩
  have hρ : Continuous ρ := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (σ z.re, σ z.im)) (by fun_prop)
  have hρi : Function.Injective ρ := fun z w h =>
    Complex.ext (hσm.injective (congrArg Complex.re h)) (hσm.injective (congrArg Complex.im h))
  have hρ3 : ∀ z : ℂ, |z.re| ≤ 3 → |z.im| ≤ 3 → ρ z = z := fun z h h' =>
    Complex.ext (hσ3 _ h) (hσ3 _ h')
  have hle : ∀ x c, |c| ≤ 3 → (σ x ≤ c ↔ x ≤ c) := fun x c hc => by
    conv_lhs => rw [← hσ3 c hc]
    exact hσm.le_iff_le
  have hge : ∀ x c, |c| ≤ 3 → (c ≤ σ x ↔ c ≤ x) := fun x c hc => by
    conv_lhs => rw [← hσ3 c hc]
    exact hσm.le_iff_le
  have hφc : Continuous (φ₀ ∘ ρ) := φ₀.continuous.comp hρ
  have hφi : Function.Injective (φ₀ ∘ ρ) := φ₀.injective.comp hρi
  have hX : ∀ w, φ₀ w ∈ (crossing true b).curve ↔ ‖φ₀ w‖ ≤ 1 ∧ |w.re| = 2 := fun w =>
    and_congr_right' (h1 w)
  have hφb : ∀ z, ‖φ₀ (ρ z)‖ < 1 := fun z => hR _ (hσ5 _) (hσ5 _)
  have hsq : (φ₀ ∘ ρ) '' square = φ₀ '' square := image_congr fun z hz => by
    have hz1 : z.re ∈ Icc (-1 : ℝ) 1 := hz.1
    have hz2 : z.im ∈ Icc (-1 : ℝ) 1 := hz.2
    rw [Function.comp_apply, hρ3 z ((abs_le.2 hz1).trans (by norm_num))
      ((abs_le.2 hz2).trans (by norm_num))]
  obtain ⟨q, hq⟩ := exists_image_closedBall_eq_square
  have hq' : (q.trans φ₀) '' closedBall 0 1 = (φ₀ ∘ ρ) '' square := by
    rw [hsq, ← hq, ← image_comp]
    rfl
  have hφ : IsWindow (crossing true b).curve ((q.trans φ₀) '' closedBall 0 1) (φ₀ ∘ ρ) :=
    { isOpenEmbedding := .of_continuous_injective_isOpenMap hφc hφi fun U hU =>
        Complex.isOpen_image_of_continuousOn_of_injOn hU hφc.continuousOn hφi.injOn
      range_subset := range_subset_iff.2 fun z => mem_ball_zero_iff.2 (hφb z)
      image_square := hq'.symm
      mem_iff := fun z => by
        rw [Function.comp_apply, hX, and_iff_right (hφb z).le]
        change |σ z.re| = 2 ↔ _
        rw [le_antisymm_iff, abs_le, le_abs', hle _ _ (by norm_num), hge _ _ (by norm_num),
          hge _ _ (by norm_num), hle _ _ (by norm_num), ← abs_le, ← le_abs', ← le_antisymm_iff] }
  obtain ⟨T, h⟩ := exists_addsDisc (crossing true b) (q.trans φ₀)
    (hq' ▸ (image_subset_range _ _).trans hφ.range_subset)
    (disjoint_right.2 fun z hz hz' => by
      rw [hq'] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have h1 := (hφ.mem_iff w).1 hz'
      have h2 : |w.re| ≤ 1 := abs_le.2 hw.1
      linarith)
  refine ⟨T, _, h, _, hφ, ?_, ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, hρ3 _ (by norm_num) (by norm_num [abs_le]),
      hρ3 _ (by norm_num) (by norm_num [abs_le])]
    norm_num at hopp
    exact hopp
  have hW := h.isCobordism_tube hφ
  set W := windowSurface (crossing true b).curve (φ₀ ∘ ρ)
    (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc (1 / 4) (3 / 4))) with hW_def
  have hmem : ∀ w t, (φ₀ w, t) ∈ W ↔ t ∈ Icc (0 : ℝ) 1 ∧ ‖φ₀ w‖ ≤ 1 ∧
      (|w.re| = 2 ∧ ¬(w.im ∈ Ioo (3 / 2) 2 ∧ t ∈ Ioo (1 / 4) (3 / 4)) ∨
        |w.re| ≤ 2 ∧ (w.im ∈ Icc (3 / 2) 2 ∧ (t = 1 / 4 ∨ t = 3 / 4) ∨
          (w.im = 3 / 2 ∨ w.im = 2) ∧ t ∈ Icc (1 / 4) (3 / 4))) := by
    intro w t
    by_cases hw : w ∈ range ρ
    · obtain ⟨z, rfl⟩ := hw
      have h3 : ((φ₀ ∘ ρ) z, t) ∈ W ↔ _ := apply_mem_windowSurface hφi
      rw [mem_frontier_beam (by norm_num) (by norm_num)] at h3
      refine h3.trans (and_congr_right' ?_)
      rw [and_iff_right (hφb z).le]
      change _ ↔ |σ z.re| = 2 ∧ ¬(σ z.im ∈ Ioo (3 / 2) 2 ∧ _) ∨ |σ z.re| ≤ 2 ∧
        (σ z.im ∈ Icc (3 / 2) 2 ∧ _ ∨ (σ z.im = 3 / 2 ∨ σ z.im = 2) ∧ _)
      have e1 : |σ z.re| ≤ 2 ↔ |z.re| ≤ 2 := by
        rw [abs_le, abs_le, hge _ _ (by norm_num), hle _ _ (by norm_num)]
      have e2 : |σ z.re| = 2 ↔ |z.re| = 2 := by
        rw [le_antisymm_iff, le_antisymm_iff, e1, le_abs', le_abs', hge _ _ (by norm_num),
          hle _ _ (by norm_num)]
      have h4 := hle z.im 2 (by norm_num)
      have h5 := hge z.im 2 (by norm_num)
      have h6 := hle z.im (3 / 2) (by norm_num [abs_le])
      have h7 := hge z.im (3 / 2) (by norm_num [abs_le])
      have e3 : σ z.im ∈ Icc (3 / 2) 2 ↔ z.im ∈ Icc (3 / 2) 2 := and_congr h7 h4
      have e4 : σ z.im ∈ Ioo (3 / 2) 2 ↔ z.im ∈ Ioo (3 / 2) 2 :=
        and_congr (lt_iff_lt_of_le_iff_le h6) (lt_iff_lt_of_le_iff_le h5)
      have e5 : ∀ c, |c| ≤ 3 → (σ z.im = c ↔ z.im = c) := fun c hc => by
        rw [le_antisymm_iff, le_antisymm_iff, hle _ _ hc, hge _ _ hc]
      rw [e1, e2, e3, e4, e5 _ (by norm_num [abs_le]), e5 _ (by norm_num)]
    · have h3 : φ₀ w ∉ range (φ₀ ∘ ρ) := by
        rintro ⟨z, hz⟩
        exact hw ⟨z, φ₀.injective hz⟩
      have h4 : 3 < |w.re| ∨ 3 < |w.im| := by
        by_contra! h4
        exact hw ⟨w, hρ3 w h4.1 h4.2⟩
      rw [hW_def, mem_windowSurface_of_notMem h3, hX]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      clear * - h4
      simp only [mem_Ioo, mem_Icc]
      grind
  set U : Set (ℂ × ℝ) :=
    {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1, 1 / 2 + (1 - 1 / 2) * p.2) ∈ W} with hU_def
  have hU : IsCobordism (crossing true b) (crossing true (!b)) U := by
    refine hW.slab (by norm_num) (by norm_num) le_rfl hW.top ?_
    filter_upwards [Ico_mem_nhdsGE (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with t ht z
    obtain ⟨w, rfl⟩ := φ₀.surjective z
    have h3 : φ₀ w ∈ (crossing true (!b)).curve ↔ ‖φ₀ w‖ ≤ 1 ∧ _ := and_congr_right' (by
      rw [crossingLevel_not, h2])
    rw [hmem, h3]
    clear * - ht
    simp only [mem_Ioo, mem_Icc, mem_Ico] at ht ⊢
    grind
  have hUW : W = EmbeddedCob3.stack U (flip ⁻¹' U) := by
    refine eq_stack hW.subset_solidCylinder hU.subset_solidCylinder
      hU.reverse.subset_solidCylinder (fun z t ht ht' => ?_) fun z t ht ht' => ?_
    · rw [mem_preimage, flip_apply]
      have h3 : (1 / 2 : ℝ) + (1 - 1 / 2) * (1 - 2 * t) = 1 - t := by ring
      have h4 : (z, 1 - 2 * t) ∈ U ↔ (z, 1 - t) ∈ W := by
        rw [hU_def, mem_ofPred_eq, h3]
        exact and_iff_right ⟨by linarith, by linarith⟩
      obtain ⟨w, rfl⟩ := φ₀.surjective z
      rw [h4, hmem, hmem]
      clear * -
      simp only [mem_Ioo, mem_Icc]
      grind
    · have h3 : (1 / 2 : ℝ) + (1 - 1 / 2) * (2 * t - 1) = t := by ring
      rw [hU_def, mem_ofPred_eq, h3]
      exact (and_iff_right ⟨by linarith, by linarith⟩).symm
  have hUd : IsDiscs U := by
    obtain ⟨e⟩ := nonempty_straightSaddle_homeomorph hA (by norm_num) hB
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    convert (IsDiscs.of_homeomorph e).image (φ₀.prodCongr (Homeomorph.refl ℝ))
    ext ⟨z, t⟩
    obtain ⟨w, rfl⟩ := φ₀.surjective z
    have h3 : ∀ X, (φ₀ w, t) ∈ φ₀.prodCongr (Homeomorph.refl ℝ) '' X ↔ (w, t) ∈ X := fun X =>
      (φ₀.prodCongr (Homeomorph.refl ℝ)).injective.mem_set_image (a := (w, t))
    have h4 : |w.re| ≤ 2 → w.im ∈ Icc (3 / 2) 2 → ‖φ₀ w‖ ≤ 1 := fun h5 h6 =>
      (hR w (h5.trans (by norm_num)) (abs_le.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩)).le
    have h5 := hAB w
    rw [h3, hU_def, mem_ofPred_eq, hmem]
    generalize (‖φ₀ w‖ ≤ 1) = P at h4 h5 ⊢
    clear * - h4 h5 hA hB
    have h6 : |w.re| = 2 ↔ w.re = 2 ∨ w.re = -2 := abs_eq zero_le_two
    have h7 : (1 / 2 + (1 - 1 / 2) * t : ℝ) = 1 / 2 + t / 2 := by ring
    rw [h7]
    simp only [straightSaddle, threeSides, mem_union, mem_prod, mem_ofPred_eq, mem_singleton_iff,
      uIcc_of_ge hA.le, uIcc_of_le hB.le, mem_Icc, mem_Ioo] at h4 h5 ⊢
    generalize |w.re| = r at h4 h5 h6 ⊢
    generalize w.re = x at h6 ⊢
    generalize w.im = y at h4 h5 ⊢
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · rcases lt_trichotomy t (1 / 2) with h8 | h8 | h8
      · grind
      · grind
      · grind
    · grind
  have h3 : crossingCob true b (!b) = homMk U hU :=
    (crossingCob_eq_discs true b).trans ((homMk_eq_discs _ hU).2 hUd).symm
  rw [h3, reverse_homMk, homMk_comp_homMk, AddsDisc.tube]
  exact homMk_eq_homMk.2 (hUW ▸ .refl _)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)} {k : ℂ ≃ₜ ℂ} {a : ℝ} {R : Set ℂ}

/-- A smoothing that is a crossing inside a disc is this crossing plugged into the disc. -/
theorem plugs_crossing {b : Bool} (hk : k '' closedBall 0 1 ⊆ ball 0 1)
    (hR : ∀ z, z ∈ R ↔ z ∈ S.curve ∧ z ∉ k '' ball 0 1)
    (h : ∀ w, ‖w‖ ≤ 1 → (k w ∈ S.curve ↔ crossingFun (crossingLevel true b) w = 0)) :
    Plugs k R (crossing true b) S := by
  refine ⟨hk, disjoint_left.2 fun z hz => ((hR z).1 hz).2, ?_⟩
  ext z
  obtain ⟨w, rfl⟩ := k.surjective z
  rw [mem_union, hR, k.injective.mem_set_image, k.injective.mem_set_image]
  refine ⟨fun hw => ?_, fun hw => hw.elim (fun hw => hw.1) fun hw => (h w hw.1).2 hw.2⟩
  by_cases hw1 : w ∈ ball 0 1
  · have hw2 := (mem_ball_zero_iff.1 hw1).le
    exact .inr ⟨hw2, (h w hw2).1 hw⟩
  · exact .inl ⟨hw, hw1⟩

/-- **A saddle that is followed by the same saddle upside down** is a tube between the two strands
at the saddle. -/
theorem SaddleAt.exists_tube (h : SaddleAt S S' C k a) : ∃ (T : DiskCob3 B) (D : Set ℂ)
    (hD : AddsDisc S T D) (φ : ℂ → ℂ) (hφ : IsWindow S.curve D φ) (w : ℂ), range φ ⊆ k '' ball 0 1 ∧
      ‖w‖ < 1 ∧ φ ⟨2, 7 / 4⟩ = k w ∧ φ ⟨-2, 7 / 4⟩ = k (-w) ∧
      homMk C h.isCobordism ≫ DiskCob3.reverse (homMk C h.isCobordism) = hD.tube hφ := by
  obtain ⟨b, hb, hb'⟩ : ∃ b, crossingLevel true b = -a ∧ crossingLevel true (!b) = a := by
    rcases eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [h.sq_eq_one, one_pow]) with rfl | rfl
    exacts [⟨false, by simp [crossingLevel], by simp [crossingLevel]⟩,
      ⟨true, by simp [crossingLevel], by simp [crossingLevel]⟩]
  have hS : Plugs k (S.curve \ k '' ball 0 1) (crossing true b) S :=
    plugs_crossing h.image_subset (fun z => Iff.rfl) fun w hw => hb ▸ h.mem_top hw
  have hS' : Plugs k (S.curve \ k '' ball 0 1) (crossing true (!b)) S' := by
    obtain ⟨ε, hε, hbot⟩ := h.isCobordism.exists_bottom
    refine plugs_crossing h.image_subset (fun z => and_congr_left fun hz => ?_) fun w hw => ?_
    · rw [← hbot z 0 le_rfl hε, h.outside z 0 hz, and_iff_left (by simp)]
    · rw [h.reverse.mem_top hw, neg_neg, hb']
  obtain ⟨T₀, D, hD, φ, hφ, hopp, h1⟩ := exists_crossing_tube b
  obtain ⟨T, hT⟩ := hS.exists_plugs T₀
  have hφb : ∀ z, ‖φ z‖ < 1 := fun z => mem_ball_zero_iff.1 (hφ.range_subset ⟨z, rfl⟩)
  have hφk : IsWindow S.curve (k '' D) (k ∘ φ) :=
    { isOpenEmbedding := k.isOpenEmbedding.comp hφ.isOpenEmbedding
      range_subset := range_subset_iff.2 fun z => mem_ball_zero_iff.2 (hS.norm_lt_one (hφb z).le)
      image_square := by rw [image_comp, hφ.image_square]
      mem_iff := fun z => by
        rw [Function.comp_apply, h.mem_top (hφb z).le, ← hφ.mem_iff, ← hb]
        exact (and_iff_right (hφb z).le).symm }
  refine ⟨T, _, hD.plug hS hT, _, hφk, φ ⟨2, 7 / 4⟩, ?_, hφb _, rfl, congrArg k hopp, ?_⟩
  · exact range_subset_iff.2 fun z => mem_image_of_mem k (hφ.range_subset ⟨z, rfl⟩)
  have h2 : homMk C h.isCobordism = DiskCob3.plug hS hS' (crossingCob true b (!b)) := by
    have h3 : C = plugSurface k (S.curve \ k '' ball 0 1) {p | p ∈ solidCylinder ∧
        crossingFun (ramp (crossingLevel true (!b)) (crossingLevel true b) p.2) p.1 = 0} := by
      ext ⟨z, t⟩
      obtain ⟨w, rfl⟩ := k.surjective z
      rw [mem_plugSurface, k.symm_apply_apply, hb, hb']
      by_cases hw : w ∈ ball 0 1
      · rw [or_iff_left fun h3 => h3.1.2 (mem_image_of_mem k hw)]
        have hw1 := (mem_ball_zero_iff.1 hw).le
        refine ⟨fun h3 => ?_, fun h3 => (h.inside w t hw1 h3.1.2).2 h3.2⟩
        have ht := (h.isCobordism.subset_solidCylinder h3).2
        exact ⟨⟨mem_closedBall_zero_iff.2 hw1, ht⟩, (h.inside w t hw1 ht).1 h3⟩
      · have hw1 : k w ∉ k '' ball 0 1 := fun h3 => hw (k.injective.mem_set_image.1 h3)
        rw [h.outside _ t hw1, or_iff_right_of_imp]
        · exact and_congr_left' (and_iff_left hw1).symm
        · rintro ⟨⟨h3, ht⟩, h4⟩
          refine ⟨⟨(h.mem_top (mem_closedBall_zero_iff.1 h3)).2 ?_, hw1⟩, ht⟩
          rw [mem_ball_zero_iff, not_lt] at hw
          rw [crossingFun_of_lt (by linarith)] at h4 ⊢
          exact h4
    exact homMk_eq_homMk.2 (by
      conv_lhs => rw [h3])
  have h3 : DiskCob3.plug hS hS (hD.tube hφ) = (hD.plug hS hT).tube hφk := by
    have h3 : ∀ V, plugSurface k (S.curve \ k '' ball 0 1)
        (windowSurface (crossing true b).curve φ V) = windowSurface S.curve (k ∘ φ) V := fun V => by
      ext ⟨z, t⟩
      obtain ⟨w, rfl⟩ := k.surjective z
      rw [mem_plugSurface, k.symm_apply_apply]
      by_cases hw : w ∈ range φ
      · obtain ⟨v, rfl⟩ := hw
        rw [or_iff_left fun h3 => h3.1.2 (mem_image_of_mem k (hφ.range_subset ⟨v, rfl⟩)),
          apply_mem_windowSurface hφ.injective]
        exact (apply_mem_windowSurface hφk.injective).symm
      · have hw1 : k w ∉ range (k ∘ φ) := by
          rintro ⟨v, hv⟩
          exact hw ⟨v, k.injective hv⟩
        rw [mem_windowSurface_of_notMem hw, mem_windowSurface_of_notMem hw1, hS.mem_iff,
          k.symm_apply_apply, and_comm, ← or_and_right, and_comm]
    exact homMk_eq_homMk.2 (by rw [h3])
  rw [h2, ← plug_reverse, ← plug_comp, h1, h3]

end BarNatan.DiskCob3
