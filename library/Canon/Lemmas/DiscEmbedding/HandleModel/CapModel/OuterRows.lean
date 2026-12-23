/-
The windows about the rows of a disc.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.RowPlumbing
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.StarMoves
import Canon.Lemmas.Schoenflies.Radial

/-!
# The windows about the rows of a disc

The plane maps onto itself along a row at a small scale.  Thin windows about the rows of a disc
lie with their places in a smaller disc, the diffeomorphism which carries them there may be
replaced by one supported in the open disc, and the full turn along the middles of the rows extends
over the plane as a phase.

## Main definitions

* `DiscEmbedding.CapModel.rowMove`: the map of the plane along a row.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_windowMove`: the supported diffeomorphism.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_rowPhase`: the phase.
-/

open Set Metric Complex

noncomputable section

namespace DiscEmbedding

namespace CapModel

variable {t L e : ℝ}

/-- The map of the plane along a row starting at `s`, as in the plumbed disc about the row. -/
def rowMove (s : ℂ) (t L e : ℝ) (x : ℂ) : ℂ :=
  s + ((rowCoord t L e x.re : ℂ) + ((e * x.im : ℝ) : ℂ) * I)

theorem surjective_rowCoord (he : 0 < e) :
    Function.Surjective (rowCoord t L e) := by
  refine continuous_rowCoord.surjective ?_ ?_
  · refine Filter.tendsto_atTop.2 fun b => ?_
    filter_upwards [Filter.eventually_ge_atTop (max (5 / 2) ((b - L) / e + 4))] with y hy
    rw [rowCoord_of_ge ((le_max_left _ _).trans hy)]
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hy) he.le
    rw [mul_add, mul_div_cancel₀ _ he.ne'] at this
    linarith
  · refine Filter.tendsto_atBot.2 fun b => ?_
    filter_upwards [Filter.eventually_le_atBot (min (-(5 / 2)) (b / e - 4))] with y hy
    rw [rowCoord_of_le (hy.trans (min_le_left _ _))]
    have := mul_le_mul_of_nonneg_left (hy.trans (min_le_right _ _)) he.le
    rw [mul_sub, mul_div_cancel₀ _ he.ne'] at this
    linarith

/-- The map along a row is a homeomorphism of the plane. -/
theorem exists_rowMove (s : ℂ) (he : 0 < e) (h : 6 * e ≤ t) (hL : 16 * t ≤ L) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ x, G x = rowMove s t L e x := by
  let f := ((strictMono_rowCoord he h hL).orderIsoOfSurjective _
    (surjective_rowCoord he)).toHomeomorph
  let P := Complex.equivRealProdCLM.toHomeomorph
  refine ⟨((P.trans (f.prodCongr (Homeomorph.mulLeft₀ e he.ne'))).trans P.symm).trans
    (Homeomorph.addLeft s), fun x => ?_⟩
  show s + P.symm (rowCoord t L e x.re, e * x.im) = _
  rw [rowMove]
  congr 1
  rw [P.symm_apply_eq]
  show (rowCoord t L e x.re, e * x.im) = Complex.equivRealProdCLM _
  simp [Complex.equivRealProdCLM_apply]

/-- The thin window along a row. -/
theorem rowMove_mem (he : 0 < e) (h : 6 * e ≤ t) (hL : 16 * t ≤ L) (s : ℂ) {x : ℂ}
    (hx : ‖x‖ ≤ 8) : ∃ σ ∈ Icc (-(4 * e)) (L + 4 * e), ∃ y : ℝ, |y| ≤ 8 * e ∧
      rowMove s t L e x = s + ((σ : ℂ) + (y : ℂ) * I) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((abs_re_le_norm x).trans hx)
  have hm := (strictMono_rowCoord he h hL).monotone
  have g1 := hm h1
  have g2 := hm h2
  rw [rowCoord_of_le (by norm_num)] at g1
  rw [rowCoord_of_ge (y := 8) (by norm_num)] at g2
  refine ⟨_, ⟨by linarith, by linarith⟩, e * x.im, ?_, rfl⟩
  rw [abs_mul, abs_of_pos he]
  linarith [mul_le_mul_of_nonneg_left ((abs_im_le_norm x).trans hx) he.le]

/-- Near `0` the map along a row is linear. -/
theorem rowMove_linear (s : ℂ) {x : ℂ} (hx : ‖x‖ ≤ 1 / 3) :
    rowMove s t L e x = rowMove s t L e 0 + ⟨3 / 16 * t * x.re, e * x.im⟩ := by
  rw [rowMove, rowMove, rowCoord_middle ((abs_re_le_norm x).trans hx),
    show ((0 : ℂ)).re = 0 from rfl, rowCoord_zero]
  apply Complex.ext <;> simp [add_assoc]

/-- A homeomorphism of the plane fixed outside the open disc agrees, on what it keeps inside a
smaller disc, with one which is fixed outside a smaller disc. -/
theorem exists_supportedMove {H : ℂ ≃ₜ ℂ} (hH : ∀ x, 1 ≤ ‖x‖ → H x = x) {r₀ r₁ : ℝ}
    (h0 : 0 ≤ r₀) (h01 : r₀ < r₁) (h1 : r₁ < 1) :
    ∃ H' : ℂ ≃ₜ ℂ, (∀ x, r₁ ≤ ‖x‖ → H' x = x) ∧
      ∀ x, ‖x‖ ≤ r₀ → ‖H x‖ ≤ r₀ → H' x = H x := by
  have hM : -1 < (1 - r₁) / (r₁ - r₀) := by
    linarith [div_pos (sub_pos.2 h1) (sub_pos.2 h01)]
  set h := Schoenflies.stretchHomeo (0 : ℂ) h0 hM
  refine ⟨(h.trans H).trans h.symm, fun x hx => ?_, fun x hx hx' => ?_⟩
  · have hn := Schoenflies.norm_stretchHomeo_sub (0 : ℂ) h0 hM x
    rw [sub_zero, sub_zero, Schoenflies.stretch_of_ge (by linarith)] at hn
    have h2 : 1 ≤ ‖h x‖ := by
      show 1 ≤ ‖Schoenflies.stretchHomeo (0 : ℂ) h0 hM x‖
      rw [hn]
      have := mul_le_mul_of_nonneg_left (show r₁ - r₀ ≤ ‖x‖ - r₀ by linarith)
        (div_pos (sub_pos.2 h1) (sub_pos.2 h01)).le
      rw [div_mul_cancel₀ _ (sub_pos.2 h01).ne'] at this
      linarith
    show h.symm (H (h x)) = x
    rw [hH _ h2, h.symm_apply_apply]
  · show h.symm (H (h x)) = H x
    rw [Schoenflies.stretchHomeo_apply_of_le _ h0 hM (by rwa [sub_zero]),
      Schoenflies.stretchHomeo_symm_apply_of_le _ h0 hM (by rwa [sub_zero])]

end CapModel

namespace PlumbedDiscs.CornerPlan

open CapModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan)

/-- The windows about the rows lie, with their places and the boxes of the preimages, in a
smaller disc. -/
theorem exists_windowRadius : ∃ r ∈ Ico (0 : ℝ) 1, ∃ d > (0 : ℝ), d ≤ P.scale ∧
    ∀ pq ∈ C.pairs, ‖pq.1.2‖ + C.radius ≤ r ∧ ‖pq.2.2‖ + C.radius ≤ r ∧
      ∀ σ ∈ Icc (-d) (P.len + d), ∀ y : ℝ, |y| ≤ d →
        ‖P.start pq + ((σ : ℂ) + (y : ℂ) * I)‖ ≤ r ∧
          ‖P.move pq.1.1 (P.start pq + ((σ : ℂ) + (y : ℂ) * I))‖ ≤ r := by
  classical
  have hone : ∀ pq ∈ C.pairs, ∀ᶠ d : ℝ in nhds 0, ∀ σ ∈ Icc (0 : ℝ) P.len, ∀ u ∈
      Icc (-d) d, ∀ y ∈ Icc (-d) d,
      ‖P.start pq + (((σ + u : ℝ) : ℂ) + (y : ℂ) * I)‖ < 1 ∧
        ‖P.move pq.1.1 (P.start pq + (((σ + u : ℝ) : ℂ) + (y : ℂ) * I))‖ < 1 := by
    intro pq h
    have hc : Continuous (P.move pq.1.1) := (P.contDiff _).continuous
    set O := {z : ℂ | ‖P.start pq + z‖ < 1 ∧ ‖P.move pq.1.1 (P.start pq + z)‖ < 1}
    have c1 : Continuous fun z : ℂ => P.start pq + z := continuous_const.add continuous_id
    have hO : IsOpen O := (isOpen_lt c1.norm continuous_const).inter
      (isOpen_lt (hc.comp c1).norm continuous_const)
    have hsub : (fun σ : ℝ => (σ : ℂ)) '' Icc 0 P.len ⊆ O := by
      rintro _ ⟨σ, hσ, rfl⟩
      refine ⟨?_, P.norm_lt pq h σ hσ⟩
      by_contra hle
      have := P.norm_lt pq h σ hσ
      rw [P.fixed _ _ (not_lt.1 hle)] at this
      exact hle this
    obtain ⟨ε, hε, hεO⟩ := (isCompact_Icc.image continuous_ofReal).exists_thickening_subset_open
      hO hsub
    filter_upwards [eventually_lt_nhds (half_pos hε)] with d hd σ hσ u hu y hy
    refine hεO (Metric.mem_thickening_iff.2 ⟨(σ : ℂ), mem_image_of_mem _ hσ, ?_⟩)
    rw [dist_eq_norm, show ((σ + u : ℝ) : ℂ) + (y : ℂ) * I - (σ : ℂ) = (u : ℂ) + (y : ℂ) * I by
      push_cast; ring]
    exact (norm_add_mul_I_le _ _).trans_lt (by linarith [abs_le.2 hu, abs_le.2 hy])
  obtain ⟨d, hd, hd0⟩ := (((Filter.eventually_all_finset C.pairs).2 hone).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have ht := P.scale_pos.1
  set d' := min d P.scale
  have hd' : 0 < d' := lt_min hd0 ht
  set f : ((ι × ℂ) × (ι × ℂ)) × ℝ × ℝ → ℝ := fun q =>
    max (max (‖q.1.1.2‖ + C.radius) (‖q.1.2.2‖ + C.radius))
      (max ‖P.start q.1 + ((q.2.1 : ℂ) + (q.2.2 : ℂ) * I)‖
        ‖P.move q.1.1.1 (P.start q.1 + ((q.2.1 : ℂ) + (q.2.2 : ℂ) * I))‖)
  have hmax : ∀ pq ∈ C.pairs, ∃ r < 1,
      ∀ u ∈ Icc (-d') (P.len + d') ×ˢ Icc (-d') d', f (pq, u) ≤ r := by
    intro pq h
    have hne : (Icc (-d') (P.len + d') ×ˢ Icc (-d') d').Nonempty :=
      (nonempty_Icc.2 (by linarith [P.scale_pos.2.2])).prod (nonempty_Icc.2 (by linarith))
    have hc : Continuous fun u => f (pq, u) := by
      have := (P.contDiff pq.1.1).continuous
      simp only [f]
      fun_prop
    obtain ⟨u₀, hu₀, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hc.continuousOn
    refine ⟨f (pq, u₀), ?_, fun u hu => hm hu⟩
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hu₀
    obtain ⟨n1, n2⟩ := C.norm_pairs pq h
    have key := hd pq h (max 0 (min P.len u₀.1))
      ⟨le_max_left _ _, max_le (by linarith [P.scale_pos.2.2]) (min_le_left _ _)⟩
      (u₀.1 - max 0 (min P.len u₀.1)) ⟨?_, ?_⟩ u₀.2
      ⟨by linarith [min_le_left d P.scale], by linarith [min_le_left d P.scale]⟩
    · rw [add_sub_cancel] at key
      exact max_lt (max_lt n1 n2) (max_lt key.1 key.2)
    · rcases le_total u₀.1 0 with h' | h'
      · rw [max_eq_left (min_le_of_right_le h')]
        linarith [min_le_left d P.scale]
      · linarith [max_le h' (min_le_right P.len u₀.1)]
    · rcases le_total u₀.1 P.len with h' | h'
      · linarith [le_max_right 0 (min P.len u₀.1), min_eq_right h']
      · rw [min_eq_left h', max_eq_right (by linarith [P.scale_pos.2.2])]
        linarith [min_le_left d P.scale]
  choose! r hr hle using hmax
  obtain ⟨R, hR, hRle⟩ : ∃ R ∈ Ico (0 : ℝ) 1, ∀ pq ∈ C.pairs, r pq ≤ R := by
    rcases C.pairs.eq_empty_or_nonempty with he | hne
    · exact ⟨0, ⟨le_rfl, one_pos⟩, by simp [he]⟩
    · exact ⟨max 0 (C.pairs.sup' hne r), ⟨le_max_left _ _,
        max_lt one_pos ((Finset.sup'_lt_iff hne).2 hr)⟩,
        fun pq h => (Finset.le_sup' r h).trans (le_max_right _ _)⟩
  refine ⟨R, hR, d', hd', min_le_right _ _, fun pq h => ?_⟩
  have key : ∀ u ∈ Icc (-d') (P.len + d') ×ˢ Icc (-d') d', f (pq, u) ≤ R :=
    fun u hu => (hle pq h u hu).trans (hRle pq h)
  have h00 := key (0, 0) ⟨⟨by linarith, by linarith [P.scale_pos.2.2]⟩, by linarith, by linarith⟩
  simp only [f, max_le_iff] at h00
  refine ⟨h00.1.1, h00.1.2, fun σ hσ y hy => ?_⟩
  have hu := key (σ, y) ⟨hσ, abs_le.1 hy⟩
  simp only [f, max_le_iff] at hu
  exact hu.2

/-- **The rows are carried into the disc by a homeomorphism supported inside.** -/
theorem exists_windowMove (i : ι) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h01 : r₀ < r₁) (h1 : r₁ < 1) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ x, r₁ ≤ ‖x‖ → H x = x) ∧
      ∀ x, ‖x‖ ≤ r₀ → ‖P.move i x‖ ≤ r₀ → H x = P.move i x := by
  obtain ⟨H, hH⟩ := exists_homeomorph_of_fixed (P.contDiff i).continuous (P.injective i)
    (P.fixed i)
  obtain ⟨H', h, h'⟩ := exists_supportedMove (H := H) (fun x hx => by rw [hH, P.fixed i x hx])
    h0 h01 h1
  exact ⟨H', h, fun x hx hx' => by rw [h' x hx (by rwa [hH]), hH]⟩

/-- The unit discs about `-4` and `4` go along a row onto the discs of the scale about the two
preimages of the double point. -/
theorem move_rowMove_ends {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ C.pairs) {e : ℝ} (he : 0 < e)
    (h6 : 6 * e ≤ P.scale) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e (-4 + u)) = pq.1.2 + e • u ∧
      P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e (4 + u)) = pq.2.2 + e • u := by
  have hsmall : ‖e • u‖ < 8 * P.scale := by
    rw [norm_smul, Real.norm_of_nonneg he.le]
    nlinarith [norm_nonneg u]
  have heq : ((e * u.re : ℝ) : ℂ) + ((e * u.im : ℝ) : ℂ) * I = e • u := by
    apply Complex.ext <;> simp
  obtain ⟨h1, h2⟩ := abs_le.1 ((abs_re_le_norm u).trans hu)
  constructor
  · rw [rowMove, show (-4 + u).im = u.im by simp, show (-4 + u).re = -4 + u.re by simp,
      rowCoord_of_le (by linarith), show e * (-4 + u.re + 4) = e * u.re by ring, heq,
      P.move_fst pq h _ hsmall]
  · rw [rowMove, show (4 + u).im = u.im by simp, show (4 + u).re = 4 + u.re by simp,
      rowCoord_of_ge (by linarith), show P.len + e * (4 + u.re - 4) = P.len + e * u.re by ring,
      ofReal_add, add_assoc (P.len : ℂ), heq, ← add_assoc (P.start pq), P.move_snd pq h _ hsmall]

/-- The rows of a disc keep more than the windows apart. -/
theorem eq_of_window {pq pq' : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs)
    (hi : pq.1.1 = pq'.1.1) {σ σ' : ℝ} (hσ : σ ∈ Icc (-(4 * P.scale)) (P.len + 4 * P.scale))
    (hσ' : σ' ∈ Icc (-(4 * P.scale)) (P.len + 4 * P.scale))
    (he : (P.start pq).re + σ = (P.start pq').re + σ') : pq = pq' := by
  by_contra hne
  have := P.rows pq h pq' h' hi hne
  rw [sub_re, show (P.start pq).re - (P.start pq').re = σ' - σ by linarith] at this
  obtain ⟨ht, -, -⟩ := P.scale_pos
  linarith [abs_le.2 (⟨by linarith [hσ.2, hσ'.1], by linarith [hσ.1, hσ'.2]⟩ :
    -(P.len + 8 * P.scale) ≤ σ' - σ ∧ σ' - σ ≤ P.len + 8 * P.scale)]

/-- **The full turn along the middle of the rows extends over the plane.** -/
theorem exists_rowPhase (i : ι) (r : Bool) {H : ℂ ≃ₜ ℂ} {d R : ℝ} (hd : 0 < d)
    (hdt : d ≤ P.scale) (hHR : ∀ x, R ≤ ‖x‖ → H x = x)
    (hwin : ∀ pq ∈ C.pairs, pq.1.1 = i → ∀ σ ∈ Icc (-d) (P.len + d), ∀ y : ℝ, |y| ≤ d →
      ‖P.start pq + ((σ : ℂ) + (y : ℂ) * I)‖ < R) :
    ∃ φ : ℂ → ℂ, Continuous φ ∧ (∀ x, ‖φ x‖ = 1) ∧ (∀ x, R ≤ ‖x‖ → φ x = 1) ∧
      ∀ pq ∈ C.pairs, pq.1.1 = i → ∀ σ ∈ Icc (-(d / 2)) (P.len + d / 2), ∀ y : ℝ, |y| ≤ d / 2 →
        φ (H (P.start pq + ((σ : ℂ) + (y : ℂ) * I))) = rowTwist r (σ / P.scale) := by
  classical
  set dist' : (ι × ℂ) × (ι × ℂ) → ℂ → ℝ := fun pq x =>
    max |(x - P.start pq).im| (max (-(x - P.start pq).re) ((x - P.start pq).re - P.len))
  set cut : (ι × ℂ) × (ι × ℂ) → ℂ → ℝ := fun pq x =>
    max 0 (min 1 (2 - 2 * dist' pq x / d))
  set ang : (ι × ℂ) × (ι × ℂ) → ℂ → ℝ := fun pq x =>
    cut pq x * (bif r then 0 else -2 * cornerTurn ((x - P.start pq).re / P.scale))
  have hin : ∀ pq x, cut pq x ≠ 0 → (x - P.start pq).re ∈ Icc (-d) (P.len + d) ∧
      |(x - P.start pq).im| ≤ d := by
    intro pq x h
    have hlt : dist' pq x < d := by
      by_contra hle
      refine h (max_eq_left (min_le_of_right_le ?_))
      rw [sub_nonpos, le_div_iff₀ hd]
      linarith [not_lt.1 hle]
    have e1 : |(x - P.start pq).im| ≤ dist' pq x := le_max_left _ _
    have e2 : -(x - P.start pq).re ≤ dist' pq x := le_max_of_le_right (le_max_left _ _)
    have e3 : (x - P.start pq).re - P.len ≤ dist' pq x := le_max_of_le_right (le_max_right _ _)
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  set F : ℂ → ℝ := fun x => ∑ pq ∈ C.pairs.filter (fun pq => pq.1.1 = i), ang pq x
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun pq _ => Continuous.mul (by fun_prop) ?_
    cases r
    · have h1 : Continuous fun x : ℂ => (x - P.start pq).re / P.scale :=
        (Complex.continuous_re.comp (continuous_id.sub continuous_const)).div_const _
      have h2 : Continuous fun x : ℂ => cornerTurn ((x - P.start pq).re / P.scale) :=
        continuous_const.mul (Real.smoothTransition.continuous.comp
          ((continuous_const.mul h1).sub continuous_const))
      exact continuous_const.mul h2
    · exact continuous_const
  refine ⟨fun x => exp ((F (H.symm x) : ℝ) * I),
    Complex.continuous_exp.comp ((continuous_ofReal.comp (hF.comp H.symm.continuous)).mul
      continuous_const), fun x => norm_exp_ofReal_mul_I _, fun x hx => ?_,
    fun pq h hi σ hσ y hy => ?_⟩
  · have e : H.symm x = x := by rw [H.symm_apply_eq, hHR x hx]
    have h0 : F x = 0 := Finset.sum_eq_zero fun pq hpq => by
      obtain ⟨h, hi⟩ := Finset.mem_filter.1 hpq
      by_contra hne
      obtain ⟨h1, h2⟩ := hin pq x (left_ne_zero_of_mul hne)
      have := hwin pq h hi _ h1 _ h2
      rw [re_add_im, add_sub_cancel] at this
      linarith
    simp [e, h0]
  · set x := P.start pq + ((σ : ℂ) + (y : ℂ) * I) with hx
    have hxr : (x - P.start pq).re = σ ∧ (x - P.start pq).im = y := by
      rw [hx, add_sub_cancel_left]
      simp
    have hsum : F x = ang pq x := by
      refine Finset.sum_eq_single pq (fun pq' hpq' hne => ?_)
        fun hn => absurd (Finset.mem_filter.2 ⟨h, hi⟩) hn
      obtain ⟨h', hi'⟩ := Finset.mem_filter.1 hpq'
      by_contra h0
      obtain ⟨h1, -⟩ := hin pq' x (left_ne_zero_of_mul h0)
      refine hne (P.eq_of_window h' h (hi'.trans hi.symm) (σ := (x - P.start pq').re)
        ⟨by linarith [h1.1], by linarith [h1.2]⟩
        (σ' := σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ ?_)
      have := hxr.1
      simp only [sub_re] at this ⊢
      linarith
    have hcut : cut pq x = 1 := by
      have hle : dist' pq x ≤ d / 2 := by
        simp only [dist', hxr.1, hxr.2]
        exact max_le hy (max_le (by linarith [hσ.1]) (by linarith [hσ.2]))
      simp only [cut]
      rw [min_eq_left, max_eq_right zero_le_one]
      have : 2 * dist' pq x / d ≤ 1 := (div_le_one hd).2 (by linarith)
      linarith
    show exp ((F (H.symm (H x)) : ℝ) * I) = _
    rw [H.symm_apply_apply, hsum]
    simp only [ang, hcut, one_mul, hxr.1]
    cases r
    · simp only [cond_false, rowTwist, Bool.false_eq_true, if_false, turnPhase,
        ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    · simp [rowTwist]

end PlumbedDiscs.CornerPlan

end DiscEmbedding
