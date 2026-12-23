import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.CrossSquare
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PlanarMoves

/-!
# The planar map of a tubed stage

The disc less the parallel subdiscs is laid into a stage of tubed discs: its outer part onto the
disc, each annulus about a subdisc through the foot of a tube, along the tube and over the torus
up to the bands of its sockets.

## Main results

* `DiscEmbedding.StageEmbedding.exists_tubedPlanar`: the planar map.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

open SaddleBlock StageHandle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*} {n : ℕ}

/-- The disc with the rim pushed in by `σ`, fixed up to radius `m`. -/
def rimSqueeze (m σ : ℝ) (y : ℂ) : ℂ :=
  (1 - σ * max 0 (‖y‖ - m) / ((1 - m) * max ‖y‖ m)) • y

theorem continuous_rimSqueeze {m : ℝ} (hm : 0 < m) (hm1 : m < 1) (σ : ℝ) :
    Continuous (rimSqueeze m σ) := by
  unfold rimSqueeze
  exact (continuous_const.sub ((continuous_const.mul (continuous_const.max
    (continuous_norm.sub continuous_const))).div (continuous_const.mul
      (continuous_norm.max continuous_const))
      fun y => (mul_pos (sub_pos.2 hm1) (hm.trans_le (le_max_right _ _))).ne')).smul continuous_id

theorem rimSqueeze_of_le {m : ℝ} {y : ℂ} (hy : ‖y‖ ≤ m) (σ : ℝ) : rimSqueeze m σ y = y := by
  simp [rimSqueeze, max_eq_left (sub_nonpos.2 hy)]

theorem rimSqueeze_props {m σ : ℝ} (hm : 0 < m) (hσ : 0 ≤ σ) (hσm : σ < 1 - m) {y : ℂ}
    (hy : ‖y‖ ≤ 1) (hym : m ≤ ‖y‖) :
    ‖rimSqueeze m σ y‖ = ‖y‖ - σ * ((‖y‖ - m) / (1 - m)) ∧
      rimSqueeze m σ y = ((‖y‖ - σ * ((‖y‖ - m) / (1 - m))) / ‖y‖) • y ∧
      0 < ‖y‖ - σ * ((‖y‖ - m) / (1 - m)) := by
  have h1 : 0 < ‖y‖ := hm.trans_le hym
  have h2 : 0 < 1 - m := hσ.trans_lt hσm
  have h3 : 0 ≤ (‖y‖ - m) / (1 - m) ∧ (‖y‖ - m) / (1 - m) ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.2 hym) h2.le, (div_le_one h2).2 (by linarith)⟩
  have h4 : σ * ((‖y‖ - m) / (1 - m)) ≤ ‖y‖ - m := by
    rw [mul_div_assoc', div_le_iff₀ h2]
    nlinarith
  have h5 : rimSqueeze m σ y = ((‖y‖ - σ * ((‖y‖ - m) / (1 - m))) / ‖y‖) • y := by
    rw [rimSqueeze, max_eq_right (sub_nonneg.2 hym), max_eq_left hym]
    congr 1
    field_simp
  refine ⟨?_, h5, by linarith⟩
  rw [h5, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) h1.le),
    div_mul_cancel₀ _ h1.ne']

theorem rimSqueeze_injective {m σ : ℝ} (hm : 0 < m) (hσ : 0 ≤ σ) (hσm : σ < 1 - m) :
    InjOn (rimSqueeze m σ) (closedBall 0 1) := by
  have h2 : 0 < 1 - m := hσ.trans_lt hσm
  have key : ∀ {y z : ℂ}, ‖y‖ ≤ 1 → ‖z‖ ≤ m → rimSqueeze m σ y = z → y = z := by
    intro y z hy hz he
    by_cases hym : ‖y‖ ≤ m
    · rwa [rimSqueeze_of_le hym] at he
    obtain ⟨h1, -, -⟩ := rimSqueeze_props hm hσ hσm hy (not_le.1 hym).le
    rw [he] at h1
    have h3 : 0 < (‖y‖ - m) * (1 - σ / (1 - m)) :=
      mul_pos (sub_pos.2 (not_le.1 hym)) (sub_pos.2 ((div_lt_one h2).2 hσm))
    have h4 : (‖y‖ - m) * (1 - σ / (1 - m)) = ‖y‖ - σ * ((‖y‖ - m) / (1 - m)) - m := by ring
    linarith
  intro y hy z hz he
  rw [mem_closedBall_zero_iff] at hy hz
  by_cases hzm : ‖z‖ ≤ m
  · exact key hy hzm (he.trans (rimSqueeze_of_le hzm σ))
  by_cases hym : ‖y‖ ≤ m
  · exact (key hz hym (he.symm.trans (rimSqueeze_of_le hym σ))).symm
  obtain ⟨h1, h1', h1p⟩ := rimSqueeze_props hm hσ hσm hy (not_le.1 hym).le
  obtain ⟨h3, h3', -⟩ := rimSqueeze_props hm hσ hσm hz (not_le.1 hzm).le
  have h4 : ‖y‖ = ‖z‖ := by
    rw [he, h3] at h1
    have h5 : (‖y‖ - ‖z‖) * (1 - σ / (1 - m)) = 0 := by
      have : (‖y‖ - ‖z‖) * (1 - σ / (1 - m)) = (‖y‖ - σ * ((‖y‖ - m) / (1 - m))) -
          (‖z‖ - σ * ((‖z‖ - m) / (1 - m))) := by ring
      linarith
    linarith [(mul_eq_zero.1 h5).resolve_right (sub_pos.2 ((div_lt_one h2).2 hσm)).ne']
  rw [h1', h3', ← h4] at he
  exact smul_right_injective ℂ (div_pos h1p (hm.trans (not_le.1 hym))).ne' he

theorem exists_rimSqueeze_eq {m σ : ℝ} (hm : 0 < m) (hσ : 0 ≤ σ) (hσm : σ < 1 - m) {x : ℂ}
    (hx : ‖x‖ ≤ 1 - σ) : ∃ y, ‖y‖ ≤ 1 ∧ rimSqueeze m σ y = x ∧
      (‖x‖ ≤ m → y = x) ∧ (m < ‖x‖ → m < ‖y‖) := by
  rcases le_or_gt ‖x‖ m with hle | hlt
  · exact ⟨x, by linarith, rimSqueeze_of_le hle σ, fun _ => rfl, fun h => absurd h (not_lt.2 hle)⟩
  have h2 : 0 < 1 - m := hσ.trans_lt hσm
  have hk : 0 < 1 - σ / (1 - m) := sub_pos.2 ((div_lt_one h2).2 hσm)
  set r := m + (‖x‖ - m) / (1 - σ / (1 - m)) with hr
  have hr1 : r ≤ 1 := by
    have : (‖x‖ - m) / (1 - σ / (1 - m)) ≤ 1 - m := by
      rw [div_le_iff₀ hk, mul_sub, mul_one, mul_div_cancel₀ _ h2.ne']
      linarith
    linarith
  have hrm : m < r := lt_add_of_pos_right _ (div_pos (sub_pos.2 hlt) hk)
  have hval : r - σ * ((r - m) / (1 - m)) = ‖x‖ := by
    have e1 : (r - m) * (1 - σ / (1 - m)) = ‖x‖ - m := by
      rw [hr, add_sub_cancel_left, div_mul_cancel₀ _ hk.ne']
    have e2 : r - σ * ((r - m) / (1 - m)) = (r - m) * (1 - σ / (1 - m)) + m := by ring
    linarith
  have hx0 : 0 < ‖x‖ := hm.trans hlt
  have hn : ‖(r / ‖x‖) • x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hx0.le),
      div_mul_cancel₀ _ hx0.ne']
  refine ⟨(r / ‖x‖) • x, hn.le.trans hr1, ?_, fun h => absurd h (not_le.2 hlt),
    fun _ => by rwa [hn]⟩
  obtain ⟨-, h1, -⟩ := rimSqueeze_props hm hσ hσm (hn.le.trans hr1) (by rw [hn]; exact hrm.le)
  rw [h1, hn, hval, smul_smul, div_mul_div_comm, mul_comm r, div_self (by positivity), one_smul]

/-- The point at `s` along, and in the direction `u` about, the collar of a pair: over its torus
up to `s = 1`, down its tube up to `s = 2`, out on its disc up to `s = 3`. -/
def collarPoint (T : TubedDiscs J M ι) (k : ι) (pq : (ι × ℂ) × (ι × ℂ)) (R b : ℝ) (w : ℝ × ℂ) : M :=
  if w.1 ≤ 1 then T.torus pq (((1 - w.1) * (b / squareNorm w.2) + w.1 * T.tubeRadius) • w.2, 0)
  else if w.1 ≤ 2 then
    T.toFun k (pq.1.2 + T.tubeRadius • w.2, (((2 - w.1) * T.height : ℝ) : ℂ))
  else T.toFun k (pq.1.2 + (T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius)) • w.2, 0)

/-- The parameters of a collar. -/
def collarDomain : Set (ℝ × ℂ) := Icc 0 3 ×ˢ sphere 0 1

/-- The square norm is positive on the circle. -/
theorem squareNorm_pos {u : ℂ} (hu : ‖u‖ = 1) : 0 < squareNorm u := by
  have h := Complex.norm_le_abs_re_add_abs_im u
  have h1 := le_max_left |u.re| |u.im|
  have h2 := le_max_right |u.re| |u.im|
  unfold squareNorm
  linarith

section Collar

variable {T : TubedDiscs J M ι} {k : ι} {pq : (ι × ℂ) × (ι × ℂ)} {R b : ℝ}

/-- The radius over the torus. -/
theorem collar_torus {u : ℂ} (hu : ‖u‖ = 1) (hb : 1 / 4 < b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.tubeRadius ≤ (1 - s) * (b / squareNorm u) + s * T.tubeRadius ∧
      squareNorm (((1 - s) * (b / squareNorm u) + s * T.tubeRadius) • u) ≤ b ∧
      T.tubeRadius < b / squareNorm u := by
  have hr := T.tubeRadius_pos
  have h0 := squareNorm_pos hu
  have h1 : squareNorm u ≤ 1 := hu ▸ squareNorm_le_norm u
  have h2 : T.tubeRadius < b / squareNorm u := by
    rw [lt_div_iff₀ h0]
    nlinarith
  have h3 : T.tubeRadius ≤ (1 - s) * (b / squareNorm u) + s * T.tubeRadius := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h2.le)]
  refine ⟨h3, ?_, h2⟩
  rw [squareNorm_smul (hr.1.le.trans h3), add_mul, mul_assoc, div_mul_cancel₀ _ h0.ne']
  have h4 : T.tubeRadius * squareNorm u ≤ b := by nlinarith
  nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h4)]

/-- The three ranges of a collar. -/
theorem collar_cases (hk : pq.1.1 = k) (h : pq ∈ T.pairs) (hR : T.tubeRadius < R)
    (hRr : R < T.radius) (hb : 1 / 4 < b) (hb2 : b < 1 / 2) {w : ℝ × ℂ} (hw : w ∈ collarDomain) :
    (w.1 ≤ 1 ∧ ∃ z, z = ((1 - w.1) * (b / squareNorm w.2) + w.1 * T.tubeRadius) • w.2 ∧
        collarPoint T k pq R b w = T.torus pq (z, 0) ∧ squareNorm z ≤ b ∧
        ‖z‖ = (1 - w.1) * (b / squareNorm w.2) + w.1 * T.tubeRadius ∧
        ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖) ∨
      (1 < w.1 ∧ w.1 ≤ 2 ∧ ((T.tubeRadius • w.2, (2 - w.1) * T.height) ∈ T.tubeDomain) ∧
        collarPoint T k pq R b w = T.tubePoint pq (T.tubeRadius • w.2, (2 - w.1) * T.height)) ∨
      (2 < w.1 ∧ ∃ y, y = pq.1.2 + (T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius)) • w.2 ∧
        collarPoint T k pq R b w = T.toFun k (y, 0) ∧ y ∈ T.kept k ∧
        ‖y - pq.1.2‖ = T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius) ∧ ‖y - pq.1.2‖ ≤ R) := by
  obtain ⟨hs, hu⟩ := hw
  rw [mem_sphere_zero_iff_norm] at hu
  have hr := T.tubeRadius_pos
  rcases le_or_gt w.1 1 with h1 | h1
  · obtain ⟨hc1, hc2, -⟩ := collar_torus (T := T) hu hb ⟨hs.1, h1⟩
    refine Or.inl ⟨h1, _, rfl, by rw [collarPoint, if_pos h1], hc2, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, hu, mul_one, abs_of_nonneg (hr.1.le.trans hc1)]
    · refine fun l hl => ?_
      rcases eq_or_ne l 0 with rfl | hne
      · rw [sub_zero, norm_smul, Real.norm_eq_abs, hu, mul_one,
          abs_of_nonneg (hr.1.le.trans hc1)]
        exact hc1
      · obtain ⟨⟨m, hm⟩, m', hm'⟩ := mem_gaussLattice.1 hl
        set z := ((1 - w.1) * (b / squareNorm w.2) + w.1 * T.tubeRadius) • w.2
        obtain ⟨hz1, hz2⟩ := max_le_iff.1 hc2
        have key : ∀ (x y : ℝ) (j : ℤ), y = j → y ≠ 0 → |x| ≤ b → 1 - b ≤ |x - y| := by
          intro x y j hy hy0 hx
          subst hy
          have h5 : (1 : ℝ) ≤ |(j : ℝ)| := by
            rw [← Int.cast_abs]
            exact_mod_cast Int.one_le_abs (by exact_mod_cast hy0)
          linarith [abs_sub_abs_le_abs_sub (j : ℝ) x, abs_sub_comm x (j : ℝ)]
        by_cases hre : l.re = 0
        · have him : l.im ≠ 0 := fun h => hne (Complex.ext hre h)
          have := Complex.abs_im_le_norm (z - l)
          rw [sub_im] at this
          linarith [key z.im l.im m' hm' him hz2, hr.2.2]
        · have := Complex.abs_re_le_norm (z - l)
          rw [sub_re] at this
          linarith [key z.re l.re m hm hre hz1, hr.2.2]
  rcases le_or_gt w.1 2 with h2 | h2
  · refine Or.inr (Or.inl ⟨h1, h2, ⟨?_, ?_, ?_⟩, ?_⟩)
    · rw [mem_sphere_zero_iff_norm, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.1.le]
    · exact mul_nonneg (by linarith) T.height_pos.1.le
    · exact mul_le_of_le_one_left T.height_pos.1.le (by linarith)
    · rw [collarPoint, if_neg (not_le.2 h1), if_pos h2, TubedDiscs.tubePoint, hk]
  · have h4 : (w.1 - 2) * (R - T.tubeRadius) ∈ Icc 0 (R - T.tubeRadius) :=
      ⟨mul_nonneg (by linarith) (by linarith), mul_le_of_le_one_left (by linarith)
        (by linarith [hs.2])⟩
    have hn : ‖(T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius)) • w.2‖ =
        T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius) := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith [h4.1])]
    refine Or.inr (Or.inr ⟨h2, _, rfl, by rw [collarPoint, if_neg (not_le.2 h1),
      if_neg (not_le.2 h2)], ⟨?_, fun pq' h' hk' => ?_⟩, by rw [add_sub_cancel_left, hn],
      by rw [add_sub_cancel_left, hn]; linarith [h4.2]⟩)
    · have := norm_add_le pq.1.2 ((T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius)) • w.2)
      linarith [(T.norm_pairs pq h).1, h4.2]
    · rcases eq_or_ne pq' pq with rfl | hne
      · rw [add_sub_cancel_left, hn]; linarith [h4.1]
      · set v := (T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius)) • w.2
        have hd := (T.separated pq h pq' h').1 (hk.trans hk'.symm) (Ne.symm hne)
        have := norm_sub_le_norm_sub_add_norm_sub pq.1.2 (pq.1.2 + v) pq'.1.2
        rw [sub_add_cancel_left, norm_neg] at this
        linarith [h4.2, T.tubeRadius_lt_radius]

theorem continuousOn_collarPoint (hk : pq.1.1 = k) (h : pq ∈ T.pairs) (hR : T.tubeRadius < R)
    (hRr : R < T.radius) : ContinuousOn (collarPoint T k pq R b) collarDomain := by
  have hr := T.tubeRadius_pos
  have hsq : ∀ w ∈ collarDomain, squareNorm w.2 ≠ 0 := fun w hw =>
    (squareNorm_pos (mem_sphere_zero_iff_norm.1 hw.2)).ne'
  set S₁ := collarDomain ∩ {w : ℝ × ℂ | w.1 ≤ 1}
  set S₂ := collarDomain ∩ {w : ℝ × ℂ | 1 ≤ w.1 ∧ w.1 ≤ 2}
  set S₃ := collarDomain ∩ {w : ℝ × ℂ | 2 ≤ w.1}
  have hD : IsClosed collarDomain := isClosed_Icc.prod isClosed_sphere
  have e : collarDomain = S₁ ∪ S₂ ∪ S₃ := by
    ext w
    simp only [S₁, S₂, S₃, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hw => by
      rcases le_or_gt w.1 1 with h1 | h1
      · exact Or.inl (Or.inl ⟨hw, h1⟩)
      rcases le_or_gt w.1 2 with h2 | h2
      · exact Or.inl (Or.inr ⟨hw, h1.le, h2⟩)
      · exact Or.inr ⟨hw, h2.le⟩, by tauto⟩
  have c1 : ContinuousOn (collarPoint T k pq R b) S₁ := by
    have hc : ContinuousOn (fun w : ℝ × ℂ =>
        ((((1 - w.1) * (b / squareNorm w.2) + w.1 * T.tubeRadius) • w.2 : ℂ), (0 : ℂ))) S₁ :=
      ((((continuousOn_const.sub continuousOn_fst).mul (continuousOn_const.div
        (continuous_squareNorm.comp continuous_snd).continuousOn fun w hw => hsq w hw.1)).add
        (continuousOn_fst.mul continuousOn_const)).smul continuousOn_snd).prodMk continuousOn_const
    refine ((T.isTube_torus pq h).contMDiff.continuous.comp_continuousOn hc).congr fun w hw => ?_
    show collarPoint T k pq R b w = _
    rw [collarPoint, if_pos (show w.1 ≤ 1 from hw.2)]
    rfl
  have c2 : ContinuousOn (collarPoint T k pq R b) S₂ := by
    refine ((T.continuousOn_toFun k).comp (f := fun w : ℝ × ℂ =>
      (pq.1.2 + T.tubeRadius • w.2, (((2 - w.1) * T.height : ℝ) : ℂ))) (by fun_prop)
      fun w hw => ?_).congr fun w hw => ?_
    · refine T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h ?_)
        (T.norm_ofReal_lt_radius ⟨mul_nonneg (by linarith [hw.2.2]) T.height_pos.1.le,
          mul_le_of_le_one_left T.height_pos.1.le (by linarith [hw.2.1])⟩)
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hw.1.2, mul_one, Real.norm_of_nonneg hr.1.le]
      exact T.tubeRadius_lt_radius
    · show collarPoint T k pq R b w =
        T.toFun k (pq.1.2 + T.tubeRadius • w.2, (((2 - w.1) * T.height : ℝ) : ℂ))
      rcases hw.2.1.eq_or_lt with h1 | h1
      · rw [collarPoint, if_pos h1.symm.le, ← h1, T.torus_eq pq h _ 0 ?_ (by simpa using hr.1.le),
          hk]
        · norm_num
        · norm_num [norm_smul, mem_sphere_zero_iff_norm.1 hw.1.2, abs_of_pos hr.1]
      · rw [collarPoint, if_neg (not_le.2 h1), if_pos hw.2.2]
  have c3 : ContinuousOn (collarPoint T k pq R b) S₃ := by
    refine ((T.continuousOn_toFun k).comp (f := fun w : ℝ × ℂ =>
      (pq.1.2 + (T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius)) • w.2, (0 : ℂ))) (by fun_prop)
      fun w hw => ?_).congr fun w hw => ?_
    · refine T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h ?_)
        (by simpa using T.radius_pos)
      have : 0 ≤ (w.1 - 2) * (R - T.tubeRadius) :=
        mul_nonneg (sub_nonneg.2 hw.2) (by linarith)
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hw.1.2, mul_one,
        Real.norm_of_nonneg (by linarith)]
      nlinarith [hw.1.1.2, sub_nonneg.2 hR.le]
    · show collarPoint T k pq R b w =
        T.toFun k (pq.1.2 + (T.tubeRadius + (w.1 - 2) * (R - T.tubeRadius)) • w.2, 0)
      rcases (show (2 : ℝ) ≤ w.1 from hw.2).eq_or_lt with h1 | h1
      · rw [collarPoint, if_neg (by linarith), if_pos h1.symm.le, ← h1]
        simp
      · rw [collarPoint, if_neg (by linarith), if_neg (not_le.2 h1)]
  rw [e]
  have k1 : IsClosed S₁ := hD.inter (isClosed_le continuous_fst continuous_const)
  have k2 : IsClosed S₂ := hD.inter ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const))
  exact (c1.union_of_isClosed c2 k1 k2).union_of_isClosed c3 (k1.union k2)
    (hD.inter (isClosed_le continuous_const continuous_fst))

/-- A kept point near the foot, a point of the tube and a point of the torus within the square
are collar points. -/
theorem exists_collarPoint_eq (hk : pq.1.1 = k) (h : pq ∈ T.pairs) (hR : T.tubeRadius < R)
    (hb : 1 / 4 < b) {y : M}
    (hy : (∃ x : ℂ, T.tubeRadius ≤ ‖x - pq.1.2‖ ∧ ‖x - pq.1.2‖ ≤ R ∧ T.toFun k (x, 0) = y) ∨
      y ∈ T.tube pq ∨ ∃ z : ℂ, T.tubeRadius ≤ ‖z‖ ∧ squareNorm z ≤ b ∧ T.torus pq (z, 0) = y) :
    ∃ w ∈ collarDomain, collarPoint T k pq R b w = y := by
  have hr := T.tubeRadius_pos
  have hdir : ∀ z : ℂ, 0 < ‖z‖ → ‖‖z‖⁻¹ • z‖ = 1 ∧ ‖z‖ • ‖z‖⁻¹ • z = z := fun z hz =>
    ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.ne'],
      by rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]⟩
  rcases hy with ⟨x, hx, hxR, rfl⟩ | ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ | ⟨z, hz, hzb, rfl⟩
  · obtain ⟨hu, he⟩ := hdir _ (hr.1.trans_le hx)
    set u := ‖x - pq.1.2‖⁻¹ • (x - pq.1.2)
    set s := (‖x - pq.1.2‖ - T.tubeRadius) / (R - T.tubeRadius) with hs
    have hR' : 0 < R - T.tubeRadius := sub_pos.2 hR
    have hs01 : 0 ≤ s ∧ s ≤ 1 :=
      ⟨div_nonneg (sub_nonneg.2 hx) hR'.le, (div_le_one hR').2 (by linarith)⟩
    refine ⟨(2 + s, u), ⟨⟨by linarith, by linarith⟩, mem_sphere_zero_iff_norm.2 hu⟩, ?_⟩
    have hval : (T.tubeRadius + (2 + s - 2) * (R - T.tubeRadius)) • u = x - pq.1.2 := by
      rw [add_sub_cancel_left, hs, div_mul_cancel₀ _ hR'.ne', add_sub_cancel, he]
    rcases hs01.1.eq_or_lt with h0 | h0
    · rw [← h0] at hval
      simp only [collarPoint, ← h0, add_zero, sub_self, zero_mul] at hval ⊢
      rw [if_neg (by norm_num), if_pos le_rfl, hval]
      simp
    · simp only [collarPoint]
      rw [if_neg (by linarith), if_neg (by linarith), hval, add_sub_cancel]
  · rw [mem_sphere_zero_iff_norm] at ha
    replace ht : t ∈ Icc 0 T.height := ht
    have hu : ‖T.tubeRadius⁻¹ • a‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.1.le), ha, inv_mul_cancel₀ hr.1.ne']
    have hs : t / T.height ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 T.height_pos.1.le, (div_le_one T.height_pos.1).2 ht.2⟩
    refine ⟨(2 - t / T.height, T.tubeRadius⁻¹ • a),
      ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, mem_sphere_zero_iff_norm.2 hu⟩, ?_⟩
    show collarPoint T k pq R b _ = T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ))
    have hback : T.tubeRadius • T.tubeRadius⁻¹ • a = a := by
      rw [smul_smul, mul_inv_cancel₀ hr.1.ne', one_smul]
    simp only [collarPoint, sub_sub_cancel, div_mul_cancel₀ _ T.height_pos.1.ne', hback]
    rcases hs.2.eq_or_lt with h1 | h1
    · have ht1 : t = T.height := (div_eq_one_iff_eq T.height_pos.1.ne').1 h1
      rw [h1, if_pos (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, sub_self, zero_mul,
        zero_add, one_mul, hback, T.torus_eq pq h a 0 ha.le (by simpa using hr.1.le), ht1]
      simp
    · rw [if_neg (by linarith), if_pos (by linarith [hs.1]), hk]
  · obtain ⟨hu, he⟩ := hdir z (hr.1.trans_le hz)
    set u := ‖z‖⁻¹ • z
    have hu0 := squareNorm_pos hu
    set B := b / squareNorm u with hB
    have hzB : ‖z‖ ≤ B := by
      rw [hB, le_div_iff₀ hu0, ← squareNorm_smul (norm_nonneg z), he]
      exact hzb
    have hrB : T.tubeRadius < B := (collar_torus (T := T) hu hb ⟨le_rfl, zero_le_one⟩).2.2
    have hs : (B - ‖z‖) / (B - T.tubeRadius) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hzB) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    refine ⟨((B - ‖z‖) / (B - T.tubeRadius), u),
      ⟨⟨hs.1, hs.2.trans (by norm_num)⟩, mem_sphere_zero_iff_norm.2 hu⟩, ?_⟩
    simp only [collarPoint, ← hB]
    rw [if_pos hs.2]
    set s := (B - ‖z‖) / (B - T.tubeRadius)
    have hsB : s * (B - T.tubeRadius) = B - ‖z‖ := div_mul_cancel₀ _ (sub_pos.2 hrB).ne'
    rw [show (1 - s) * B + s * T.tubeRadius = ‖z‖ by linarith, he]

/-- A collar point determines its pair and its parameters. -/
theorem collarPoint_inj {pq' : (ι × ℂ) × (ι × ℂ)} (hk : pq.1.1 = k) (hk' : pq'.1.1 = k)
    (h : pq ∈ T.pairs) (h' : pq' ∈ T.pairs) (hR : T.tubeRadius < R) (hRr : R < T.radius)
    (hb : 1 / 4 < b) (hb2 : b < 1 / 2) {w w' : ℝ × ℂ} (hw : w ∈ collarDomain)
    (hw' : w' ∈ collarDomain) (he : collarPoint T k pq R b w = collarPoint T k pq' R b w') :
    pq = pq' ∧ w = w' := by
  wlog hle : w.1 ≤ w'.1 generalizing pq pq' w w'
  · obtain ⟨e1, e2⟩ := this hk' hk h' h hw' hw he.symm (not_le.1 hle).le
    exact ⟨e1.symm, e2.symm⟩
  have hr := T.tubeRadius_pos
  have hu := mem_sphere_zero_iff_norm.1 hw.2
  have hu' := mem_sphere_zero_iff_norm.1 hw'.2
  have hdir : ∀ {a a' : ℝ}, 0 < a → a • w.2 = a' • w'.2 → a = a' → w.2 = w'.2 :=
    fun {a a'} ha h2 h3 => smul_right_injective ℂ ha.ne' (by rw [← h3] at h2; exact h2)
  rcases collar_cases hk h hR hRr hb hb2 hw with ⟨hs, z, hz, hpt, hzb, hzn, hzl⟩ |
      ⟨hs, hs2, hmem, hpt⟩ | ⟨hs, y, hy, hpt, hyk, hyn, hyR⟩ <;>
    rcases collar_cases hk' h' hR hRr hb hb2 hw' with ⟨hs', z', hz', hpt', hzb', hzn', hzl'⟩ |
      ⟨hs', hs2', hmem', hpt'⟩ | ⟨hs', y', hy', hpt', hyk', hyn', hyR'⟩ <;>
    rw [hpt, hpt'] at he
  · obtain rfl : pq = pq' := by_contra fun hne => T.torus_disjoint pq h pq' h' hne z z' he
    have hzz := eq_of_squareNorm_lt (T.isTube_torus pq h) (hzb.trans_lt hb2) (hzb'.trans_lt hb2) he
    subst hzz
    obtain ⟨hc1, -, hc3⟩ := collar_torus (T := T) hu hb ⟨hw.1.1, hs⟩
    have hnn : (1 - w.1) * (b / squareNorm w.2) + w.1 * T.tubeRadius =
        (1 - w'.1) * (b / squareNorm w'.2) + w'.1 * T.tubeRadius := hzn.symm.trans hzn'
    have huu := hdir (hr.1.trans_le hc1) (hz.symm.trans hz') hnn
    rw [← huu] at hnn
    refine ⟨rfl, Prod.ext ?_ huu⟩
    have : (w.1 - w'.1) * (T.tubeRadius - b / squareNorm w.2) = 0 := by linear_combination hnn
    linarith [(mul_eq_zero.1 this).resolve_right (sub_neg.2 hc3).ne]
  · obtain ⟨-, ht, -⟩ := T.torus_mem_tube pq h pq' h' z _ _ hmem'.2
      (mem_sphere_zero_iff_norm.1 hmem'.1).le he
    nlinarith [T.height_pos.1]
  · exact absurd he.symm (T.kept_ne_punctured h hyk' hzl)
  · linarith
  · obtain rfl := T.eq_of_mem_tube_or_punctured h h' (Or.inl ⟨_, hmem, rfl⟩)
      (Or.inl ⟨_, hmem', he.symm⟩)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (T.injOn_tubePoint h hmem hmem' he)
    exact ⟨rfl, Prod.ext (by linarith [mul_right_cancel₀ T.height_pos.1.ne' e2])
      (smul_right_injective ℂ hr.1.ne' e1)⟩
  · rw [TubedDiscs.tubePoint] at he
    obtain ⟨-, hyp, ht⟩ := T.eq_of_kept_tube h hyk' (mem_sphere_zero_iff_norm.1 hmem.1) hmem.2
      he.symm
    obtain rfl : pq = pq' := PlumbedDiscs.eq_of_norm_sub_lt h h' (hk.trans hk'.symm) (x := y')
      (by rw [hyp, add_sub_cancel_left, mem_sphere_zero_iff_norm.1 hmem.1]
          exact T.tubeRadius_lt_radius) (hyR'.trans_lt hRr)
    rw [hyp, add_sub_cancel_left, mem_sphere_zero_iff_norm.1 hmem.1] at hyn'
    nlinarith [sub_pos.2 hR]
  · linarith
  · linarith
  · obtain ⟨-, rfl⟩ := T.eq_of_kept hyk hyk' he
    obtain rfl : pq = pq' := PlumbedDiscs.eq_of_norm_sub_lt h h' (hk.trans hk'.symm)
      (hyR.trans_lt hRr) (hyR'.trans_lt hRr)
    have hnn := hyn.symm.trans hyn'
    have hs0 : 0 ≤ (w.1 - 2) * (R - T.tubeRadius) := mul_nonneg (by linarith) (by linarith)
    exact ⟨rfl, Prod.ext (by linarith [mul_right_cancel₀ (sub_pos.2 hR).ne' (add_left_cancel hnn)])
      (hdir (by linarith) (add_left_cancel (hy.symm.trans hy')) hnn)⟩

end Collar

/-- What covers the outer part of the disc and the collars fills the stage with the crosses,
up to the pushed in rim. -/
theorem fill_stage {T : TubedDiscs J M ι} {k : ι} {q : Fin n → {pq // pq ∈ T.pairs}}
    (hq : ∀ j, (q j).1.1.1 = k) (hall : ∀ pq ∈ T.pairs, pq.1.1 = k → ∃ j, (q j).1 = pq) {η : ℝ}
    (hη : 0 < η) {R : ℝ} (hR : T.tubeRadius < R) (hb : 1 / 4 < squareSide η)
    {L : Bool → ℝ → ℝ} {β : Fin n → ℝ × ℝ × ℝ → M}
    (hβ : ∀ j, ContinuousOn (β j) surface ∧ InjOn (β j) surface ∧ ∀ ε t y, |y| ≤ 1 →
      β j (bandPoint L ε t y) = T.socket (!ε) (q j) (⟨t, holeLevel ε * (η * y)⟩, 0))
    {θ : ℂ → M} {σ : ℝ}
    (hcollar : ∀ j, ∀ w ∈ collarDomain, ∃ a ∈ planarDisc n,
      θ a = collarPoint T k (q j).1 R (squareSide η) w)
    (houter : ∀ x : ℂ, ‖x‖ ≤ 1 - σ → (∀ j, R ≤ ‖x - (q j).1.1.2‖) →
      ∃ a ∈ planarDisc n, θ a = T.toFun k (x, 0)) :
    ∀ s ∈ T.stage k, (∃ a ∈ planarDisc n, θ a = s) ∨ (∃ j, ∃ p ∈ surface, β j p = s) ∨
      ∃ x : ℂ, 1 - σ < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ T.toFun k (x, 0) = s := by
  intro s hs
  have hcollar' : ∀ j, ∀ y, (∃ w ∈ collarDomain, collarPoint T k (q j).1 R (squareSide η) w = y) →
      ∃ a ∈ planarDisc n, θ a = y := by
    rintro j _ ⟨w, hw, rfl⟩
    exact hcollar j w hw
  rcases T.mem_stage_iff.1 hs with ⟨x, hx, rfl⟩ | ⟨pq, hpq, hi, hy⟩
  · by_cases hfarx : ∀ j, R ≤ ‖x - (q j).1.1.2‖
    · rcases lt_or_ge (1 - σ) ‖x‖ with hrim | hrim
      · exact Or.inr (Or.inr ⟨x, hrim, hx.1, rfl⟩)
      · exact Or.inl (houter x hrim hfarx)
    · push Not at hfarx
      obtain ⟨j, hj⟩ := hfarx
      exact Or.inl (hcollar' j _ (exists_collarPoint_eq (hq j) (q j).2 hR hb
        (Or.inl ⟨x, hx.2 _ (q j).2 (hq j), hj.le, rfl⟩)))
  · obtain ⟨j, rfl⟩ := hall pq hpq hi
    rcases hy with hy | hy
    · exact Or.inl (hcollar' j _ (exists_collarPoint_eq (hq j) (q j).2 hR hb
        (Or.inr (Or.inl hy))))
    rw [T.punctured_eq (q j).2 0] at hy
    obtain ⟨z, ⟨hzl, hz1, hz2⟩, rfl⟩ := hy
    rw [sub_zero] at hz1 hz2
    rcases le_or_gt (squareNorm z) (squareSide η) with hzb | hzb
    · exact Or.inl (hcollar' j _ (exists_collarPoint_eq (hq j) (q j).2 hR hb
        (Or.inr (Or.inr ⟨z, by simpa using hzl 0 (zero_mem _), hzb, rfl⟩))))
    · obtain ⟨e, he, hez⟩ := exists_surface_eq (β := β j) (L := L) (T.isTube_torus _ (q j).2) hη
        (fun ε t y hy => by rw [(hβ j).2.2 ε t y hy, T.socket_apply, mul_zero]; rfl)
        (max_le hz1 hz2) hzb.le
      exact Or.inr (Or.inl ⟨j, e, he, hez⟩)

/-- A collar meets a cross at its start only. -/
theorem eq_zero_of_collarPoint_eq {T : TubedDiscs J M ι} {k : ι}
    {q : Fin n → {pq // pq ∈ T.pairs}} (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q) {R : ℝ}
    (hR1 : T.tubeRadius < R) (hR2 : R < T.radius) {η : ℝ} (hη : 0 < η) {L : Bool → ℝ → ℝ}
    (hL : ∀ ε, IsTurn 0 (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) η (L ε))
    {β : Fin n → ℝ × ℝ × ℝ → M}
    (hβ : ∀ j, ContinuousOn (β j) surface ∧ InjOn (β j) surface ∧ ∀ ε t y, |y| ≤ 1 →
      β j (bandPoint L ε t y) = T.socket (!ε) (q j) (⟨t, holeLevel ε * (η * y)⟩, 0))
    {i j : Fin n} {w : ℝ × ℂ} (hw : w ∈ collarDomain) {e : ℝ × ℝ × ℝ} (he : e ∈ surface)
    (hae : collarPoint T k (q i).1 R (squareSide η) w = β j e) : i = j ∧ w.1 = 0 := by
  obtain ⟨hb1, hb2⟩ := squareSide_mem hη
  obtain ⟨ε, t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL he
  have hval := (hβ j).2.2 ε t y hy
  rw [T.socket_apply, mul_zero] at hval
  have hu := mem_sphere_zero_iff_norm.1 hw.2
  rcases collar_cases (hq i) (q i).2 hR1 hR2 hb1 hb2 hw with
    ⟨hs, z, hz, hpt, hzb, -, -⟩ | ⟨hs, -, hmem, hpt⟩ | ⟨-, y', -, hpt, hyk, -, -⟩ <;>
    rw [hpt] at hae
  · obtain rfl : i = j := by
      by_contra hne'
      rw [hval] at hae
      exact T.torus_disjoint _ (q i).2 _ (q j).2 (fun h' => hne' (hqi (Subtype.ext h'))) _ _ hae
    have hb' := le_squareNorm_of_eq (T.isTube_torus _ (q i).2) hη hL
      (fun ε' t' y' hy' => by rw [(hβ i).2.2 ε' t' y' hy', T.socket_apply, mul_zero]; rfl)
      (bandPoint_mem L ε t hy) hae
    obtain ⟨hc1, -, hc3⟩ := collar_torus (T := T) hu hb1 ⟨hw.1.1, hs⟩
    have hu0 := squareNorm_pos hu
    rcases hzb.eq_or_lt with h2 | h2
    · refine ⟨rfl, ?_⟩
      have h3 := congrArg squareNorm hz
      rw [squareNorm_smul (T.tubeRadius_pos.1.le.trans hc1), h2, add_mul, mul_assoc,
        div_mul_cancel₀ _ hu0.ne'] at h3
      have h4 : w.1 * (squareSide η - T.tubeRadius * squareNorm w.2) = 0 := by linarith
      rw [lt_div_iff₀ hu0] at hc3
      exact (mul_eq_zero.1 h4).resolve_right (sub_pos.2 hc3).ne'
    · linarith
  · rw [hval, TubedDiscs.tubePoint] at hae
    obtain ⟨-, -, l, hl, hzl⟩ := T.torus_mem_tube _ (q j).2 _ (q i).2 _ _ _ hmem.2
      (mem_sphere_zero_iff_norm.1 hmem.1).le hae.symm
    have := quarter_lt_norm_socketBase_sub (!ε) ⟨t, holeLevel ε * (η * y)⟩ hl
    rw [socketBase, hzl, mem_sphere_zero_iff_norm.1 hmem.1] at this
    linarith [T.tubeRadius_pos.2.2]
  · rw [hval] at hae
    exact absurd hae (T.kept_ne_punctured (q j).2 hyk fun l hl =>
      (T.tubeRadius_pos.2.2.trans (quarter_lt_norm_socketBase_sub (!ε)
        ⟨t, holeLevel ε * (η * y)⟩ hl)).le)

/-- **The planar map of a tubed stage.** -/
theorem exists_tubedPlanar [T2Space M] {T : TubedDiscs J M ι} {k : ι}
    {q : Fin n → {pq // pq ∈ T.pairs}} (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q)
    (hall : ∀ pq ∈ T.pairs, pq.1.1 = k → ∃ j, (q j).1 = pq) {N : M × ℂ → M} {κ : ℝ}
    (hF : IsStageFrame J (T.toFun k) 1 (fun j ε => T.socket (!ε) (q j)) (fun _ => 0)
      (fun _ => OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) (T.stage k) N κ)
    {η : ℝ} (hη : 0 < η) {L : Bool → ℝ → ℝ}
    (hL : ∀ ε, IsTurn 0 (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) η (L ε))
    {β : Fin n → ℝ × ℝ × ℝ → M}
    (hβ : ∀ j, ContinuousOn (β j) surface ∧ InjOn (β j) surface ∧ ∀ ε t y, |y| ≤ 1 →
      β j (bandPoint L ε t y) = T.socket (!ε) (q j) (⟨t, holeLevel ε * (η * y)⟩, 0))
    {σ : ℝ} (hσ : 0 ≤ σ) (hσT : 4 * σ < T.radius - T.tubeRadius)
    (hσ2 : 4 * σ < 1) :
    ∃ θ : ℂ → M, IsPlanarMap (T.toFun k) (T.stage k) κ σ β θ ∧
      ∀ s ∈ T.stage k, (∃ a ∈ planarDisc n, θ a = s) ∨ (∃ j, ∃ p ∈ surface, β j p = s) ∨
        ∃ x : ℂ, 1 - σ < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ T.toFun k (x, 0) = s := by
  set r₀ := T.tubeRadius with hr₀
  set R := (r₀ + T.radius) / 2 with hR
  have hr0 := T.tubeRadius_pos
  have hrr := T.tubeRadius_lt_radius
  have hR1 : r₀ < R := by linarith
  have hR2 : R < T.radius := by linarith
  have hR0 : 0 < R := by linarith [hr0.1]
  set m := max (1 / 2) (1 - (T.radius - R)) with hm
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hm1 : m < 1 := max_lt (by norm_num) (by linarith)
  have hσm : σ < 1 - m := by
    rcases max_choice (1 / 2 : ℝ) (1 - (T.radius - R)) with e | e <;> rw [← hm] at e <;> linarith
  set p : Fin n → ℂ := fun j => (q j).1.1.2
  have hpm : ∀ j, ‖p j‖ + R < m := fun j => by
    linarith [(T.norm_pairs _ (q j).2).1, le_max_right (1 / 2 : ℝ) (1 - (T.radius - R))]
  obtain ⟨hb1, hb2⟩ := squareSide_mem hη
  set b := squareSide η
  have hsep : ∀ i j, i ≠ j → 2 * R < ‖p i - p j‖ := fun i j hij =>
    lt_trans (by linarith) (sep_centre hq hqi i j hij)
  obtain ⟨h, hfix, hpar⟩ := exists_homeomorph_parallelDisc (p := p) (a := fun _ : Fin n => R)
    (fun _ => by linarith [hr0.1]) (fun i j hij => by
      refine (disjoint_closedBall_closedBall_iff (by linarith [hr0.1]) (by linarith [hr0.1])).2 ?_
      rw [dist_eq_norm]
      linarith [hsep i j hij])
    (fun j x hx => by
      rw [mem_ball_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hx
      linarith [norm_le_norm_add_norm_sub' x (p j), hpm j, norm_sub_rev x (p j)])
  have hpar' : ∀ j, ∀ x : ℂ, ‖x‖ ≤ 3 / 2 →
      h (parallelDisc n j x) = p j + (R * (2 / 3)) • x := fun j x hx => by
    have := hpar j ((2 / 3 : ℝ) • x) (by rw [norm_smul]; norm_num; linarith)
    rwa [smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul, smul_smul] at this
  have hdist : ∀ j, ∀ x : ℂ, ‖x‖ ≤ 3 / 2 → ‖h (parallelDisc n j x) - p j‖ = R * (2 / 3) * ‖x‖ :=
    fun j x hx => by
      rw [hpar' j x hx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith [hr0.1])]
  have hparin : ∀ j, ∀ x : ℂ, ‖x‖ ≤ 3 / 2 → ‖h (parallelDisc n j x)‖ < m := fun j x hx => by
    have := hdist j x hx
    nlinarith [norm_le_norm_add_norm_sub' (h (parallelDisc n j x)) (p j), hpm j, hr0.1,
      norm_sub_rev (h (parallelDisc n j x)) (p j)]
  have hsame : ∀ i j, ∀ x y : ℂ, ‖x‖ ≤ 3 / 2 → ‖y‖ ≤ 3 / 2 →
      parallelDisc n i x = parallelDisc n j y → i = j ∧ x = y := fun i j x y hx hy he => by
    obtain rfl : i = j := by
      by_contra hij
      have h1 := hdist i x hx
      have h2 := hdist j y hy
      rw [← he] at h2
      have := norm_sub_le_norm_sub_add_norm_sub (p i) (h (parallelDisc n i x)) (p j)
      rw [norm_sub_rev (p i) (h (parallelDisc n i x)), h1, h2] at this
      nlinarith [hsep i j hij, hr0.1]
    exact ⟨rfl, parallelDisc_injective i he⟩
  have hone : ∀ a : ℂ, ‖a‖ ≤ 1 → ‖h a‖ ≤ 1 := fun a ha => by
    by_contra hlt
    have := hfix (h a) (not_le.1 hlt).le
    rw [h.injective this] at hlt
    exact hlt ha
  -- the outer part of the disc
  set O : Set ℂ := closedBall 0 1 ∩ {a | ∀ j, ∀ x, ‖x‖ < 3 / 2 → parallelDisc n j x ≠ a}
  have hOiff : ∀ a, (∀ j, ∀ x, ‖x‖ < 3 / 2 → parallelDisc n j x ≠ a) ↔
      ∀ j, R ≤ ‖h a - p j‖ := by
    refine fun a => forall_congr' fun j => ⟨fun hh => not_lt.1 fun hlt => ?_, fun hh x hx hxa => ?_⟩
    · set x : ℂ := (3 / (2 * R)) • (h a - p j)
      have hc : (0 : ℝ) < 3 / (2 * R) := div_pos (by norm_num) (by linarith)
      have hx : ‖x‖ < 3 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hc.le]
        calc 3 / (2 * R) * ‖h a - p j‖ < 3 / (2 * R) * R := mul_lt_mul_of_pos_left hlt hc
          _ = 3 / 2 := by field_simp
      refine hh x hx (h.injective ?_)
      rw [hpar' j x hx.le, smul_smul, show R * (2 / 3) * (3 / (2 * R)) = 1 by field_simp,
        one_smul, add_sub_cancel]
    · have := hdist j x hx.le
      rw [hxa] at this
      nlinarith [hr0.1]
  have hOc : IsCompact O := by
    refine (isCompact_closedBall 0 1).inter_right ?_
    simp only [hOiff, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
  -- the values there
  have hout : ∀ a ∈ O, rimSqueeze m σ (h a) ∈ T.kept k ∧
      (∀ j, R ≤ ‖rimSqueeze m σ (h a) - p j‖ ∧
        (‖rimSqueeze m σ (h a) - p j‖ ≤ R → rimSqueeze m σ (h a) = h a)) ∧
      ‖rimSqueeze m σ (h a)‖ ≤ 1 - σ ∧ (‖rimSqueeze m σ (h a)‖ = 1 - σ → ‖a‖ = 1) := by
    rintro a ⟨ha, haj⟩
    have ha1 := hone a (mem_closedBall_zero_iff.1 ha)
    have hfar : ∀ j, R ≤ ‖h a - p j‖ := (hOiff a).1 haj
    have hy : (∀ j, R ≤ ‖rimSqueeze m σ (h a) - p j‖ ∧
        (‖rimSqueeze m σ (h a) - p j‖ ≤ R → rimSqueeze m σ (h a) = h a)) ∧
        ‖rimSqueeze m σ (h a)‖ ≤ 1 - σ ∧ (‖rimSqueeze m σ (h a)‖ = 1 - σ → ‖a‖ = 1) := by
      rcases le_or_gt ‖h a‖ m with hle | hlt
      · rw [rimSqueeze_of_le hle]
        exact ⟨fun j => ⟨hfar j, fun _ => rfl⟩, by linarith, fun he => by linarith⟩
      obtain ⟨e1, -, -⟩ := rimSqueeze_props hm0 hσ hσm ha1 hlt.le
      have hm1 : 0 < 1 - m := by linarith
      set τ := (‖h a‖ - m) / (1 - m)
      have hτ : 0 ≤ τ ∧ τ ≤ 1 :=
        ⟨div_nonneg (by linarith) hm1.le, (div_le_one hm1).2 (by linarith)⟩
      have hτe : τ * (1 - m) = ‖h a‖ - m := div_mul_cancel₀ _ hm1.ne'
      refine ⟨fun j => ?_, ?_⟩
      · have h1 : R < ‖rimSqueeze m σ (h a) - p j‖ := by
          have := norm_le_norm_add_norm_sub' (rimSqueeze m σ (h a)) (p j)
          rw [e1] at this
          nlinarith [hpm j, norm_sub_rev (rimSqueeze m σ (h a)) (p j)]
        exact ⟨h1.le, fun h2 => absurd h2 (not_le.2 h1)⟩
      · rw [e1]
        refine ⟨by nlinarith, fun he => ?_⟩
        have h1 : (1 - τ) * (1 - m - σ) = 0 := by nlinarith
        rcases mul_eq_zero.1 h1 with h2 | h2
        · have h3 : ‖h a‖ = 1 := by nlinarith
          rw [← h.injective (hfix (h a) h3.ge), h3]
        · linarith
    exact ⟨⟨hy.2.1.trans (by linarith), fun pq hpq hpk => by
      obtain ⟨j, rfl⟩ := hall pq hpq hpk
      exact hR1.le.trans (hy.1 j).1⟩, hy⟩
  -- the collars
  choose G hGc hGi hGn hGfix hGe hGo using fun j =>
    exists_squareTwist (T.isTube_torus _ (q j).2) hη hL
    (hβ j).1 (hβ j).2.1 fun ε t y hy => by
      rw [(hβ j).2.2 ε t y hy, T.socket_apply, mul_zero]
      rfl
  set A : Set ℂ := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) (3 / 2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun x hx => mem_closedBall_zero_iff.2 hx.2
  let par : Fin n → ℂ → ℝ × ℂ := fun j x => (6 * (‖x‖ - 1), ‖x‖⁻¹ • G j x)
  let F : Fin n → ℂ → M := fun j x => collarPoint T k (q j).1 R b (par j x)
  have hne : ∀ x ∈ A, x ≠ (0 : ℂ) := fun x hx h0 => by
    have := hx.1
    rw [h0, norm_zero] at this
    linarith
  have hpdom : ∀ j, MapsTo (par j) A collarDomain := fun j x hx => ⟨⟨by linarith [hx.1],
    by linarith [hx.2]⟩, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, hGn, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x hx))])⟩
  have hFc : ∀ j, ContinuousOn (F j) A := fun j =>
    (continuousOn_collarPoint (hq j) (q j).2 hR1 hR2).comp
      (((continuous_const.mul (continuous_norm.sub continuous_const)).continuousOn).prodMk
        ((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 (hne x hx)).smul
          ((hGc j).mono fun x hx => hne x hx))) (hpdom j)
  let g : ℂ → M := fun a => T.toFun k (rimSqueeze m σ (h a), 0)
  set Γ : Set (ℂ × M) := (fun a => (a, g a)) '' O ∪
    ⋃ j, (fun x => (parallelDisc n j x, F j x)) '' A
  have hgc : ContinuousOn g O := (T.continuousOn_kept k).comp
    ((continuous_rimSqueeze hm0 hm1 σ).comp h.continuous).continuousOn fun a ha => (hout a ha).1
  have hΓ : IsCompact Γ := (hOc.image_of_continuousOn (continuousOn_id.prodMk hgc)).union
    (isCompact_iUnion fun j => hAc.image_of_continuousOn
      ((continuous_parallelDisc j).continuousOn.prodMk (hFc j)))
  have hkey : ∀ a ∈ O, ∀ j, ∀ x ∈ A, (a = parallelDisc n j x ↔ g a = F j x) := by
    intro a ha j x hx
    constructor
    · rintro rfl
      have h3 : ‖x‖ = 3 / 2 := le_antisymm hx.2 (not_lt.1 fun hlt => ha.2 j x hlt rfl)
      show T.toFun k _ = collarPoint T k (q j).1 R b (par j x)
      rw [rimSqueeze_of_le (hparin j x hx.2).le, hpar' j x hx.2]
      simp only [collarPoint, par, h3, hGfix j x h3.ge]
      rw [if_neg (by norm_num), if_neg (by norm_num), smul_smul]
      congr 4
      ring
    · intro he
      obtain ⟨hyk, hyR, -, -⟩ := hout a ha
      rcases collar_cases (hq j) (q j).2 hR1 hR2 hb1 hb2 (hpdom j hx) with
        ⟨-, z, -, hpt, -, -, hzl⟩ | ⟨-, -, hmem, hpt⟩ | ⟨hs, y, hy, hpt, hyk', hyn, hy2⟩ <;>
        rw [show F j x = _ from hpt] at he
      · exact absurd he (T.kept_ne_punctured (q j).2 hyk hzl)
      · rw [TubedDiscs.tubePoint] at he
        obtain ⟨-, hyp, -⟩ := T.eq_of_kept_tube (q j).2 hyk (mem_sphere_zero_iff_norm.1 hmem.1)
          hmem.2 he
        have := (hyR j).1
        rw [hyp, add_sub_cancel_left, mem_sphere_zero_iff_norm.1 hmem.1] at this
        linarith
      · obtain ⟨-, he'⟩ := T.eq_of_kept hyk hyk' he
        have h1 := hyR j
        rw [he'] at h1
        have h4 : ‖y - p j‖ = R := le_antisymm hy2 h1.1
        rw [h1.2 h4.le] at hy
        have h5 : (par j x).1 = 3 := by
          have h6 := (h1.2 h4.le) ▸ hyn
          rw [← h1.2 h4.le, h4] at h6
          have : ((par j x).1 - 3) * (R - r₀) = 0 := by linear_combination -h6
          linarith [(mul_eq_zero.1 this).resolve_right (sub_pos.2 hR1).ne']
        have h3 : ‖x‖ = 3 / 2 := by simp only [par] at h5; linarith
        refine h.injective ?_
        rw [hy, hpar' j x hx.2]
        simp only [par, h3, hGfix j x h3.ge, smul_smul]
        congr 2
        ring
  have hall' : ∀ u ∈ Γ, ∀ v ∈ Γ, (u.1 = v.1 ↔ u.2 = v.2) := by
    rintro _ (⟨a, ha, rfl⟩ | hu) _ (⟨a', ha', rfl⟩ | hv)
    · refine ⟨fun he => congrArg g he, fun he => ?_⟩
      exact h.injective (rimSqueeze_injective hm0 hσ hσm
        (mem_closedBall_zero_iff.2 (hone a (mem_closedBall_zero_iff.1 ha.1)))
        (mem_closedBall_zero_iff.2 (hone a' (mem_closedBall_zero_iff.1 ha'.1)))
        (T.eq_of_kept (hout a ha).1 (hout a' ha').1 he).2)
    · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hv
      exact hkey a ha j x hx
    · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hu
      exact ⟨fun he => ((hkey a' ha' j x hx).1 he.symm).symm,
        fun he => ((hkey a' ha' j x hx).2 he.symm).symm⟩
    · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hu
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hv
      constructor
      · intro he
        obtain ⟨rfl, rfl⟩ := hsame j i x y hx.2 hy.2 he
        rfl
      · intro he
        obtain ⟨e1, e2⟩ := collarPoint_inj (hq j) (hq i) (q j).2 (q i).2 hR1 hR2 hb1 hb2
          (hpdom j hx) (hpdom i hy) he
        obtain rfl := hqi (Subtype.ext e1)
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e2
        have hn : ‖x‖ = ‖y‖ := by simp only [par] at h1; linarith
        simp only [par, ← hn] at h2
        rw [hGi j (hne x hx) (hne y hy) (smul_right_injective ℂ
          (inv_ne_zero (norm_ne_zero_iff.2 (hne x hx))) h2)]
  have : Nonempty M := ⟨T.toFun k (0, 0)⟩
  obtain ⟨θ, hθc, hθb, hθv⟩ := exists_bijOn_of_graph hΓ
    (fun u hu v hv he => Prod.ext he ((hall' u hu v hv).1 he))
    (fun u hu v hv he => Prod.ext ((hall' u hu v hv).2 he) he)
  have hfst : Prod.fst '' Γ = planarDisc n := by
    simp only [Γ, image_union, image_iUnion, image_image, image_id']
    refine Subset.antisymm (union_subset (fun a ha => ⟨ha.1, fun j ⟨x, hx, he⟩ => ha.2 j x
      ((mem_ball_zero_iff.1 hx).trans (by norm_num)) he⟩) (iUnion_subset fun j => ?_))
        fun a ha => ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => ?_), fun i ⟨y, hy, he⟩ => ?_⟩
      · have := hparin j x hx.2
        rw [hfix _ hlt.le] at this
        linarith
      · obtain ⟨-, rfl⟩ := hsame i j y x ((mem_ball_zero_iff.1 hy).le.trans (by norm_num)) hx.2 he
        linarith [mem_ball_zero_iff.1 hy, hx.1]
    · by_cases hj : ∀ j, ∀ x, ‖x‖ < 3 / 2 → parallelDisc n j x ≠ a
      · exact Or.inl ⟨ha.1, hj⟩
      · push Not at hj
        obtain ⟨j, x, hx, rfl⟩ := hj
        exact Or.inr (mem_iUnion.2 ⟨j, x, ⟨not_lt.1 fun hlt =>
          ha.2 j ⟨x, mem_ball_zero_iff.2 hlt, rfl⟩, hx.le⟩, rfl⟩)
  rw [hfst] at hθc hθb
  have hout' : ∀ a ∈ O, θ a = g a := fun a ha => hθv _ (Or.inl ⟨a, ha, rfl⟩)
  have hcol : ∀ j, ∀ x ∈ A, θ (parallelDisc n j x) = F j x := fun j x hx =>
    hθv _ (Or.inr (mem_iUnion.2 ⟨j, x, hx, rfl⟩))
  have hsplit : ∀ a ∈ planarDisc n, a ∈ O ∨ ∃ j, ∃ x ∈ A, parallelDisc n j x = a := fun a ha => by
    rw [← hfst] at ha
    obtain ⟨u, ⟨a', ha', rfl⟩ | hu, rfl⟩ := ha
    · exact Or.inl ha'
    · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hu
      exact Or.inr ⟨j, x, hx, rfl⟩
  have hmaps : ∀ a ∈ planarDisc n, θ a ∈ T.stage k := fun a ha => by
    rcases hsplit a ha with h1 | ⟨j, x, hx, rfl⟩
    · rw [hout' a h1]
      exact T.mem_stage_iff.2 (Or.inl ⟨_, (hout a h1).1, rfl⟩)
    · rw [hcol j x hx]
      rcases collar_cases (hq j) (q j).2 hR1 hR2 hb1 hb2 (hpdom j hx) with
        ⟨-, z, -, hpt, -, -, hzl⟩ | ⟨-, -, hmem, hpt⟩ | ⟨-, y, -, hpt, hyk, -, -⟩ <;>
        rw [show F j x = _ from hpt, T.mem_stage_iff]
      · exact Or.inr ⟨_, (q j).2, hq j, Or.inr ⟨z, hzl, rfl⟩⟩
      · exact Or.inr ⟨_, (q j).2, hq j, Or.inl ⟨_, hmem, rfl⟩⟩
      · exact Or.inl ⟨y, hyk, rfl⟩
  have hcollar : ∀ j, ∀ w ∈ collarDomain, ∃ a ∈ planarDisc n,
      θ a = collarPoint T k (q j).1 R b w := by
    rintro j ⟨s, u⟩ ⟨hs, hu⟩
    rw [mem_sphere_zero_iff_norm] at hu
    replace hs : s ∈ Icc (0 : ℝ) 3 := hs
    obtain ⟨x, hGx⟩ := hGo j ((1 + s / 6) • u)
    have hpos : 0 < 1 + s / 6 := by linarith [hs.1]
    have hxn : ‖x‖ = 1 + s / 6 := by
      rw [← hGn j x, hGx, norm_smul, hu, mul_one, Real.norm_of_nonneg hpos.le]
    have hx : x ∈ A := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨parallelDisc n j x, hfst.subset ⟨_, Or.inr (mem_iUnion.2 ⟨j, x, hx, rfl⟩), rfl⟩, ?_⟩
    rw [hcol j x hx]
    show collarPoint T k (q j).1 R b (6 * (‖x‖ - 1), ‖x‖⁻¹ • G j x) = _
    rw [hGx, hxn, inv_smul_smul₀ hpos.ne', add_sub_cancel_left, mul_div_cancel₀ _ (by norm_num)]
  have houter : ∀ x : ℂ, ‖x‖ ≤ 1 - σ → (∀ j, R ≤ ‖x - p j‖) →
      ∃ a ∈ planarDisc n, θ a = T.toFun k (x, 0) := by
    intro x hrim hfarx
    obtain ⟨y, hy1, hy, hyle, hygt⟩ := exists_rimSqueeze_eq hm0 hσ hσm hrim
    have hyh : h (h.symm y) = y := h.apply_symm_apply y
    have haO : h.symm y ∈ O := by
      refine ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => ?_), (hOiff _).2 fun j => ?_⟩
      · have := hfix _ hlt.le
        rw [hyh] at this
        rw [← this] at hlt
        linarith
      · rw [hyh]
        rcases le_or_gt ‖x‖ m with hxm | hxm
        · rw [hyle hxm]; exact hfarx j
        · linarith [hygt hxm, hpm j, norm_le_norm_add_norm_sub' y (p j), norm_sub_rev y (p j)]
    refine ⟨h.symm y, hfst.subset ⟨_, Or.inl ⟨_, haO, rfl⟩, rfl⟩, ?_⟩
    rw [hout' _ haO]
    show T.toFun k (rimSqueeze m σ (h (h.symm y)), 0) = _
    rw [hyh, hy]
  have hfill := fill_stage hq hall hη hR1 hb1 hβ hcollar houter
  refine ⟨θ, ⟨hθc, hθb.injOn, hmaps, fun j e he => ?_, fun j a ha e he hae => ?_,
    fun a ha => ?_, fun a ha x hx hae => ?_⟩, hfill⟩
  · have h1 : ‖edgeMap e‖ = 1 := mem_sphere_zero_iff_norm.1 (bijOn_edgeMap.mapsTo he)
    rw [hcol j _ ⟨h1.ge, by linarith⟩]
    show collarPoint T k (q j).1 R b _ = _
    simp only [par, h1, collarPoint, sub_self, mul_zero, inv_one, one_smul, zero_mul, sub_zero,
      one_mul, add_zero, zero_le_one, if_true]
    exact hGe j e he
  · rcases hsplit a ha with h1 | ⟨i, x, hx, rfl⟩
    · rw [hout' a h1] at hae
      obtain ⟨ε, t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL he
      rw [(hβ j).2.2 ε t y hy, T.socket_apply, mul_zero] at hae
      exact absurd hae (T.kept_ne_punctured (q j).2 (hout a h1).1 fun l hl =>
        (T.tubeRadius_pos.2.2.trans (quarter_lt_norm_socketBase_sub (!ε)
          ⟨t, holeLevel ε * (η * y)⟩ hl)).le)
    · rw [hcol i x hx] at hae
      obtain ⟨rfl, h0⟩ := eq_zero_of_collarPoint_eq (T := T) (k := k) hq hqi hR1 hR2 hη hL hβ
        (hpdom i hx) he hae
      refine ⟨x, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      simp only [par] at h0
      linarith
  · have h1 : a ∈ O := ⟨mem_closedBall_zero_iff.2 ha.le, fun j x hx he => by
      have := hparin j x hx.le
      rw [he, hfix a ha.ge, ha] at this
      linarith⟩
    rw [hout' a h1]
    show T.toFun k (rimSqueeze m σ (h a), 0) = _
    rw [hfix a ha.ge]
    rcases le_or_gt ‖a‖ m with hle | hlt
    · linarith
    · obtain ⟨-, e2, -⟩ := rimSqueeze_props hm0 hσ hσm ha.le hlt.le
      rw [e2, ha]
      congr 3
      rw [div_self (sub_pos.2 hm1).ne', mul_one, div_one]
  · have hmem := hmaps a ha
    obtain ⟨hx1, -⟩ := hF.rim_unique _ hmem x 0 0 hx (by simpa using hF.pos.le)
      (by simpa using hF.pos.le) (by rw [hF.apply_zero _ hmem, hae])
    have hlow : m < 1 - σ := by linarith
    rcases le_or_gt ‖x‖ m with hxm | hxm
    · exact ⟨hxm.trans hlow.le, fun he => absurd he (hxm.trans_lt hlow).ne⟩
    -- outside radius `m` the point is kept
    have hfar : ∀ j, R < ‖x - p j‖ := fun j => by
      linarith [norm_le_norm_add_norm_sub' x (p j), hpm j, norm_sub_rev x (p j)]
    have hxk : x ∈ T.kept k := ⟨hx1, fun pq hpq hi => by
      obtain ⟨j, rfl⟩ := hall pq hpq hi
      exact hR1.le.trans (hfar j).le⟩
    rcases hsplit a ha with h1 | ⟨j, y, hy, rfl⟩
    · rw [hout' a h1] at hae
      obtain ⟨hyk, -, hle, heq⟩ := hout a h1
      rw [← (T.eq_of_kept hyk hxk hae).2]
      exact ⟨hle, heq⟩
    · rw [hcol j y hy] at hae
      exfalso
      rcases collar_cases (hq j) (q j).2 hR1 hR2 hb1 hb2 (hpdom j hy) with
        ⟨-, z, -, hpt, -, -, hzl⟩ | ⟨-, -, hm', hpt⟩ | ⟨-, y', -, hpt, hyk, -, hyR⟩ <;>
        rw [show F j y = _ from hpt] at hae
      · exact T.kept_ne_punctured (q j).2 hxk hzl hae.symm
      · rw [TubedDiscs.tubePoint, hq j] at hae
        obtain ⟨-, hxp, -⟩ := T.eq_of_kept_tube (q j).2 hxk (mem_sphere_zero_iff_norm.1 hm'.1) hm'.2
          (by rw [hq j]; exact hae.symm)
        have := hfar j
        rw [hxp, add_sub_cancel_left, mem_sphere_zero_iff_norm.1 hm'.1] at this
        linarith
      · have := hfar j
        rw [← (T.eq_of_kept hyk hxk hae).2] at this
        linarith

end DiscEmbedding.StageEmbedding
