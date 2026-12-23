/-
The shears of all corner circles of a disc at once.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Shear
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.ChartMeet
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterRows
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterThin

/-!
# The shears at the corners of a disc

Thin enough, the tubes of the corner circles are disjoint from one another and from the collar of
the rim, and their points ahead of the circles, `X > 0`, are on no disc and no filled corner.  So
the shears at the corners of one disc compose to one homeomorphism fixing the discs, the filled
corners and the thin tube of the rim.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrant_notMem_support`: off the axes a place of the
  chart is on no disc.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.loop_notMem_support_union_fins`: places ahead of a
  circle.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_shears`: the homeomorphism.
-/

open Set Metric Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open CapModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {R : ℝ}

/-- The circle of a corner runs along the loop. -/
theorem circle_core {w : ℝ} (hw : 0 < w) (pq : (ι × ℂ) × (ι × ℂ)) (x : ℝ) :
    P.circle w pq ((x : ℂ), 0) = P.loop pq ((x : ℂ), 0) := by
  rw [show (x : ℂ) = ⟨x, 0⟩ from Complex.ext rfl rfl, P.circle_eq_loop hw]
  simp [bandOffset, circleFibre, OpenPartialHomeomorph.univBall_apply_zero]
  rfl

/-- A place near the line of a loop is in the thin tube of its circle. -/
theorem loop_mem_tubeBox {w q : ℝ} (hw : 0 < w) (hq : 2 * q ≤ w) (s : ℝ) {h : ℝ} (hh : |h| ≤ q)
    {v : ℂ} (hv : ‖v‖ ≤ q) :
    P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * v) ∈ tubeBox (P.circle w pq) (2 * q / w) := by
  have hq0 : 0 ≤ q := (abs_nonneg h).trans hh
  obtain ⟨k, rfl⟩ : ∃ k, bandOffset w k = h :=
    ⟨(OpenPartialHomeomorph.univBall (0 : ℝ) w).symm h, by
      rw [← univBall_eq_bandOffset hw, (OpenPartialHomeomorph.univBall (0 : ℝ) w).right_inv]
      rw [OpenPartialHomeomorph.univBall_target _ hw, mem_ball_zero_iff, Real.norm_eq_abs]
      rcases hq0.eq_or_lt with h0 | h0 <;> linarith⟩
  set ρ := (OpenPartialHomeomorph.univBall (0 : ℂ) w).symm (cornerPhase * v)
  have hρ : circleFibre w ρ = v := circleFibre_univBall_symm hw (by linarith)
  refine ⟨(⟨s, k⟩, ρ), ⟨abs_le_of_bandOffset_le hw hq hh,
    norm_le_of_circleFibre_le hw hq (by rwa [hρ])⟩, ?_⟩
  rw [P.circle_eq_loop hw, hρ]

/-- The circles of corners avoid the rims. -/
theorem loop_line_notMem_rim (h : pq ∈ C.pairs) (x : ℝ) (i : ι) :
    P.loop pq ((x : ℂ), 0) ∉ C.rim i := by
  rintro ⟨z, hz, he⟩
  rw [mem_sphere_zero_iff_norm] at hz
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩] at he
    have hσ := P.stripPos_mem hx
    have hlt := P.norm_lt pq h (stripPos P.scale P.len (x - n))
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    simp only at he
    exact hlt.ne ((C.eq_of_toFun_eq_rim hz hlt.le he.symm).2 ▸ hz)
  · rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩] at he
    obtain ⟨ha, hb⟩ := P.norm_box_lt (τ := 4 * (x - n) - 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨h1, h2⟩ := C.norm_pairs pq h
    simp only at he
    rcases box_eq_disc_cases h (ha.trans_le htr) (hb.trans_le htr) hz.le he.symm with
      ⟨-, -, e⟩ | ⟨-, -, e⟩
    · linarith [norm_add_le pq.1.2 ((P.scale * cornerFoot (4 * (x - n) - 2) : ℝ) : ℂ), e ▸ hz]
    · linarith [norm_add_le pq.2.2 (sheetFlip (C.sign pq)
        ((-(P.scale * cornerFoot (1 - (4 * (x - n) - 2))) : ℝ) : ℂ)), e ▸ hz,
        PlumbedDiscs.norm_sheetFlip (C.sign pq)
          ((-(P.scale * cornerFoot (1 - (4 * (x - n) - 2))) : ℝ) : ℂ)]

/-- **Off the axes** a place of the chart is on no disc. -/
theorem quadrant_notMem_support (hR : R ≤ P.scale) (hrow : P.RowsIn R) (h : pq ∈ C.pairs)
    {x : (ℝ × ℝ) × ℂ} (hx : x ∈ P.quadrantDom R) (h1 : 0 < x.1.1) (h2 : 0 < x.1.2) :
    P.quadrant pq x ∉ C.support := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have hne : ∀ (τ p y : ℝ), 0 < p → turnPhase τ * (-(p : ℂ) + (y : ℂ) * I) ≠ 0 := fun τ p y hp =>
    mul_ne_zero (turnPhase_ne_zero τ) fun e => hp.ne' (by simpa using congrArg Complex.re e)
  unfold quadrant
  split_ifs with hq
  · obtain ⟨b1, b2⟩ := P.box_bounds hR hx hq
    rw [Prod.mk_add_mk, zero_add]
    exact box_notMem_support h (by linarith) (by linarith)
      (fun e => h1.ne' (by simpa using congrArg Complex.re e)) (hne _ _ _ h2)
  · obtain ⟨r1, r2, r3⟩ := P.row_bounds hR hx (not_le.1 hq) (C.sign pq)
    intro hs
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hs
    set σ := P.len - x.1.2
    have hσ : 0 < σ ∧ σ < P.len :=
      ⟨(show (0 : ℝ) < P.middle by simp only [middle]; linarith).trans_le r2.1, by
        linarith [r2.2]⟩
    rcases C.eq_cases (P.row_mem hrow h r2 r1) hz (r3.trans_le (by linarith))
        (by simpa using C.radius_pos) he.symm with
      ⟨-, -, e⟩ | ⟨pq', h', ⟨e1, -, e2, -⟩ | ⟨e1, -, -, e2⟩⟩
    · exact hne _ _ _ h1 e
    · rw [sheetFlip_zero, add_zero] at e2
      have hm := P.move_fst pq' h' 0 (by rw [norm_zero]; linarith)
      rw [e1, ← e2] at hm
      obtain ⟨-, e⟩ := P.eq_of_row_eq_row h h' e1.symm (P.middle_re_mem r2)
        (P.re_mem_of_norm_lt (a := 0) (by rw [norm_zero]; linarith))
        (hm.trans (add_zero _)).symm
      have := congrArg Complex.re e
      simp at this
      linarith
    · rw [sheetFlip_zero, add_zero] at e2
      have hi : pq.1.1 = pq'.1.1 := (e1.symm.trans (P.self pq' h').symm :)
      have hm := P.move_snd pq' h' 0 (by rw [norm_zero]; linarith)
      rw [← hi, ← e2, add_zero, add_zero] at hm
      obtain ⟨-, e⟩ := P.eq_of_row_eq_row h h' hi (P.middle_re_mem r2)
        (z' := (P.len : ℂ)) (by simp; constructor <;> linarith) hm.symm
      have := congrArg Complex.re e
      simp at this
      linarith

/-- **Ahead of a circle** the thin tube holds no point of the discs and the filled corners. -/
theorem loop_notMem_support_union_fins {κ : ℝ}
    (hκ : IsRising (Icc (-κ) κ) (Icc (-13 / 64) (51 / 64)) (Iic (5 / 8))
      fun X s => P.cornerPlaces s X)
    (hR : 8 * R ≤ P.scale) (hRκ : R ≤ κ) (hrow : P.RowsIn (2 * R)) (h : pq ∈ C.pairs) (s : ℝ)
    {k X Y : ℝ} (hX : 0 < X) (hXR : X ≤ R) (hk : |k| ≤ R) (hY : |Y| ≤ R) :
    P.loop pq ((s : ℂ) + (k : ℂ) * I, cornerPhase * ((X : ℂ) + (Y : ℂ) * I)) ∉
      C.support ∪ P.fins := by
  obtain ⟨ht, htr, hL⟩ := P.scale_pos
  have hX' : |X| ≤ R := by rwa [abs_of_pos hX]
  obtain ⟨s', hs', he⟩ := P.exists_quadrant_eq_loop h hR s hX' hk hY
  rw [← he]
  rintro (hm | hm)
  · obtain ⟨p1, p2⟩ := P.cornerPlaces_pos hR hs' hX hXR
    exact P.quadrant_notMem_support (by linarith) hrow h (P.cornerPlaces_mem hR hs' hX' hk hY)
      p1 p2 hm
  obtain ⟨pq', h', ⟨⟨u, τ⟩, ⟨hu, hτ⟩, hfin⟩⟩ := mem_iUnion₂.1 hm
  set p := u * (P.scale * cornerFoot τ) with hp
  set q := u * (P.scale * cornerFoot (1 - τ)) with hq
  have hf : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ P.scale * cornerFoot σ ∧ P.scale * cornerFoot σ ≤ P.scale :=
    fun σ hσ => ⟨mul_nonneg ht.le (cornerFoot_nonneg σ),
      mul_le_of_le_one_right ht.le ((cornerFoot_le_self hσ.1).trans hσ.2)⟩
  obtain ⟨f0, f1⟩ := hf τ hτ
  obtain ⟨g0, g1⟩ := hf (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hp' : 0 ≤ p ∧ p ≤ P.scale * cornerFoot τ :=
    ⟨mul_nonneg hu.1 f0, mul_le_of_le_one_left f0 hu.2⟩
  have hq' : 0 ≤ q ∧ q ≤ P.scale * cornerFoot (1 - τ) :=
    ⟨mul_nonneg hu.1 g0, mul_le_of_le_one_left g0 hu.2⟩
  have hy : ((p, q), (0 : ℂ)) ∈ P.quadrantDom (2 * R) := by
    refine ⟨by dsimp only; linarith, by simp only [middle]; linarith, by dsimp only; linarith,
      by simp only [middle]; linarith, fun h2 => absurd h2 (not_le.2 (by dsimp only; linarith)),
      ?_, ?_⟩ <;> simp <;> linarith [(abs_nonneg X).trans hX']
  have hpl : P.quadrant pq' ((p, q), 0) =
      C.toFun pq'.1.1 ((pq'.1.2, 0) + u • P.cornerPlace τ) := by
    rw [quadrant, if_pos (by dsimp only; linarith), turnPhase_of_le
      ((div_le_iff₀ ht).2 (by dsimp only; linarith))]
    simp [cornerPlace, hp, hq]
  obtain ⟨-, s'', hs'', e⟩ := P.eq_corner_of_quadrant_eq hR hrow h h' hy hs' hX' hk hY
    (hpl.trans hfin)
  have e1 : (p, q) = P.cornerPlaces s'' X := congrArg Prod.fst e
  -- behind the front at the circle
  have h0 : (0 : ℝ) ∈ Icc (-κ) κ := ⟨by linarith, by linarith⟩
  have hXI : X ∈ Icc (-κ) κ := ⟨by linarith, by linarith⟩
  have ha : (τ + 2) / 4 ∈ Icc (-13 / 64 : ℝ) (51 / 64) :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hplace : P.cornerPlaces ((τ + 2) / 4) 0 =
      (P.scale * cornerFoot τ, P.scale * cornerFoot (1 - τ)) := by
    have : 4 * ((τ + 2) / 4) - 2 = τ := by ring
    simp only [cornerPlaces, this, if_pos (show (1 / 4 : ℝ) ≤ (τ + 2) / 4 by linarith [hτ.1])]
    simp
  refine (hκ.isFront 0 h0).ne_of_le_of_lt ha hs'' (x := (p, q)) (y := P.cornerPlaces s'' X)
    ?_ ?_ (hκ.fst_le 0 h0 X hXI hX.le s'' hs'') (hκ.snd_le 0 h0 X hXI hX.le s'' hs'')
    (hκ.fst_lt 0 h0 X hXI hX s'' hs'') (hκ.snd_lt 0 h0 X hXI hX s'' hs'') e1
  · rw [hplace]
    exact hp'.2
  · rw [hplace]
    exact hq'.2

/-- **The shears.** For all small `R` a homeomorphism shears the turned fibres of the loops of a
disc near the circles, fixes what is off the thin tubes of these circles, the thin tube of the
rim, the discs and the filled corners. -/
theorem exists_shears [T2Space M] [IsManifold J ∞ M] {i : ι} {S : ℂ × ℂ → M}
    (hS : IsTube J circlePeriods S) (hcol : C.HasCollar i S) {w : ℝ} (hw : 0 < w)
    (htube : ∀ pq ∈ C.pairs, IsTube J circlePeriods (P.circle w pq)) :
    ∃ R₀ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∀ R ∈ Ioc 0 R₀, ∃ H : M ≃ₜ M,
      (∀ pq ∈ C.pairs, pq.1.1 = i → ∀ s h : ℝ, |h| ≤ R → ∀ v : ℂ, |v.re| ≤ R → |v.im| ≤ 2 * R →
        H (P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * v)) =
          P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * ⟨v.re, v.im - max v.re 0⟩)) ∧
      (∀ y, (∀ pq ∈ C.pairs, pq.1.1 = i → y ∉ tubeBox (P.circle w pq) (12 * R / w)) → H y = y) ∧
      (∀ y ∈ tubeBox S κ₁, H y = y) ∧ ∀ y ∈ C.support ∪ P.fins, H y = y := by
  classical
  obtain ⟨r, hr, d, hd, -, hrows⟩ := P.exists_windowRadius
  have hrow : ∀ {R}, R ≤ d → P.RowsIn R := fun hR pq h σ hσ y hy =>
    (((hrows pq h).2.2 σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y (hy.trans hR)).2).trans hr.2.le
  obtain ⟨κ, hκ, hrise⟩ := P.exists_isRising_cornerPlaces
  -- thin tubes are apart
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ pq ∈ C.pairs,
      Disjoint (tubeBox (P.circle w pq) c) (tubeBox S c) ∧ ∀ pq' ∈ C.pairs, pq ≠ pq' →
        Disjoint (tubeBox (P.circle w pq) c) (tubeBox (P.circle w pq') c) := by
    refine (eventually_all_finset _).2 fun pq h => Filter.Eventually.and ?_
      ((eventually_all_finset _).2 fun pq' h' => ?_)
    · obtain ⟨c₀, hc₀, hd₀⟩ := exists_disjoint_tubeBox (htube pq h) hS fun s t e =>
        P.loop_line_notMem_rim h s i (by
          rw [← P.circle_core hw, e, hcol.rim_eq]
          exact ⟨t, rfl⟩)
      filter_upwards [Ioc_mem_nhdsGT hc₀] with c hc using
        hd₀.mono (tubeBox_mono _ hc.2) (tubeBox_mono _ hc.2)
    · by_cases hne : pq = pq'
      · exact Eventually.of_forall fun c hn => absurd hne hn
      obtain ⟨c₀, hc₀, hd₀⟩ := exists_disjoint_tubeBox (htube pq h) (htube pq' h') fun s t e => by
        rw [P.circle_core hw, P.circle_core hw] at e
        exact hne (P.eq_of_loop_line h h' e).1
      filter_upwards [Ioc_mem_nhdsGT hc₀] with c hc _ using
        hd₀.mono (tubeBox_mono _ hc.2) (tubeBox_mono _ hc.2)
  obtain ⟨c, hc, hapart⟩ :=
    (eventually_mem_nhdsWithin.and hev).exists
  obtain ⟨ht, -, -⟩ := P.scale_pos
  set A := min (min (P.scale / 8) κ) (min (d / 2) (w / 4))
  have hA : 0 < A := lt_min (lt_min (by linarith) hκ) (lt_min (by linarith) (by linarith))
  have hA1 : 8 * A ≤ P.scale := by
    linarith [show A ≤ P.scale / 8 from (min_le_left _ _).trans (min_le_left _ _)]
  have hA2 : A ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have hA3 : 2 * A ≤ d := by
    linarith [show A ≤ d / 2 from (min_le_right _ _).trans (min_le_left _ _)]
  have hA4 : 4 * A ≤ w := by
    linarith [show A ≤ w / 4 from (min_le_right _ _).trans (min_le_right _ _)]
  refine ⟨min (A / 4) (c * w / 12), lt_min (by linarith) (by
    have := mul_pos (show (0 : ℝ) < c from hc) hw
    linarith), c, hc, fun R hR => ?_⟩
  have hR0 : 0 < R := hR.1
  have hRA : 4 * R ≤ A := by linarith [hR.2.trans (min_le_left _ _)]
  have hRc : 12 * R / w ≤ c := by
    rw [div_le_iff₀ hw]
    linarith [hR.2.trans (min_le_right _ _)]
  have h16 : 16 * R ≤ w := by linarith
  -- one shear
  have hone : ∀ pq ∈ C.pairs, ∃ H : M ≃ₜ M,
      (∀ s h : ℝ, |h| ≤ R → ∀ v : ℂ, |v.re| ≤ R → |v.im| ≤ 2 * R →
        H (P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * v)) =
          P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * ⟨v.re, v.im - max v.re 0⟩)) ∧
      (∀ y, y ∉ tubeBox (P.circle w pq) (12 * R / w) → H y = y) ∧
      ∀ y ∈ C.support ∪ P.fins, H y = y := by
    intro pq hpq
    obtain ⟨H, hH, hfix⟩ := P.exists_shear (htube pq hpq) hR0 h16
    refine ⟨H, fun s h hh v hX hY => ?_, hfix, fun y hy => ?_⟩
    · rw [hH s h (by linarith) v ((norm_le_abs_re_add_abs_im v).trans_lt (by linarith)),
        shearPlace_near hR0 hh hX hY]
    by_contra hne
    obtain ⟨⟨z, ρ⟩, -, rfl⟩ : y ∈ tubeBox (P.circle w pq) (12 * R / w) :=
      by_contra fun h => hne (hfix y h)
    obtain ⟨s, k⟩ := z
    rw [P.circle_eq_loop hw] at hy hne
    set h := bandOffset w k
    set v := circleFibre w ρ
    have hh : |h| < w := by
      have := (OpenPartialHomeomorph.univBall (0 : ℝ) w).map_source (x := k) (by simp)
      rwa [OpenPartialHomeomorph.univBall_target _ hw, univBall_eq_bandOffset hw,
        mem_ball_zero_iff] at this
    rw [hH s h hh v (norm_circleFibre_lt hw ρ)] at hne
    have hv : ¬ (2 * R ≤ |h| ∨ 2 * R ≤ |v.re| ∨ v.re ≤ 0 ∨ 4 * R ≤ |v.im|) := fun hv => hne (by
      rw [shearPlace_eq_self hR0 hv])
    push Not at hv
    obtain ⟨v1, v2, v3, v4⟩ := hv
    rw [← Complex.re_add_im v] at hy
    exact P.loop_notMem_support_union_fins hrise hA1 hA2 (hrow hA3) hpq s v3
      (by linarith [le_abs_self v.re]) (by linarith) (by linarith) hy
  have hin : ∀ pq : (ι × ℂ) × (ι × ℂ), ∀ s h : ℝ, |h| ≤ R → ∀ v : ℂ, ‖v‖ ≤ 4 * R →
      P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * v) ∈
        tubeBox (P.circle w pq) (12 * R / w) := fun pq s h hh v hv => by
    refine tubeBox_mono _ ?_ (P.loop_mem_tubeBox hw (q := 4 * R) (by linarith) s (by linarith) hv)
    exact div_le_div_of_nonneg_right (by linarith) hw.le
  have hall : ∀ F : Finset ((ι × ℂ) × (ι × ℂ)), F ⊆ C.pairs → ∃ H : M ≃ₜ M,
      (∀ pq ∈ F, ∀ s h : ℝ, |h| ≤ R → ∀ v : ℂ, |v.re| ≤ R → |v.im| ≤ 2 * R →
        H (P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * v)) =
          P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * ⟨v.re, v.im - max v.re 0⟩)) ∧
      (∀ y, (∀ pq ∈ F, y ∉ tubeBox (P.circle w pq) (12 * R / w)) → H y = y) ∧
      ∀ y ∈ C.support ∪ P.fins, H y = y := by
    intro F
    induction F using Finset.induction with
    | empty => exact fun _ => ⟨Homeomorph.refl M, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
    | insert a F ha ih =>
      intro hF
      obtain ⟨haC, hF⟩ := Finset.insert_subset_iff.1 hF
      obtain ⟨G, hG, hGfix, hGK⟩ := ih hF
      obtain ⟨A', hA', hAfix, hAK⟩ := hone a haC
      have hdis : ∀ pq ∈ F, Disjoint (tubeBox (P.circle w pq) (12 * R / w))
          (tubeBox (P.circle w a) (12 * R / w)) := fun pq hpq =>
        (((hapart pq (hF hpq)).2 a haC fun e => ha (e ▸ hpq))).mono (tubeBox_mono _ hRc)
          (tubeBox_mono _ hRc)
      refine ⟨A'.trans G, fun pq hpq s h hh v hX hY => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · show G (A' _) = _
        have hv := norm_le_abs_re_add_abs_im v
        rcases Finset.mem_insert.1 hpq with rfl | hpq
        · rw [hA' s h hh v hX hY]
          refine hGfix _ fun pq' hpq' hm => disjoint_left.1 (hdis pq' hpq') hm (hin pq s h hh _ ?_)
          refine (norm_le_abs_re_add_abs_im _).trans ?_
          show |v.re| + |v.im - max v.re 0| ≤ _
          linarith [abs_sub v.im (max v.re 0), abs_of_nonneg (le_max_right v.re 0),
            max_le (le_abs_self v.re) (abs_nonneg v.re)]
        · rw [hAfix _ fun hm => disjoint_left.1 (hdis pq hpq)
            (hin pq s h hh v (by linarith)) hm]
          exact hG pq hpq s h hh v hX hY
      · show G (A' y) = y
        rw [hAfix y (hy a (Finset.mem_insert_self a F))]
        exact hGfix y fun pq hpq => hy pq (Finset.mem_insert_of_mem hpq)
      · show G (A' y) = y
        rw [hAK y hy, hGK y hy]
  obtain ⟨H, hH, hHfix, hHK⟩ := hall (C.pairs.filter fun pq => pq.1.1 = i)
    (Finset.filter_subset _ _)
  refine ⟨H, fun pq h hi => hH pq (Finset.mem_filter.2 ⟨h, hi⟩), fun y hy => hHfix y fun pq hpq =>
    hy pq (Finset.mem_filter.1 hpq).1 (Finset.mem_filter.1 hpq).2, fun y hy => hHfix y
      fun pq hpq hm => ?_, hHK⟩
  exact disjoint_left.1 (hapart pq (Finset.mem_filter.1 hpq).1).1 (tubeBox_mono _ hRc hm) hy

end DiscEmbedding.PlumbedDiscs.CornerPlan
