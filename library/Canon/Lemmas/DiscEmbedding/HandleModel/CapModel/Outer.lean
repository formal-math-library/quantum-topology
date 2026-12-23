/-
The planar part of the model of a cap in a plumbed disc.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterFrame
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterRows

/-!
# The planar part of the model of a cap in a plumbed disc

For self pairs with senses adding up to `0` the handle less the halved parallel copies is mapped
into the thin plumbed disc: on the halved circles it reads the rims of the kinky handles in the
discs about the rows, on the rim it is the thin fibre over a slightly smaller circle, and over the
windows about the rows its fibres are as thin as the rows.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_outerPart`: the planar part of the model.
-/

open Set Metric Complex Function

noncomputable section

namespace DiscEmbedding

open CapModel StageHandle StageEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

namespace PlumbedDiscs

variable {C : PlumbedDiscs J M ι}

/-- Fibres thinner than the distance to the preimages of the double points do not meet. -/
theorem injOn_toFun_of_thin {α : Type*} {A : Set α} {i : ι} {X V : α → ℂ} {e : ℝ}
    (hX : MapsTo X A (closedBall 0 1)) (hV : ∀ a ∈ A, ‖V a‖ < C.radius)
    (hfar : ∀ a ∈ A, ∀ pq ∈ C.pairs,
      (pq.1.1 = i → e ≤ ‖X a - pq.1.2‖) ∧ (pq.2.1 = i → e ≤ ‖X a - pq.2.2‖))
    (hthin : ∀ a ∈ A, ∀ pq ∈ C.pairs, (pq.1.1 = i ∧ ‖X a - pq.1.2‖ < C.radius ∨
      pq.2.1 = i ∧ ‖X a - pq.2.2‖ < C.radius) → ‖V a‖ < e)
    (hinj : InjOn (fun a => (X a, V a)) A) : InjOn (fun a => C.toFun i (X a, V a)) A := by
  intro a ha b hb h
  obtain ⟨-, h1, h2⟩ | ⟨pq, hpq, ⟨e1, e2, hx, hy⟩ | ⟨e1, e2, hy, hx⟩⟩ :=
    C.eq_cases (hX ha) (hX hb) (hV a ha) (hV b hb) h
  · exact hinj ha hb (Prod.ext h1 h2)
  · refine absurd ((hfar b hb pq hpq).2 e2) (not_le.2 ?_)
    rw [hy, add_sub_cancel_left, norm_sheetFlip]
    refine hthin a ha pq hpq (Or.inl ⟨e1, ?_⟩)
    rw [hx, add_sub_cancel_left, norm_sheetFlip]
    exact hV b hb
  · refine absurd ((hfar b hb pq hpq).1 e2) (not_le.2 ?_)
    rw [hy, add_sub_cancel_left, norm_sheetFlip]
    refine hthin a ha pq hpq (Or.inr ⟨e1, ?_⟩)
    rw [hx, add_sub_cancel_left, norm_sheetFlip]
    exact hV b hb

namespace CornerPlan

variable (P : C.CornerPlan)

/-- Outside the windows the preimages of the double point are at distance the scale. -/
theorem le_norm_sub_of_notMem_window {i : ι} {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ C.pairs)
    (hi : pq.1.1 = i) {e : ℝ} (he : 0 < e) (h6 : 6 * e ≤ P.scale) {x : ℂ}
    (hx : x ∉ (fun y => P.move i (rowMove (P.start pq) P.scale P.len e y)) '' kinkFill) :
    e ≤ ‖x - pq.1.2‖ ∧ e ≤ ‖x - pq.2.2‖ := by
  subst hi
  have key : ∀ (p : ℂ) (m : ℝ), (m = -4 ∨ m = 4) →
      (∀ u : ℂ, ‖u‖ < 1 → P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e ((m : ℂ) + u)) =
        p + e • u) → e ≤ ‖x - p‖ := by
    intro p m hm hp
    by_contra hlt
    have hu : ‖e⁻¹ • (x - p)‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg he.le, inv_mul_lt_iff₀ he, mul_one]
      exact not_le.1 hlt
    refine hx ⟨(m : ℂ) + e⁻¹ • (x - p), disc_mem_kinkFill ?_, ?_⟩
    · rcases hm with rfl | rfl
      · left
        rwa [ofReal_neg, ofReal_ofNat, add_comm (-4 : ℂ), neg_add_cancel_right]
      · right
        rwa [ofReal_ofNat, sub_add_cancel_left, norm_neg]
    · show P.move pq.1.1 _ = x
      rw [hp _ hu, smul_inv_smul₀ he.ne', add_sub_cancel]
  refine ⟨key _ (-4) (Or.inl rfl) fun u hu => ?_, key _ 4 (Or.inr rfl) fun u hu => ?_⟩
  · simpa using (P.move_rowMove_ends h he h6 hu.le).1
  · simpa using (P.move_rowMove_ends h he h6 hu.le).2

/-- **The planar part of the model of a cap.** -/
theorem exists_outerPart (i : ι) (r : Bool) {N : ℕ} (q : Fin N → (ι × ℂ) × (ι × ℂ))
    (hq : ∀ j, q j ∈ C.pairs ∧ (q j).1.1 = i) (hinj : Injective q)
    (hsurj : ∀ pq ∈ C.pairs, pq.1.1 = i → ∃ j, q j = pq)
    (hsum : ∑ j, rowSense (C.sign (q j)) r = 0) :
    ∃ r₁ ∈ Ico (0 : ℝ) 1, ∃ e₁ > (0 : ℝ),
      (∀ pq ∈ C.pairs, ‖pq.1.2‖ + C.radius ≤ r₁ ∧ ‖pq.2.2‖ + C.radius ≤ r₁ ∧
        ∀ σ ∈ Icc 0 P.len, ∀ y : ℝ, |y| ≤ e₁ →
          ‖P.move pq.1.1 (P.start pq + ((σ : ℂ) + (y : ℂ) * I))‖ ≤ r₁) ∧
      ∀ e ∈ Ioc 0 e₁, ∀ η ∈ Ioo 0 C.radius, ∀ S ∈ Ioc r₁ 1,
      ∃ (Ψ : ℂ → ℂ) (v : ℂ → ℂ → ℂ),
        Continuous Ψ ∧
        ContinuousOn (fun z : ℂ × ℂ => C.toFun i (Ψ z.1, v z.1 z.2))
          (outerDisc N ×ˢ closedBall 0 1) ∧
        InjOn (fun z : ℂ × ℂ => C.toFun i (Ψ z.1, v z.1 z.2)) (outerDisc N ×ˢ closedBall 0 1) ∧
        Ψ '' outerDisc N = closedBall 0 S \
          ⋃ j, (fun y => P.move i (rowMove (P.start (q j)) P.scale P.len e y)) '' kinkFill ∧
        (∀ a ∈ outerDisc N, (‖Ψ a‖ = S → ‖a‖ = 1) ∧ v a 0 = 0 ∧ ∀ b, ‖b‖ ≤ 1 →
          ‖v a b‖ ≤ max η (e / 4) ∧ (‖Ψ a‖ ≤ r₁ → ‖v a b‖ ≤ e / 4)) ∧
        (∀ a, ‖a‖ = 1 → Ψ a = S • a ∧
          ∀ b, v a b = η • stageFibre (if r then -1 else 1) b) ∧
        ∀ j c, ‖c‖ = 1 →
          Ψ (parallelDisc N j ((1 / 2 : ℝ) • c)) =
            P.move i (rowMove (P.start (q j)) P.scale P.len e (kinkOutline c)) ∧
          ∀ b, C.toFun i (Ψ (parallelDisc N j ((1 / 2 : ℝ) • c)),
              v (parallelDisc N j ((1 / 2 : ℝ) • c)) b) =
            P.rowPlumbing (q j) e r (kinkOutline c,
              pushBall (levelPush b) (kinkFrame (rowSense (C.sign (q j)) r) c * levelBase b)) := by
  obtain ⟨R, ⟨hR0, hR1⟩, d, hd, hdt, hwin⟩ := P.exists_windowRadius
  obtain ⟨ht, htr, hlen⟩ := P.scale_pos
  set r₁ := (R + 1) / 2 with hr₁
  have hRr : R < r₁ := by linarith
  obtain ⟨H, hH, hH'⟩ := P.exists_windowMove i hR0 hRr (by linarith)
  obtain ⟨φ, hφ, hφ1, hφr, hφw⟩ := P.exists_rowPhase i r hd hdt hH fun pq h hi σ hσ y hy =>
    ((hwin pq h).2.2 σ hσ y hy).1.trans_lt hRr
  refine ⟨r₁, ⟨by linarith, by linarith⟩, d / 16, by positivity, fun pq h => ?_,
    fun e ⟨he, hed⟩ η ⟨hη, hηr⟩ S ⟨hS, hS1⟩ => ?_⟩
  · obtain ⟨w1, w2, w3⟩ := hwin pq h
    exact ⟨w1.trans hRr.le, w2.trans hRr.le, fun σ hσ y hy =>
      (w3 σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y (by linarith)).2.trans hRr.le⟩
  have h6 : 6 * e ≤ P.scale := by linarith
  choose G hG using fun j => exists_rowMove (P.start (q j)) he h6 hlen.le
  -- the windows
  have hwindow : ∀ j x, ‖x‖ ≤ 8 → ∃ σ ∈ Icc (-(4 * e)) (P.len + 4 * e), ∃ y : ℝ,
      |y| ≤ 8 * e ∧ G j x = P.start (q j) + ((σ : ℂ) + (y : ℂ) * I) ∧
      ‖G j x‖ ≤ R ∧ H (G j x) = P.move i (G j x) := fun j x hx => by
    obtain ⟨σ, hσ, y, hy, e1⟩ := rowMove_mem he h6 hlen.le (P.start (q j)) hx
    obtain ⟨h1, h2⟩ := (hwin _ (hq j).1).2.2 σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y
      (by linarith)
    rw [(hq j).2, ← e1, ← hG j] at h2
    rw [← e1, ← hG j] at h1
    exact ⟨σ, hσ, y, hy, (hG j x).trans e1, h1, hH' _ h1 h2⟩
  have hsep : Pairwise fun a b =>
      Disjoint (G a '' closedBall 0 8) (G b '' closedBall 0 8) := fun a b hab => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he'⟩
    obtain ⟨σ, hσ, y, -, e1, -⟩ := hwindow a x (mem_closedBall_zero_iff.1 hx)
    obtain ⟨σ', hσ', y', -, e2, -⟩ := hwindow b x' (mem_closedBall_zero_iff.1 hx')
    rw [e1, e2] at he'
    refine hab (hinj (P.eq_of_window (hq a).1 (hq b).1 ((hq a).2.trans (hq b).2.symm)
      (σ := σ) (σ' := σ') ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩ ?_))
    simpa using (congrArg Complex.re he').symm
  have hfill : ∀ j, H '' (G j '' kinkFill) =
      (fun y => P.move i (rowMove (P.start (q j)) P.scale P.len e y)) '' kinkFill := fun j => by
    rw [image_image]
    refine image_congr fun x ⟨s, hs, c, hc, hxs⟩ => ?_
    have h8 : ‖x‖ ≤ 8 := by
      rw [hxs, norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [(kinkOutline_spec hc).2, hs.2, norm_nonneg (kinkOutline c)]
    obtain ⟨-, -, -, -, -, -, e3⟩ := hwindow j x h8
    rw [e3, hG]
  obtain ⟨Ψ, hΨrim, hΨball, hΨhole⟩ := exists_outerPlane G (A := 3 / 16 * P.scale) (B := e)
    (δ := 1 / 3) (by positivity) he (by norm_num)
    (fun j z hz => by rw [hG, hG, rowMove_linear _ hz]) hsep (M := H) (r := r₁) (S := S)
    (fun j => by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨-, -, -, -, -, h1, -⟩ := hwindow j x (mem_closedBall_zero_iff.1 hx)
      exact mem_ball_zero_iff.2 (h1.trans_lt hRr)) hH hS.le (by linarith)
  have himage := image_outerDisc hΨball hΨhole
  simp only [hfill] at himage
  set lam : ℂ → ℝ := fun a =>
    e / 4 + max 0 (min 1 ((‖Ψ a‖ - r₁) / (S - r₁))) * (η - e / 4)
  have hlc : ContinuousOn lam (outerDisc N) := Continuous.continuousOn (by
    have := Ψ.continuous
    fun_prop)
  have hlam : ∀ a, 0 < lam a ∧ lam a ≤ max η (e / 4) ∧ (‖Ψ a‖ ≤ r₁ → lam a = e / 4) := fun a => by
    set u := max 0 (min 1 ((‖Ψ a‖ - r₁) / (S - r₁)))
    have hu0 : 0 ≤ u := le_max_left _ _
    have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have el : lam a = (1 - u) * (e / 4) + u * η := by
      show e / 4 + u * (η - e / 4) = _
      ring
    refine ⟨?_, ?_, fun h => ?_⟩
    · rw [el]
      rcases eq_or_lt_of_le hu0 with h | h
      · rw [← h]
        linarith
      · nlinarith
    · rw [el]
      nlinarith [le_max_left η (e / 4), le_max_right η (e / 4)]
    · have : u = 0 := max_eq_left (min_le_of_right_le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
      rw [el, this]
      ring
  obtain ⟨Φ, hΦc, hΦ, hΦrim, hΦhole⟩ := exists_outerFibre
    (fun j => rowSense (C.sign (q j)) r) (fun j => rowSense_eq _ _) hsum hlc
    (fun a _ => (hlam a).1) he
  set v : ℂ → ℂ → ℂ := fun a b => φ (Ψ a) * sheetFlip r (Φ a b)
  have hnv : ∀ a b, ‖v a b‖ = ‖Φ a b‖ := fun a b => by
    show ‖φ (Ψ a) * sheetFlip r (Φ a b)‖ = _
    rw [norm_mul, hφ1, one_mul, norm_sheetFlip]
  have hbound : ∀ a ∈ outerDisc N, ∀ b : ℂ, ‖b‖ ≤ 1 →
      ‖v a b‖ ≤ max η (e / 4) ∧ (‖Ψ a‖ ≤ r₁ → ‖v a b‖ ≤ e / 4) := fun a ha b hb => by
    have h1 := (hΦ a ha).2.2 b hb
    rw [hnv]
    refine ⟨h1.trans (max_le (hlam a).2.1 (le_max_right _ _)), fun h => ?_⟩
    rwa [(hlam a).2.2 h, max_self] at h1
  have hin : ∀ a ∈ outerDisc N, ‖Ψ a‖ ≤ S ∧ ∀ j,
      Ψ a ∉ (fun y => P.move i (rowMove (P.start (q j)) P.scale P.len e y)) '' kinkFill :=
    fun a ha => by
      have := mem_image_of_mem Ψ ha
      rw [himage] at this
      exact ⟨mem_closedBall_zero_iff.1 this.1, fun j hj => this.2 (mem_iUnion.2 ⟨j, hj⟩)⟩
  have hrad : max η (e / 4) < C.radius := max_lt hηr (by linarith)
  have hvc : ContinuousOn (fun z : ℂ × ℂ => v z.1 z.2) (outerDisc N ×ˢ closedBall 0 1) := by
    have hf : Continuous (sheetFlip r) := by
      cases r
      · exact Complex.continuous_conj.congr fun z => by simp [sheetFlip]
      · exact continuous_id.congr fun z => by simp [sheetFlip]
    exact (hφ.comp (Ψ.continuous.comp continuous_fst)).continuousOn.mul
      (hf.comp_continuousOn hΦc)
  refine ⟨Ψ, v, Ψ.continuous, ?_, ?_, himage, fun a ha => ⟨fun h => ?_, ?_, hbound a ha⟩,
    fun a ha => ⟨hΨrim a ha, fun b => ?_⟩, fun j c hc => ?_⟩
  · refine (C.contMDiffOn i).continuousOn.comp
      ((Ψ.continuous.comp continuous_fst).continuousOn.prodMk hvc) fun z ⟨ha, hb⟩ => ⟨?_, ?_⟩
    · exact mem_ball_zero_iff.2 (by linarith [(hin _ ha).1])
    · exact mem_ball_zero_iff.2
        ((hbound _ ha _ (mem_closedBall_zero_iff.1 hb)).1.trans_lt hrad)
  · refine C.injOn_toFun_of_thin (e := e) (fun z hz => mem_closedBall_zero_iff.2
      ((hin _ hz.1).1.trans hS1)) (fun z hz => (hbound _ hz.1 _
        (mem_closedBall_zero_iff.1 hz.2)).1.trans_lt hrad) (fun z hz pq h => ?_)
      (fun z hz pq h hnear => ?_) fun z hz w hw hzw => ?_
    · have hs := P.self pq h
      have key : pq.1.1 = i → e ≤ ‖Ψ z.1 - pq.1.2‖ ∧ e ≤ ‖Ψ z.1 - pq.2.2‖ := fun hi => by
        obtain ⟨j, rfl⟩ := hsurj pq h hi
        exact P.le_norm_sub_of_notMem_window h hi he h6 ((hin _ hz.1).2 j)
      exact ⟨fun hi => (key hi).1, fun hi => (key (hs.trans hi)).2⟩
    · obtain ⟨w1, w2, -⟩ := hwin pq h
      have hle : ‖Ψ z.1‖ ≤ r₁ := by
        rcases hnear with ⟨-, hn⟩ | ⟨-, hn⟩
        · linarith [norm_le_norm_add_norm_sub' (Ψ z.1) pq.1.2]
        · linarith [norm_le_norm_add_norm_sub' (Ψ z.1) pq.2.2]
      exact ((hbound _ hz.1 _ (mem_closedBall_zero_iff.1 hz.2)).2 hle).trans_lt (by linarith)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hzw
      have ea : z.1 = w.1 := Ψ.injective e1
      refine Prod.ext ea ((hΦ _ hw.1).1 hz.2 hw.2 ?_)
      simp only [v, ea] at e2
      have := mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hφ1]; exact one_ne_zero)) e2
      simpa only [sheetFlip_sheetFlip] using congrArg (sheetFlip r) this
  · have hS0 : 0 < S := by linarith
    have e1 : Ψ (S⁻¹ • Ψ a) = Ψ a := by
      rw [hΨrim _ (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hS0.le, h,
        inv_mul_cancel₀ hS0.ne']), smul_inv_smul₀ hS0.ne']
    rw [← Ψ.injective e1, norm_smul, norm_inv, Real.norm_of_nonneg hS0.le, h,
      inv_mul_cancel₀ hS0.ne']
  · show φ (Ψ a) * sheetFlip r (Φ a 0) = 0
    rw [(hΦ a ha).2.1, sheetFlip_zero, mul_zero]
  · show φ (Ψ a) * sheetFlip r (Φ a b) = _
    have hn : ‖Ψ a‖ = S := by
      rw [hΨrim a ha, norm_smul, ha, mul_one, Real.norm_of_nonneg (by linarith)]
    have hl : lam a = η := by
      simp only [lam, hn, div_self (sub_pos.2 hS).ne', min_self, max_eq_right zero_le_one]
      ring
    rw [hφr _ (hn ▸ hS.le), one_mul, hΦrim a ha b, hl]
    cases r <;> apply Complex.ext <;> simp [sheetFlip, stageFibre]
  · have h8 : ‖kinkOutline c‖ ≤ 8 := (kinkOutline_spec hc).2.trans (by norm_num)
    have hΨj := hΨhole j c hc 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at hΨj
    obtain ⟨-, -, -, -, -, -, e3⟩ := hwindow j _ h8
    have hpos : Ψ (parallelDisc N j ((1 / 2 : ℝ) • c)) =
        P.move i (rowMove (P.start (q j)) P.scale P.len e (kinkOutline c)) := by
      rw [hΨj, e3, hG]
    refine ⟨hpos, fun b => ?_⟩
    obtain ⟨σ, hσ, y, hy, e1⟩ := rowMove_mem he h6 hlen.le (P.start (q j)) h8
    have hσe : σ = rowCoord P.scale P.len e (kinkOutline c).re := by
      have := congrArg Complex.re e1
      simpa [rowMove] using this.symm
    have hφj : φ (Ψ (parallelDisc N j ((1 / 2 : ℝ) • c))) =
        rowTwist r (rowCoord P.scale P.len e (kinkOutline c).re / P.scale) := by
      rw [hΨj, hG, e1, hφw _ (hq j).1 (hq j).2 σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y
        (by linarith), hσe]
    rw [rowPlumbing, (hq j).2]
    refine congrArg (C.toFun i) (Prod.ext hpos ?_)
    show φ _ * sheetFlip r (Φ _ b) = e • (_ * sheetFlip r _)
    rw [hφj, hΦhole j c hc b, ← mul_smul_comm]
    congr 1
    cases r <;> simp [sheetFlip]

end CornerPlan

end PlumbedDiscs

end DiscEmbedding
