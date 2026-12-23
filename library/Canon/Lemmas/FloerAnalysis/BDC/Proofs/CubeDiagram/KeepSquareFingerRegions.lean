import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.Descent

/-!
# A finger between two faces does not cut their region apart

If the two edges of a finger lie in different faces, what is left of the region of the strip after
the cut across it is connected: both sides of the finger see the face made of the two. So the
regions off the tip are the old ones, an old dart sees the base points which it saw, and two old
darts are in one region if they were.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.FingerChart.FingerFrame.isPreconnected_regionSet_diff_cut`;
* `Canon.Floer.Heegaard.CurveSystem.FingerChart.FingerFrame.mem_regionSet_old_iff`;
* `Canon.Floer.Heegaard.CurveSystem.FingerChart.FingerFrame.base_mem_regionSet_old_iff`;
* `Canon.Floer.Heegaard.CurveSystem.FingerChart.FingerFrame.dartRegion_old_eq_iff`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.FingerChart

open Nice
open Examples (E2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {F : H.CurveFrame o} {i j : Fin m}
  {u₁ u₂ : ℝ} {v v' : Bool}

/-- Near a point off the chart there is no point of the cut. -/
theorem eventually_notMem_cut (c : H.FingerChart o) {p : S} (hp : p ∉ c.chart.source) :
    ∀ᶠ y in 𝓝 p, y ∉ c.cut := by
  set K : Set E2 := {w | w 0 = 0 ∧ w 1 ∈ Icc (0 : ℝ) 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)))
      ((Metric.isBounded_closedBall (x := (0 : E2)) (r := 1)).subset fun w hw => ?_)
    obtain ⟨h0, h1, h2⟩ := hw
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left zero_le_one, Real.norm_eq_abs, Real.norm_eq_abs, h0, abs_zero,
      abs_of_nonneg h1]
    nlinarith
  filter_upwards [(hK.image c.continuous_symm).isClosed.isOpen_compl.mem_nhds fun h => hp (by
    obtain ⟨w, -, he⟩ := h
    exact he ▸ c.symm_mem_source w)] with y hy hyc
  obtain ⟨w, hw, rfl⟩ := hyc
  exact hy ⟨w, ⟨hw.1, Ioo_subset_Icc_self hw.2⟩, rfl⟩

namespace FingerFrame

variable (FF : c.FingerFrame F H' i j u₁ u₂ v v') {t a : H.Dart}

/-- Each new dart but those inside the tip is in a face with an old one. -/
theorem exists_sameFace_old_of_new (ht : F.OnEdge false i u₁ v t)
    (ha : F.OnEdge true j u₂ v' a) (r f l : Bool) (hfl : f = false ∨ l = false) :
    ∃ d, FF.frame.SameFace (FF.old d) (FF.new (r, f, l)) := by
  cases l
  · -- outside the finger: an end of the alpha edge
    obtain ⟨d, hd⟩ : ∃ d, F.OnEdge true j u₂ (f == !v') d := by
      by_cases e : (f == !v') = v'
      · exact ⟨a, e.symm ▸ ha⟩
      · exact ⟨_, (show (f == !v') = !v' by cases f <;> cases v' <;> simp_all) ▸ ha.flip_side⟩
    have key : ∀ d, F.OnEdge true j u₂ (f == !v') d → xor f (decide (d.2.val % 2 = 0)) = r →
        ∃ d, FF.frame.SameFace (FF.old d) (FF.new (r, f, false)) := fun d hd hr => by
      have := CurveFrame.sameFace_edgeStep (F := FF.frame) true (FF.old d)
      rw [FF.edgeStep_true_old hd, hr] at this
      exact ⟨d, this⟩
    by_cases hr : xor f (decide (d.2.val % 2 = 0)) = r
    · exact key d hd hr
    · refine key _ hd.edgeStep ?_
      have hpar := F.edgeStep_mod_two true d
      rw [show decide ((F.edgeStep true d).2.val % 2 = 0) = !decide (d.2.val % 2 = 0) by
        rw [← decide_not, decide_eq_decide]; omega]
      revert hr; cases r <;> cases f <;> cases decide (d.2.val % 2 = 0) <;> simp
  · -- the strip inside: an end of the beta edge
    obtain rfl : f = false := hfl.resolve_right (Bool.false_ne_true ·.symm)
    obtain ⟨d, hd⟩ : ∃ d, F.OnEdge false i u₁ (true == !v) d :=
      ⟨_, (show (true == !v) = !v by cases v <;> rfl) ▸ ht.flip_side⟩
    have key : ∀ d, F.OnEdge false i u₁ (true == !v) d →
        xor true (decide (d.2.val % 2 = 0)) = r →
        ∃ d, FF.frame.SameFace (FF.old d) (FF.new (r, false, true)) := fun d hd hr => by
      have := CurveFrame.sameFace_edgeStep (F := FF.frame) false (FF.old d)
      rw [FF.edgeStep_false_old hd, hr] at this
      exact ⟨d, this⟩
    by_cases hr : xor true (decide (d.2.val % 2 = 0)) = r
    · exact key d hd hr
    · refine key _ hd.edgeStep ?_
      have hpar := F.edgeStep_mod_two false d
      rw [show decide ((F.edgeStep false d).2.val % 2 = 0) = !decide (d.2.val % 2 = 0) by
        rw [← decide_not, decide_eq_decide]; omega]
      revert hr; cases r <;> cases decide (d.2.val % 2 = 0) <;> simp

/-- A face of the fingered system has an old dart or is that of the tip. -/
theorem exists_sameFace_old_or_tip (ht : F.OnEdge false i u₁ v t) (ha : F.OnEdge true j u₂ v' a)
    (z : H'.Dart) : (∃ d, FF.frame.SameFace (FF.old d) z) ∨
      FF.frame.SameFace (FF.new (true, true, true)) z := by
  obtain ⟨d | ⟨r, f, l⟩, rfl⟩ := FF.bijective.2 z
  · exact Or.inl ⟨d, Relation.EqvGen.refl _⟩
  by_cases hfl : f = false ∨ l = false
  · exact Or.inl (FF.exists_sameFace_old_of_new ht ha r f l hfl)
  obtain ⟨rfl, rfl⟩ : f = true ∧ l = true := by simpa [not_or] using hfl
  refine Or.inr ?_
  cases r
  · have := CurveFrame.sameFace_edgeStep (F := FF.frame) true (FF.new (true, true, true))
    rwa [FF.edgeStep_true_new] at this
  · exact Relation.EqvGen.refl _

/-- The region of an old dart is not that of the tip. -/
theorem dartRegion_old_ne_tip (hf : c.IsFingered H') (d : H.Dart) (r : Bool) :
    dartRegion FF.frame.isTransverse (FF.new (r, true, true)) ≠
      dartRegion FF.frame.isTransverse (FF.old d) := by
  intro he
  have ho : IsOpen H.complement := F.isOpen_complement
  have ho' : IsOpen H'.complement := FF.frame.isOpen_complement
  obtain ⟨E, hEs, hEt, hEid, -⟩ := hf.exists_regionsHomeomorph ho ho'
  have hp : (d.1 : S) ∉ c.chart.source := fun h => by
    linarith [(c.alpha_iff _ h).1 d.1.2.1, (c.beta_iff _ h).1 d.1.2.2]
  obtain ⟨z, ⟨hzR, hzR'⟩, hzid, hzc⟩ := ((FF.frequently_region d).and_eventually
    ((hEid _ hp).and (c.eventually_notMem_cut hp))).exists
  have hzs : z ∈ E.source := by rw [hEs]; exact ⟨regionSet_subset_complement _ hzR, hzc⟩
  obtain ⟨x, hxt, hxR⟩ := FF.exists_mem_tip r
  have hzt := hf.regionSet_subset_tip ho ho' (he ▸ hxR) hxt hzR'
  have := E.map_source hzs
  rw [hEt, hzid hzs] at this
  exact this.2 hzt

/-- The two sides of the finger see one region if the cut edges lie in different faces. -/
theorem dartRegion_new_side (ht : F.OnEdge false i u₁ v t) (ha : F.OnEdge true j u₂ v' a)
    (hta : ¬ F.SameFace t a) (r : Bool) :
    dartRegion FF.frame.isTransverse (FF.new (r, false, false)) =
      dartRegion FF.frame.isTransverse (FF.old a) := by
  have ha' : F.OnEdge true j u₂ (false == !v') a := by cases v' <;> exact ha
  have key : ∀ d, F.OnEdge true j u₂ (false == !v') d → F.SameFace a d →
      dartRegion FF.frame.isTransverse (FF.new (decide (d.2.val % 2 = 0), false, false)) =
        dartRegion FF.frame.isTransverse (FF.old a) := fun d hd had => by
    rw [← Bool.false_xor (decide (d.2.val % 2 = 0)), ← FF.edgeStep_true_old hd,
      CurveFrame.dartRegion_edgeStep]
    exact (FF.sameFace_old ht ha hta had).dartRegion_eq.symm
  by_cases hr : decide (a.2.val % 2 = 0) = r
  · exact hr ▸ key a ha' (Relation.EqvGen.refl a)
  · have hpar := F.edgeStep_mod_two true a
    have he : decide ((F.edgeStep true a).2.val % 2 = 0) = !decide (a.2.val % 2 = 0) := by
      rw [← decide_not, decide_eq_decide]
      omega
    obtain rfl : (!decide (a.2.val % 2 = 0)) = r := Bool.not_eq.2 hr
    exact he ▸ key _ ha'.edgeStep (CurveFrame.sameFace_edgeStep true a)

/-- Beside the finger and below the alpha line, at both new crossings, is the region of the old
face at the cut alpha edge. -/
theorem exists_mem_outside (hf : c.IsFingered H') (ht : F.OnEdge false i u₁ v t)
    (ha : F.OnEdge true j u₂ v' a) (hta : ¬ F.SameFace t a) (r : Bool) :
    ∃ z ∈ c.chart.source, (0 < sgn r * c.chart z 0 ∧
      fingerProfile (c.chart z 0) < c.chart z 1 ∧ c.chart z 1 < 1) ∧
      z ∈ H'.regionSet (dartRegion FF.frame.isTransverse (FF.old a)) := by
  set P : S := c.chart.symm !₂[sgn r, 1]
  have hPs : P ∈ c.chart.source := c.symm_mem_source _
  have hP : P ∈ H'.crossings := by
    rw [hf.crossings_eq]
    cases r
    exacts [Or.inr (Or.inr (by simp [P])), Or.inr (Or.inl (by simp [P]))]
  set c₁ := dartChart FF.frame.isTransverse (⟨P, hP⟩ : H'.crossings)
  obtain ⟨sA, hsA⟩ : ∃ s : Bool, ∀ᶠ z in 𝓝 P, ∀ e : Bool,
      0 < sgn e * (c.chart z 1 - (fun _ => (1 : ℝ)) (c.chart z 0)) →
        0 < sgn (s == e) * c₁.chart z 1 := by
    refine exists_side_eventually hPs c₁.mem_source c₁.apply_eq_zero continuous_const ?_
    filter_upwards [c₁.chart.open_source.mem_nhds c₁.mem_source,
      c.chart.open_source.mem_nhds hPs] with z hz hz'
    rw [← c₁.alpha_iff z hz, hf.alphaUnion_eq]
    exact c.alpha_iff z hz'
  obtain ⟨sB, hsB⟩ : ∃ s : Bool, ∀ᶠ z in 𝓝 P, ∀ e : Bool,
      0 < sgn e * (c.chart z 1 - fingerProfile (c.chart z 0)) →
        0 < sgn (s == e) * c₁.chart z 0 := by
    refine exists_side_eventually hPs c₁.mem_source c₁.apply_eq_zero
      contDiff_fingerProfile.continuous ?_
    filter_upwards [c₁.chart.open_source.mem_nhds c₁.mem_source,
      c.chart.open_source.mem_nhds hPs] with z hz hz'
    rw [← c₁.beta_iff z hz]
    exact hf.beta_iff z hz'
  -- the quadrant with given signs sees the points near the crossing with these signs
  set D : Bool → H'.Dart := fun b => (⟨P, hP⟩, quad true (sB == !b) (sA == b))
  have hD : ∀ b, ∀ᶠ z in 𝓝 P, 0 < sgn b * (c.chart z 1 - 1) →
      0 < sgn (!b) * (c.chart z 1 - fingerProfile (c.chart z 0)) →
        z ∈ H'.regionSet (dartRegion FF.frame.isTransverse (D b)) := fun b => by
    filter_upwards [hsA, hsB, c₁.chart.open_source.mem_nhds c₁.mem_source] with z h1 h2 h3 ha hb
    refine mem_regionSet_dartRegion FF.frame.isTransverse (D b) h3
      (mem_openQuadrant_quad ?_ ?_)
    · simpa [axisMap] using h2 _ hb
    · simpa [axisMap] using h1 _ ha
  -- a point of the tip by the crossing and one beside the finger
  have hpt : ∀ b : Bool, ∃ z ∈ c.chart.source, (0 < sgn r * c.chart z 0) ∧
      0 < sgn b * (c.chart z 1 - 1) ∧
      0 < sgn (!b) * (c.chart z 1 - fingerProfile (c.chart z 0)) ∧
      z ∈ H'.regionSet (dartRegion FF.frame.isTransverse (D b)) := fun b => by
    have htd : Tendsto (fun e : ℝ => c.chart.symm !₂[sgn r * (1 - sgn b * e), 1 + sgn b * e])
        (𝓝[>] 0) (𝓝 P) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((c.continuous_symm.comp (by fun_prop)).tendsto' 0 _ (by simp [P]))
    obtain ⟨e, he, he0, he1⟩ :=
      ((htd.eventually (hD b)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num))).exists
    have hp : fingerProfile (sgn r * (1 - sgn b * e)) = 2 - (1 - sgn b * e) ^ 2 := by
      rw [fingerProfile_eq (by cases r <;> cases b <;> simp <;> nlinarith)]
      cases r <;> simp only [sgn_true, sgn_false] <;> ring
    have h₁ : 0 < sgn b * ((1 + sgn b * e) - 1) := by
      rw [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]
      exact he0
    have h₂ : 0 < sgn (!b) * ((1 + sgn b * e) - fingerProfile (sgn r * (1 - sgn b * e))) := by
      rw [hp]
      cases b <;> simp <;> nlinarith
    refine ⟨_, c.symm_mem_source _, ?_, ?_, ?_, he ?_ ?_⟩ <;> rw [c.apply_symm]
    · cases r <;> cases b <;> simp <;> linarith
    · simpa using h₁
    · simpa using h₂
    · simpa using h₁
    · simpa using h₂
  obtain ⟨x, hxs, -, hx₁, hx₂, hxR⟩ := hpt true
  obtain ⟨z, hzs, hzr, hz₁, hz₂, hzR⟩ := hpt false
  have hxt : x ∈ c.tip :=
    ⟨c.chart x, ⟨by simpa using hx₁, by simpa using hx₂⟩, c.chart.left_inv hxs⟩
  -- the tip is one region, so its quadrant is that of a dart inside the tip
  have htip : ∀ r', dartRegion FF.frame.isTransverse (FF.new (r', true, true)) =
      dartRegion FF.frame.isTransverse (D true) := fun r' => by
    obtain ⟨φ⟩ := nonempty_homeomorph_fingerTip
    have : PreconnectedSpace fingerTip :=
      have := Subtype.preconnectedSpace (Metric.isPreconnected_ball (x := (0 : E2)) (r := 1))
      φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
    have hcon : IsPreconnected c.tip :=
      (isPreconnected_iff_preconnectedSpace.2 this).image _ c.continuous_symm.continuousOn
    obtain ⟨y, hyt, hyR⟩ := FF.exists_mem_tip r'
    exact eq_of_mem_regionSet
      (subset_regionSet_of_isPreconnected hcon hf.tip_subset_complement hyt hyR hxt) hxR
  obtain ⟨d | ⟨r', f, l⟩, hd⟩ := FF.bijective.2 (D true)
  · refine absurd hPs ?_
    rw [← show (d.1 : S) = P from (FF.coe_old d).symm.trans
      (congrArg (fun q : H'.Dart => (q.1 : S)) hd)]
    exact fun h => by linarith [(c.alpha_iff _ h).1 d.1.2.1, (c.beta_iff _ h).1 d.1.2.2]
  replace hd : FF.new (r', f, l) = D true := hd
  obtain ⟨rfl, rfl⟩ : f = true ∧ l = true := by
    by_contra h
    obtain ⟨d, hd'⟩ := FF.exists_sameFace_old_of_new ht ha r' f l
      (by revert h; cases f <;> cases l <;> simp)
    refine FF.dartRegion_old_ne_tip hf d r' ?_
    rw [htip r', ← hd]
    exact hd'.dartRegion_eq.symm
  have hq : ∀ x y : Bool, flipSide true (flipSide false (quad true (x == !true) (y == true))) =
      quad true (x == !false) (y == false) := by decide
  have hopp : D false = FF.new (r', false, false) := by
    have e : H'.flipDart true (H'.flipDart false (D true)) = D false := by
      exact Prod.ext rfl (hq sB sA)
    rw [← e, ← hd, FF.flipDart_false_new, FF.flipDart_true_new]
    rfl
  refine ⟨z, hzs, ⟨hzr, ?_, ?_⟩, ?_⟩
  · have := hz₂
    simp at this
    linarith
  · have := hz₁
    simp at this
    linarith
  · rw [← FF.dartRegion_new_side ht ha hta r', ← hopp]
    exact hzR

include FF in
/-- The region of the strip stays connected without the cut. -/
theorem isPreconnected_stripRegion_diff_cut (hf : c.IsFingered H')
    (ht : F.OnEdge false i u₁ v t) (ha : F.OnEdge true j u₂ v' a) (hta : ¬ F.SameFace t a) :
    IsPreconnected (H.regionSet c.stripRegion \ c.cut) := by
  have := ChartedSpace.locallyConnectedSpace E2 S
  have ho : IsOpen H.complement := F.isOpen_complement
  have ho' : IsOpen H'.complement := FF.frame.isOpen_complement
  obtain ⟨E, hEs, hEt, hEid, hEv⟩ := hf.exists_regionsHomeomorph ho ho'
  set U := H.complement \ c.cut
  set R' := dartRegion FF.frame.isTransverse (FF.old a)
  choose z hzW hzw hzR' using FF.exists_mem_outside hf ht ha hta
  have hsub : H'.regionSet R' ⊆ E.target := fun y hy => by
    refine hEt.symm ▸ ⟨regionSet_subset_complement R' hy, fun hyt => ?_⟩
    obtain ⟨w, hw, he⟩ := hf.regionSet_subset_tip ho ho' hy hyt (hzR' true)
    have hw' := (hzw true).2.2
    rw [← he, c.apply_symm] at hw'
    exact hw'.not_gt hw.1
  set P := E.symm '' H'.regionSet R'
  have hP : IsPreconnected P := by
    refine IsPreconnected.image ?_ _ (E.continuousOn_symm.mono hsub)
    rw [regionSet_eq_connectedComponentIn (hzR' true)]
    exact isPreconnected_connectedComponentIn
  have hPU : P ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    show _ ∈ U
    rw [← hEs]
    exact E.map_target (hsub hy)
  -- the two halves of the strip
  set Q : Bool → Set S := fun r => c.chart.symm '' {w | w 1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < sgn r * w 0}
  have hQU : ∀ r, Q r ⊆ U := by
    rintro r _ ⟨w, ⟨⟨h0, h1⟩, hr⟩, rfl⟩
    rw [c.mem_complement_diff_cut_iff (c.symm_mem_source w), c.apply_symm]
    exact ⟨h0.ne', h1.ne, fun h => by rw [h.1, mul_zero] at hr; exact hr.false⟩
  have hQ : ∀ r, IsPreconnected (Q r) := fun r => by
    refine IsPreconnected.image ?_ _ c.continuous_symm.continuousOn
    have h : Convex ℝ {w : E2 | w 1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < sgn r * w 0} :=
      ((convex_Ioo (0 : ℝ) 1).linear_preimage
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap).inter
        ((convex_Ioi (0 : ℝ)).linear_preimage
          (sgn r • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap))
    exact h.isPreconnected
  have hQP : ∀ r, E.symm (z r) ∈ P ∩ Q r := fun r => by
    refine ⟨mem_image_of_mem _ (hzR' r), ?_⟩
    set y := E.symm (z r)
    have hys : y ∈ E.source := E.map_target (hsub (hzR' r))
    have hEy : E y = z r := E.right_inv (hsub (hzR' r))
    have hyW : y ∈ c.chart.source := by
      by_contra hy
      exact hy (((hEid y hy).self_of_nhds hys).symm.trans hEy ▸ hzW r)
    have hyd : c.chart y ∈ fingerDomain := (c.mem_complement_diff_cut_iff hyW).1 (show y ∈ U by rwa [hEs] at hys)
    obtain ⟨w, hw, hlow, hhigh, hmid⟩ := hEv _ hyd
    rw [c.chart.left_inv hyW, hEy] at hw
    obtain rfl : c.chart (z r) = w := by rw [hw, c.apply_symm]
    obtain ⟨hr, hlt, hlt'⟩ := hzw r
    have h01 : c.chart y 1 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rcases lt_trichotomy (c.chart y 1) 0 with h | h | h
        exacts [absurd (hlow h).2 hlt.not_gt, absurd h hyd.1, h]
      · rcases lt_trichotomy (c.chart y 1) 1 with h | h | h
        exacts [h, absurd h hyd.2.1, absurd (hhigh h).1 hlt'.not_gt]
    refine ⟨c.chart y, ⟨h01, ?_⟩, c.chart.left_inv hyW⟩
    have := (hmid h01).2.2
    cases r <;> simp at hr ⊢ <;> nlinarith
  set C₀ := connectedComponentIn U (E.symm (z true))
  have hy₀ : E.symm (z true) ∈ U := hPU (hQP true).1
  have hQC : ∀ r, Q r ⊆ C₀ := fun r => subset_union_right.trans
    ((hP.union _ (hQP r).1 (hQP r).2 (hQ r)).subset_connectedComponentIn
      (Or.inl (hQP true).1) (union_subset hPU (hQU r)))
  have hRo : IsOpen (H.regionSet c.stripRegion) := by
    rw [regionSet_eq_connectedComponentIn (c.symm_mem_stripRegion (v := !₂[0, 1 / 2]) (by norm_num))]
    exact ho.connectedComponentIn
  have hUo : IsOpen U := hEs ▸ E.open_source
  have hsubC : H.regionSet c.stripRegion \ c.cut ⊆ C₀ := by
    rintro y ⟨hyR, hyc⟩
    have hyU : y ∈ U := ⟨regionSet_subset_complement _ hyR, hyc⟩
    set C := connectedComponentIn U y
    suffices ∃ r, (C ∩ Q r).Nonempty by
      obtain ⟨r, p, hp, hpQ⟩ := this
      show y ∈ connectedComponentIn U (E.symm (z true))
      rw [connectedComponentIn_eq (hQC r hpQ), ← connectedComponentIn_eq hp]
      exact mem_connectedComponentIn hyU
    by_contra! hno
    have hcl : closure C ∩ H.regionSet c.stripRegion ⊆ C := by
      rintro p ⟨hp, hpR⟩
      by_cases hpc : p ∈ c.cut
      · obtain ⟨w, hw, rfl⟩ := hpc
        have hN : c.chart.symm '' {w : E2 | w 1 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 (c.chart.symm w) :=
          (c.isOpenEmbedding_symm.isOpenMap _
            (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))).mem_nhds ⟨w, hw.2, rfl⟩
        obtain ⟨-, ⟨q, hq, rfl⟩, hqC⟩ := mem_closure_iff_nhds.1 hp _ hN
        have hq0 : q 0 ≠ 0 := fun h =>
          (connectedComponentIn_subset _ _ hqC).2 ⟨q, ⟨h, hq⟩, rfl⟩
        refine ((hno (decide (0 < q 0))).subset ⟨hqC, q, ⟨hq, ?_⟩, rfl⟩).elim
        rcases hq0.lt_or_gt with h | h
        · simp [h.not_gt, h]
        · simp [h]
      · have hpU : p ∈ U := ⟨regionSet_subset_complement _ hpR, hpc⟩
        obtain ⟨q, hqp, hqC⟩ := mem_closure_iff_nhds.1 hp _
          (hUo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpU))
        show p ∈ connectedComponentIn U y
        rw [connectedComponentIn_eq hqC, ← connectedComponentIn_eq hqp]
        exact mem_connectedComponentIn hpU
    have hall : H.regionSet c.stripRegion ⊆ C := by
      refine IsPreconnected.subset_of_closure_inter_subset ?_ hUo.connectedComponentIn
        ⟨y, hyR, mem_connectedComponentIn hyU⟩ hcl
      rw [regionSet_eq_connectedComponentIn hyR]
      exact isPreconnected_connectedComponentIn
    have hmid : c.chart.symm !₂[(0 : ℝ), 1 / 2] ∈ c.cut := ⟨_, by norm_num, rfl⟩
    exact (connectedComponentIn_subset _ _ (hall (c.cut_subset_stripRegion hmid))).2 hmid
  have hC₀R : C₀ ⊆ H.regionSet c.stripRegion := by
    obtain ⟨w, hw, he⟩ := (hQP true).2
    exact subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans sdiff_subset) (mem_connectedComponentIn hy₀)
      (he ▸ c.symm_mem_stripRegion hw.1)
  rw [show H.regionSet c.stripRegion \ c.cut = C₀ from Subset.antisymm hsubC fun y hy =>
    ⟨hC₀R hy, (connectedComponentIn_subset _ _ hy).2⟩]
  exact isPreconnected_connectedComponentIn

include FF in
/-- A region stays connected without the cut. -/
theorem isPreconnected_regionSet_diff_cut (hf : c.IsFingered H')
    (ht : F.OnEdge false i u₁ v t) (ha : F.OnEdge true j u₂ v' a) (hta : ¬ F.SameFace t a)
    (R : H.Region) : IsPreconnected (H.regionSet R \ c.cut) := by
  by_cases hR : R = c.stripRegion
  · exact hR ▸ FF.isPreconnected_stripRegion_diff_cut hf ht ha hta
  · rw [sdiff_eq_left.2 (Set.disjoint_left.2 fun w hw hwc =>
      hR (eq_of_mem_regionSet hw (c.cut_subset_stripRegion hwc)))]
    rcases (H.regionSet R).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · exact h ▸ isPreconnected_empty
    · rw [regionSet_eq_connectedComponentIn hz]
      exact isPreconnected_connectedComponentIn

include FF in
/-- A homeomorphism of the complements without cut and tip which moves only points of the chart
takes the region of a dart to that of the old dart in its place. -/
theorem mem_regionSet_old_iff (hf : c.IsFingered H') (ht : F.OnEdge false i u₁ v t)
    (ha : F.OnEdge true j u₂ v' a) (hta : ¬ F.SameFace t a) {E : OpenPartialHomeomorph S S}
    (hEs : E.source = H.complement \ c.cut) (hEt : E.target = H'.complement \ c.tip)
    (hEid : ∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, y ∈ E.source → E y = y) (d : H.Dart) :
    (∃ z ∈ E.source, E z = z ∧ z ∈ H.regionSet (dartRegion F.isTransverse d) ∧
      z ∈ H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d))) ∧
    ∀ y ∈ E.source, E y ∈ H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) ↔
      y ∈ H.regionSet (dartRegion F.isTransverse d) := by
  set R := dartRegion F.isTransverse d
  set R' := dartRegion FF.frame.isTransverse (FF.old d)
  have ho : IsOpen H.complement := F.isOpen_complement
  have ho' : IsOpen H'.complement := FF.frame.isOpen_complement
  have hp : (d.1 : S) ∉ c.chart.source := fun h => by
    linarith [(c.alpha_iff _ h).1 d.1.2.1, (c.beta_iff _ h).1 d.1.2.2]
  obtain ⟨z, ⟨hzR, hzR'⟩, hzid, hzc⟩ := ((FF.frequently_region d).and_eventually
    ((hEid _ hp).and (c.eventually_notMem_cut hp))).exists
  have hzs : z ∈ E.source := by rw [hEs]; exact ⟨regionSet_subset_complement R hzR, hzc⟩
  have hzE : E z = z := hzid hzs
  refine ⟨⟨z, hzs, hzE, hzR, hzR'⟩, fun y hys => ⟨fun hyR => ?_, fun hyR => ?_⟩⟩
  · have hzt : z ∉ c.tip := by
      have := E.map_source hzs
      rw [hEt, hzE] at this
      exact this.2
    have hsub : H'.regionSet R' ⊆ E.target := fun w hw => hEt.symm ▸
      ⟨regionSet_subset_complement R' hw, fun hwt =>
        hzt (hf.regionSet_subset_tip ho ho' hw hwt hzR')⟩
    have hcon : IsPreconnected (E.symm '' H'.regionSet R') := by
      refine IsPreconnected.image ?_ _ (E.continuousOn_symm.mono hsub)
      rw [regionSet_eq_connectedComponentIn hzR']
      exact isPreconnected_connectedComponentIn
    refine subset_regionSet_of_isPreconnected hcon ?_ ⟨z, hzR', ?_⟩ hzR ⟨E y, hyR, E.left_inv hys⟩
    · rintro _ ⟨w, hw, rfl⟩
      have := E.map_target (hsub hw)
      rw [hEs] at this
      exact this.1
    · conv_lhs => rw [← hzE]
      exact E.left_inv hzs
  · have hsub : H.regionSet R \ c.cut ⊆ E.source := fun w hw =>
      hEs.symm ▸ ⟨regionSet_subset_complement R hw.1, hw.2⟩
    refine subset_regionSet_of_isPreconnected
      ((FF.isPreconnected_regionSet_diff_cut hf ht ha hta R).image _ (E.continuousOn.mono hsub))
      ?_ ⟨z, ⟨hzR, hzc⟩, hzE⟩ hzR' ⟨y, ⟨hyR, ?_⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      have := E.map_source (hsub hw)
      rw [hEt] at this
      exact this.1
    · rw [hEs] at hys
      exact hys.2

/-- An old dart sees the base points which it saw. -/
theorem base_mem_regionSet_old_iff (hf : c.IsFingered H') (hw : ∀ l, H.base l ∈ H.complement)
    (ht : F.OnEdge false i u₁ v t) (ha : F.OnEdge true j u₂ v' a) (hta : ¬ F.SameFace t a)
    (d : H.Dart) (l : Fin k) :
    H'.base l ∈ H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) ↔
      H.base l ∈ H.regionSet (dartRegion F.isTransverse d) := by
  obtain ⟨E, hEs, hEt, hEid, -⟩ :=
    hf.exists_regionsHomeomorph F.isOpen_complement FF.frame.isOpen_complement
  have hbW : H.base l ∉ c.chart.source := c.base_notMem l
  have hbs : H.base l ∈ E.source := hEs.symm ▸ ⟨hw l, fun h => hbW (c.cut_subset_source h)⟩
  have hb : E (H.base l) = H.base l := (hEid _ hbW).self_of_nhds hbs
  have h := (FF.mem_regionSet_old_iff hf ht ha hta hEs hEt hEid d).2 _ hbs
  rw [show H'.base = H.base from hf.base_eq]
  rwa [hb] at h

/-- Two old darts are in one region if and only if they were. -/
theorem dartRegion_old_eq_iff (hf : c.IsFingered H') (ht : F.OnEdge false i u₁ v t)
    (ha : F.OnEdge true j u₂ v' a) (hta : ¬ F.SameFace t a) (d d' : H.Dart) :
    dartRegion FF.frame.isTransverse (FF.old d) = dartRegion FF.frame.isTransverse (FF.old d') ↔
      dartRegion F.isTransverse d = dartRegion F.isTransverse d' := by
  obtain ⟨E, hEs, hEt, hEid, -⟩ :=
    hf.exists_regionsHomeomorph F.isOpen_complement FF.frame.isOpen_complement
  obtain ⟨⟨z, hzs, hzE, hzR, hzR'⟩, -⟩ := FF.mem_regionSet_old_iff hf ht ha hta hEs hEt hEid d
  have h := (FF.mem_regionSet_old_iff hf ht ha hta hEs hEt hEid d').2 z hzs
  rw [hzE] at h
  exact ⟨fun he => eq_of_mem_regionSet hzR (h.1 (he ▸ hzR')),
    fun he => eq_of_mem_regionSet hzR' (h.2 (he ▸ hzR))⟩

end FingerFrame

end Canon.Floer.Heegaard.CurveSystem.FingerChart

end
