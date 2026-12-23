import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Inflection
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.FoldChart

/-!
# Two charts of one family of saddles

Two charts of one family of saddles have the same centres, and the same profile where it is above
the lower end of the box.  Where it is, the first time is an open interval around the centre lying
between the intervals of the first time, with ends moving continuously.  When both charts are
positive, over this interval they have the same points, so the same frames and
labels; so what is built from a positive chart over it does not depend on the chart.

## Main results

* `CobordismLow.Sites.exists_crossing_before`: levels before the maximum of a concave family.
* `CobordismLow.Sites.FoldChart.centre_eq`, `centrePoint_eq`, `profile_eq`.
* `CobordismLow.Sites.FoldChart.exists_lowerCrossing`, `exists_upperCrossing`,
  `exists_eq_Ioo`: levels of the profile.
* `CobordismLow.Sites.FoldChart.isBetween_of_lt_profile`.
* `CobordismLow.Sites.FoldChart.IsPositive.frameDet_pos`: positive charts are oriented everywhere.
* `CobordismLow.Sites.FoldChart.point_eq`, `frameCoord_eq`, `labelCoord_eq`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionTwo.Framed (labelType)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

/-- Where the derivative of each function of a family decreases, a level below the values at its
zeros is taken before them, at a point moving continuously with the parameter. -/
theorem exists_crossing_before {P : Type*} [TopologicalSpace P] {μ : ℝ × P → ℝ} (hμ : Continuous μ)
    (hd : ∀ s, Differentiable ℝ fun x ↦ μ (x, s))
    (hanti : ∀ s, StrictAnti (deriv fun x ↦ μ (x, s))) {c : P → ℝ} (hc : Continuous c)
    (hcrit : ∀ s, deriv (fun x ↦ μ (x, s)) (c s) = 0) {v : P → ℝ} (hv : Continuous v)
    (hlt : ∀ s, v s < μ (c s, s)) :
    ∃ e : P → ℝ, Continuous e ∧ ∀ s, e s < c s ∧ μ (e s, s) = v s ∧
      ∀ x ≤ c s, (v s < μ (x, s) ↔ e s < x) := by
  have hmono : ∀ s, StrictMonoOn (fun x ↦ μ (x, s)) (Iic (c s)) := fun s ↦
    strictMonoOn_of_deriv_pos (convex_Iic _) (hd s).continuous.continuousOn fun x hx ↦ by
      rw [interior_Iic] at hx
      exact hcrit s ▸ hanti s hx
  have hroot : ∀ s, ∃ e < c s, μ (e, s) = v s := fun s ↦ by
    set f := fun x ↦ μ (x, s)
    have hf : Continuous f := hμ.comp (Continuous.prodMk_left s)
    set δ := deriv f (c s - 1)
    have hδ : 0 < δ :=
      hcrit s ▸ hanti s (show c s - 1 < c s by linarith)
    set t := max ((f (c s - 1) - v s) / δ) 0
    have h := (convex_Iic (c s - 1)).mul_sub_le_image_sub_of_le_deriv hf.continuousOn
      (fun x _ ↦ (hd s x).differentiableWithinAt)
      (C := δ) (fun x hx ↦ (hanti s).antitone
        (mem_Iic.1 (interior_subset hx)))
      (c s - 1 - t) (mem_Iic.2 (sub_le_self _ (le_max_right _ _))) (c s - 1) (mem_Iic.2 le_rfl)
      (sub_le_self _ (le_max_right _ _))
    have ht : f (c s - 1) - v s ≤ δ * t := (div_le_iff₀' hδ).1 (le_max_left _ _)
    have hle : f (c s - 1 - t) ≤ v s := by
      rw [sub_sub_cancel] at h
      linarith
    obtain ⟨e, he, hev⟩ := intermediate_value_Ico
      (show c s - 1 - t ≤ c s by linarith [le_max_right ((f (c s - 1) - v s) / δ) 0])
      hf.continuousOn ⟨hle, hlt s⟩
    exact ⟨e, he.2, hev⟩
  choose e he hev using hroot
  have hiff : ∀ s, ∀ x ≤ c s, (v s < μ (x, s) ↔ e s < x) := fun s x hx ↦ by
    rw [← hev s]
    exact (hmono s).lt_iff_lt (a := e s) (b := x) (he s).le hx
  refine ⟨e, continuous_iff_continuousAt.2 fun s₀ ↦ tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩,
    fun s ↦ ⟨he s, hev s, hiff s⟩⟩
  · obtain ⟨y, hy, hy'⟩ := exists_between hl
    have h : μ (y, s₀) < v s₀ :=
      hev s₀ ▸ hmono s₀ (mem_Iic.2 (hy'.trans (he s₀)).le) (he s₀).le hy'
    filter_upwards [(hμ.comp
      (Continuous.prodMk_right y)).continuousAt.eventually_lt hv.continuousAt h,
      continuousAt_const.eventually_lt hc.continuousAt
      (hy'.trans (he s₀))] with s hs hs'
    exact hy.trans_le (not_lt.1 fun h' ↦ hs.not_gt ((hiff s y hs'.le).2 h'))
  · obtain ⟨y, hy', hy⟩ := exists_between (lt_min hu (he s₀))
    rw [lt_min_iff] at hy
    have h : v s₀ < μ (y, s₀) := (hiff s₀ y hy.2.le).2 hy'
    filter_upwards [hv.continuousAt.eventually_lt
      (hμ.comp (Continuous.prodMk_right y)).continuousAt h,
      continuousAt_const.eventually_lt hc.continuousAt hy.2] with s hs hs'
    exact ((hiff s y hs'.le).1 hs).trans hy.1

end CobordismLow.Sites

namespace CobordismLow.Sites.FoldChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C C' : FoldChart σ)
  {s : Canon.TopologicalSimplex a.len} {x : ℝ}

/-- Two charts have the same critical point in each member. -/
theorem centrePoint_eq (s : Canon.TopologicalSimplex a.len) :
    C'.centrePoint s = C.centrePoint s := by
  obtain ⟨u, hu, he⟩ := C.exists_point_eq (p := C'.centrePoint s) (C'.point_mem (C'.centre_mem s))
  have hs : (C'.centrePoint s).2 = s := C'.point_snd _
  rw [hs] at hu he
  have hc := C'.critical_centre s
  rw [← he] at hc
  obtain ⟨h₀, h₁⟩ := (C.critical_iff hu).1 hc
  rw [← he, centrePoint, show u = ![C.centre s, 0] from funext fun i ↦ by
    fin_cases i
    · exact h₀
    · exact h₁]

/-- Two charts have the same centres. -/
theorem centre_eq (s : Canon.TopologicalSimplex a.len) : C'.centre s = C.centre s := by
  rw [← (C'.time_centrePoint s).1, centrePoint_eq C C' s, (C.time_centrePoint s).1]

/-- Two charts have the same critical values. -/
theorem value₀_eq (s : Canon.TopologicalSimplex a.len) : C'.value₀ s = C.value₀ s := by
  rw [← (C'.time_centrePoint s).2, centrePoint_eq C C' s, (C.time_centrePoint s).2]

/-! ### Levels of the profile -/

/-- A level below the critical value is taken before the centre, at a point moving continuously
with the level and the parameter. -/
theorem exists_lowerCrossing {v : Canon.TopologicalSimplex a.len → ℝ} (hv : Continuous v)
    (hlt : ∀ s, v s < C.value₀ s) :
    ∃ e : Canon.TopologicalSimplex a.len → ℝ, Continuous e ∧ ∀ s, e s < C.centre s ∧
      C.profile (e s, s) = v s ∧
        ∀ x ≤ C.centre s, (v s < C.profile (x, s) ↔ e s < x) :=
  exists_crossing_before C.continuous_profile
    (fun s x ↦ (C.hasDerivAt_profile s x).differentiableAt) C.strictAnti_deriv
    C.continuous_centre C.deriv_centre hv hlt

/-- A level below the critical value is taken after the centre, at a point moving continuously
with the level and the parameter. -/
theorem exists_upperCrossing {v : Canon.TopologicalSimplex a.len → ℝ} (hv : Continuous v)
    (hlt : ∀ s, v s < C.value₀ s) :
    ∃ e : Canon.TopologicalSimplex a.len → ℝ, Continuous e ∧ ∀ s, C.centre s < e s ∧
      C.profile (e s, s) = v s ∧
        ∀ x, C.centre s ≤ x → (v s < C.profile (x, s) ↔ x < e s) := by
  obtain ⟨e, hec, he⟩ := exists_crossing_before (μ := fun z ↦ C.profile (-z.1, z.2))
    (c := fun s ↦ -C.centre s)
    (C.continuous_profile.comp (continuous_fst.neg.prodMk continuous_snd))
    (fun s x ↦ (C.hasDerivAt_profile s (-x)).differentiableAt.comp x differentiableAt_id.neg)
    (fun s x y hxy ↦ by
      simp only [deriv_comp_neg (f := fun x ↦ C.profile (x, s))]
      exact neg_lt_neg (C.strictAnti_deriv s (neg_lt_neg hxy)))
    C.continuous_centre.neg
    (fun s ↦ by simp [deriv_comp_neg (f := fun x ↦ C.profile (x, s)), C.deriv_centre s])
    hv fun s ↦ by simpa [value₀] using hlt s
  exact ⟨fun s ↦ -e s, hec.neg, fun s ↦ ⟨lt_neg.1 (he s).1, (he s).2.1, fun x hx ↦ by
    simpa [lt_neg] using (he s).2.2 (-x) (neg_le_neg hx)⟩⟩

/-- The first times at which the profile is above a level below the critical value form an
interval around the centre, whose ends move continuously. -/
theorem exists_eq_Ioo {v : Canon.TopologicalSimplex a.len → ℝ} (hv : Continuous v)
    (hlt : ∀ s, v s < C.value₀ s) :
    ∃ e₀ e₁ : Canon.TopologicalSimplex a.len → ℝ, Continuous e₀ ∧ Continuous e₁ ∧
      ∀ s, C.centre s ∈ Ioo (e₀ s) (e₁ s) ∧ C.profile (e₀ s, s) = v s ∧
        C.profile (e₁ s, s) = v s ∧ {x | v s < C.profile (x, s)} = Ioo (e₀ s) (e₁ s) := by
  obtain ⟨e₀, hc₀, h₀⟩ := C.exists_lowerCrossing hv hlt
  obtain ⟨e₁, hc₁, h₁⟩ := C.exists_upperCrossing hv hlt
  refine ⟨e₀, e₁, hc₀, hc₁, fun s ↦
    ⟨⟨(h₀ s).1, (h₁ s).1⟩, (h₀ s).2.1, (h₁ s).2.1, Set.ext fun x ↦ ?_⟩⟩
  rcases le_total x (C.centre s) with hx | hx
  · exact ((h₀ s).2.2 x hx).trans ⟨fun h ↦ ⟨h, hx.trans_lt (h₁ s).1⟩, And.left⟩
  · exact ((h₁ s).2.2 x hx).trans ⟨fun h ↦ ⟨(h₀ s).1.trans_le hx, h⟩, And.right⟩

/-- Where the profile is above the lower end of the box, the first time lies in the span and
between the intervals of the first time. -/
theorem isBetween_of_lt_profile (h : (σ.family.intervals 1).lo 0 s < C.profile (x, s)) :
    (![x, 0], s) ∈ C.dom ∧ IsBetween (σ.family.intervals 0) x s := by
  set I := σ.family.intervals 0
  have hc := C.centre_mem_box s
  have hb := C.isBetween_centre s
  have hfold : ∀ y, y ∈ Ioo (I.lo 0 s) (I.hi (Fin.last _) s) →
      (σ.family.intervals 1).lo 0 s < C.profile (y, s) →
        (![y, 0], s) ∈ C.dom ∧ IsBetween I y s := fun y hy hlt ↦ by
    have hmem : (![y, 0], s) ∈ C.dom := C.mem_dom_iff.2 fun r ↦ by
      fin_cases r
      · exact hy
      · exact ⟨by simpa using hlt,
          by simpa using (C.profile_le_centre s y).trans_lt hc.2.2⟩
    have hns := (fold_not_surjects_iff one_ne_zero C.isPatch C.smooth
      (fun q hq ↦ ⟨(C.times q hq).1, by rw [(C.times q hq).2, one_mul]⟩) hmem).2 rfl
    have := isBetween_of_not_surjects (i := 0) (C.point_mem hmem) le_rfl hns
    rw [C.point_snd, C.point_time, (C.times _ hmem).1] at this
    exact ⟨hmem, this⟩
  obtain ⟨hlo, hhi⟩ := hb.mem_Ioo_iff.1 hc.1
  rw [hb.slot_eq_zero_iff] at hlo
  rw [slot_eq_one_iff] at hhi
  refine hfold x ⟨not_le.1 fun hle ↦ ?_, not_le.1 fun hle ↦ ?_⟩ h
  · obtain ⟨y, hy₀, hy₁⟩ := exists_between (I.lo_lt_hi 0 s)
    have hyc : y < C.centre s := hy₁.trans hlo
    have := C.strictMonoOn_profile s |>.monotoneOn ((hle.trans hy₀.le).trans hyc.le)
      (mem_Iic.2 hyc.le) (hle.trans hy₀.le)
    exact (hfold y ⟨hy₀, hyc.trans hc.1.2⟩ (h.trans_le this)).2 0 ⟨hy₀.le, hy₁.le⟩
  · obtain ⟨y, hy₀, hy₁⟩ := exists_between (I.lo_lt_hi (Fin.last _) s)
    have hyc : C.centre s < y := hhi.trans hy₀
    have := C.strictAntiOn_profile s |>.antitoneOn (mem_Ici.2 hyc.le)
      (hyc.le.trans (hy₁.le.trans hle)) (hy₁.le.trans hle)
    exact (hfold y ⟨hc.1.1.trans hyc, hy₁⟩ (h.trans_le this)).2 _ ⟨hy₀.le, hy₁.le⟩

/-- Above the lower end of the box two charts have the same profile, with all its derivatives,
and the same points of the fold. -/
theorem profile_eq (h : (σ.family.intervals 1).lo 0 s < C.profile (x, s)) :
    (σ.family.intervals 1).lo 0 s < C'.profile (x, s) ∧
      C'.point (![x, 0], s) = C.point (![x, 0], s) ∧
        ∀ j, iteratedDeriv j (fun X ↦ C'.profile (X, s)) x =
          iteratedDeriv j (fun X ↦ C.profile (X, s)) x := by
  obtain ⟨⟨-, hp⟩, hd⟩ := fold_congr one_ne_zero C.isPatch C.smooth
    (fun q hq ↦ ⟨(C.times q hq).1, by rw [(C.times q hq).2, one_mul]⟩) one_ne_zero C'.isPatch
    C'.smooth (fun q hq ↦ ⟨(C'.times q hq).1, by rw [(C'.times q hq).2, one_mul]⟩)
    (C.isBetween_of_lt_profile h).1
  refine ⟨?_, hp, hd⟩
  have := hd 0
  simp only [iteratedDeriv_zero] at this
  rwa [this]

/-! ### Positive charts -/

/-- A positive chart is oriented by the frames everywhere. -/
theorem IsPositive.frameDet_pos {C : FoldChart σ} (hC : C.IsPositive)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ C.dom) :
    0 < frameDet (C.frameCoord q) := by
  obtain ⟨u, s⟩ := q
  have := contractibleSpace_foldBox (σ := σ.family) (Or.inl rfl) C.smooth (s := s)
    (fun x _ hx ↦ (C.eq_centre hx).symm ▸ (C.centre_mem_box s).2)
    ⟨C.centre s, C.centre_mem_box s⟩
  have hdom : ∀ v, v ∈ foldBox σ.family 1 C.profile s ↔ (v, s) ∈ C.dom := fun v ↦
    (C.mem_dom_iff (q := (v, s))).symm
  have hc : Continuous fun v : foldBox σ.family 1 C.profile s ↦
      frameDet (C.frameCoord (v.1, s)) := by
    have := C.continuousOn_frameCoord.comp_continuous
      (f := fun v : foldBox σ.family 1 C.profile s ↦ (v.1, s)) (by fun_prop)
      fun v ↦ (hdom v.1).1 v.2
    unfold frameDet
    fun_prop
  by_contra! hle
  obtain ⟨r, hr⟩ := intermediate_value_univ (⟨u, (hdom u).2 hq⟩ : foldBox σ.family 1 C.profile s)
    ⟨_, (hdom _).2 (C.centre_mem s)⟩ hc (show (0 : ℝ) ∈ _ from ⟨hle, (hC s).le⟩)
  exact frameDet_ne_zero (C.linearIndependent_frameCoord ((hdom r.1).1 r.2)) hr

/-- Two positive charts have the same points over the interval where the profile is above the
lower end of the box. -/
theorem point_eq (hC : C.IsPositive) (hC' : C'.IsPositive)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ C.dom)
    (h : (σ.family.intervals 1).lo 0 q.2 < C.profile (q.1 0, q.2)) :
    q ∈ C'.dom ∧ C'.point q = C.point q := by
  obtain ⟨u, s⟩ := q
  set S := {v : Fin 2 → ℝ | (σ.family.intervals 1).lo 0 s < C.profile (v 0, s) ∧ (v, s) ∈ C.dom}
  have hS : IsOpen S := (isOpen_lt continuous_const
    (C.continuous_profile.comp ((continuous_apply 0).prodMk continuous_const))).inter
      (C.isPatch.isOpen.preimage (Continuous.prodMk_left s))
  have hμ : ∀ v ∈ S, C'.profile (v 0, s) = C.profile (v 0, s) := fun v hv ↦ by
    simpa using (C.profile_eq C' hv.1).2.2 0
  have hdom : ∀ v ∈ S, ∀ w : Fin 2 → ℝ, w 0 = v 0 → w 1 ^ 2 = v 1 ^ 2 → (w, s) ∈ C'.dom :=
    fun v hv w hw₀ hw₁ ↦ C'.mem_dom_iff.2 fun r ↦ by
      have hbox := C.mem_dom_iff.1 hv.2
      fin_cases r
      · simpa [hw₀] using hbox 0
      · simpa [hw₀, hw₁, hμ v hv] using hbox 1
  exact ⟨hdom u ⟨h, hq⟩ u rfl rfl, C.isPatch.point_eq_of_oriented C'.isPatch one_ne_zero
    (fun q hq ↦ ⟨(C.times q hq).1, by rw [(C.times q hq).2, one_mul]⟩)
    (fun q hq ↦ ⟨(C'.times q hq).1, by rw [(C'.times q hq).2, one_mul]⟩) hS
    (fun v hv ↦ ⟨hv.2, hdom v hv v rfl rfl, hdom v hv _ (by simp [reflectEquiv_apply])
      (by simp [reflectEquiv_apply]), hμ v hv⟩) frameDet frameDet_reflect
    (fun v hv ↦ hC.frameDet_pos hv.2)
    (fun v hv ↦ hC'.frameDet_pos (hdom v hv _ (by simp [reflectEquiv_apply])
      (by simp [reflectEquiv_apply]))) u ⟨h, hq⟩⟩

/-- Two positive charts read frames and labels equally there. -/
theorem frameCoord_eq_and_labelCoord_eq (hC : C.IsPositive) (hC' : C'.IsPositive)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ C.dom)
    (h : (σ.family.intervals 1).lo 0 q.2 < C.profile (q.1 0, q.2)) :
    C'.frameCoord q = C.frameCoord q ∧ C'.labelCoord q = C.labelCoord q := by
  obtain ⟨u, s⟩ := q
  refine C.isPatch.coordinateFrame_eq_of_eventually C'.isPatch (ContinuousLinearEquiv.refl ℝ _) hq
    (C.point_eq C' hC hC' hq h).1 ?_
  have ho : IsOpen {v : Fin 2 → ℝ | (σ.family.intervals 1).lo 0 s < C.profile (v 0, s)} :=
    isOpen_lt continuous_const
      (C.continuous_profile.comp ((continuous_apply 0).prodMk continuous_const))
  filter_upwards [ho.mem_nhds h,
    (C.isPatch.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hq] with v hv hv'
  exact (C.point_eq C' hC hC' (q := (v, s)) hv' hv).2

/-- Two positive charts read frames equally there. -/
theorem frameCoord_eq (hC : C.IsPositive) (hC' : C'.IsPositive)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ C.dom)
    (h : (σ.family.intervals 1).lo 0 q.2 < C.profile (q.1 0, q.2)) :
    C'.frameCoord q = C.frameCoord q :=
  (C.frameCoord_eq_and_labelCoord_eq C' hC hC' hq h).1

/-- Two positive charts read labels equally there. -/
theorem labelCoord_eq (hC : C.IsPositive) (hC' : C'.IsPositive)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ C.dom)
    (h : (σ.family.intervals 1).lo 0 q.2 < C.profile (q.1 0, q.2)) :
    C'.labelCoord q = C.labelCoord q :=
  (C.frameCoord_eq_and_labelCoord_eq C' hC hC' hq h).2

/-- Two positive charts have the same frame at the centre. -/
theorem centreFrame_eq (hC : C.IsPositive) (hC' : C'.IsPositive)
    (s : Canon.TopologicalSimplex a.len) : C'.centreFrame s = C.centreFrame s := by
  simp only [centreFrame, centre_eq C C' s]
  exact C.frameCoord_eq C' hC hC' (C.centre_mem s) (by
    simpa [value₀] using (C.centre_mem_box s).2.1)

end CobordismLow.Sites.FoldChart
