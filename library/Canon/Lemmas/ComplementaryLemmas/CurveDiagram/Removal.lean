/-
The components of a curve diagram from which a small loop is removed.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Crossings
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Following
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Skein.Bracelet.Basic

/-!
# Removing a small loop from a curve diagram

Let the curve diagram `D'` be obtained from `D` when a small loop inside a disc is removed, as in
the skein reductions (U) and (P) of D. Thurston, *Positive basis for surface skein algebras*. Then
the small loop is a component of `D` without crossings, the other components of `D` are those of
`D'`, and the two diagrams have the same crossings.

* `ComplementaryLemmas.CurveBranches.isOpen_disc` : the interior of an embedded disc is open.
* `ComplementaryLemmas.CurveBranches.exists_removal`.
* `ComplementaryLemmas.CurveBranches.cross_eq_of_removal`.
-/

open Set Topology Filter CurveDiagram

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

include I in
/-- The image of an open part of the open unit disc under an embedding of the closed disc in a
surface is open. -/
theorem isOpen_image_disc {e : Metric.closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e) {O : Set ℂ}
    (hO : IsOpen O) : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ O}) := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  let g : Metric.ball (0 : ℂ) 1 → S := fun z ↦ e ⟨z, Metric.ball_subset_closedBall z.2⟩
  have hg : Continuous g := he.continuous.comp (by fun_prop)
  have hinj : Function.Injective g := fun z w h ↦
    Subtype.ext (congrArg (fun u : Metric.closedBall (0 : ℂ) 1 ↦ (u : ℂ)) (he.injective h))
  have hopen : IsOpenMap g := by
    refine Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ) (F := E) (ι := I)
      (by rw [hfin, Complex.finrank_real_complex]) I.continuous I.injective (fun p ↦ ?_)
      (fun q ↦ ⟨chartAt H q, mem_chart_source H q⟩) hg hinj
    exact ⟨(Metric.isOpen_ball.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _, by simp⟩
  have h1 : e '' {z | ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ O} = g '' (Subtype.val ⁻¹' O) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_ball_zero_iff.2 hz.1⟩, hz.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, Metric.ball_subset_closedBall z.2⟩, ⟨mem_ball_zero_iff.1 z.2, hz⟩, rfl⟩
  rw [h1]
  exact hopen _ (hO.preimage continuous_subtype_val)

/-- The small circle in an embedded disc. -/
def smallCircle (e : Metric.closedBall (0 : ℂ) 1 → S) : Set S :=
  e '' {z | ↑z ∈ circlePicture}

/-- A parametrization of the small circle, by the circle through a point of it. -/
noncomputable def circleParam (e : Metric.closedBall (0 : ℂ) 1 → S) {w : ℂ} (hw : ‖w‖ = 2⁻¹)
    (t : ℝ) : S :=
  e ⟨w * pos (.inr () : Unit ⊕ Unit) t, by
    have : ‖pos (.inr () : Unit ⊕ Unit) t‖ = 1 := by
      change ‖Complex.exp _‖ = 1
      rw [Complex.norm_exp]
      simp
    rw [mem_closedBall_zero_iff, norm_mul, hw, this]
    norm_num⟩

theorem norm_pos_inr (t : ℝ) : ‖pos (.inr () : Unit ⊕ Unit) t‖ = 1 := by
  change ‖Complex.exp _‖ = 1
  rw [Complex.norm_exp]
  simp

theorem continuous_circleParam {e : Metric.closedBall (0 : ℂ) 1 → S} (he : Continuous e) {w : ℂ}
    (hw : ‖w‖ = 2⁻¹) : Continuous (circleParam e hw) :=
  he.comp ((continuous_const.mul (continuous_pos _)).subtype_mk _)

omit [TopologicalSpace S] in
theorem circleParam_mem {e : Metric.closedBall (0 : ℂ) 1 → S} {w : ℂ} (hw : ‖w‖ = 2⁻¹) (t : ℝ) :
    circleParam e hw t ∈ smallCircle e := by
  refine mem_image_of_mem e ?_
  change ‖w * _‖ = 2⁻¹
  rw [norm_mul, hw, norm_pos_inr, mul_one]

omit [TopologicalSpace S] in
/-- A point of the small circle is on the parametrization, at a small parameter if the point is on
the same side as `w`. -/
theorem exists_circleParam_eq {e : Metric.closedBall (0 : ℂ) 1 → S} {w : ℂ} (hw : ‖w‖ = 2⁻¹)
    {z : Metric.closedBall (0 : ℂ) 1} (hz : ↑z ∈ circlePicture) :
    ∃ t : ℝ, circleParam e hw t = e z ∧
      (0 < ((z : ℂ) / w).re → t ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) := by
  have hz' : ‖(z : ℂ)‖ = 2⁻¹ := hz
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    norm_num at hw
  have hu : ‖(z : ℂ) / w‖ = 1 := by rw [norm_div, hz', hw]; norm_num
  refine ⟨((z : ℂ) / w).arg / (2 * Real.pi), ?_, fun h ↦ ?_⟩
  · refine congrArg e (Subtype.ext ?_)
    change w * Complex.exp (2 * Real.pi * Complex.I *
      ((((z : ℂ) / w).arg / (2 * Real.pi) : ℝ) : ℂ)) = z
    have h1 : 2 * Real.pi * Complex.I * ((((z : ℂ) / w).arg / (2 * Real.pi) : ℝ) : ℂ) =
        ((z : ℂ) / w).arg * Complex.I := by
      push_cast
      field_simp
    have h2 := Complex.norm_mul_exp_arg_mul_I ((z : ℂ) / w)
    rw [hu, Complex.ofReal_one, one_mul] at h2
    rw [h1, h2]
    field_simp
  · have h1 : |((z : ℂ) / w).arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 h.le
    have hpi := Real.pi_pos
    rw [abs_le] at h1
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith [h1.1]
    · rw [div_le_iff₀ (by positivity)]
      linarith [h1.2]

theorem isPreconnected_smallCircle {e : Metric.closedBall (0 : ℂ) 1 → S} (he : Continuous e) :
    IsPreconnected (smallCircle e) := by
  have hw : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
  have h1 : smallCircle e = range (circleParam e hw) := by
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, ht, -⟩ := exists_circleParam_eq (e := e) hw hz
      exact ⟨t, ht⟩
    · rintro _ ⟨t, rfl⟩
      exact circleParam_mem hw t
  rw [h1]
  exact isPreconnected_range (continuous_circleParam he hw)

theorem isClosed_smallCircle [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S}
    (he : Continuous e) : IsClosed (smallCircle e) := by
  have h1 : IsClosed {z : Metric.closedBall (0 : ℂ) 1 | ↑z ∈ circlePicture} :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  exact (h1.isCompact.image he).isClosed

/-- The diagram shows a small loop in the disc, without a mark on the loop. -/
theorem support_inter_disc {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.IsPictureIn e Q circlePicture) :
    D.support ∩ e '' {z | ‖(z : ℂ)‖ < 1} = smallCircle e := by
  rw [h.2.2]
  congr 1
  ext z
  refine ⟨fun h ↦ h.2, fun hz ↦ ⟨?_, hz⟩⟩
  have hz' : ‖(z : ℂ)‖ = 2⁻¹ := hz
  rw [hz']
  norm_num

theorem notMem_marks_smallCircle {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.IsPictureIn e Q circlePicture) (hQ : Disjoint Q circlePicture) {x : S}
    (hx : x ∈ smallCircle e) : x ∉ (P : Set S) := by
  obtain ⟨z, hz, rfl⟩ := hx
  intro hP
  have h1 : e z ∈ ↑P ∩ range e := ⟨hP, mem_range_self z⟩
  rw [h.2.1] at h1
  obtain ⟨w, hw, hwz⟩ := h1
  rw [h.1.injective hwz] at hw
  exact disjoint_left.1 hQ hw hz

/-- There is no crossing on a small loop. -/
theorem notMem_cross_of_mem_smallCircle [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S}
    {Q : Set ℂ} (h : D.IsPictureIn e Q circlePicture) (hQ : Disjoint Q circlePicture) {x : S}
    (hx : x ∈ smallCircle e) : x ∉ D.cross := by
  rw [mem_cross_iff_hasBranches D (notMem_marks_smallCircle h hQ hx)]
  obtain ⟨w, hw, rfl⟩ := hx
  have hw' : ‖(w : ℂ)‖ = 2⁻¹ := hw
  have hw0 : (w : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw'
    norm_num at hw'
  let g : ℝ → S := fun t ↦ circleParam e hw' (t / 4)
  have hg0 : g 0 = e w := by
    refine congrArg e (Subtype.ext ?_)
    change (w : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((0 / 4 : ℝ) : ℂ)) = w
    simp
  have hU : e '' {z | ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ {u : ℂ | 0 < (u / w).re}} ∈ 𝓝 (g 0) := by
    rw [hg0]
    refine (isOpen_image_disc (I := I) h.1 ?_).mem_nhds ⟨w, ⟨?_, ?_⟩, rfl⟩
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const _))
    · rw [hw']; norm_num
    · change 0 < ((w : ℂ) / w).re
      rw [div_self hw0]
      norm_num
  rw [← hg0]
  refine not_hasBranches_three
    ((continuous_circleParam h.1.continuous hw').comp (continuous_id.div_const 4)).continuousOn
    (fun s hs t ht hst ↦ ?_) hU fun y hy _ ↦ ?_
  · have h1 := congrArg (fun u : Metric.closedBall (0 : ℂ) 1 ↦ (u : ℂ)) (h.1.injective hst)
    have h2 : pos (.inr () : Unit ⊕ Unit) (s / 4) = pos (.inr () : Unit ⊕ Unit) (t / 4) :=
      mul_left_cancel₀ hw0 h1
    have h3 := eq_of_pos_eq _ h2 (by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
    linarith
  · obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hy
    constructor
    · intro hz
      have h1 : e z ∈ smallCircle e := by
        rw [← support_inter_disc h]
        exact ⟨hz, mem_image_of_mem e hz1⟩
      obtain ⟨z', hz', hzz⟩ := h1
      rw [h.1.injective hzz] at hz'
      obtain ⟨t, ht, hts⟩ := exists_circleParam_eq (e := e) hw' hz'
      have hts := hts hz2
      refine ⟨4 * t, ⟨by linarith [hts.1], by linarith [hts.2]⟩, ?_⟩
      change circleParam e hw' (4 * t / 4) = e z
      rw [mul_div_cancel_left₀ t (by norm_num), ht]
    · rintro ⟨t, -, ht⟩
      have h1 : g t ∈ smallCircle e := circleParam_mem hw' _
      rw [ht, ← support_inter_disc h] at h1
      exact h1.1

/-- The image of a component is the closure of the set of its inner points. -/
theorem image_dom_eq_closure [T2Space S] (D : CurveDiagram I S P) (c : Fin D.nA ⊕ Fin D.nL) :
    D.path c '' dom c = closure (D.path c '' innerDom c) := by
  have hcont := continuousOn_path D c
  rcases c with i | j
  · have h1 : IsClosed (D.path (.inl i) '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn hcont).isClosed
    refine subset_antisymm ?_ (closure_minimal (image_mono (innerDom_subset_dom _)) h1)
    have h2 : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    change D.path (.inl i) '' Icc 0 1 ⊆ _
    rw [← h2]
    refine ContinuousOn.image_closure ?_
    rw [h2]
    exact hcont
  · have h1 : D.path (.inr j) '' univ = D.path (.inr j) '' Icc 0 1 := by
      refine subset_antisymm ?_ (image_mono (subset_univ _))
      rintro _ ⟨s, -, rfl⟩
      exact ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, path_rep D (.inr j) s⟩
    have h2 : IsClosed (D.path (.inr j) '' univ) := by
      rw [h1]
      exact (isCompact_Icc.image_of_continuousOn (hcont.mono (subset_univ _))).isClosed
    exact h2.closure_eq.symm

/-- An unmarked point of a component is an inner point. -/
theorem mem_innerDom_of_notMem (D : CurveDiagram I S P) {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ}
    (hs : s ∈ dom c) (hP : D.path c s ∉ (P : Set S)) : s ∈ innerDom c := by
  rcases c with i | j
  · refine ⟨lt_of_le_of_ne hs.1 fun h ↦ hP ?_, lt_of_le_of_ne hs.2 fun h ↦ hP ?_⟩
    · rw [← h]; exact (D.end_mem i).1
    · rw [h]; exact (D.end_mem i).2
  · exact mem_univ _

/-- **The components after the removal of a small loop.** Let `D'` be `D` with the small loop in
the disc `e` removed. Then the components of `D'` are the components of `D`, with the same images,
except one more component of `D`, whose image is the small loop. -/
theorem exists_removal [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.Replaces e Q circlePicture ∅ D') (hQ : Disjoint Q circlePicture) :
    ∃ (f : Fin D'.nA ⊕ Fin D'.nL → Fin D.nA ⊕ Fin D.nL) (c₀ : Fin D.nA ⊕ Fin D.nL),
      Function.Injective f ∧ (∀ c, D.path (f c) '' dom (f c) = D'.path c '' dom c) ∧
        (∀ c, c ≠ c₀ ↔ c ∈ range f) ∧ D.path c₀ '' dom c₀ = smallCircle e := by
  obtain ⟨hD, hD', hout⟩ := h
  have hV : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) := by
    simpa using isOpen_image_disc (I := I) hD.1 isOpen_univ
  set V := e '' {z | ‖(z : ℂ)‖ < 1}
  have hDV : D.support ∩ V = smallCircle e := support_inter_disc hD
  have hD'V : ∀ y ∈ D'.support, y ∉ V := by
    intro y hy hyV
    have h1 : y ∈ D'.support ∩ V := ⟨hy, hyV⟩
    rw [hD'.2.2] at h1
    obtain ⟨z, hz, -⟩ := h1
    exact hz.2
  have hC := isClosed_smallCircle hD.1.continuous
  have hP : IsClosed (P : Set S) := P.finite_toSet.isClosed
  have hCV : smallCircle e ⊆ V := hDV ▸ inter_subset_right
  have hCD : smallCircle e ⊆ D.support := hDV ▸ inter_subset_left
  -- the two diagrams agree near unmarked points away from the loop
  have hsub : ∀ c, ∀ s ∈ innerDom c, ∀ᶠ y in 𝓝 (D'.path c s), y ∈ D'.support → y ∈ D.support := by
    intro c s hs
    filter_upwards [hP.isOpen_compl.mem_nhds (notMem_marks D' hs)] with y hyP hy
    have h1 : y ∈ D'.support \ (V ∪ ↑P) := ⟨hy, fun h ↦ h.elim (hD'V y hy) hyP⟩
    rw [← hout] at h1
    exact h1.1
  have hsub' : ∀ c, ∀ s ∈ innerDom c, D.path c s ∉ smallCircle e →
      ∀ᶠ y in 𝓝 (D.path c s), y ∈ D.support → y ∈ D'.support := by
    intro c s hs hsC
    filter_upwards [hP.isOpen_compl.mem_nhds (notMem_marks D hs), hC.isOpen_compl.mem_nhds hsC]
      with y hyP hyC hy
    have h1 : y ∈ D.support \ (V ∪ ↑P) :=
      ⟨hy, fun h ↦ h.elim (fun hyV ↦ hyC (hDV ▸ ⟨hy, hyV⟩)) hyP⟩
    rw [hout] at h1
    exact h1.1
  have himage : ∀ (D : CurveDiagram I S P) (c : Fin D.nA ⊕ Fin D.nL),
      D.path c '' innerDom c ⊆ D.support := by
    rintro D c _ ⟨s, hs, rfl⟩
    exact mem_iUnion.2 ⟨c, s, innerDom_subset_dom c hs, rfl⟩
  -- a component of `D` lies on the loop or away from the disc
  have hdich : ∀ c, D.path c '' innerDom c ⊆ smallCircle e ∨
      ∀ y ∈ D.path c '' innerDom c, y ∉ smallCircle e := by
    intro c
    have hpre : IsPreconnected (D.path c '' innerDom c) :=
      (isPreconnected_innerDom c).image _ fun s hs ↦ (continuousAt_path D hs).continuousWithinAt
    have h0 : D.path c '' innerDom c ⊆ V ∨ D.path c '' innerDom c ⊆ (smallCircle e)ᶜ := by
      refine isPreconnected_iff_subset_of_disjoint.1 hpre V (smallCircle e)ᶜ hV hC.isOpen_compl
        (fun y hy ↦ ?_) (eq_empty_of_forall_notMem fun y hy ↦ hy.2.2 ?_)
      · by_cases hyC : y ∈ smallCircle e
        · exact Or.inl (hCV hyC)
        · exact Or.inr hyC
      · rw [← hDV]
        exact ⟨himage D c hy.1, hy.2.1⟩
    exact h0.imp (fun h1 y hy ↦ hDV ▸ ⟨himage D c hy, h1 hy⟩) fun h1 y hy ↦ h1 hy
  have hhalf : ∀ (D : CurveDiagram I S P) (c : Fin D.nA ⊕ Fin D.nL), (1 / 2 : ℝ) ∈ innerDom c := by
    rintro D (i | j)
    · exact ⟨by norm_num, by norm_num⟩
    · exact mem_univ _
  -- a component away from the loop is a component of `D'`
  have haway : ∀ d, (∀ y ∈ D.path d '' innerDom d, y ∉ smallCircle e) →
      ∃ c, D.path d '' innerDom d = D'.path c '' innerDom c := by
    intro d hd
    obtain ⟨c, hc⟩ := exists_component_of_subset D' D d fun s hs ↦
      hsub' d s hs (hd _ (mem_image_of_mem _ hs))
    obtain ⟨d', hd'⟩ := exists_component_of_subset D D' c (hsub c)
    have := component_eq_of_subset D (hc.trans hd')
    subst this
    exact ⟨c, hc.antisymm hd'⟩
  have hback : ∀ c, ∃ d, D.path d '' innerDom d = D'.path c '' innerDom c := by
    intro c
    obtain ⟨d, hd⟩ := exists_component_of_subset D D' c (hsub c)
    have hd1 : ∀ y ∈ D.path d '' innerDom d, y ∉ smallCircle e := by
      refine (hdich d).resolve_left fun h1 ↦ ?_
      have h2 : D'.path c (1 / 2) ∈ D'.path c '' innerDom c := mem_image_of_mem _ (hhalf D' c)
      exact hD'V _ (himage D' c h2) (hCV (h1 (hd h2)))
    obtain ⟨c', hc'⟩ := haway d hd1
    have := component_eq_of_subset D' (hc' ▸ hd)
    subst this
    exact ⟨d, hc'⟩
  choose f hf using hback
  -- the component on the loop
  have hne : (smallCircle e).Nonempty := ⟨_, circleParam_mem (w := 2⁻¹) (by norm_num) 0⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hon : ∀ x ∈ smallCircle e, ∃ c, x ∈ D.path c '' innerDom c ∧
      D.path c '' innerDom c ⊆ smallCircle e := by
    intro x hx
    obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 (hCD hx)
    have hs' := mem_innerDom_of_notMem D hs (notMem_marks_smallCircle hD hQ hx)
    exact ⟨c, ⟨s, hs', rfl⟩, (hdich c).resolve_right fun h1 ↦ h1 _ ⟨s, hs', rfl⟩ hx⟩
  have hclosed : ∀ c, D.path c '' innerDom c ⊆ smallCircle e →
      D.path c '' innerDom c = D.path c '' dom c := by
    intro c hc
    refine subset_antisymm (image_mono (innerDom_subset_dom c)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 : D.path c s ∈ smallCircle e := by
      have h2 : D.path c s ∈ closure (D.path c '' innerDom c) := by
        rw [← image_dom_eq_closure]
        exact ⟨s, hs, rfl⟩
      exact closure_minimal hc hC h2
    exact ⟨s, mem_innerDom_of_notMem D hs (notMem_marks_smallCircle hD hQ h1), rfl⟩
  obtain ⟨c₀, hc₀, hc₀C⟩ := hon x₀ hx₀
  have hone : ∀ c, D.path c '' innerDom c ⊆ smallCircle e →
      ∀ y ∈ D.path c '' innerDom c, y ∈ D.path c₀ '' innerDom c₀ → c = c₀ := by
    intro c hc y hy hy0
    by_contra hcc
    exact notMem_cross_of_mem_smallCircle hD hQ (hc hy) (mem_cross_of_mem_components D hcc hy hy0)
  have hcl : ∀ c, D.path c '' innerDom c ⊆ smallCircle e → IsClosed (D.path c '' innerDom c) := by
    intro c hc
    rw [hclosed c hc, image_dom_eq_closure]
    exact isClosed_closure
  have hwhole : smallCircle e ⊆ D.path c₀ '' innerDom c₀ := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_smallCircle hD.1.continuous) (D.path c₀ '' innerDom c₀)
      (⋃ c ∈ {c | D.path c '' innerDom c ⊆ smallCircle e ∧ c ≠ c₀}, D.path c '' innerDom c)
      (hcl c₀ hc₀C) ((toFinite _).isClosed_biUnion fun c hc ↦ hcl c hc.1) (fun x hx ↦ ?_)
      ?_).resolve_right fun h1 ↦ ?_
    · obtain ⟨c, hc, hcC⟩ := hon x hx
      by_cases hcc : c = c₀
      · exact Or.inl (hcc ▸ hc)
      · exact Or.inr (mem_biUnion (show c ∈ {c | _ ∧ _} from ⟨hcC, hcc⟩) hc)
    · refine eq_empty_of_forall_notMem ?_
      rintro x ⟨-, h1, h2⟩
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 h2
      exact hc.2 (hone c hc.1 x hxc h1)
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (h1 hx₀)
      exact hc.2 (hone c hc.1 x₀ hxc hc₀)
  refine ⟨f, c₀, fun c d hcd ↦ ?_, fun c ↦ ?_, fun c ↦ ⟨fun hc ↦ ?_, ?_⟩, ?_⟩
  · exact component_eq_of_subset D' (((hf c).symm.trans (hcd ▸ rfl)).trans (hf d)).subset
  · rw [image_dom_eq_closure, image_dom_eq_closure, hf]
  · have h1 : ∀ y ∈ D.path c '' innerDom c, y ∉ smallCircle e := by
      refine (hdich c).resolve_left fun h1 ↦ hc ?_
      have h2 : D.path c (1 / 2) ∈ D.path c '' innerDom c := mem_image_of_mem _ (hhalf D c)
      exact hone c h1 _ h2 (hwhole (h1 h2))
    obtain ⟨c', hc'⟩ := haway c h1
    exact ⟨c', component_eq_of_subset D ((hf c').trans hc'.symm).subset⟩
  · rintro ⟨c', rfl⟩ hcc
    have h2 : D'.path c' (1 / 2) ∈ D'.path c' '' innerDom c' := mem_image_of_mem _ (hhalf D' c')
    refine hD'V _ (himage D' c' h2) (hCV (hc₀C ?_))
    rw [← hcc, hf]
    exact h2
  · rw [← hclosed c₀ hc₀C]
    exact hc₀C.antisymm hwhole

/-- The removal of a small loop does not change the crossings. -/
theorem cross_eq_of_removal [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.Replaces e Q circlePicture ∅ D') (hQ : Disjoint Q circlePicture) :
    D'.cross = D.cross := by
  obtain ⟨hD, hD', hout⟩ := h
  have hC := isClosed_smallCircle hD.1.continuous
  have hP : IsClosed (P : Set S) := P.finite_toSet.isClosed
  have hD'V : ∀ y ∈ D'.support, y ∉ e '' {z | ‖(z : ℂ)‖ < 1} := by
    intro y hy hyV
    have h1 : y ∈ D'.support ∩ e '' {z | ‖(z : ℂ)‖ < 1} := ⟨hy, hyV⟩
    rw [hD'.2.2] at h1
    obtain ⟨z, hz, -⟩ := h1
    exact hz.2
  have hcrossP : ∀ (D : CurveDiagram I S P), ∀ x ∈ D.cross, x ∉ (P : Set S) ∧ x ∈ D.support := by
    rintro D x ⟨q, -, -, hq, -, rfl, -⟩
    exact ⟨notMem_marks D (openDom_subset_innerDom _ hq), mem_iUnion.2 ⟨q.1, q.2,
      innerDom_subset_dom _ (openDom_subset_innerDom _ hq), rfl⟩⟩
  have key : ∀ x, x ∉ (P : Set S) → x ∉ smallCircle e → (x ∈ D'.cross ↔ x ∈ D.cross) := by
    intro x hxP hxC
    rw [mem_cross_iff_hasBranches D' hxP, mem_cross_iff_hasBranches D hxP]
    refine hasBranches_congr (inter_mem (hP.isOpen_compl.mem_nhds hxP)
      (hC.isOpen_compl.mem_nhds hxC)) fun y hy _ ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have h2 : y ∈ D'.support \ (e '' {z | ‖(z : ℂ)‖ < 1} ∪ ↑P) :=
        ⟨h1, fun h ↦ h.elim (hD'V y h1) hy.1⟩
      rw [← hout] at h2
      exact h2.1
    · have h2 : y ∈ D.support \ (e '' {z | ‖(z : ℂ)‖ < 1} ∪ ↑P) :=
        ⟨h1, fun h ↦ h.elim (fun hyV ↦ hy.2 (support_inter_disc hD ▸ ⟨h1, hyV⟩)) hy.1⟩
      rw [hout] at h2
      exact h2.1
  ext x
  constructor
  · intro hx
    refine (key x (hcrossP D' x hx).1 fun hxC ↦ ?_).1 hx
    rw [← support_inter_disc hD] at hxC
    exact hD'V x (hcrossP D' x hx).2 hxC.2
  · intro hx
    exact (key x (hcrossP D x hx).1 fun hxC ↦
      notMem_cross_of_mem_smallCircle hD hQ hxC hx).2 hx

/-- **One component fewer.** Let `D'` be `D` with the small loop in the disc `e` removed, and let
`R` be a property of sets which the small loop has. Then `D` has exactly one more component with
this property than `D'`. For the property "without crossings and the rim of a disc with at most one
mark" this is the drop of the complexity under the removal of a loop. -/
theorem card_components_of_removal [T2Space S] {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.Replaces e Q circlePicture ∅ D') (hQ : Disjoint Q circlePicture) {R : Set S → Prop}
    (hR : R (smallCircle e)) :
    Nat.card {c // R (D.path c '' dom c)} = Nat.card {c // R (D'.path c '' dom c)} + 1 := by
  obtain ⟨f, c₀, hf, himage, hrange, hc₀⟩ := exists_removal h hQ
  have hne : ∀ c, f c ≠ c₀ := fun c ↦ (hrange _).2 (mem_range_self c)
  have h0 : {c | R (D.path c '' dom c)} = insert c₀ (f '' {c | R (D'.path c '' dom c)}) := by
    ext c
    by_cases hc : c = c₀
    · subst hc
      simp only [mem_ofPred_eq, mem_insert_iff, true_or, iff_true]
      rwa [hc₀]
    · obtain ⟨d, rfl⟩ := (hrange c).1 hc
      rw [mem_insert_iff, or_iff_right hc, hf.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, himage]
  have h1 := congrArg Set.ncard h0
  rw [ncard_insert_of_notMem (by rintro ⟨c, -, hc⟩; exact hne c hc) (toFinite _),
    ncard_image_of_injective _ hf] at h1
  exact h1

/-- The small loop in a disc is the rim of a smaller disc, which holds no other marks than the
given one. -/
theorem exists_disc_smallCircle {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) : ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
      e' '' {z | ‖(z : ℂ)‖ = 1} = smallCircle e ∧ ↑P ∩ range e' ⊆ e '' {z | ↑z ∈ Q} := by
  let g : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z ↦ ⟨2⁻¹ * z, by
    have hz := mem_closedBall_zero_iff.1 z.2
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith⟩
  have hg : IsEmbedding g := by
    refine (Continuous.isClosedEmbedding (by fun_prop) fun z w hzw ↦ ?_).isEmbedding
    exact Subtype.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val hzw))
  refine ⟨e ∘ g, h.1.comp hg, ?_, ?_⟩
  · rw [image_comp, smallCircle]
    congr 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change ‖2⁻¹ * (w : ℂ)‖ = 2⁻¹
      rw [norm_mul, show ‖(w : ℂ)‖ = 1 from hw, mul_one, norm_inv, Complex.norm_ofNat]
    · intro hz
      have hz' : ‖(z : ℂ)‖ = 2⁻¹ := hz
      have h2 : ‖2 * (z : ℂ)‖ = 1 := by
        rw [norm_mul, hz', Complex.norm_ofNat]
        norm_num
      refine ⟨⟨2 * z, mem_closedBall_zero_iff.2 h2.le⟩, h2, Subtype.ext ?_⟩
      change 2⁻¹ * (2 * (z : ℂ)) = z
      ring
  · rw [← h.2.1]
    exact inter_subset_inter_right _ (range_comp_subset_range g e)

end ComplementaryLemmas.CurveBranches
