/-
Charts along an added pair of circles, and periodic domains split along each of them.
-/
import Canon.Lemmas.FloerAnalysis.BP.AddPair
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MOV.DomainJump
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Charts along an added pair of circles

Near each of its points either circle of an added pair is an axis of a chart in which the other
curves lie on the other axis.  So a periodic domain of the larger diagram splits along each new
circle against all other curves.

## Main results

* `FloerAnalysis.BP.exists_straightening_chart`, `FloerAnalysis.BP.exists_crossing_chart`: small
  charts at the crossings of a pointed diagram.
* `FloerAnalysis.BP.PairData.hasAxisCharts_a`, `FloerAnalysis.BP.PairData.hasAxisCharts_b`: the
  charts along the two circles.
* `FloerAnalysis.BP.PairData.isSplit_of_sum_eq_zero`,
  `FloerAnalysis.BP.PairData.isSplit_of_isPeriodicDomain`: the splitting.
* `FloerAnalysis.BP.PairData.old_compl_subset_closure`: erasing the new circles is harmless.
-/

open Set Metric Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.BP

/-- At a crossing of a pointed diagram there is a straightening in any neighbourhood in which the
two families are the two axes. -/
theorem exists_straightening_chart (D : PointedDiagram) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) {U : Set D.Surface} (hU : U ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 p e ∧ e.source ⊆ U ∧
      ∀ x ∈ e.source,
        (x ∈ circleSet D.lower ↔ (e x).im = 0) ∧ (x ∈ circleSet D.upper ↔ (e x).re = 0) := by
  obtain ⟨⟨i, s, hs⟩, ⟨j, t, ht⟩⟩ := (by simpa [circleSet] using hp :
    (∃ i s, D.lower i s = p) ∧ ∃ j t, D.upper j t = p)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  subst hs
  obtain ⟨r, σ, Ψ, -, -, -, -, hst, hsub, -, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses D.isCurveFamily_lower.contMDiff D.isCurveFamily_upper.contMDiff ht.symm hU
  exact ⟨Ψ, hst, hsub, hax⟩

/-- At a crossing of a pointed diagram there is a chart onto the unit disc in any neighbourhood
in which the two families are the two axes. -/
theorem exists_crossing_chart (D : PointedDiagram) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) {U : Set D.Surface} (hU : U ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph D.Surface ℂ, e.target = ball 0 1 ∧ p ∈ e.source ∧ e p = 0 ∧
      e.source ⊆ U ∧ ∀ x ∈ e.source,
        (x ∈ circleSet D.lower ↔ (e x).im = 0) ∧ (x ∈ circleSet D.upper ↔ (e x).re = 0) := by
  obtain ⟨Ψ, hst, hsub, hax⟩ := exists_straightening_chart D hp hU
  exact ⟨Ψ, hst.target_eq, hst.mem_source, hst.map_self, hsub, hax⟩

/-- At a point of one family of a pointed diagram there is a chart onto the unit disc in any
neighbourhood in which the family is the real axis. -/
theorem exists_axis_chart {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {c : Fin d → Circle → S} (hc : CurveFamily.IsCurveFamily c) {p : S}
    (hp : p ∈ circleSet c) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.target = ball 0 1 ∧ p ∈ e.source ∧ e p = 0 ∧
      e.source ⊆ U ∧ ∀ x ∈ e.source, (x ∈ circleSet c ↔ (e x).im = 0) := by
  obtain ⟨i, s, rfl⟩ := (by simpa [circleSet] using hp : ∃ i s, c i s = p)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨r, Ψ, -, -, hst, hsub, -, hax⟩ :=
    exists_straightening_arc (n := 1) one_ne_zero hc hc.contMDiff i θ hU
  exact ⟨Ψ, hst.target_eq, hst.mem_source, hst.map_self, hsub, hax⟩

/-- The exchange of the two coordinates of the plane. -/
def coordSwap : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.im, z.re⟩
  invFun z := ⟨z.im, z.re⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_im.prodMk Complex.continuous_re)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_im.prodMk Complex.continuous_re)

/-- With axis charts, the points of `A` are limits of points off both sets. -/
theorem subset_closure_of_hasAxisCharts {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : HasAxisCharts A B) : A ⊆ closure (A ∪ B)ᶜ := by
  intro p hp
  obtain ⟨e, het, he0, heAB⟩ := h p hp
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 ((e.continuousAt_symm
    (by simp [het] : (0 : ℂ) ∈ e.target)).preimage_mem_nhds (he0.symm ▸ hU))
  obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball 0 hr
  obtain ⟨hz1, hre, him⟩ := hz
  simp only [ZMod.val_zero, pow_zero, mul_one] at hre him
  exact ⟨e.symm z, hrU hzr, fun h' => h'.elim
    (fun hA => him.ne' ((heAB z (mem_ball_zero_iff.2 hz1)).1.1 hA))
    fun hB => hre.ne' ((heAB z (mem_ball_zero_iff.2 hz1)).2 hB)⟩

namespace PairData

variable {D : PointedDiagram} (P : PairData D)

/-- The circles of the two families of the smaller diagram. -/
abbrev old : Set D.Surface :=
  circleSet D.lower ∪ circleSet D.upper

/-- The lower circles of the larger diagram. -/
theorem circleSet_lower : circleSet P.addPair.lower = range P.a ∪ circleSet D.lower :=
  iUnion_range_cons P.a D.lower

/-- The upper circles of the larger diagram. -/
theorem circleSet_upper : circleSet P.addPair.upper = range P.b ∪ circleSet D.upper :=
  iUnion_range_cons P.b D.upper

/-- The new circles are closed. -/
theorem isClosed_range : IsClosed (range P.a) ∧ IsClosed (range P.b) :=
  ⟨by simpa using (P.addPair.isClosed_circles 0).1, by simpa using (P.addPair.isClosed_circles 0).2⟩

/-- A family of circles of a pointed diagram is closed. -/
theorem isClosed_circleSet (D : PointedDiagram) :
    IsClosed (circleSet D.lower) ∧ IsClosed (circleSet D.upper) :=
  ⟨isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1,
    isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2⟩

/-- The old circles form a closed set. -/
theorem isClosed_old : IsClosed (old (D := D)) :=
  (isClosed_circleSet D).1.union (isClosed_circleSet D).2

/-- The new circles are disjoint from the circles of their own old family, the new lower circle
also from the old upper ones. -/
theorem disjoint_new :
    Disjoint (range P.a) (old (D := D)) ∧ Disjoint (range P.b) (circleSet D.upper) := by
  simp only [old, circleSet, disjoint_union_right, disjoint_iUnion_right]
  exact ⟨⟨P.a_disjoint, P.a_disjoint_upper⟩, P.b_disjoint⟩

/-- At a point of the new upper circle that lies on another curve the larger diagram has a
crossing. -/
theorem mem_crossing_of_mem_b {p : D.Surface} (hp : p ∈ range P.b)
    (hp' : p ∈ range P.a ∪ old (D := D)) :
    p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper := by
  rw [P.circleSet_lower, P.circleSet_upper]
  refine ⟨?_, Or.inl hp⟩
  rcases hp' with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (disjoint_left.1 P.disjoint_new.2 hp)

/-- Along the new lower circle the other curves lie on the other axis of a chart. -/
theorem hasAxisCharts_a : HasAxisCharts (range P.a) (range P.b ∪ old (D := D)) := by
  intro p hp
  have hO : (old (D := D))ᶜ ∈ 𝓝 p :=
    isClosed_old.isOpen_compl.mem_nhds (disjoint_left.1 P.disjoint_new.1 hp)
  by_cases hpb : p ∈ range P.b
  · obtain ⟨e, ht, hps, h0, hsub, hax⟩ := exists_crossing_chart P.addPair
      (p := p) (by rw [P.circleSet_lower, P.circleSet_upper]; exact ⟨Or.inl hp, Or.inl hpb⟩) hO
    refine ⟨e, ht, by rw [← h0, e.left_inv hps], fun z hz => ?_⟩
    have hzt : z ∈ e.target := ht ▸ hz
    have h := hax _ (e.map_target hzt)
    rw [e.right_inv hzt, P.circleSet_lower, P.circleSet_upper] at h
    have hno := hsub (e.map_target hzt)
    refine ⟨⟨fun hA => h.1.1 (Or.inl hA), fun h' => (h.1.2 h').resolve_right
      fun h'' => hno (Or.inl h'')⟩, fun hB => h.2.1 ?_⟩
    exact hB.elim Or.inl fun h' => absurd h' hno
  · obtain ⟨e, ht, hps, h0, hsub, hax⟩ := exists_axis_chart P.addPair.isCurveFamily_lower
      (p := p) (by rw [P.circleSet_lower]; exact Or.inl hp)
      (Filter.inter_mem hO (P.isClosed_range.2.isOpen_compl.mem_nhds hpb))
    refine ⟨e, ht, by rw [← h0, e.left_inv hps], fun z hz => ?_⟩
    have hzt : z ∈ e.target := ht ▸ hz
    have h := hax _ (e.map_target hzt)
    rw [e.right_inv hzt, P.circleSet_lower] at h
    have hno := hsub (e.map_target hzt)
    exact ⟨⟨fun hA => h.1 (Or.inl hA), fun h' => (h.2 h').resolve_right
      fun h'' => hno.1 (Or.inl h'')⟩, fun hB => absurd hB fun hB => hB.elim hno.2 hno.1⟩

/-- Along the new upper circle the other curves lie on the other axis of a chart. -/
theorem hasAxisCharts_b : HasAxisCharts (range P.b) (range P.a ∪ old (D := D)) := by
  intro p hp
  have hO : (circleSet D.upper)ᶜ ∈ 𝓝 p :=
    (isClosed_circleSet D).2.isOpen_compl.mem_nhds (disjoint_left.1 P.disjoint_new.2 hp)
  by_cases hpa : p ∈ range P.a ∪ old (D := D)
  · obtain ⟨e, ht, hps, h0, hsub, hax⟩ := exists_crossing_chart P.addPair
      (P.mem_crossing_of_mem_b hp hpa) hO
    have hball : ∀ z : ℂ, coordSwap z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, show coordSwap z = ⟨z.im, z.re⟩ from rfl,
        Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply,
        add_comm]
    refine ⟨e.trans coordSwap.toOpenPartialHomeomorph, ?_, ?_, fun z hz => ?_⟩
    · ext z
      simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
        univ_inter, mem_preimage, ht]
      exact hball z
    · have : coordSwap.symm 0 = 0 := Complex.ext rfl rfl
      simp only [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply, this]
      rw [← h0, e.left_inv hps]
    · have hzt : coordSwap.symm z ∈ e.target := ht ▸ (hball z).2 hz
      have h := hax _ (e.map_target hzt)
      rw [e.right_inv hzt, P.circleSet_lower, P.circleSet_upper] at h
      have hno := hsub (e.map_target hzt)
      simp only [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply]
      exact ⟨⟨fun hB => h.2.1 (Or.inl hB), fun h' => (h.2.2 h').resolve_right hno⟩,
        fun hA => h.1.1 (hA.elim Or.inl fun h' => h'.elim Or.inr fun h'' => absurd h'' hno)⟩
  · obtain ⟨e, ht, hps, h0, hsub, hax⟩ := exists_axis_chart P.addPair.isCurveFamily_upper
      (p := p) (by rw [P.circleSet_upper]; exact Or.inl hp)
      ((P.isClosed_range.1.union isClosed_old).isOpen_compl.mem_nhds hpa)
    refine ⟨e, ht, by rw [← h0, e.left_inv hps], fun z hz => ?_⟩
    have hzt : z ∈ e.target := ht ▸ hz
    have h := hax _ (e.map_target hzt)
    rw [e.right_inv hzt, P.circleSet_upper] at h
    have hno := hsub (e.map_target hzt)
    exact ⟨⟨fun hB => h.1 (Or.inl hB), fun h' => (h.2 h').resolve_right
      fun h'' => hno (Or.inr (Or.inr h''))⟩, fun hA => absurd hA hno⟩

/-- The circles of the larger diagram are the new ones and the old ones. -/
theorem union_circleSet : circleSet P.addPair.lower ∪ circleSet P.addPair.upper =
    range P.a ∪ range P.b ∪ old (D := D) := by
  rw [P.circleSet_lower, P.circleSet_upper]
  ext x
  simp only [old, mem_union]
  tauto

/-- A point off the circles of the larger diagram is off the old ones. -/
theorem compl_subset_compl_old :
    (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ ⊆ (old (D := D))ᶜ :=
  compl_subset_compl.2 (P.union_circleSet ▸ subset_union_right)

/-- The points off the circles of the larger diagram are dense off the old ones. -/
theorem old_compl_subset_closure :
    (old (D := D))ᶜ ⊆ closure (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ := by
  intro x hx
  rw [P.union_circleSet]
  by_cases hxa : x ∈ range P.a
  · have := subset_closure_of_hasAxisCharts P.hasAxisCharts_a hxa
    rwa [← union_assoc] at this
  · by_cases hxb : x ∈ range P.b
    · have := subset_closure_of_hasAxisCharts P.hasAxisCharts_b hxb
      rwa [← union_assoc, union_comm (range P.b)] at this
    · refine subset_closure ?_
      rintro ((h' | h') | h')
      exacts [hxa h', hxb h', hx h']

/-- A function that is constant on the regions of the larger diagram and has alternating sum
zero at the crossings on the new circles splits along each of them against all other curves. -/
theorem isSplit_of_sum_eq_zero {φ : D.Surface → ℤ}
    (hφ : ∀ x ∈ univ \ (circleSet P.addPair.lower ∪ circleSet P.addPair.upper),
      ∀ y ∈ connectedComponentIn
          (univ \ (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)) x, φ y = φ x)
    (hsum : ∀ p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper,
      p ∈ range P.a ∪ range P.b →
        ∀ c, IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) p c →
          ∀ q : ZMod 4 → D.Surface, (∀ j, q j ∈ cornerSet c j) →
            ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0) :
    IsSplit (range P.a) (range P.b ∪ old (D := D)) φ ∧
      IsSplit (range P.b) (range P.a ∪ old (D := D)) φ := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hsymm : ∀ {A B : Set D.Surface}, IsSplit A B φ → IsSplit B A φ := by
    intro A B h q
    obtain ⟨U, hU, hqU, f, g, hf, hg, hfg⟩ := h q
    exact ⟨U, hU, hqU, g, f, hg, hf, fun x hx => by
      rw [hfg x ⟨hx.1, by rw [union_comm]; exact hx.2⟩, add_comm]⟩
  have hunion : circleSet P.addPair.lower ∪ circleSet P.addPair.upper =
      range P.a ∪ (range P.b ∪ old (D := D)) := by
    rw [P.union_circleSet, union_assoc]
  have hunion' : range P.a ∪ old (D := D) ∪ range P.b =
      range P.a ∪ (range P.b ∪ old (D := D)) := by
    rw [union_assoc, union_comm (old (D := D)) (range P.b)]
  have hcorner : ∀ {A B : Set D.Surface}, ∀ p ∈ circleSet P.addPair.lower ∩
      circleSet P.addPair.upper, p ∈ range P.a ∪ range P.b → ∀ U ∈ 𝓝 p,
      (∀ x ∈ U, (x ∈ A ↔ x ∈ circleSet P.addPair.lower) ∧
        (x ∈ B ↔ x ∈ circleSet P.addPair.upper)) →
      ∃ c, IsCrossingChart univ A B p c ∧ ∀ q : ZMod 4 → D.Surface,
        (∀ j, q j ∈ cornerSet c j) → ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0 := by
    intro A B p hp hp' U hU hAB
    obtain ⟨e, ht, hps, h0, hsub, hax⟩ := exists_crossing_chart P.addPair hp hU
    refine ⟨CornerChart.onUniv e, CornerChart.isCrossingChart_onUniv ht hps h0 fun x hx =>
      ⟨(hAB x (hsub hx)).1.trans (hax x hx).1, (hAB x (hsub hx)).2.trans (hax x hx).2⟩, ?_⟩
    exact hsum p hp hp' _ (CornerChart.isCrossingChart_onUniv ht hps h0 hax)
  refine ⟨?_, hsymm ?_⟩
  · refine isSplit_of_forall_exists P.isClosed_range.1 (P.isClosed_range.2.union isClosed_old)
      (by rw [← hunion]; exact hφ) fun p hp => ?_
    have hno : p ∉ old (D := D) := disjoint_left.1 P.disjoint_new.1 hp.1
    have hpb : p ∈ range P.b := hp.2.resolve_right hno
    refine hcorner p (by rw [P.circleSet_lower, P.circleSet_upper]; exact ⟨Or.inl hp.1, Or.inl hpb⟩)
      (Or.inl hp.1) _ (isClosed_old.isOpen_compl.mem_nhds hno) fun x hx => ?_
    simp only [old, mem_compl_iff, mem_union, not_or] at hx
    rw [P.circleSet_lower, P.circleSet_upper]
    simp [old, hx.1, hx.2]
  · refine isSplit_of_forall_exists (P.isClosed_range.1.union isClosed_old) P.isClosed_range.2
      (by rw [hunion', ← hunion]; exact hφ) fun p hp => ?_
    refine hcorner p (P.mem_crossing_of_mem_b hp.2 hp.1) (Or.inr hp.2) _
      ((isClosed_circleSet D).2.isOpen_compl.mem_nhds (disjoint_left.1 P.disjoint_new.2 hp.2))
      fun x hx => ?_
    rw [P.circleSet_lower, P.circleSet_upper]
    simp [old, show x ∉ circleSet D.upper from hx]

/-- A periodic domain of the larger diagram splits along each of the new circles against all
other curves. -/
theorem isSplit_of_isPeriodicDomain {W : Set D.Surface} {φ : D.Surface → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) W φ) :
    IsSplit (range P.a) (range P.b ∪ old (D := D)) φ ∧
      IsSplit (range P.b) (range P.a ∪ old (D := D)) φ :=
  P.isSplit_of_sum_eq_zero hφ.1 fun p hp _ => hφ.2.2 p hp

end PairData

end FloerAnalysis.BP
