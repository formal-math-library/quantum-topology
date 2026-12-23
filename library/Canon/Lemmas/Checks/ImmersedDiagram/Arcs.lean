/-
The lifted diagram is covered by finitely many open arcs.
-/
import Canon.Lemmas.Checks.ImmersedDiagram.Lift

/-!
# The lifted diagram is a one-dimensional manifold

Off the marked points the lifted diagram is covered by finitely many open arcs
(`Checks.ImmersedDiagram.CrossCharts.exists_finite_cover`): the lifts of the arcs of the diagram
without its crossings, and the two strands of each crossing.
-/

open Set Topology Filter MarkedSurface

noncomputable section

namespace Checks.ImmersedDiagram

variable {S : Type*} [TopologicalSpace S] {M K : Set S} {ι : Type*}

/-- A curve diagram is a curve diagram without crossings once the crossings are marked. -/
theorem isCurveDiagram_union (hK : IsCurveDiagram M K) :
    IsCurveDiagram (M ∪ {p | IsCrossing M K p}) K where
  isCompact := hK.isCompact
  unmarked p hp hpM := hK.unmarked p hp fun h => hpM (Or.inl h)
  marked p hp hpM := by
    rcases hpM with h | h
    · exact hK.marked p hp h
    · exact ⟨{1, Complex.I, -1, -Complex.I}, by simp, by simp, Or.inl (by
        have h1 := h.2.2
        rw [cross, cross_eq_rays] at h1
        exact h1)⟩
  finite_marked := (hK.finite_marked.union hK.finite_crossings).subset fun p hp =>
    hp.2.imp (fun h => ⟨hp.1, h⟩) id

/-- When the crossings are counted among the marked points, no point is a crossing. -/
theorem not_isCrossing_union (p : S) : ¬ IsCrossing (M ∪ {p | IsCrossing M K p}) K p :=
  fun h => h.2.1 (Or.inr ⟨h.1, fun hM => h.2.1 (Or.inl hM), h.2.2⟩)

namespace CrossCharts

variable [Fintype ι] (C : CrossCharts M K ι) [T2Space S]

/-- The lift of an arc of the diagram without its crossings. -/
def arc (φ : ℝ → ↥(K \ (M ∪ {p | IsCrossing M K p}))) (t : ℝ) : ↥(C.lift \ Prod.fst ⁻¹' M) :=
  ⟨((φ t : S), C.level (φ t)), (C.mem_lift_iff (φ t).2.1 fun h => (φ t).2.2 (Or.inr h)).2 rfl,
    fun h => (φ t).2.2 (Or.inl h)⟩

/-- The lift of an open arc of the diagram without its crossings is an open arc of the lifted
diagram. -/
theorem isOpenEmbedding_arc (hK : IsCurveDiagram M K)
    {φ : ℝ → ↥(K \ (M ∪ {p | IsCrossing M K p}))} (hφ : IsOpenEmbedding φ) :
    IsOpenEmbedding (C.arc φ) := by
  have h1 : Continuous fun t => (φ t : S) := continuous_subtype_val.comp hφ.continuous
  have h2 : Continuous fun t => C.level (φ t) := continuous_iff_continuousAt.2 fun t =>
    (C.continuousAt_level fun h => (φ t).2.2 (Or.inr h)).comp_of_eq h1.continuousAt rfl
  refine ⟨IsEmbedding.of_comp ((h1.prodMk h2).subtype_mk _)
    (continuous_fst.comp continuous_subtype_val) (IsEmbedding.subtypeVal.comp hφ.isEmbedding), ?_⟩
  obtain ⟨W, hW, hWφ⟩ := isOpen_induced_iff.1 hφ.isOpen_range
  have h3 : range (C.arc φ) =
      (fun z : ↥(C.lift \ Prod.fst ⁻¹' M) => z.1.1) ⁻¹' (W ∩ {p | IsCrossing M K p}ᶜ) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(hWφ ▸ mem_range_self t : φ t ∈ Subtype.val ⁻¹' W), fun h => (φ t).2.2 (Or.inr h)⟩
    · rintro ⟨hzW, hzC⟩
      have hzK := C.fst_mem z.2.1
      obtain ⟨t, ht⟩ : (⟨z.1.1, hzK, fun h => h.elim z.2.2 hzC⟩ :
          ↥(K \ (M ∪ {p | IsCrossing M K p}))) ∈ range φ := hWφ ▸ hzW
      refine ⟨t, Subtype.ext (Prod.ext (congrArg Subtype.val ht) ?_)⟩
      rw [(C.mem_lift_iff hzK hzC (s := z.1.2)).1 z.2.1]
      exact congrArg C.level (congrArg Subtype.val ht)
  rw [h3]
  exact (hW.inter hK.finite_crossings.isClosed.isOpen_compl).preimage
    (continuous_fst.comp continuous_subtype_val)

omit [Fintype ι] [T2Space S] in
/-- The inverse of a chart is continuous on the whole plane. -/
theorem continuous_symm (c : ι) : Continuous (C.chart c).symm := by
  rw [← continuousOn_univ, ← C.target_eq c]
  exact (C.chart c).continuousOn_symm

omit [Fintype ι] [T2Space S] in
/-- The inverse of a chart takes its values in the domain of the chart. -/
theorem symm_mem (c : ι) (z : ℂ) : (C.chart c).symm z ∈ (C.chart c).source :=
  (C.chart c).map_target (C.target_eq c ▸ mem_univ z)

omit [Fintype ι] [T2Space S] in
/-- A chart after its inverse is the identity of the plane. -/
theorem apply_symm (c : ι) (z : ℂ) : C.chart c ((C.chart c).symm z) = z :=
  (C.chart c).right_inv (C.target_eq c ▸ mem_univ z)

omit [T2Space S] in
/-- A strand of a crossing, in the direction `w` of the chart and at the heights `g`, is an open arc
of the lifted diagram, if an open set `W` of `S × ℝ` cuts it out. -/
theorem isOpenEmbedding_strand (c : ι) {w : ℂ} {f : ℂ → ℝ} (hf : Continuous f)
    (hfw : ∀ t : ℝ, f (t * w) = t) {g : ℝ → ℝ} (hg : Continuous g)
    (hmem : ∀ t : ℝ, ((C.chart c).symm (t * w), g t) ∈ C.lift \ Prod.fst ⁻¹' M)
    {W : Set (S × ℝ)} (hW : IsOpen W)
    (hiff : ∀ z ∈ C.lift, z.1 ∈ (C.chart c).source →
      (z ∈ W ↔ C.chart c z.1 = f (C.chart c z.1) * w ∧ z.2 = g (f (C.chart c z.1)))) :
    IsOpenEmbedding fun t : ℝ =>
      (⟨((C.chart c).symm (t * w), g t), hmem t⟩ : ↥(C.lift \ Prod.fst ⁻¹' M)) := by
  refine .of_continuous_injective_isOpenMap ?_ (fun s t h => ?_) fun U hU => ?_
  · exact (((C.continuous_symm c).comp (by fun_prop)).prodMk hg).subtype_mk _
  · have h1 := congrArg (C.chart c) (congrArg Prod.fst (congrArg Subtype.val h))
    simp only [C.apply_symm] at h1
    rw [← hfw s, h1, hfw]
  · have h1 : (fun t : ℝ => (⟨((C.chart c).symm (t * w), g t), hmem t⟩ :
        ↥(C.lift \ Prod.fst ⁻¹' M))) '' U =
        Subtype.val ⁻¹' (W ∩ Prod.fst ⁻¹' ((C.chart c).source ∩ C.chart c ⁻¹' (f ⁻¹' U))) := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(hiff _ (hmem t).1 (C.symm_mem c _)).2 ?_, C.symm_mem c _, ?_⟩
        · simp only [C.apply_symm, hfw, true_and]
        · show f (C.chart c ((C.chart c).symm (t * w))) ∈ U
          rwa [C.apply_symm, hfw]
      · rintro ⟨hzW, hzs, hzU⟩
        obtain ⟨h2, h3⟩ := (hiff _ z.2.1 hzs).1 hzW
        exact ⟨f (C.chart c z.1.1), hzU, Subtype.ext (Prod.ext (by
          show (C.chart c).symm _ = _
          rw [← h2, (C.chart c).left_inv hzs]) h3.symm)⟩
    rw [h1]
    exact (hW.inter (((C.chart c).isOpen_inter_preimage (hU.preimage hf)).preimage
      continuous_fst)).preimage continuous_subtype_val

omit [T2Space S] in
/-- No marked point of the lifted diagram lies over a chart. -/
theorem mem_diff_of_mem {c : ι} {z : S × ℝ} (hz : z ∈ C.lift) (hc : z.1 ∈ (C.chart c).source) :
    z ∈ C.lift \ Prod.fst ⁻¹' M := ⟨hz, C.notMem c _ hc (C.fst_mem hz)⟩

omit [T2Space S] in
/-- The horizontal strand of a crossing lies in the lifted diagram at the height zero. -/
theorem horizontal_mem (c : ι) (t : ℝ) :
    ((C.chart c).symm (t * 1), (0 : ℝ)) ∈ C.lift \ Prod.fst ⁻¹' M :=
  C.mem_diff_of_mem ((C.mem_lift_and_lt_iff (C.symm_mem c _)).2
    ⟨by rw [C.apply_symm]; simp, rfl⟩).1 (C.symm_mem c _)

omit [T2Space S] in
/-- The vertical strand of a crossing lies in the lifted diagram at the height `(1 + |t|)⁻¹`. -/
theorem vertical_mem (c : ι) (t : ℝ) :
    ((C.chart c).symm (t * Complex.I), (1 + |t|)⁻¹) ∈ C.lift \ Prod.fst ⁻¹' M :=
  C.mem_diff_of_mem ((C.mem_lift_and_pos_iff (C.symm_mem c _)).2
    ⟨by rw [C.apply_symm]; simp, by rw [C.height_of_mem (C.symm_mem c _), C.apply_symm]; simp⟩).1
    (C.symm_mem c _)

/-- **Off the marked points the lifted diagram is covered by finitely many open arcs.** -/
theorem exists_finite_cover (hK : IsCurveDiagram M K) :
    ∃ F : Set (ℝ → ↥(C.lift \ Prod.fst ⁻¹' M)), F.Finite ∧ (∀ φ ∈ F, IsOpenEmbedding φ) ∧
      ⋃ φ ∈ F, range φ = univ := by
  obtain ⟨F, hF, hemb, hcov⟩ :=
    (isCurveDiagram_union hK).exists_finite_cover_isOpenEmbedding not_isCrossing_union
  let a : ι → ℝ → ↥(C.lift \ Prod.fst ⁻¹' M) := fun c t => ⟨_, C.horizontal_mem c t⟩
  let b : ι → ℝ → ↥(C.lift \ Prod.fst ⁻¹' M) := fun c t => ⟨_, C.vertical_mem c t⟩
  have ha : ∀ c, IsOpenEmbedding (a c) := fun c =>
    C.isOpenEmbedding_strand c Complex.continuous_re (by simp) continuous_const
      (C.horizontal_mem c) (W := {z | z.2 < C.height z.1})
      (isOpen_lt continuous_snd (C.continuous_height.comp continuous_fst)) fun z hz hzc => by
        have h := C.mem_lift_and_lt_iff hzc
        simp only [hz, true_and] at h
        refine h.trans (and_congr_left fun _ => ?_)
        simp [Complex.ext_iff, eq_comm]
  have hb : ∀ c, IsOpenEmbedding (b c) := fun c =>
    C.isOpenEmbedding_strand c Complex.continuous_im (by simp) (g := fun t => (1 + |t|)⁻¹)
      ((continuous_const.add continuous_abs).inv₀ fun t => (by positivity : (1 : ℝ) + |t| ≠ 0))
      (C.vertical_mem c) (W := {z | 0 < z.2}) (isOpen_lt continuous_const continuous_snd)
      fun z hz hzc => by
        have h := C.mem_lift_and_pos_iff hzc
        simp only [hz, true_and] at h
        rw [C.height_of_mem hzc] at h
        refine h.trans ⟨fun h => ?_, fun h => ?_⟩
        · rw [Complex.abs_im_eq_norm.2 h.1]
          exact ⟨Complex.ext (by simpa using h.1) (by simp), h.2⟩
        · have h0 : (C.chart c z.1).re = 0 := by
            have := congrArg Complex.re h.1
            simpa using this
          rw [← Complex.abs_im_eq_norm.2 h0]
          exact ⟨h0, h.2⟩
  refine ⟨C.arc '' F ∪ (range a ∪ range b), (hF.image _).union ((finite_range a).union
    (finite_range b)), ?_, eq_univ_of_forall fun z => ?_⟩
  · rintro _ (⟨φ, hφ, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩)
    exacts [C.isOpenEmbedding_arc hK (hemb φ hφ), ha c, hb c]
  · have hzK := C.fst_mem z.2.1
    by_cases hc : IsCrossing M K z.1.1
    · obtain ⟨c, hzc, h0⟩ := (C.isCrossing_iff _).1 hc
      have h1 : (C.chart c).symm 0 = z.1.1 := by rw [← h0, (C.chart c).left_inv hzc]
      rcases z.2.1 with ⟨-, h⟩ | ⟨-, h⟩
      · exact mem_biUnion (Or.inr (Or.inl ⟨c, rfl⟩)) ⟨0, Subtype.ext (Prod.ext
          (by simpa [a] using h1) h.symm)⟩
      · refine mem_biUnion (Or.inr (Or.inr ⟨c, rfl⟩)) ⟨0, Subtype.ext (Prod.ext
          (by simpa [b] using h1) ?_)⟩
        rw [h, C.height_of_mem hzc, h0]
        simp [b]
    · obtain ⟨φ, hφ, t, ht⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ
        (⟨z.1.1, hzK, fun h => h.elim z.2.2 hc⟩ : ↥(K \ (M ∪ {p | IsCrossing M K p}))))
      refine mem_biUnion (Or.inl ⟨φ, hφ, rfl⟩) ⟨t, Subtype.ext (Prod.ext
        (congrArg Subtype.val ht) ?_)⟩
      rw [(C.mem_lift_iff hzK hc (s := z.1.2)).1 z.2.1]
      exact congrArg C.level (congrArg Subtype.val ht)

end CrossCharts

end Checks.ImmersedDiagram
