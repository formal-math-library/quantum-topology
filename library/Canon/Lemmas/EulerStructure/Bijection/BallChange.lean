/-
Relative vector fields which agree off a convex part of a chart are homologous.
-/
import Canon.Lemmas.EulerStructure.AvoidedPoint
import Canon.Lemmas.EulerStructure.Bijection.ChartBall
import Canon.Lemmas.EulerStructure.Correspondence.Generic
import Canon.Lemmas.EulerStructure.Homologous

/-!
# Changing a relative vector field inside a chart

Two relative vector fields on a manifold, of any dimension and with or without boundary, which agree
off a compact part of the interior, inside a convex open set of a chart, are homologous.  A convex
body `N` without an inner point `b` is pushed to its frontier, where the fields agree; carried along
by the push, the first field is deformed, over the complement of `b`, to the second one.

## Main results

* `SmoothEulerStructure.homologous_of_segment_ne_zero`: fields which are nowhere opposite.
* `SmoothEulerStructure.homologous_of_eqOn_compl_body`: fields which agree off a convex body.
* `SmoothEulerStructure.homologous_of_eqOn_compl`: fields which agree off a compact part of a convex
  open set of a chart.
* `VectorFieldTrace.IsChartBall.homologous`: fields which agree off a compact part of a chart ball.
-/

open Set Filter Bundle VectorFieldTrace ComparisonTheorems.EulerStructure
open scoped Manifold Topology

noncomputable section

namespace SmoothEulerStructure

/-- A compact part of a convex open set lies in the interior of a compact convex part. -/
theorem exists_convex_isCompact_between {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hKU : K ⊆ U) : ∃ N : Set E, IsCompact N ∧ Convex ℝ N ∧ K ⊆ interior N ∧ N ⊆ U := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨∅, isCompact_empty, convex_empty, by simp, empty_subset _⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball c
  set V : Set E := U ∩ Metric.ball c R with hV
  have hVo : IsOpen V := hU.inter Metric.isOpen_ball
  have hVc : Convex ℝ V := hUc.inter (convex_ball c R)
  have hKV : K ⊆ V := subset_inter hKU hR
  let φ : ℝ → E → E := fun t x => c + t • (x - c)
  have hφ : ∀ t ≠ 0, ∀ x, φ t⁻¹ (φ t x) = x := fun t ht x => by
    simp [φ, smul_smul, inv_mul_cancel₀ ht]
  obtain ⟨t, ht, h1⟩ : ∃ t > 1, ∀ x ∈ K, φ t x ∈ V := by
    have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ x ∈ K, φ t x ∈ V := by
      refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
      have h2 : Continuous fun z : ℝ × E => φ z.1 z.2 := by fun_prop
      exact h2.continuousAt.eventually (hVo.mem_nhds (by simpa [φ] using hKV hx))
    obtain ⟨t, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
    exact ⟨t, h3, h2⟩
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  refine ⟨φ t⁻¹ '' closure V, ?_, ?_, fun x hx => ?_, ?_⟩
  · exact (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure.image (by fun_prop)
  · rw [show φ t⁻¹ = AffineMap.homothety c t⁻¹ from funext fun x => by
      simp [φ, AffineMap.homothety_apply, add_comm]]
    exact hVc.closure.affine_image _
  · refine mem_interior.2 ⟨φ t ⁻¹' V, fun z hz => ⟨φ t z, subset_closure hz, hφ t ht0 z⟩,
      hVo.preimage (by fun_prop), h1 x hx⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hVc.closure_subset_image_homothety_interior_of_one_lt
      (x := c) (by rw [hVo.interior_eq]; exact hKV hc) t ht hz
    have h2 : AffineMap.homothety c t y = φ t y := by
      simp [φ, AffineMap.homothety_apply, add_comm]
    rw [h2, hφ t ht0]
    exact (interior_subset hy).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  {u v : ∀ x : M, TangentSpace I x} {o : M}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Fields which are nowhere opposite.**  Two relative vector fields whose values are joined by
segments without zeros are homologous. -/
theorem homologous_of_segment_ne_zero (hu : IsRelativeVectorField I u)
    (hv : IsRelativeVectorField I v)
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • v x ≠ 0) : Homologous I u v := fun _ =>
  ⟨fun t x => (1 - t) • u x + t • v x, Manifold.continuousOn_tangent_smul_add_smul
    (hu.1.comp continuous_snd).continuousOn (hv.1.comp continuous_snd).continuousOn
      (by fun_prop) (by fun_prop), fun t ht x _ => ⟨h x t ht, fun hx => convex_setOf_isOutward x
        (hu.2.2 x hx) (hv.2.2 x hx) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)⟩,
    fun x _ => ⟨by simp, by simp⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A vector field is found from its reading in a chart. -/
theorem _root_.VectorFieldTrace.constField_fieldIn {w : ∀ x : M, TangentSpace I x} {y : M}
    (hy : y ∈ (extChartAt I o).source) :
    constField I o (fieldIn I o w (extChartAt I o y)) y = w y := by
  rw [fieldIn_extChartAt hy]
  exact symm_coord hy (w y)

/-- **Fields which agree off a convex body.**  Two relative vector fields which agree off the
interior of a compact convex set of a chart, inside the interior of the model, are homologous. -/
theorem homologous_of_eqOn_compl_body (hu : IsRelativeVectorField I u)
    (hv : IsRelativeVectorField I v) {N : Set E} (hN : Convex ℝ N) (hNc : IsCompact N)
    (hNt : N ⊆ (extChartAt I o).target) (hNi : N ⊆ interior (range I))
    (h : ∀ x, (x ∈ (extChartAt I o).source → extChartAt I o x ∉ interior N) → u x = v x) :
    Homologous I u v := by
  classical
  set e := extChartAt I o
  rcases (interior N).eq_empty_or_nonempty with h0 | ⟨c, hc⟩
  · have huv : u = v := funext fun x => h x fun _ => by simp [h0]
    exact huv ▸ .of_isRelativeVectorField hu
  -- the body `K` in the manifold, its interior `V`, and the push of `K` without `b`
  let K : Set M := e.source ∩ e ⁻¹' N
  let V : Set M := e.source ∩ e ⁻¹' interior N
  set b : M := e.symm c with hb
  have hbs : b ∈ e.source := e.map_target (hNt (interior_subset hc))
  have heb : e b = c := e.right_inv (hNt (interior_subset hc))
  have hVo : IsOpen V := isOpen_extChartAt_preimage' o isOpen_interior
  have hVK : V ⊆ K := fun y hy => ⟨hy.1, interior_subset (s := N) hy.2⟩
  have hKc : IsClosed K := by
    have : e.symm '' N = K := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e.map_target (hNt hz), by rwa [mem_preimage, e.right_inv (hNt hz)]⟩
      · exact fun hy => ⟨e y, hy.2, e.left_inv hy.1⟩
    exact this ▸ (hNc.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono hNt)).isClosed
  obtain ⟨ρ, hρ, hρN, hρf⟩ := exists_retraction_frontier hN hNc ⟨c, hc⟩ (interior_subset hc)
  have hρN' : ∀ z, z ≠ c → ρ z ∈ N := fun z hz => hNc.isClosed.frontier_subset (hρN z hz)
  have hf : ∀ w : ∀ x : M, TangentSpace I x, IsRelativeVectorField I w →
      ContinuousOn (fieldIn I o w) N := fun w hw =>
    continuousOn_coord (f := e.symm) (hw.1.comp_continuousOn
      ((continuousOn_extChartAt_symm o).mono hNt)) fun z hz => e.map_target (hNt hz)
  have hf0 : ∀ w : ∀ x : M, TangentSpace I x, IsRelativeVectorField I w → ∀ z ∈ N,
      fieldIn I o w z ≠ 0 := fun w hw z hz h0 => hw.2.1 (e.symm z)
    ((fieldIn_eq_zero_iff (e.map_target (hNt hz))).1 (by rwa [e.right_inv (hNt hz)]))
  have huv : ∀ z ∈ frontier N, fieldIn I o u z = fieldIn I o v z := fun z hz => by
    have h1 := h (e.symm z) fun _ => by
      rw [e.right_inv (hNt (hNc.isClosed.frontier_subset hz))]
      exact hz.2
    simp only [fieldIn]
    rw [h1]
  let s : ℝ → ℝ := fun t => min (2 * t) (2 - 2 * t)
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_min (by linarith [ht.1]) (by linarith [ht.2]), by
      rcases le_total t (1 / 2) with h1 | h1
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)⟩
  let P : ℝ → E → E := fun t z => (1 - s t) • z + s t • ρ z
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ N, z ≠ c → P t z ∈ N := fun t ht z hz hzc =>
    hN hz (hρN' z hzc) (sub_nonneg.2 (hs t ht).2) (hs t ht).1 (sub_add_cancel _ _)
  let g : ℝ → E → E := fun t z =>
    if t ≤ 1 / 2 then fieldIn I o u (P t z) else fieldIn I o v (P t z)
  have hg0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ N, z ≠ c → g t z ≠ 0 := fun t ht z hz hzc => by
    simp only [g]
    split_ifs
    exacts [hf0 u hu _ (hP t ht z hz hzc), hf0 v hv _ (hP t ht z hz hzc)]
  have hgf : ∀ t, ∀ z ∈ frontier N, z ≠ c → g t z = fieldIn I o u z := fun t z hz hzc => by
    have h1 : P t z = z := by
      simp only [P, hρf z hz hzc, ← add_smul, sub_add_cancel, one_smul]
    simp only [g, h1, huv z hz, ite_self]
  have hPc : ContinuousOn (fun q : ℝ × E => P q.1 q.2) (Icc 0 1 ×ˢ (N \ {c})) := by
    have h1 : ContinuousOn (fun q : ℝ × E => ρ q.2) (Icc (0 : ℝ) 1 ×ˢ (N \ {c})) :=
      hρ.comp continuousOn_snd fun q hq => hq.2.2
    have h2 : Continuous fun q : ℝ × E => s q.1 := by fun_prop
    exact ((continuous_const.sub h2).continuousOn.smul continuousOn_snd).add
      (h2.continuousOn.smul h1)
  have hgc : ContinuousOn (fun q : ℝ × E => g q.1 q.2) (Icc 0 1 ×ˢ (N \ {c})) := by
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have h1 : q.1 = 1 / 2 := frontier_le_subset_eq (f := fun q : ℝ × E => q.1)
        (g := fun _ => (1 / 2 : ℝ)) continuous_fst continuous_const hq.2
      have h2 : P q.1 q.2 = ρ q.2 := by norm_num [P, s, h1]
      rw [h2, huv _ (hρN _ hq.1.2.2)]
    · exact (hf u hu).comp (hPc.mono inter_subset_left) fun q hq =>
        hP _ hq.1.1 _ hq.1.2.1 hq.1.2.2
    · exact (hf v hv).comp (hPc.mono inter_subset_left) fun q hq =>
        hP _ hq.1.1 _ hq.1.2.1 hq.1.2.2
  have hcb : ∀ y ∈ e.source, y ≠ b → e y ≠ c := fun y hy hyb h1 =>
    hyb (e.injOn hy hbs (h1.trans heb.symm))
  -- the homotopy
  let G : ℝ → ∀ y : M, TangentSpace I y := fun t y =>
    if y ∈ K then constField I o (g t (e y)) y else u y
  have hGf : ∀ t, ∀ y ∉ V, y ≠ b → G t y = u y := fun t y hy hyb => by
    by_cases hyK : y ∈ K
    · have h1 : e y ∈ frontier N := ⟨subset_closure hyK.2, fun h1 => hy ⟨hyK.1, h1⟩⟩
      simp only [G, if_pos hyK]
      rw [hgf t _ h1 (hcb y hyK.1 hyb), constField_fieldIn hyK.1]
    · exact if_neg hyK
  have hGc : ContinuousOn (fun q : ℝ × M => (⟨q.2, G q.1 q.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ {b}ᶜ) := by
    have h1 : (fun q : ℝ × M => (⟨q.2, G q.1 q.2⟩ : TangentBundle I M)) = fun q : ℝ × M =>
        if q.2 ∈ K then (⟨q.2, constField I o (g q.1 (e q.2)) q.2⟩ : TangentBundle I M)
          else ⟨q.2, u q.2⟩ := by
      funext q
      by_cases hq : q.2 ∈ K
      · rw [if_pos hq]
        exact congrArg (TotalSpace.mk q.2) (if_pos hq)
      · rw [if_neg hq]
        exact congrArg (TotalSpace.mk q.2) (if_neg hq)
    rw [h1]
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have h2 : q.2 ∈ frontier K := continuous_snd.frontier_preimage_subset K hq.2
      have h3 : q.2 ∈ K := hKc.frontier_subset h2
      have h4 := hGf q.1 q.2 (fun h => h2.2 (interior_maximal hVK hVo h)) hq.1.2
      exact congrArg (TotalSpace.mk q.2) ((if_pos h3).symm.trans h4)
    · have h2 : closure {q : ℝ × M | q.2 ∈ K} = {q | q.2 ∈ K} :=
        (hKc.preimage continuous_snd).closure_eq
      rw [h2]
      exact continuousOn_symm_coord continuousOn_snd (hgc.comp (f := fun q : ℝ × M => (q.1, e q.2))
        (continuousOn_fst.prodMk ((continuousOn_extChartAt o).comp continuousOn_snd
          fun q hq => hq.2.1)) fun q hq => ⟨hq.1.1, hq.2.2, hcb _ hq.2.1 hq.1.2⟩)
            fun q hq => hq.2.1
    · exact (hu.1.comp continuous_snd).continuousOn
  have hGg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, y ≠ b →
      G t y ≠ 0 ∧ (y ∈ I.boundary M → IsOutward I y (G t y)) := by
    intro t ht y hyb
    by_cases hyK : y ∈ K
    · refine ⟨?_, fun hy => ((mem_boundary_iff hyK.1).1 hy (hNi hyK.2)).elim⟩
      simp only [G, if_pos hyK]
      intro h0
      refine hg0 t ht _ hyK.2 (hcb y hyK.1 hyb) ((coord_symm hyK.1 _).symm.trans ?_)
      exact (congrArg _ h0).trans (map_zero _)
    · simp only [G, if_neg hyK]
      exact ⟨hu.2.1 y, hu.2.2 y⟩
  have hG0 : ∀ y, y ≠ b → G 0 y = u y := fun y hyb => by
    by_cases hyK : y ∈ K
    · have h3 : g 0 (e y) = fieldIn I o u (e y) := by norm_num [g, P, s]
      simp only [G, if_pos hyK]
      rw [h3, constField_fieldIn hyK.1]
    · exact if_neg hyK
  have hG1 : ∀ y, y ≠ b → G 1 y = v y := fun y hyb => by
    by_cases hyK : y ∈ K
    · have h3 : g 1 (e y) = fieldIn I o v (e y) := by norm_num [g, P, s]
      simp only [G, if_pos hyK]
      rw [h3, constField_fieldIn hyK.1]
    · exact (if_neg hyK).trans (h y fun hy hy' => hyK ⟨hy, interior_subset (s := N) hy'⟩)
  intro x
  by_cases hx : x ∈ connectedComponent b
  · exact exists_homotopy_of_mem_connectedComponent hu hv hx ⟨G, hGc.mono
      (prod_mono subset_rfl fun y hy => hy.2), fun t ht y hy => hGg t ht y hy.2,
        fun y hy => ⟨hG0 y hy.2, hG1 y hy.2⟩⟩
  · have hxb : ∀ y ∈ connectedComponent x \ {x}, y ≠ b := by
      rintro y hy rfl
      exact hx (connectedComponent_eq hy.1 ▸ mem_connectedComponent)
    exact ⟨G, hGc.mono (prod_mono subset_rfl hxb), fun t ht y hy => hGg t ht y (hxb y hy),
        fun y hy => ⟨hG0 y (hxb y hy), hG1 y (hxb y hy)⟩⟩

/-- **Fields which agree off a compact part of a convex set of a chart.**  Two relative vector
fields which agree off a compact set of interior points, inside a convex open set of a chart, are
homologous. -/
theorem homologous_of_eqOn_compl (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v)
    {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) (hUt : U ∩ range I ⊆ (extChartAt I o).target)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ (extChartAt I o).source ∩ extChartAt I o ⁻¹' U)
    (hKi : K ⊆ I.interior M) (h : ∀ x ∉ K, u x = v x) : Homologous I u v := by
  obtain ⟨N, hNc, hN, hKN, hNU⟩ := exists_convex_isCompact_between
    (hK.image_of_continuousOn ((continuousOn_extChartAt o).mono fun x hx => (hKU hx).1))
    (hU.inter isOpen_interior) (hUc.inter I.convex_range.interior) (U := U ∩ interior (range I)) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hKU hx).2, not_not.1 fun h0 => (I.isInteriorPoint_iff_not_isBoundaryPoint x).1
        (hKi hx) ((mem_boundary_iff (hKU hx).1).2 h0)⟩)
  exact homologous_of_eqOn_compl_body hu hv hN hNc
    (fun z hz => hUt ⟨(hNU hz).1, interior_subset (hNU hz).2⟩) (fun z hz => (hNU hz).2)
    fun x hx => h x fun hxK => hx (hKU hxK).1 (hKN ⟨x, hxK, rfl⟩)

/-- **Fields which agree off a compact part of a chart ball** are homologous. -/
theorem _root_.VectorFieldTrace.IsChartBall.homologous {V : Set M} (hV : IsChartBall I V)
    (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v) {K : Set M} (hKV : K ⊆ V)
    (hK : IsCompact K) (h : ∀ x ∉ K, u x = v x) : Homologous I u v := by
  have hVi := hV.subset_interior
  obtain ⟨c, y, r, -, hy, rfl⟩ := hV
  exact homologous_of_eqOn_compl hu hv Metric.isOpen_ball (convex_ball y r)
    (fun z hz => interior_subset (hy (Metric.ball_subset_closedBall hz.1))) hK hKV
    (hKV.trans hVi) h

end SmoothEulerStructure
