/-
Two relative vector fields of the annulus that are not homologous.
-/
import Canon.FurtherNotions.HomologousFields
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.EulerStructure.IntervalField
import Canon.Lemmas.EulerStructure.TorusWinding

/-!
# Two fields of the annulus

On the annulus `S¹ × [0, 1]` let `u` be the field that turns by a half turn, from one end to the
other, through the direction of the circle, and `v` the one that turns through the opposite
direction.  Both are relative vector fields.  Along a segment `{q} × [0, 1]` a homotopy from `u` to
`v` is a map from the square to the plane, and the signs of its two coordinates on the edges of
the square force it to have a zero.  So `u` and `v` are not homotopic off any point.

## Main results

* `ComparisonTheorems.HomologousFields.exists_zero_of_square`: the theorem of Poincaré and Miranda for a
  square.
* `ComparisonTheorems.HomologousFields.not_areHomotopicOn_annulus`: the two fields are not homotopic on
  a set that contains a segment from one end of the annulus to the other.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HomologousFields

/-- The point of `[-1/2, 1/2]` next to a number. -/
private def clamp (r : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) r)

private theorem clamp_mem (r : ℝ) : clamp r ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- A number moved by `r` and brought back to its place was not moved, if the move does not lead
out of the interval. -/
private theorem eq_zero_of_clamp_eq {r s : ℝ} (hs : clamp (s - r) = s)
    (hlo : s = -1 / 2 → r ≤ 0) (hhi : s = 1 / 2 → 0 ≤ r) : r = 0 := by
  unfold clamp at hs
  rcases le_total (1 / 2) (s - r) with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num)] at hs
    linarith [hhi hs.symm]
  · rw [min_eq_right h] at hs
    rcases le_total (-1 / 2) (s - r) with h' | h'
    · rw [max_eq_right h'] at hs
      linarith
    · rw [max_eq_left h'] at hs
      linarith [hlo hs.symm]

/-- **The theorem of Poincaré and Miranda for a square.**  Two continuous functions on a square,
the first of opposite signs on two opposite edges and the second on the two other edges, have a
common zero. -/
theorem exists_zero_of_square {f g : unitInterval × unitInterval → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf0 : ∀ t, f (0, t) ≤ 0) (hf1 : ∀ t, 0 ≤ f (1, t))
    (hg0 : ∀ s, g (s, 0) ≤ 0) (hg1 : ∀ s, 0 ≤ g (s, 1)) : ∃ p, f p = 0 ∧ g p = 0 := by
  have hc : Continuous clamp := by unfold clamp; fun_prop
  let ι : ℝ → unitInterval := fun r =>
    ⟨clamp r + 1 / 2, by linarith [(clamp_mem r).1], by linarith [(clamp_mem r).2]⟩
  have hι : Continuous ι := (hc.add continuous_const).subtype_mk _
  have hι0 : ι (-1 / 2) = 0 := Subtype.ext (by
    show max (-1 / 2 : ℝ) (min (1 / 2) (-1 / 2)) + 1 / 2 = 0
    norm_num)
  have hι1 : ι (1 / 2) = 1 := Subtype.ext (by
    show max (-1 / 2 : ℝ) (min (1 / 2) (1 / 2)) + 1 / 2 = 1
    norm_num)
  let P : EuclideanSpace ℝ (Fin 2) → unitInterval × unitInterval := fun z => (ι (z 0), ι (z 1))
  have hP : Continuous P := by
    refine (hι.comp ?_).prodMk (hι.comp ?_)
    · exact PiLp.continuous_apply 2 _ 0
    · exact PiLp.continuous_apply 2 _ 1
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    WithLp.toLp 2 ![clamp (z 0 - f (P z)), clamp (z 1 - g (P z))]
  have hh : Continuous h := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp only
    · exact hc.comp ((PiLp.continuous_apply 2 _ 0).sub (hf.comp hP))
    · exact hc.comp ((PiLp.continuous_apply 2 _ 1).sub (hg.comp hP))
  obtain ⟨z, -, hz⟩ := Brouwer.exists_fixedPoint_closedBall (f := h) hh.continuousOn
    fun w _ => mem_closedBall_zero_iff.2 (by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_one.2 ?_
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [(clamp_mem (w 0 - f (P w))).1, (clamp_mem (w 0 - f (P w))).2,
        (clamp_mem (w 1 - g (P w))).1, (clamp_mem (w 1 - g (P w))).2])
  have h0 : clamp (z 0 - f (P z)) = z 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hz
  have h1 : clamp (z 1 - g (P z)) = z 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hz
  refine ⟨P z, eq_zero_of_clamp_eq h0 (fun e => ?_) fun e => ?_,
    eq_zero_of_clamp_eq h1 (fun e => ?_) fun e => ?_⟩
  · simpa only [P, e, hι0] using hf0 (ι (z 1))
  · simpa only [P, e, hι1] using hf1 (ι (z 1))
  · simpa only [P, e, hι0] using hg0 (ι (z 0))
  · simpa only [P, e, hι1] using hg1 (ι (z 0))

open Manifold.FlatTorus SmoothEulerStructure in
/-- **Two relative vector fields of the annulus that are not homotopic.**  The two fields
`(w, (2 t - 1) ∂/∂t)` and `(-w, (2 t - 1) ∂/∂t)`, where `w` is the unit field of the circle, point
out of the annulus at both ends.  They are not homotopic, through fields without zeros that
do so, on a set that contains a segment `{q} × [0, 1]`. -/
theorem not_areHomotopicOn_annulus {A : Set (Manifold.FlatTorus 1 × unitInterval)}
    {q : Manifold.FlatTorus 1} (hq : ∀ t, (q, t) ∈ A) :
    ¬ AreHomotopicOn ((𝓡 1).prod (𝓡∂ 1)) A (cylinderField (torusFrame (0 : Fin 1)))
      (cylinderField fun p => -torusFrame (0 : Fin 1) p) := by
  rintro ⟨F, hF, hF', h01⟩
  -- the homotopy along the segment, as a map to the two tangent bundles
  let c : unitInterval × unitInterval → TangentBundle ((𝓡 1).prod (𝓡∂ 1))
      (Manifold.FlatTorus 1 × unitInterval) := fun p => ⟨(q, p.2), F p.1 ⟨(q, p.2), hq p.2⟩⟩
  have hc : Continuous c := hF.comp (f := fun p : unitInterval × unitInterval =>
    (p.1, (⟨(q, p.2), hq p.2⟩ : A))) (by fun_prop)
  have hsplit := (contMDiff_equivTangentBundleProd (I := 𝓡 1) (I' := 𝓡∂ 1)
    (M := Manifold.FlatTorus 1) (M' := unitInterval) (n := 0)).continuous.comp hc
  let f : unitInterval × unitInterval → ℝ := fun p =>
    -((F p.1 ⟨(q, p.2), hq p.2⟩ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).1 0)
  let g : unitInterval × unitInterval → ℝ := fun p => IntervalOverPoint.chartSign p.2 *
    (F p.1 ⟨(q, p.2), hq p.2⟩ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).2 0
  have hf : Continuous f :=
    ((PiLp.continuous_apply 2 _ 0).comp (continuous_tangentBundle_snd.comp hsplit.fst)).neg
  have hg : Continuous g := by
    have h1 : Continuous fun p : unitInterval × unitInterval =>
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) p.2
          (F p.1 ⟨(q, p.2), hq p.2⟩ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).2 : ℝ) :=
      (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
        (contMDiff_subtypeVal_Icc.continuous_tangentMap
          (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)))).comp hsplit.snd
    exact h1.congr fun p => IntervalOverPoint.mfderiv_subtypeVal p.2 _
  -- at the two ends the homotopy points out of the annulus
  have hend : ∀ (s t : unitInterval), t = 0 ∨ t = 1 →
      (F s ⟨(q, t), hq t⟩ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).2 0 < 0 := by
    intro s t ht
    have h := ((hF' s ⟨(q, t), hq t⟩).2 (by
      rw [boundary_product]
      exact ⟨mem_univ _, ht⟩)).2
    refine (isOutward_unitInterval_end_iff ht _).1 ?_
    unfold IsOutward at h ⊢
    rw [extChartAt_prod, ModelWithCorners.range_prod, interior_prod_eq] at h
    filter_upwards [h] with r hr using hr.2
  have hne : ¬ ∃ p, f p = 0 ∧ g p = 0 := fun ⟨p, hp1, hp2⟩ => by
    refine (hF' p.1 ⟨(q, p.2), hq p.2⟩).1 (Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_))
    · rw [Subsingleton.elim i 0]
      exact neg_eq_zero.1 hp1
    · rw [Subsingleton.elim i 0]
      exact (mul_eq_zero.1 hp2).resolve_left (IntervalOverPoint.chartSign_ne_zero _)
  refine hne (exists_zero_of_square hf hg (fun t => ?_) (fun t => ?_) (fun s => ?_) fun s => ?_)
  · simp only [f, (h01 _).1]
    show -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 ≤ 0
    simp
  · simp only [f, (h01 _).2]
    show 0 ≤ -(-(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0)
    simp
  · have h := hend s 0 (Or.inl rfl)
    show IntervalOverPoint.chartSign ⊥ * _ ≤ 0
    rw [IntervalOverPoint.chartSign_bot, one_mul]
    exact h.le
  · have h := hend s 1 (Or.inr rfl)
    show 0 ≤ IntervalOverPoint.chartSign ⊤ * _
    rw [IntervalOverPoint.chartSign_top, neg_one_mul]
    exact neg_nonneg.2 h.le

end ComparisonTheorems.HomologousFields
