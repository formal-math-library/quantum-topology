import Canon.CobordismLow.Framed.Bordism
import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.FlatSurface
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.PlaneLine
import Canon.Lemmas.CobordismLow.Reflect
import Canon.Lemmas.CobordismLow.Slice
import Canon.Lemmas.CobordismLow.AngleHomotopy
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.FrameDet

/-!
# Tests for framed points, sheets and framed bordisms

The examples are the two standard points, the twisted strands and the elbow. The tests show what
the collars, the invariance in height and the compact slab force on every framed bordism.
-/

noncomputable section

namespace CobordismLow.BordismSanity

open Set Filter Topology FramedSurface Models
open scoped ContDiff

/-! ### Framed points and sheets -/

/-- Independent vectors of the plane have a nonzero determinant. -/
theorem det_ne_zero {v : Fin 2 → ℝ × ℝ} (h : LinearIndependent ℝ v) : frameDet v ≠ 0 := by
  intro hd
  simp only [frameDet] at hd
  have h2 := Fintype.linearIndependent_iff.1 h ![(v 1).2, -(v 0).2]
    (by ext <;> simp [Fin.sum_univ_two] <;> linarith)
  have h1 := Fintype.linearIndependent_iff.1 h ![(v 1).1, -(v 0).1]
    (by ext <;> simp [Fin.sum_univ_two] <;> linarith)
  exact h.ne_zero 1 (Prod.ext (by simpa using h1 0) (by simpa using h2 0))

/-- The framing at a point has an orientation: its determinant is not zero. -/
theorem det_frame_ne_zero (X : FramedPoints) {x : Ambient} (hx : x ∈ X.carrier) :
    frameDet (X.frame x) ≠ 0 :=
  det_ne_zero (X.linearIndependent x hx)

/-- A point cannot be framed by a repeated vector. -/
theorem not_degenerate (X : FramedPoints) :
    ¬ (0 ∈ X.carrier ∧ X.frame 0 0 = X.frame 0 1) := fun ⟨h0, he⟩ ↦
  absurd ((X.linearIndependent 0 h0).injective he) (by decide)

/-- Framed points are determined by the points and the bases at them. -/
theorem eq_of_eqOn (X Y : FramedPoints) (hc : X.carrier = Y.carrier)
    (h : ∀ x ∈ X.carrier, X.frame x = Y.frame x) : X = Y := by
  refine FramedPoints.ext hc (funext fun x ↦ ?_)
  by_cases hx : x ∈ X.carrier
  · exact h x hx
  · rw [X.frame_eq_zero x hx, Y.frame_eq_zero x (hc ▸ hx)]

/-- The positive point has one point, with a positive basis. -/
theorem positive_spec :
    FramedPoints.positive.carrier = {0} ∧ frameDet (FramedPoints.positive.frame 0) = 1 := by
  simp [FramedPoints.positive, FramedPoints.singleton, frameDet]

/-- The negative point has one point, with a negative basis. -/
theorem negative_spec :
    FramedPoints.negative.carrier = {0} ∧ frameDet (FramedPoints.negative.frame 0) = -1 := by
  simp [FramedPoints.negative, FramedPoints.singleton, frameDet]

/-- The two standard points differ. -/
theorem positive_ne_negative : FramedPoints.positive ≠ FramedPoints.negative := fun h ↦ by
  have h1 := positive_spec.2
  rw [h, negative_spec.2] at h1
  norm_num at h1

/-- A framed manifold may have two points of opposite orientations, or none. -/
theorem elbowSource_spec : elbowSource.carrier.card = 2 ∧ frameDet (elbowSource.frame 0) = 1 ∧
    frameDet (elbowSource.frame (axis 0)) = -1 ∧ FramedPoints.empty.carrier = ∅ := by
  have h : axis 0 ≠ 0 := fun h ↦ by simpa using congrArg (axisCoord 0) h
  simp [elbowSource, frameDet, FramedPoints.empty, h, Ne.symm h]

/-- Points may be framed against the orientation of the plane. -/
theorem exists_negative_frame : ∃ X : FramedPoints, ∃ x ∈ X.carrier, frameDet (X.frame x) < 0 :=
  ⟨FramedPoints.negative, 0, by rw [negative_spec.1]; exact Finset.mem_singleton_self 0,
    by rw [negative_spec.2]; norm_num⟩

/-- The basis at a point need be neither orthogonal nor of area one. -/
theorem exists_skew_point : ∃ X : FramedPoints, ∃ x ∈ X.carrier,
    X.frame x = ![(2, 0), (1, 1)] :=
  ⟨FramedPoints.singleton 0 ![(2, 0), (1, 1)] <| LinearIndependent.pair_iff.2 fun s t h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp at h1 h2
      constructor <;> linarith,
    0, Finset.mem_singleton_self 0, by simp [FramedPoints.singleton]⟩

/-- The leading vector may be any vector of a basis, for instance the one along the time. -/
theorem exists_leading_time :
    ∃ X : FramedPoints, ∃ x ∈ X.carrier, X.frame x 0 = (0, 1) ∧ X.frame x 1 = (1, 0) :=
  ⟨FramedPoints.singleton 0 ![(0, 1), (1, 0)] <| LinearIndependent.pair_iff.2 fun s t h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp at h1 h2
      exact ⟨h2, h1⟩,
    0, Finset.mem_singleton_self 0, by simp [FramedPoints.singleton]⟩

/-- No path of bases of the plane joins the standard positive basis to the negative one. -/
theorem no_path_positive_negative (γ : ℝ → Fin 2 → ℝ × ℝ) (hγ : Continuous γ)
    (h0 : γ 0 = FramedPoints.positive.frame 0) (h1 : γ 1 = FramedPoints.negative.frame 0) :
    ∃ t, ¬ LinearIndependent ℝ (γ t) := by
  have hc : Continuous fun t ↦ frameDet (γ t) := by unfold frameDet; fun_prop
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := (0 : ℝ))
    ⟨1, by simp only [h1]; rw [negative_spec.2]; norm_num⟩
    ⟨0, by simp only [h0]; rw [positive_spec.2]; norm_num⟩
  exact ⟨t, fun h ↦ det_ne_zero h ht⟩

/-- Two vectors of the plane with nonzero determinant are independent. -/
theorem linearIndependent_of_det_ne_zero {v : Fin 2 → ℝ × ℝ} (h : frameDet v ≠ 0) :
    LinearIndependent ℝ v := by
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv]
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  refine ⟨?_, ?_⟩
  · exact (mul_eq_zero.1 (show s * frameDet v = 0 by
      simp only [frameDet]; linear_combination (v 1).2 * h1 - (v 1).1 * h2)).resolve_right h
  · exact (mul_eq_zero.1 (show t * frameDet v = 0 by
      simp only [frameDet]; linear_combination (v 0).1 * h2 - (v 0).2 * h1)).resolve_right h

/-- A basis of positive determinant is joined to the standard positive one by a path of such
bases. -/
theorem exists_path_standard {v : Fin 2 → ℝ × ℝ} (h : 0 < frameDet v) :
    ∃ γ : ℝ → Fin 2 → ℝ × ℝ, Continuous γ ∧ (∀ τ, 0 < frameDet (γ τ)) ∧
      γ 0 = ![(1, 0), (0, 1)] ∧ γ 1 = v := by
  set A : Fin 2 → Fin 2 → ℝ := fun i ↦ ![(v i).1, (v i).2]
  have hA : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := by simpa [A, frameDet] using h
  have hr : 0 < rowNorm A := rowNorm_pos_of_det_ne_zero hA.ne'
  set φ := Complex.arg ⟨A 0 0, A 0 1⟩
  have hφ : IsAngle A φ := (isAngle_iff_exp_eq hr).2 rfl
  refine ⟨fun τ i ↦ (angleHomotopy A φ τ i 0, angleHomotopy A φ τ i 1), ?_,
    fun τ ↦ angleHomotopy_det_pos hA φ τ, ?_, ?_⟩
  · have hc : Continuous (angleHomotopy A φ) :=
      continuousOn_angleHomotopy.comp_continuous (f := fun τ : ℝ ↦ ((A, φ), τ))
        (continuous_const.prodMk continuous_id) fun _ ↦ hr
    exact continuous_pi fun i ↦ ((continuous_apply 0).comp ((continuous_apply i).comp hc)).prodMk
      ((continuous_apply 1).comp ((continuous_apply i).comp hc))
  · funext i
    simp only [angleHomotopy_zero]
    fin_cases i <;> simp
  · funext i
    simp only [angleHomotopy_one hφ]
    simp [A]

/-- Every framed point is isotopic to the standard positive or to the standard negative one: its
basis is joined to one of theirs by a path of bases. -/
theorem exists_path_positive_or_negative (X : FramedPoints) {x : Ambient} (hx : x ∈ X.carrier) :
    ∃ γ : ℝ → Fin 2 → ℝ × ℝ, Continuous γ ∧ (∀ τ, LinearIndependent ℝ (γ τ)) ∧ γ 1 = X.frame x ∧
      (γ 0 = FramedPoints.positive.frame 0 ∨ γ 0 = FramedPoints.negative.frame 0) := by
  rcases (det_frame_ne_zero X hx).lt_or_gt with hneg | hpos
  · obtain ⟨γ, hc, hd, h0, h1⟩ := exists_path_standard (v := ![X.frame x 0, -X.frame x 1]) (by
      simp only [frameDet, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_neg,
          Prod.snd_neg] at hneg ⊢
      linarith)
    refine ⟨fun τ ↦ ![γ τ 0, -γ τ 1], ?_, fun τ ↦ ?_, ?_, .inr ?_⟩
    · exact ((continuous_apply 0).comp hc).matrixVecCons
        ((((continuous_apply 1).comp hc).neg).matrixVecCons continuous_const)
    · refine linearIndependent_of_det_ne_zero (ne_of_lt ?_)
      have := hd τ
      simp only [frameDet, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_neg,
          Prod.snd_neg] at this ⊢
      linarith
    · funext i
      fin_cases i <;> simp [h1]
    · funext i
      fin_cases i <;> simp [h0, FramedPoints.negative, FramedPoints.singleton]
  · obtain ⟨γ, hc, hd, h0, h1⟩ := exists_path_standard hpos
    exact ⟨γ, hc, fun τ ↦ linearIndependent_of_det_ne_zero (hd τ).ne', h1, .inl <| by
      rw [h0]; simp [FramedPoints.positive, FramedPoints.singleton]⟩

/-- The sheet is the product of the plane with the points, whatever the height and the time. -/
theorem mem_sheet (X : FramedPoints) (s t : ℝ) (x : Ambient) :
    ((s, (t, x)) : SurfaceSpace) ∈ X.sheet.carrier ↔ x ∈ X.carrier :=
  Iff.rfl

/-- The first vector of the positive sheet points up, the second forward in time. -/
theorem positive_sheet_frame (s t : ℝ) :
    FramedPoints.positive.sheet.frame (s, (t, 0)) = ![(1, (0, 0)), (0, (1, 0))] := by
  funext i
  fin_cases i <;> simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton]

/-- The second vector of the negative sheet points back in time. -/
theorem negative_sheet_frame (s t : ℝ) :
    FramedPoints.negative.sheet.frame (s, (t, 0)) = ![(1, (0, 0)), (0, (-1, 0))] := by
  funext i
  fin_cases i <;> simp [FramedPoints.sheet, FramedPoints.negative, FramedPoints.singleton]

/-! ### Agreement and regions of the plane -/

/-- A framing turned by half a turn about time `2` agrees with the constant one up to time `1`
and from time `3` on, and not on the times between. -/
theorem agreeOn_turned :
    let A := Fixtures.turnedPlane _ (Fixtures.contDiff_bandAngle Real.pi)
    let B := Fixtures.turnedPlane _ (Fixtures.contDiff_bandAngle 0)
    AgreeOn (beforeTime 1) A B ∧ AgreeOn (afterTime 3) A B ∧
      ¬ AgreeOn (beforeTime 3) A B ∧ ¬ AgreeOn (afterTime 1) A B := by
  intro A B
  have h : ∀ q : SurfaceSpace, Fixtures.bump q.2.1 = 0 →
      (q ∈ A.carrier ↔ q ∈ B.carrier) ∧ A.frame q = B.frame q := fun q hq ↦
    ⟨by simp [A, B], Fixtures.frame_turnedPlane_congr (by simp [hq])⟩
  have hne : ∀ U : Set SurfaceSpace, ((0, (2, 0)) : SurfaceSpace) ∈ U → ¬ AgreeOn U A B := by
    intro U hU hAB
    have := congrFun (hAB _ hU).2 0
    simp only [A, B] at this
    rw [Fixtures.frame_turnedPlane_zero rfl, Fixtures.frame_turnedPlane_zero rfl] at this
    simp [Fixtures.bump_two] at this
    norm_num at this
  exact ⟨fun q hq ↦ h q (Fixtures.bump_eq_zero (.inl (le_of_lt hq))),
    fun q hq ↦ h q (Fixtures.bump_eq_zero (.inr (le_of_lt hq))),
    hne _ (by norm_num [beforeTime]), hne _ (by norm_num [afterTime])⟩

/-! ### Framed bordisms -/

variable {X Y : FramedPoints} (M : FramedBordism X Y)

/-- Up to time zero, included, a bordism is the sheet of its source. -/
theorem eq_sheet_of_le_zero {q : SurfaceSpace} (hq : q.2.1 ≤ 0) :
    (q ∈ M.toSurface.carrier ↔ q.2.2 ∈ X.carrier) ∧ M.toSurface.frame q = X.sheet.frame q := by
  obtain ⟨δ, hδ, h, -⟩ := M.exists_collar
  exact h q (lt_of_le_of_lt hq hδ)

/-- From the length on, included, a bordism is the sheet of its target. -/
theorem eq_sheet_of_length_le {q : SurfaceSpace} (hq : M.length ≤ q.2.1) :
    (q ∈ M.toSurface.carrier ↔ q.2.2 ∈ Y.carrier) ∧ M.toSurface.frame q = Y.sheet.frame q := by
  obtain ⟨δ, hδ, -, h⟩ := M.exists_collar
  exact h q (show M.length - δ < q.2.1 by linarith)

/-- Neither the points nor the framing of a bordism depend on the height. -/
theorem eq_of_height (s s' : ℝ) (p : ℝ × Ambient) :
    (((s, p) : SurfaceSpace) ∈ M.toSurface.carrier ↔ (s', p) ∈ M.toSurface.carrier) ∧
      M.toSurface.frame (s, p) = M.toSurface.frame (s', p) :=
  ⟨M.isHeightInvariant.mem_iff s' (s, p), M.isHeightInvariant.frame_eq s' (s, p)⟩

/-- The height direction is tangent to a bordism, so it is a combination of the framing. -/
theorem height_mem_span_frame {q : SurfaceSpace} (hq : q ∈ M.toSurface.carrier) :
    ∃ a b : ℝ, a • M.toSurface.frame q 0 + b • M.toSurface.frame q 1 = (1, 0) := by
  have h : ((1, 0) : SurfaceSpace) ∈ tangentConeAt ℝ M.toSurface.carrier q := by
    have := mem_tangentConeAt_of_segment_subset (x := q) (y := q + (1, 0))
      (s := M.toSurface.carrier) (by
        rw [segment_eq_image']
        rintro _ ⟨r, -, rfl⟩
        have h' := (M.isHeightInvariant.mem_iff (q.1 + r) q).1 hq
        show q + r • (q + ((1, 0) : SurfaceSpace) - q) ∈ M.toSurface.carrier
        rwa [show q + r • (q + ((1, 0) : SurfaceSpace) - q) = (q.1 + r, q.2) by ext <;> simp])
    simpa using this
  obtain ⟨a, ha⟩ := (M.toSurface.isTangentFrame q hq).exists_sum_smul_eq M.toSurface.isSubmanifold
    (Submodule.subset_span h)
  exact ⟨a 0, a 1, by simpa [Fin.sum_univ_two] using ha⟩

/-- The curve of a bordism between its ends is compact, so bounded. -/
theorem exists_bound : ∃ C : ℝ, ∀ q ∈ M.toSurface.carrier,
    q.2.1 ∈ Icc 0 M.length → ‖q.2.2‖ ≤ C := by
  obtain ⟨C, hC⟩ := M.isCompact_slab.exists_bound_of_continuousOn
    (f := fun q : SurfaceSpace ↦ q.2.2) (continuous_snd.comp continuous_snd).continuousOn
  exact ⟨C, fun q hq ht ↦ hC (0, q.2) ⟨(M.isHeightInvariant.mem_iff 0 q).1 hq, rfl, ht⟩⟩

/-- The curve of a bordism over its whole interval of times, at one height, is compact. -/
theorem isCompact_curve : IsCompact {p : ℝ × Ambient |
    ((0, p) : SurfaceSpace) ∈ M.toSurface.carrier ∧ p.1 ∈ Icc 0 M.length} := by
  convert M.isCompact_slab.image continuous_snd using 1
  ext p
  constructor
  · exact fun h ↦ ⟨(0, p), ⟨h.1, rfl, h.2⟩, rfl⟩
  · rintro ⟨⟨s, p'⟩, ⟨hp, hs, ht⟩, rfl⟩
    exact ⟨(mem_singleton_iff.1 hs) ▸ hp, ht⟩

/-- A bordism is the product of the line of heights with a smooth curve. -/
theorem isSubmanifold_curve :
    IsSubmanifold 1 {p : ℝ × Ambient | ((0, p) : SurfaceSpace) ∈ M.toSurface.carrier} ∧
      ∀ q : SurfaceSpace, q ∈ M.toSurface.carrier ↔
        ((0, q.2) : SurfaceSpace) ∈ M.toSurface.carrier :=
  ⟨isSubmanifold_one_slice M.toSurface.isSubmanifold fun s p hp ↦ (eq_of_height M 0 s p).1.1 hp,
    fun q ↦ M.isHeightInvariant.mem_iff 0 q⟩

/-- A bordism of length zero joins only equal ends. -/
theorem eq_of_length_eq_zero (h : M.length = 0) : X = Y := by
  have key : ∀ x : Ambient, (x ∈ X.carrier ↔ x ∈ Y.carrier) ∧
      X.sheet.frame (0, (0, x)) = Y.sheet.frame (0, (0, x)) := fun x ↦ by
    have h1 := eq_sheet_of_le_zero M (q := (0, (0, x))) le_rfl
    have h2 := eq_sheet_of_length_le M (q := (0, (0, x))) h.le
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  refine eq_of_eqOn X Y (Finset.ext fun x ↦ (key x).1) fun x _ ↦ funext fun i ↦ ?_
  have := congrFun (key x).2 i
  simp only [FramedPoints.sheet, Prod.mk.injEq] at this
  exact Prod.ext this.1 this.2.1

/-- A bordism from the positive to the negative point does not run straight. -/
theorem carrier_ne_plane (N : FramedBordism FramedPoints.positive FramedPoints.negative) :
    N.toSurface.carrier ≠ {q | q.2.2 = 0} := by
  intro h
  set γ : ℝ → Fin 2 → ℝ × ℝ := fun t i ↦
    ((N.toSurface.frame (0, (t, 0)) i).1, (N.toSurface.frame (0, (t, 0)) i).2.1)
  have hmem : ∀ t : ℝ, ((0, (t, 0)) : SurfaceSpace) ∈ N.toSurface.carrier := fun t ↦ by
    rw [h]; rfl
  have hc : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    have := (continuous_apply i).comp (N.toSurface.continuousOn_frame.comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)) hmem)
    exact this.fst.prodMk this.snd.fst
  have hd : Continuous fun t ↦ frameDet (γ t) := by unfold frameDet; fun_prop
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hd (c := (0 : ℝ))
    ⟨N.length, by
      simp only [γ]
      rw [(eq_sheet_of_length_le N (q := (0, (N.length, 0))) le_rfl).2, negative_sheet_frame]
      norm_num [frameDet]⟩
    ⟨0, by
      simp only [γ]
      rw [(eq_sheet_of_le_zero N (q := (0, (0, 0))) le_rfl).2, positive_sheet_frame]
      norm_num [frameDet]⟩
  refine det_ne_zero ?_ ht
  have hF := N.toSurface.isTangentFrame _ (hmem t)
  let L : ℝ × ℝ →ₗ[ℝ] SurfaceSpace :=
    { toFun := fun v ↦ (v.1, (v.2, 0))
      map_add' := fun v w ↦ by ext <;> simp
      map_smul' := fun r v ↦ by ext <;> simp }
  have hL : ⇑L ∘ γ t = N.toSurface.frame (0, (t, 0)) := funext fun i ↦ by
    have h0 : (N.toSurface.frame (0, (t, 0)) i).2.2 = 0 :=
      snd_eq_zero_of_mem_span (fun q hq ↦ by rw [h] at hq; exact hq) (hmem t) (hF.2.2 i)
    exact Prod.ext rfl (Prod.ext rfl h0.symm)
  exact LinearIndependent.of_comp L (hL.symm ▸ hF.2.1)

/-- A straight strand with a moment missing is no bordism. -/
theorem carrier_ne_punctured (c : ℝ) :
    M.toSurface.carrier ≠ {q | q.2.2 = 0 ∧ q.2.1 ≠ c} := fun h ↦ by
  have hcl : IsClosed M.toSurface.carrier :=
    isClosed_of_isCompact_inter fun K hK ↦ M.isCompact_inter hK
  have hmem : ((0, (c, 0)) : SurfaceSpace) ∈ M.toSurface.carrier := by
    refine hcl.mem_of_tendsto (b := 𝓝[≠] c)
      (f := fun t ↦ ((0, (t, 0)) : SurfaceSpace)) ?_ ?_
    · exact ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).tendsto c).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h]
      exact ⟨rfl, ht⟩
  rw [h] at hmem
  exact hmem.2 rfl

/-- The open upper half plane is no bordism. -/
theorem carrier_ne_halfPlane : M.toSurface.carrier ≠ {q | q.2.2 = 0 ∧ 0 < q.1} := fun h ↦ by
  have h' := (eq_of_height M 1 (-1) (0, 0)).1
  rw [h] at h'
  simp at h'
  norm_num at h'

/-- Lengths are not negative: a length cannot be cancelled by another. -/
theorem length_eq_zero_of_add {Z : FramedPoints} (N : FramedBordism Y Z)
    (h : M.length + N.length = 0) : M.length = 0 := by
  linarith [M.length_nonneg, N.length_nonneg]

/-- Every length `L ≥ 0` is the length of a bordism from `X` to itself: the sheet of `X`. -/
theorem exists_bordism_of_length (X : FramedPoints) (L : ℝ) (hL : 0 ≤ L) :
    ∃ N : FramedBordism X X, N.length = L := by
  refine ⟨⟨L, X.sheet, hL, X.isHeightInvariant_sheet, ?_, 1, one_pos,
    fun q _ ↦ ⟨Iff.rfl, rfl⟩, fun q _ ↦ ⟨Iff.rfl, rfl⟩⟩, rfl⟩
  convert (isCompact_singleton (x := (0 : ℝ))).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).prod X.carrier.finite_toSet.isCompact) using 1
  ext q
  simp only [FramedPoints.sheet, mem_inter_iff, mem_ofPred_eq, mem_preimage, heightTime, mem_prod,
    Finset.mem_coe]
  tauto

/-! ### Examples -/

/-- The elbow joins two points to none and its arc reaches time `2`. -/
theorem elbow_spec : elbow.length = 3 ∧
    ((0, (2, (1 / 2 : ℝ) • axis 0)) : SurfaceSpace) ∈ elbow.toSurface.carrier := by
  refine ⟨rfl, ?_⟩
  have hs : elbowStep 0 = 1 / 2 := by
    have hg : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    rw [elbowStep, zero_add, Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  have h : arc.param 0 = ((2 : ℝ), (1 / 2 : ℝ) • axis 0) := by
    simp [arc, elbowTime, hs]
  show arc.param (arc.coord ((2 : ℝ), (1 / 2 : ℝ) • axis 0)) = _
  rw [← h, arc.coord_param]

/-- The strand with no turn is the straight strand with its constant framing. -/
theorem twist_zero : (twist 0).toSurface = FramedPoints.positive.sheet :=
  eq_of_agreeOn_univ (twistSurface_agreeOn_sheet 0 fun q _ ↦ by simp [twistAngle, rotatedBasis])

/-- The strands with one turn and with none have the same points but different framings. -/
theorem twist_ne : (twist 1).toSurface.carrier = (twist 0).toSurface.carrier ∧
    twist 1 ≠ twist 0 := by
  refine ⟨Set.ext fun q ↦ mem_twistSurface.trans mem_twistSurface.symm, fun h ↦ ?_⟩
  have hg : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  have hs : Real.smoothTransition (1 / 2) = 1 / 2 := by
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  have h1 : twistAngle 1 (1 / 2) = Real.pi := by
    rw [twistAngle, show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num, hs]
    push_cast
    ring
  have := congrArg (fun M : FramedBordism _ _ ↦
    (M.toSurface.frame ((0 : ℝ), ((1 / 2 : ℝ), (0 : Ambient))) 0).1) h
  simp only [twist] at this
  rw [twistSurface_frame rfl, twistSurface_frame rfl, h1] at this
  norm_num [rotatedBasis, twistAngle] at this

/-- The strands with `n ≠ 0` turns are not isomorphic to the straight strand: no 2-bordisms there
and back compose to the cylinder. -/
theorem twist_not_iso {n : ℤ} (hn : n ≠ 0) {S : FramedTwoBordism (twist 0) (twist n)}
    {T : FramedTwoBordism (twist n) (twist 0)} {U : FramedTwoBordism (twist 0) (twist 0)}
    (hU : S.IsVertComp T U) : ¬ U.IsEquivalent (.id (twist 0)) :=
  FramedTwoBordism.not_isEquivalent_id_of_isVertComp hn twist_zero hU

/-- The turned elbow joins the empty manifold to a negative point followed by a positive one. -/
theorem exists_coelbow : ∃ T : FramedPoints, T.carrier.card = 2 ∧ frameDet (T.frame 0) < 0 ∧
    0 < frameDet (T.frame (axis 0)) ∧ Nonempty (FramedBordism FramedPoints.empty T) := by
  have h : axis 0 ≠ 0 := fun h ↦ by simpa using congrArg (axisCoord 0) h
  refine ⟨reflectPoints elbowSource, ?_, ?_, ?_, ⟨reflectPoints_empty ▸ reflect elbow⟩⟩ <;>
    simp [reflectPoints, elbowSource, frameDet, h, Ne.symm h]

/-- The negative point has endomorphisms with the same points and different framings, such as the
strand with a turn and the straight one. -/
theorem exists_negative_twists :
    ∃ M N : FramedBordism FramedPoints.negative FramedPoints.negative,
      M.toSurface.carrier = N.toSurface.carrier ∧ M ≠ N := by
  rw [← reflectPoints_positive]
  have hc := twist_ne.1
  refine ⟨reflect (twist 1), reflect (twist 0), ?_, fun h ↦ twist_ne.2 ?_⟩
  · show (timeFlip 1).toFun '' _ = (timeFlip 1).toFun '' _
    rw [hc]
  refine FramedBordism.ext rfl (ext_of_eqOn hc fun x hx ↦ funext fun i ↦ ?_)
  have he := congrArg (fun M : FramedBordism _ _ ↦ M.toSurface.frame ((timeFlip 1).toFun x) i) h
  simp only [reflect, twist] at he
  rw [frame_map_apply _ _ (by exact hx),
      frame_map_apply _ _ (by exact mem_twistSurface.2 (mem_twistSurface.1 hx))] at he
  exact (timeFlip 1).injective_fderiv trivial he

end CobordismLow.BordismSanity

end
