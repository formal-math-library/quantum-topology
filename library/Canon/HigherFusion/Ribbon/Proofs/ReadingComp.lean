import Canon.Lemmas.HigherFusion.Ribbon.Readings

/-!
# Concatenating paths of readings

Two paths that rest at the same place, one at its top and the other at its bottom, concatenate
to a path in whose class the classes of the two compose.

## Main definitions

* `HigherFusion.Ribbon.PathChart.concat`: one path after the other.

## Main results

* `HigherFusion.Ribbon.IsReading.concat`, `HigherFusion.Ribbon.ReadsAs.concat`.
-/

open Set Filter Topology Function
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- The path `A` in the lower half and then the path `B` in the upper one. -/
def PathChart.concat (A B : PathChart l) : PathChart l where
  level q := if q.2 ≤ 1 / 2 then A.level (q.1, 8 * q.2 - 2) else B.level (q.1, 8 * q.2 - 5)
  speed q := if q.2 ≤ 1 / 2 then A.speed (q.1, 8 * q.2 - 2) * 8
    else B.speed (q.1, 8 * q.2 - 5) * 8
  point q := if q.2 ≤ 1 / 2 then A.point (q.1, 8 * q.2 - 2) else B.point (q.1, 8 * q.2 - 5)
  left j q := if q.2 ≤ 1 / 2 then A.left j (q.1, 8 * q.2 - 2) else B.left j (q.1, 8 * q.2 - 5)
  width j q :=
    if q.2 ≤ 1 / 2 then A.width j (q.1, 8 * q.2 - 2) else B.width j (q.1, 8 * q.2 - 5)

/-- An increasing affine time. -/
theorem fderiv_affineTime (a b : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => a * q.2 - b) q (0, 1) = a := by
  rw [((hasFDerivAt_snd (p := q)).const_mul a |>.sub_const b).fderiv]
  simp

/-- An increasing affine time that keeps the rests at the ends. -/
theorem isEndFn_affine {a b : ℝ} (ha : 0 < a) (h₀ : a / 4 - b ≤ 1 / 4)
    (h₁ : 3 / 4 ≤ 3 * a / 4 - b) : IsEndFn fun q : ℝ × ℝ => a * q.2 - b :=
  ⟨(contDiff_const.mul contDiff_snd).sub contDiff_const,
    fun q => by rw [fderiv_affineTime]; exact ha,
    fun _ t ht => by nlinarith, fun _ t ht => by nlinarith⟩

namespace IsReading

variable {I : ∀ i, IntSimplex (k i) l} {A B : PathChart l} (hA : IsReading I A)
  (hB : IsReading I B) (h : A.rest (0, 1) = B.rest (0, 0))
include hA hB h

/-- Around the middle time both paths rest at the common place. -/
theorem middle (u t t' : ℝ) (ht : 3 / 4 < t) (ht' : t' < 1 / 4) :
    A.level (u, t) = B.level (u, t') ∧ A.speed (u, t) = B.speed (u, t') ∧
      A.point (u, t) = B.point (u, t') ∧
      ∀ j, A.left j (u, t) = B.left j (u, t') ∧ A.width j (u, t) = B.width j (u, t') := by
  obtain ⟨a1, a2, a3, a4⟩ := hA.top u t ht
  obtain ⟨b1, b2, b3, b4⟩ := hB.bottom u t' ht'
  refine ⟨?_, a3.trans b3.symm, ?_, fun j => ⟨?_, ?_⟩⟩
  · rw [a1, b1]; exact congrArg (fun D : PathChart l => D.level (0, 0)) h
  · rw [a2, b2]; exact congrArg (fun D : PathChart l => D.point (0, 0)) h
  · rw [(a4 j).1, (b4 j).1]; exact congrArg (fun D : PathChart l => D.left j (0, 0)) h
  · rw [(a4 j).2, (b4 j).2]; exact congrArg (fun D : PathChart l => D.width j (0, 0)) h

/-- Below `21/32` the concatenation is the first path. -/
theorem concat_eq_left {q : ℝ × ℝ} (hq : q.2 < 21 / 32) :
    let A' := A.comap id fun q => 8 * q.2 - 2
    (A.concat B).level q = A'.level q ∧ (A.concat B).speed q = A'.speed q ∧
      (A.concat B).point q = A'.point q ∧
      ∀ j, (A.concat B).left j q = A'.left j q ∧ (A.concat B).width j q = A'.width j q := by
  simp only [PathChart.comap, PathChart.concat, fderiv_affineTime, id_eq]
  split_ifs with h2
  · exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hA.middle hB h q.1 (8 * q.2 - 2) (8 * q.2 - 5)
      (by linarith [not_le.1 h2]) (by linarith)
    exact ⟨e1.symm, by rw [e2], e3.symm, fun j => ⟨(e4 j).1.symm, (e4 j).2.symm⟩⟩

/-- Above `11/32` the concatenation is the second path. -/
theorem concat_eq_right {q : ℝ × ℝ} (hq : 11 / 32 < q.2) :
    let B' := B.comap id fun q => 8 * q.2 - 5
    (A.concat B).level q = B'.level q ∧ (A.concat B).speed q = B'.speed q ∧
      (A.concat B).point q = B'.point q ∧
      ∀ j, (A.concat B).left j q = B'.left j q ∧ (A.concat B).width j q = B'.width j q := by
  simp only [PathChart.comap, PathChart.concat, fderiv_affineTime, id_eq]
  split_ifs with h2
  · obtain ⟨e1, e2, e3, e4⟩ := hA.middle hB h q.1 (8 * q.2 - 2) (8 * q.2 - 5)
      (by linarith) (by linarith)
    exact ⟨e1, by rw [e2], e3, e4⟩
  · exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The concatenation is a path. -/
theorem concat : IsReading I (A.concat B) := by
  have hA' := hA.comap (contDiff_id (𝕜 := ℝ) (E := ℝ))
    (isEndFn_affine (a := 8) (b := 2) (by norm_num) (by norm_num) (by norm_num))
  have hB' := hB.comap (contDiff_id (𝕜 := ℝ) (E := ℝ))
    (isEndFn_affine (a := 8) (b := 5) (by norm_num) (by norm_num) (by norm_num))
  set C := A.concat B
  -- near every time one of the two moved paths agrees with the concatenation
  have near : ∀ q : ℝ × ℝ, ∃ E, IsReading I E ∧ ∀ᶠ p in 𝓝 q, C.level p = E.level p ∧
      C.speed p = E.speed p ∧ C.point p = E.point p ∧
      ∀ j, C.left j p = E.left j p ∧ C.width j p = E.width j p := fun q => by
    rcases lt_or_ge q.2 (21 / 32) with hq | hq
    · exact ⟨_, hA', ((isOpen_Iio.preimage continuous_snd).mem_nhds hq :
        Prod.snd ⁻¹' Iio (21 / 32 : ℝ) ∈ 𝓝 q) |> fun hU => Filter.mem_of_superset hU
          fun p hp => hA.concat_eq_left hB h hp⟩
    · exact ⟨_, hB', ((isOpen_Ioi.preimage continuous_snd).mem_nhds (by
        show 11 / 32 < q.2
        linarith) : Prod.snd ⁻¹' Ioi (11 / 32 : ℝ) ∈ 𝓝 q) |> fun hU => Filter.mem_of_superset hU
          fun p hp => hA.concat_eq_right hB h hp⟩
  have ends : ∀ {J : Set ℝ} {p : ℝ × ℝ} {E : PathChart l}, p.2 ∈ J →
      (∀ q : ℝ × ℝ, q.2 ∈ J → C.level q = E.level q ∧ C.speed q = E.speed q ∧
        C.point q = E.point q ∧ ∀ j, C.left j q = E.left j q ∧ C.width j q = E.width j q) →
      IsRest E J p → IsRest C J p := by
    intro J p E hp he hE u t ht
    obtain ⟨c1, c2, c3, c4⟩ := he (u, t) ht
    obtain ⟨d1, -, d3, d4⟩ := he p hp
    obtain ⟨r1, r2, r3, r4⟩ := hE u t ht
    exact ⟨by rw [c1, r1, d1], by rw [c3, r2, d3], by rw [c2, r3],
      fun j => ⟨by rw [(c4 j).1, (r4 j).1, (d4 j).1], by rw [(c4 j).2, (r4 j).2, (d4 j).2]⟩⟩
  refine
    { smooth := contDiff_iff_contDiffAt.2 fun q => ?_
      smooth_point := contDiff_iff_contDiffAt.2 fun q => ?_
      smooth_left := fun j => contDiff_iff_contDiffAt.2 fun q => ?_
      smooth_width := fun j => contDiff_iff_contDiffAt.2 fun q => ?_
      continuous_speed := continuous_iff_continuousAt.2 fun q => ?_
      width_pos := fun j q => ?_
      contains := fun u t ht => ?_
      climb_or_wait := fun u t ht => ?_
      between := fun u t ht => ?_
      waits := fun u t ht h01 => ?_
      bottom := ends (by norm_num) (fun q hq => hA.concat_eq_left hB h
        (show q.2 < 21 / 32 by linarith [show q.2 < 1 / 4 from hq])) hA'.bottom
      top := ends (by norm_num) (fun q hq => hA.concat_eq_right hB h
        (show 11 / 32 < q.2 by linarith [show 3 / 4 < q.2 from hq])) hB'.top }
  · obtain ⟨E, hE, he⟩ := near q
    exact hE.smooth.contDiffAt.congr_of_eventuallyEq (he.mono fun p hp => hp.1)
  · obtain ⟨E, hE, he⟩ := near q
    exact hE.smooth_point.contDiffAt.congr_of_eventuallyEq
      (he.mono fun p hp => congrArg Subtype.val hp.2.2.1)
  · obtain ⟨E, hE, he⟩ := near q
    exact (hE.smooth_left j).contDiffAt.congr_of_eventuallyEq
      (he.mono fun p hp => (hp.2.2.2 j).1)
  · obtain ⟨E, hE, he⟩ := near q
    exact (hE.smooth_width j).contDiffAt.congr_of_eventuallyEq
      (he.mono fun p hp => (hp.2.2.2 j).2)
  · obtain ⟨E, hE, he⟩ := near q
    exact hE.continuous_speed.continuousAt.congr (he.mono fun p hp => hp.2.1.symm)
  · obtain ⟨E, hE, he⟩ := near q
    rw [(he.self_of_nhds.2.2.2 j).2]
    exact hE.width_pos j q
  · obtain ⟨E, hE, he⟩ := near (u, t)
    intro j
    rw [(he.self_of_nhds.2.2.2 j).1, (he.self_of_nhds.2.2.2 j).2, he.self_of_nhds.2.2.1]
    exact hE.contains u t ht j
  · obtain ⟨E, hE, he⟩ := near (u, t)
    obtain ⟨e1, e2, e3, -⟩ := he.self_of_nhds
    rw [e1, e2, e3, Filter.EventuallyEq.fderiv_eq (he.mono fun p hp => hp.1),
      Filter.EventuallyEq.fderiv_eq (f₁ := fun p => (C.point p).1)
        (f := fun p => (E.point p).1) (he.mono fun p hp => congrArg Subtype.val hp.2.2.1)]
    have hl : ∀ j, fderiv ℝ (C.left j) (u, t) = fderiv ℝ (E.left j) (u, t) ∧
        fderiv ℝ (C.width j) (u, t) = fderiv ℝ (E.width j) (u, t) := fun j =>
      ⟨Filter.EventuallyEq.fderiv_eq (he.mono fun p hp => (hp.2.2.2 j).1),
        Filter.EventuallyEq.fderiv_eq (he.mono fun p hp => (hp.2.2.2 j).2)⟩
    simp only [(hl _).1, (hl _).2]
    exact hE.climb_or_wait u t ht
  · obtain ⟨E, hE, he⟩ := near (u, t)
    rw [he.self_of_nhds.1, he.self_of_nhds.2.2.1]
    exact hE.between u t ht
  · obtain ⟨E, hE, he⟩ := near (u, t)
    rw [he.self_of_nhds.1, he.self_of_nhds.2.2.1]
    exact hE.waits u t ht h01

omit h in
/-- The ends of the concatenation. -/
theorem concat_rest :
    (A.concat B).rest (0, 0) = A.rest (0, 0) ∧ (A.concat B).rest (0, 1) = B.rest (0, 1) := by
  constructor
  · obtain ⟨a1, a2, -, a4⟩ := hA.bottom 0 (8 * 0 - 2) (show (8 * 0 - 2 : ℝ) < 1 / 4 by norm_num)
    simp only [PathChart.rest, PathChart.concat,
      if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), a1, a2, (a4 _).1, (a4 _).2]
  · obtain ⟨a1, a2, -, a4⟩ := hB.top 0 (8 * 1 - 5) (show (3 / 4 : ℝ) < 8 * 1 - 5 by norm_num)
    simp only [PathChart.rest, PathChart.concat,
      if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num), a1, a2, (a4 _).1, (a4 _).2]

end IsReading

variable {σ : OrientedTangSimplex k l} {m n p : ℕ} {P₀ : PointConfig m} {P₁ : PointConfig n}
  {P₂ : PointConfig p}

/-- Configurations with the same lines at one height are the same at all heights. -/
theorem IsEndOf.of_isAlong {D : PathChart l} {q : ℝ × ℝ} {J : Set ℝ} {t₀ : ℝ}
    (hD : IsReading σ.I D)
    (hq : ∃ m, D.level q ∈ Icc ((σ.I 2).a m (D.point q)) ((σ.I 2).b m (D.point q)))
    (hJ : IsOpen J) (hJ' : J ⊆ Ioo (-1) 2) (ht : t₀ ∈ J) (hrest : IsRest D J q)
    (hP : P₀.IsAlong J (chartFamily D σ.M) (readTangent σ D) (readFraming σ D)) :
    IsEndOf σ D q P₀ := by
  obtain ⟨m', P', hP'⟩ := hD.exists_isEndOf hq
  have hA := hP'.isAlong hD.toIsPathChart (hD.rest hq).toIsPathChart hJ hJ' hrest
  have hh : ∀ {j} (Q : PointConfig j) i, height (Q.above i t₀) = t₀ := fun Q i => by
    simp [PointConfig.above, ← toBox_snd_snd]
  have pt : ∀ {j j'} (Q : PointConfig j) (Q' : PointConfig j') i i' (h h' : ℝ),
      Q.above i h = Q'.above i' h → Q.above i h' = Q'.above i' h' := by
    intro j j' Q Q' i i' h h' e
    have := congrArg (fun x => toBox x) e
    simp only [PointConfig.above, ContinuousLinearEquiv.apply_symm_apply, Prod.ext_iff] at this
    simp only [PointConfig.above, this.1, this.2.1]
  have to' : ∀ i, ∃ i', P₀.above i t₀ = P'.above i' t₀ := fun i => by
    obtain ⟨i', hi'⟩ := (hA.1 (P₀.above i t₀, 0) (by simp only [hh]; exact ht)).1
      ((hP.1 (P₀.above i t₀, 0) (by simp only [hh]; exact ht)).2 ⟨i, by simp only [hh]⟩)
    exact ⟨i', by simpa only [hh] using hi'⟩
  have of' : ∀ i', ∃ i, P₀.above i t₀ = P'.above i' t₀ := fun i' => by
    obtain ⟨i, hi⟩ := (hP.1 (P'.above i' t₀, 0) (by simp only [hh]; exact ht)).1
      ((hA.1 (P'.above i' t₀, 0) (by simp only [hh]; exact ht)).2 ⟨i', by simp only [hh]⟩)
    exact ⟨i, by simpa only [hh] using hi.symm⟩
  refine ⟨fun y hy => (hP'.1 y hy).trans ⟨fun ⟨i', hi'⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩,
    fun y hy hhy i hi => ?_⟩
  · obtain ⟨i, e⟩ := of' i'
    exact ⟨i, hi'.trans (pt _ _ _ _ _ _ e).symm⟩
  · obtain ⟨i', e⟩ := to' i
    exact ⟨i', hi.trans (pt _ _ _ _ _ _ e)⟩
  · obtain ⟨i', e⟩ := to' i
    rw [(hP'.2 y hy hhy i' (hi.trans (pt _ _ _ _ _ _ e))).1,
      (hP'.2 y hy hhy i' (hi.trans (pt _ _ _ _ _ _ e))).2]
    have hz : (P₀.above i t₀, (0 : ℝ)) ∈ chartFamily D σ.M :=
      (hP.1 _ (by simp only [hh]; exact ht)).2 ⟨i, by simp only [hh]⟩
    obtain ⟨f1, f2⟩ := hP.2 _ hz (by simp only [hh]; exact ht) i (by simp only [hh])
    obtain ⟨g1, g2⟩ := hA.2 _ hz (by simp only [hh]; exact ht) i' (by simp only [hh]; exact e)
    exact ⟨g1.symm.trans f1, g2.symm.trans f2⟩

namespace ReadsAs

variable {D A B : PathChart l} {S₀ : Straightening P₀} {S₁ : Straightening P₁}
  {S₂ : Straightening P₂} {u : ℝ}

/-- The configurations at the ends of a reading. -/
theorem isEndOf {f : FramedHom S₀.word S₁.word} (hf : ReadsAs σ D S₀ S₁ u f) :
    IsEndOf σ D (0, 0) P₀ ∧ IsEndOf σ D (0, 1) P₁ :=
  ⟨.of_isAlong hf.1 (hf.1.waits 0 0 (by norm_num) (by simp)) isOpen_Ioo
      (Ioo_subset_Ioo le_rfl (by norm_num)) (t₀ := 0) (by norm_num)
      (fun u t ht => hf.1.bottom u t ht.2) hf.2.1.along₀,
    .of_isAlong hf.1 (hf.1.waits 0 1 (by norm_num) (by simp)) isOpen_Ioo
      (Ioo_subset_Ioo (by norm_num) le_rfl) (t₀ := 1) (by norm_num)
      (fun u t ht => hf.1.top u t ht.1) hf.2.1.along₁⟩

/-- The rests of a member are those of the path. -/
theorem _root_.HigherFusion.Ribbon.IsReading.still_rest (hD : IsReading σ.I D) (u : ℝ) :
    (D.still u).rest (0, 0) = D.rest (0, 0) ∧ (D.still u).rest (0, 1) = D.rest (0, 1) := by
  constructor
  · obtain ⟨a1, a2, -, a4⟩ := hD.bottom u 0 (show (0 : ℝ) < 1 / 4 by norm_num)
    simp only [PathChart.rest, PathChart.still, PathChart.comap, a1, a2, (a4 _).1, (a4 _).2]
  · obtain ⟨a1, a2, -, a4⟩ := hD.top u 1 (show (3 / 4 : ℝ) < 1 by norm_num)
    simp only [PathChart.rest, PathChart.still, PathChart.comap, a1, a2, (a4 _).1, (a4 _).2]

/-- **Concatenation composes classes.** -/
theorem concat {f₁ : FramedHom S₀.word S₁.word} (hA : ReadsAs σ A S₀ S₁ u f₁)
    {f₂ : FramedHom S₁.word S₂.word} (hB : ReadsAs σ B S₁ S₂ u f₂)
    (h : A.rest (0, 1) = B.rest (0, 0)) :
    ReadsAs σ (A.concat B) S₀ S₂ u (FramedHom.comp f₁ f₂) := by
  have hC := hA.1.concat hB.1 h
  set C := A.concat B
  have hCs := hC.still u
  obtain ⟨r₀, r₁⟩ := hA.1.concat_rest hB.1
  obtain ⟨s₀, s₁⟩ := hC.still_rest u
  have h₀ : IsEndOf σ (C.still u) (0, 0) P₀ := by
    unfold IsEndOf; rw [s₀, r₀]; exact hA.isEndOf.1
  have h₂ : IsEndOf σ (C.still u) (0, 1) P₂ := by
    unfold IsEndOf; rw [s₁, r₁]; exact hB.isEndOf.2
  obtain ⟨f, hf⟩ := hCs.exists_readsAs h₀ h₂ S₀ S₂ (u := 0) (by simp)
  -- the middle configuration
  have hmid : ∀ w, ∀ t ∈ Ioo (11 / 32 : ℝ) (21 / 32),
      (C.still u).level (w, t) = A.level (0, 1) ∧ (C.still u).point (w, t) = A.point (0, 1) ∧
        (C.still u).speed (w, t) = 0 ∧
        ∀ j, (C.still u).left j (w, t) = A.left j (0, 1) ∧
          (C.still u).width j (w, t) = A.width j (0, 1) := by
    intro w t ht
    obtain ⟨e1, e2, e3, e4⟩ := hA.1.concat_eq_left hB.1 h (q := (u, t)) ht.2
    simp only [PathChart.comap, id_eq, fderiv_affineTime] at e1 e2 e3 e4
    obtain ⟨a1, a2, a3, a4⟩ := hA.1.top u (8 * t - 2)
      (show (3 / 4 : ℝ) < 8 * t - 2 by linarith [ht.1])
    refine ⟨e1.trans a1, e3.trans a2, ?_, fun j => ⟨(e4 j).1.trans (a4 j).1,
      (e4 j).2.trans (a4 j).2⟩⟩
    rw [PathChart.still_speed, e2, a3, zero_mul]
  have hr : (C.still u).rest (0, 1 / 2) = A.rest (0, 1) := by
    obtain ⟨e1, e2, -, e4⟩ := hmid 0 (1 / 2) (by norm_num)
    simp only [PathChart.rest, e1, e2, (e4 _).1, (e4 _).2]
  have hm : P₁.IsAlong (Ioo (11 / 32) (21 / 32)) (chartFamily (C.still u) σ.M)
      (readTangent σ (C.still u)) (readFraming σ (C.still u)) := by
    refine IsEndOf.isAlong (p := (0, 1 / 2)) ?_ hCs.toIsPathChart (hr ▸ hA.1.rest₁.toIsPathChart)
      isOpen_Ioo (Ioo_subset_Ioo (by norm_num) (by norm_num)) fun w t ht => ?_
    · unfold IsEndOf; rw [hr]; exact hA.isEndOf.2
    · obtain ⟨e1, e2, e3, e4⟩ := hmid w t ht
      obtain ⟨c1, c2, -, c4⟩ := hmid 0 (1 / 2) (by norm_num)
      exact ⟨e1.trans c1.symm, e2.trans c2.symm, e3,
        fun j => ⟨(e4 j).1.trans (c4 j).1.symm, (e4 j).2.trans (c4 j).2.symm⟩⟩
  -- the two halves
  have half : ∀ {a b : ℕ} {Q : PointConfig a} {Q' : PointConfig b} {T : Straightening Q}
      {T' : Straightening Q'} {E : PathChart l} {g : FramedHom T.word T'.word},
      ReadsAs σ E T T' u g → ∀ c : ℝ, c ≤ 2 → 1 ≤ c →
      ReadsAs σ ((E.still u).comap id fun q => 4 * q.2 - c) T T' 0 g := by
    intro a b Q Q' T T' E g hE c hc hc'
    exact (hE.congr_slice (u' := 0) (hE.1.still u) fun t =>
      ⟨rfl, PathChart.still_speed _ _ _, rfl, fun _ => ⟨rfl, rfl⟩⟩).comap contDiff_id
        (isEndFn_affine (by norm_num) (by linarith) (by linarith)) rfl
  have hA₁ := half hA 2 (by norm_num) (by norm_num)
  have hB₁ := half hB 1 (by norm_num) (by norm_num)
  have hscale : ∀ x : EuclideanThree,
      scaleCoords ![1, 1, 1 / 2] x = boxScale 1 (1 / 2) x := fun x => by
    refine toBox.injective ?_
    rw [toBox_boxScale]
    show (![1, 1, 1 / 2] 0 * x 0, ![1, 1, 1 / 2] 1 * x 1, ![1, 1, 1 / 2] 2 * x 2) =
      ((1 : ℝ) * x 0, x 1, (1 / 2 : ℝ) * x 2)
    simp
  have rel : ∀ (E : PathChart l) (b : EuclideanThree) (J : Set ℝ), IsOpen J → IsReading σ.I E →
      (∀ x w, height x ∈ J → boxTotal E (x, w) =
        boxTotal (C.still u) (scaleCoords ![1, 1, 1 / 2] x + b, w) ∧
        ∀ i, pathFactor E (x, w) i = ![1, 1, 1 / 2] i *
          pathFactor (C.still u) (scaleCoords ![1, 1, 1 / 2] x + b, w) i) →
      ∀ x, height x ∈ J → height x ∈ Ioo (-1 : ℝ) 2 →
        height (scaleCoords ![1, 1, 1 / 2] x + b) ∈ Ioo (-1 : ℝ) 2 →
      let z := (boxScale 1 (1 / 2) x + b, (0 : ℝ))
      ((x, (0 : ℝ)) ∈ chartFamily E σ.M ↔ z ∈ chartFamily (C.still u) σ.M) ∧
        ((x, (0 : ℝ)) ∈ chartFamily E σ.M →
          (∃ c : ℝ, 0 < c ∧ readTangent σ (C.still u) z =
            c • boxScale 1 (1 / 2) (readTangent σ E (x, 0))) ∧
          ∃ s : ℝ, readFraming σ (C.still u) z = boxScale 1 (1 / 2) (readFraming σ E (x, 0)) +
            s • boxScale 1 (1 / 2) (readTangent σ E (x, 0))) := by
    intro E b J hJ hE hT x hxJ hx hxb
    rw [← hscale]
    have hmem : (x, (0 : ℝ)) ∈ chartFamily E σ.M ↔
        (scaleCoords ![1, 1, 1 / 2] x + b, (0 : ℝ)) ∈ chartFamily (C.still u) σ.M := by
      refine and_congr (by rw [(hT x 0 hxJ).1]) (iff_of_true hx hxb)
    refine ⟨hmem, fun hy => ?_⟩
    obtain ⟨⟨c, hc, e⟩, s, e'⟩ := (isNormalRows_tangleRows σ).exists_change hCs.toIsPathChart
      hE.toIsPathChart rfl
      (a := ![1, 1, 1 / 2]) (fun i => by fin_cases i <;> norm_num) b (g := id) hJ
      (fun x w h => (hT x w h).1) (fun x w h => (hT x w h).2) hxJ hy (hmem.1 hy)
    rw [← hscale, ← hscale, e, e']
    refine ⟨⟨c⁻¹, inv_pos.2 hc, by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]; rfl⟩,
      -s * c⁻¹, ?_⟩
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, neg_smul, add_neg_cancel_right]
    rfl
  have hh : ∀ (x b : EuclideanThree), height (scaleCoords ![1, 1, 1 / 2] x + b) =
      height x / 2 + height b := fun x b => by
    rw [map_add, height_apply, scaleCoords_apply]
    simp [height_apply]
    ring
  have key : f = FramedHom.comp f₁ f₂ := by
    refine IsEndsClass.eq_comp hf.2 (hC.isStill u) hm hA₁.2 hB₁.2 (fun x hx => ?_) fun x hx => ?_
    · have := rel _ 0 (Iio (21 / 16)) isOpen_Iio hA₁.1 (fun z w hz => ?_) x
        (show height x < 21 / 16 by linarith [hx.2]) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by rw [hh, map_zero]; constructor <;> linarith [hx.1, hx.2])
      · simpa using this
      · rw [add_zero]
        obtain ⟨e1, e2, e3, e4⟩ := hA.1.concat_eq_left hB.1 h (q := (u, height z / 2))
          (show height z / 2 < 21 / 32 by linarith [show height z < 21 / 16 from hz])
        simp only [PathChart.comap, id_eq, fderiv_affineTime] at e1 e2 e3 e4
        have hph : paramHeight (scaleCoords ![1, 1, 1 / 2] z, w) = (w, height z / 2) := by
          rw [paramHeight_apply]
          simp [scaleCoords_apply, height_apply]
          ring
        have hph' : paramHeight (z, w) = (w, height z) := rfl
        have hr : 8 * (height z / 2) - 2 = 4 * height z - 2 := by ring
        rw [hr] at e1 e2 e3 e4
        refine ⟨Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_), fun i => ?_⟩
        · show boxCoord _ i _ = boxCoord _ i _
          simp only [boxCoord, hph, hph', PathChart.still, PathChart.comap, C, id_eq, e1,
            (e4 _).1, (e4 _).2]
          fin_cases i <;> simp [scaleCoords_apply]
        · simp only [boxTotal, hph, hph', PathChart.still, PathChart.comap, C, id_eq, e3]
        · simp only [pathFactor, hph, hph', PathChart.still, PathChart.comap, C, id_eq, e2,
            (e4 _).2, fderiv_affineTime, fderiv_snd]
          fin_cases i <;> simp
          ring
    · have := rel _ (toBox.symm (0, 0, 1 / 2)) (Ioi (-5 / 16)) isOpen_Ioi hB₁.1
        (fun z w hz => ?_) x (show -5 / 16 < height x by linarith [hx.1])
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by rw [hh, ← toBox_snd_snd (toBox.symm _), toBox.apply_symm_apply]
            constructor <;> linarith [hx.1, hx.2])
      · exact this
      · obtain ⟨e1, e2, e3, e4⟩ := hA.1.concat_eq_right hB.1 h (q := (u, height z / 2 + 1 / 2))
          (show 11 / 32 < height z / 2 + 1 / 2 by
            linarith [show -5 / 16 < height z from hz])
        simp only [PathChart.comap, id_eq, fderiv_affineTime] at e1 e2 e3 e4
        have hph : paramHeight (scaleCoords ![1, 1, 1 / 2] z + toBox.symm (0, 0, 1 / 2), w) =
            (w, height z / 2 + 1 / 2) := by
          rw [paramHeight_apply]
          refine Prod.ext rfl ?_
          simp only
          rw [← height_apply, hh, ← toBox_snd_snd (toBox.symm _), toBox.apply_symm_apply]
        have hph' : paramHeight (z, w) = (w, height z) := rfl
        have hr : 8 * (height z / 2 + 1 / 2) - 5 = 4 * height z - 1 := by ring
        rw [hr] at e1 e2 e3 e4
        refine ⟨Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_), fun i => ?_⟩
        · show boxCoord _ i _ = boxCoord _ i _
          simp only [boxCoord, hph, hph', PathChart.still, PathChart.comap, C, id_eq, e1,
            (e4 _).1, (e4 _).2]
          fin_cases i <;> simp [scaleCoords_apply, toBox]
        · simp only [boxTotal, hph, hph', PathChart.still, PathChart.comap, C, id_eq, e3]
        · simp only [pathFactor, hph, hph', PathChart.still, PathChart.comap, C, id_eq, e2,
            (e4 _).2, fderiv_affineTime, fderiv_snd]
          fin_cases i <;> simp
          ring
  exact key ▸ hf.congr_slice hC fun t =>
    ⟨rfl, (PathChart.still_speed C u (0, t)).symm, rfl, fun _ => ⟨rfl, rfl⟩⟩

end ReadsAs

end HigherFusion.Ribbon
