/-
The exterior and the dug faces of a row of clasps in the square model.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Collar
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Model
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Tangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior

/-!
# The exterior in the square model

The straightening keeps the cube, its walls and its two faces, carries the exterior of a row of
clasps onto the cube off the open square tubes, and carries each dug face onto the level `0` of
the collar of that face.

## Main results

* `FiniteTypeFoundations.Clasp.exists_exteriorModel`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

variable {g : ℕ}

/-- The component of a face in the slab of handle `i`. -/
def faceArc : Bool → Fin g → ArcIndex g g
  | true => Sum.inl
  | false => Sum.inr

theorem exists_eq_faceArc (a : ArcIndex g g) : ∃ i, a = faceArc (ArcIndex.isTop a) i := by
  rcases a with i | i <;> exact ⟨i, rfl⟩

theorem isTop_faceArc (top : Bool) (i : Fin g) :
    ArcIndex.isTop (faceArc top i) = top := by
  cases top <;> rfl

theorem pair_faceArc (top : Bool) (i : Fin g) : pair (faceArc top i) = i := by
  cases top <;> rfl

/-- A point of a closed tube is in its slab. -/
theorem abs_chart_claspTube (top : Bool) (i : Fin g) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    |(chart i (claspTube (faceArc top i) (t, w))).1| ≤ 120 := by
  have h := (abs_claspTube_le (faceArc top i) t hw).1
  rw [pair_faceArc] at h
  rw [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)]
  linarith

/-- A point of the row of clasps as a point of space. -/
def spacePoint (x : (claspBottomTop g).carrier) : Space :=
  Subtype.val (p := fun q : Space => q ∈ standardCube) x

theorem spacePoint_mem (x : (claspBottomTop g).carrier) : spacePoint x ∈ standardCube :=
  Subtype.prop (p := fun q : Space => q ∈ standardCube) x

theorem continuous_spacePoint : Continuous (spacePoint (g := g)) :=
  continuous_subtype_val

/-- The points of the open tubes of a face. -/
def claspTubes (g : ℕ) (top : Bool) : Set Space :=
  ⋃ i : Fin g, claspTube (faceArc top i) '' (Icc 0 1 ×ˢ Metric.ball (0 : ℂ) 1)

/-- The points of the exterior, in space. -/
theorem coe_mem_exterior_iff (x : (claspBottomTop g).carrier) :
    x ∈ (claspBottomTop g).exterior ↔ ∀ top, (spacePoint x) ∉ claspTubes g top := by
  simp only [BottomTopTangle.exterior, mem_compl_iff, mem_iUnion, not_exists, claspTubes,
    mem_image, BottomTopTangle.openTube]
  constructor
  · rintro h top i ⟨t, w⟩ ⟨⟨ht, hw⟩, e⟩
    rw [mem_ball_zero_iff] at hw
    exact h (faceArc top i)
      (⟨t, ht⟩, ⟨w, mem_closedBall_zero_iff.2 (hw.le.trans one_le_two)⟩) ⟨hw, Subtype.ext e⟩
  · rintro h a ⟨t, w⟩ ⟨hw, rfl⟩
    obtain ⟨i, hi⟩ := exists_eq_faceArc a
    refine h (ArcIndex.isTop a) i ((t : ℝ), (w : ℂ)) ⟨⟨t.2, mem_ball_zero_iff.2 hw⟩, ?_⟩
    rw [← hi]; rfl

/-- A point of a face of the cube is on the boundary. -/
theorem mem_modelSurface_of_height {top : Bool} {q : Space} (hq : q ∈ standardCube)
    (hz : q 2 = faceHeight top) : q ∈ modelSurface 0 0 :=
  mem_modelSurface_zero.2 ⟨hq, fun h => by cases top <;> simp [hz, faceHeight] at h⟩

/-- **The exterior and the dug faces in the square model.** -/
theorem exists_exteriorModel (g : ℕ) :
    ∃ Θ : Space ≃ₜ Space,
      (∀ q, Θ q ∈ standardCube ↔ q ∈ standardCube) ∧
      (∀ q, max |q 0| |q 1| = 1 → Θ q = q) ∧
      ((fun x : (claspBottomTop g).carrier => Θ (spacePoint x)) '' (claspBottomTop g).exterior =
        {q | q ∈ standardCube ∧ q ∉ openSquares g true 5 ∧ q ∉ openSquares g false 5}) ∧
      ∀ top, (fun x : (claspBottomTop g).carrier => Θ (spacePoint x)) ''
        (claspBottomTop g).dugFace top = collarLevel g top 0 := by
  obtain ⟨Θ, hfix, hz, hmodel⟩ := exists_squareModel g
  have hwall : ∀ q : Space, (∀ i : Fin g, ¬(|(chart i q).1| < 120 ∧ |(chart i q).2.1| < 239)) →
      Θ q = q := fun q h => hfix q fun i => by
    rcases lt_or_ge |(chart i q).1| 120 with h' | h'
    exacts [Or.inr (not_lt.1 fun h'' => h i ⟨h', h''⟩), Or.inl h']
  have hnear : ∀ (q : Space) (i : Fin g), |(chart i q).1| < 120 ∧ |(chart i q).2.1| < 239 →
      |q 0| < 1 ∧ |q 1| < 1 := by
    rintro q i ⟨h0, h1⟩
    simp only [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)] at h0 h1
    exact ⟨abs_zero_lt_one (i := i) (by linarith), by linarith⟩
  have hcube : ∀ q, Θ q ∈ standardCube ↔ q ∈ standardCube := by
    intro q
    by_cases h : ∀ i : Fin g, ¬(|(chart i q).1| < 120 ∧ |(chart i q).2.1| < 239)
    · rw [hwall q h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ : ∃ j : Fin g,
        |(chart j (Θ q)).1| < 120 ∧ |(chart j (Θ q)).2.1| < 239 := by
      by_contra hc
      push Not at hc
      have e := Θ.injective (hwall (Θ q) fun j hj => absurd hj.2 (not_lt.2 (hc j hj.1)))
      exact absurd hi.2 (not_lt.2 (hc i (by rw [e]; exact hi.1) |>.trans_eq (by rw [e])))
    constructor <;> intro h'
    · refine ⟨(hnear q i hi).1.le, (hnear q i hi).2.le, ?_⟩
      rcases le_or_gt (9 / 10) |q 2| with hh | hh
      · rw [← (hz q).1 hh]; exact h'.2.2
      · linarith
    · refine ⟨(hnear _ j hj).1.le, (hnear _ j hj).2.le, ?_⟩
      rcases le_or_gt (9 / 10) |Θ q 2| with hh | hh
      · rw [(hz q).2 hh]; exact h'.2.2
      · linarith
  have hface : ∀ (top : Bool) q, Θ q 2 = faceHeight top ↔ q 2 = faceHeight top := by
    intro top q
    have h1 : |faceHeight top| = 1 := by cases top <;> simp [faceHeight]
    constructor <;> intro h
    · rw [← (hz q).2 (by rw [h, h1]; norm_num), h]
    · rw [(hz q).1 (by rw [h, h1]; norm_num), h]
  have hopen : ∀ (top : Bool) q, q ∈ standardCube →
      (Θ q ∈ openSquares g top 5 ↔ q ∈ claspTubes g top) := by
    intro top q hq
    have hiff : ∀ i : Fin g, |(chart i q).1| ≤ 120 →
        (hookDist (hookView top i (Θ q)) < 5 ↔
          q ∈ claspTube (faceArc top i) '' (Icc 0 1 ×ˢ Metric.ball (0 : ℂ) 1)) := fun i hi => by
      obtain ⟨-, h1, h2⟩ := hmodel i q hi hq.2.2
      rw [← mem_squareTop_iff]
      cases top
      exacts [h2, h1]
    simp only [openSquares, claspTubes, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, (hiff i ?_).1 hi⟩
      by_contra hc
      by_cases h : ∃ j : Fin g, |(chart j q).1| ≤ 120
      · obtain ⟨j, hj⟩ := h
        have hne : j ≠ i := fun e => hc (e ▸ hj)
        linarith [le_abs_chart_of_ne hne (hmodel j q hj hq.2.2).1,
          (abs_chart_le_of_hookDist (hi.le.trans (by norm_num))).1]
      · rw [not_exists] at h
        rw [hfix q fun j => Or.inl (not_le.1 (h j)).le] at hi
        exact hc ((abs_chart_le_of_hookDist (hi.le.trans (by norm_num))).1.trans (by norm_num))
    · rintro ⟨i, hi⟩
      refine ⟨i, (hiff i ?_).2 hi⟩
      obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hi
      rw [mem_ball_zero_iff] at hw
      exact abs_chart_claspTube top i t (hw.le.trans one_le_two)
  have hmem : ∀ p, (∀ top, p ∉ claspTubes g top) → ∀ hp : p ∈ standardCube,
      (⟨p, hp⟩ : standardCube) ∈ (claspBottomTop g).exterior :=
    fun p h hp => (coe_mem_exterior_iff (g := g) ⟨p, hp⟩).2 h
  refine ⟨Θ, hcube, fun q hq => ?_, ?_, fun top => ?_⟩
  · refine hwall q fun i hi => ?_
    linarith [max_lt (hnear q i hi).1 (hnear q i hi).2]
  · ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := (coe_mem_exterior_iff x).1 hx
      exact ⟨(hcube _).2 (spacePoint_mem x), fun ho => h true ((hopen true _ (spacePoint_mem x)).1 ho),
        fun ho => h false ((hopen false _ (spacePoint_mem x)).1 ho)⟩
    · rintro ⟨hq, ht, hb⟩
      have hp : Θ.symm q ∈ standardCube := (hcube _).1 (by rwa [Θ.apply_symm_apply])
      refine ⟨⟨Θ.symm q, hp⟩, hmem _ (fun top hc => ?_) hp, Θ.apply_symm_apply q⟩
      have := (hopen top _ hp).2 hc
      rw [Θ.apply_symm_apply] at this
      cases top
      exacts [hb this, ht this]
  have hlim : ∀ q ∈ standardCube, q ∈ closedSquares g top 5 →
      ∃ (i : Fin g) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 ∧ ‖w‖ ≤ 1 ∧
        claspTube (faceArc top i) (t, w) = Θ.symm q := by
    intro q hq hc
    let K : Set Space :=
      ⋃ i : Fin g, claspTube (faceArc top i) '' (Icc 0 1 ×ˢ Metric.closedBall (0 : ℂ) 1)
    have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).image
        (contDiff_claspTube _).continuous).isClosed
    have h : Θ.symm q ∈ K := by
      refine hK.closure_subset
        (map_mem_closure Θ.symm.continuous (mem_closure_openSquares hq hc) ?_)
      rintro p ⟨hp, ho⟩
      have hp' : Θ.symm p ∈ standardCube := (hcube _).1 (by rwa [Θ.apply_symm_apply])
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hopen top _ hp').1 (by rwa [Θ.apply_symm_apply]))
      exact mem_iUnion.2 ⟨i, image_mono (prod_mono le_rfl Metric.ball_subset_closedBall) hi⟩
    obtain ⟨i, ⟨t, w⟩, ⟨ht, hw⟩, e⟩ := mem_iUnion.1 h
    exact ⟨i, t, w, ht, mem_closedBall_zero_iff.1 hw, e⟩
  have hwidth : collarWidth 0 = 5 ∧ collarHeight 0 = 1 := by
    simp [collarWidth, collarHeight, collarTime_of_mem (s := 0) (by norm_num)]
  have hface' : ∀ z : ℝ, faceHeight top * z = 1 ↔ z = faceHeight top := fun z => by
    cases top <;> simp [faceHeight, neg_eq_iff_eq_neg]
  ext q
  simp only [collarLevel, mem_ofPred_eq, hwidth.1, hwidth.2, hface']
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hq : Θ (spacePoint x) ∈ standardCube := (hcube _).2 (spacePoint_mem x)
    have hle : faceHeight top * Θ (spacePoint x) 2 ≤ 1 :=
      (le_abs_self _).trans (by rw [abs_faceHeight_mul]; exact hq.2.2)
    have hext : x ∈ (claspBottomTop g).exterior → Θ (spacePoint x) ∉ openSquares g top 5 :=
      fun hx ho => (coe_mem_exterior_iff x).1 hx top ((hopen top _ (spacePoint_mem x)).1 ho)
    refine ⟨hq, ?_⟩
    rcases hx with ⟨⟨p, hp, rfl⟩, hx⟩ | hx
    · exact Or.inl ⟨(hface top _).2 hp, hext hx⟩
    obtain ⟨a, ha, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion₂.1 hx
    refine Or.inr ⟨hle, ?_,
      hext ((claspBottomTop g).tube_mem_exterior a (t, w) (le_of_eq (Eq.symm hw)))⟩
    obtain ⟨i, rfl⟩ : ∃ i, a = faceArc top i := ha ▸ exists_eq_faceArc a
    show Θ (claspTube (faceArc top i) ((t : ℝ), (w : ℂ))) ∈ _
    have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; norm_num
    refine isClosed_closedSquares.closure_subset ?_
    rw [show ((t : ℝ), (w : ℂ)) = ((t : ℝ), (1 : ℝ) • (w : ℂ)) by rw [one_smul]]
    refine map_mem_closure (f := fun r : ℝ => Θ (claspTube (faceArc top i) ((t : ℝ), r • (w : ℂ))))
      (Θ.continuous.comp ((contDiff_claspTube _).continuous.comp (by fun_prop))) hcl fun r hr => ?_
    have hr' : ‖r • (w : ℂ)‖ < 1 := by
      rw [norm_smul, show ‖(w : ℂ)‖ = 1 from hw, mul_one, Real.norm_eq_abs, abs_of_pos hr.1]
      exact hr.2
    have hc := claspTube_mem_standardCube (g := g) (faceArc top i)
      (t, ⟨r • (w : ℂ), mem_closedBall_zero_iff.2 (hr'.le.trans one_le_two)⟩)
    exact openSquares_subset_closedSquares
      ((hopen _ _ hc).2 (mem_iUnion.2 ⟨i, _, ⟨t.2, mem_ball_zero_iff.2 hr'⟩, rfl⟩))
  · rintro ⟨hq, h⟩
    have hlev : q ∈ collarLevel g top 0 := by
      simp only [collarLevel, mem_ofPred_eq, hwidth.1, hwidth.2, hface']; exact ⟨hq, h⟩
    have hp : Θ.symm q ∈ standardCube := (hcube _).1 (by rwa [Θ.apply_symm_apply])
    have hn : q ∉ openSquares g top 5 := by
      rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
    have hx : (⟨Θ.symm q, hp⟩ : standardCube) ∈ (claspBottomTop g).exterior := by
      refine hmem _ (fun top' hc => ?_) hp
      have ho := (hopen top' _ hp).2 hc
      rw [Θ.apply_symm_apply] at ho
      rcases Bool.eq_or_eq_not top' top with e | e <;> subst e
      · exact hn ho
      · exact collarLevel_notMem_not hlev (closedSquares_mono (by norm_num)
          (openSquares_subset_closedSquares ho))
    refine ⟨⟨Θ.symm q, hp⟩, ?_, Θ.apply_symm_apply q⟩
    rcases h with ⟨h1, -⟩ | ⟨-, hc, -⟩
    · have h2 : Θ.symm q 2 = faceHeight top := (hface top _).1 (by rwa [Θ.apply_symm_apply])
      exact Or.inl ⟨⟨⟨Θ.symm q, mem_modelSurface_of_height hp h2⟩, h2, rfl⟩, hx⟩
    · obtain ⟨i, t, w, ht, hw, e⟩ := hlim q hq hc
      let p : TubeDomain :=
        (⟨t, ht⟩, ⟨w, mem_closedBall_zero_iff.2 (hw.trans one_le_two)⟩)
      have e' : (claspBottomTop g).tube (faceArc top i) p = ⟨Θ.symm q, hp⟩ := Subtype.ext e
      refine Or.inr (mem_iUnion₂.2 ⟨faceArc top i, isTop_faceArc top i, p, ?_, e'⟩)
      refine le_antisymm hw (((claspBottomTop g).tube_mem_exterior_iff (faceArc top i) p).1 ?_)
      rw [e']
      exact hx

end Clasp

end FiniteTypeFoundations

end
