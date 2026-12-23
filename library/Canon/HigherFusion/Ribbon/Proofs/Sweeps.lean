import Canon.HigherFusion.Ribbon.Proofs.ReadingTransfer
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Sweeps

The standard paths in the boxes of a family: in the first two directions the rectangle of a point
is the standard frame of its intervals, the height waits in the middle of an interval or climbs
from one middle to the next, and the point moves only while the height waits.  Operators on
parameters and on the intervals of heights carry sweeps to sweeps.

## Main definitions

* `HigherFusion.Ribbon.frameLeft`, `HigherFusion.Ribbon.frameWidth`: the standard frame.
* `HigherFusion.Ribbon.sweep`, `HigherFusion.Ribbon.IsSweep`: sweeps and their conditions.
* `HigherFusion.Ribbon.restAt`: the sweep that waits at one place.

## Main results

* `HigherFusion.Ribbon.IsSweep.isReading`, `HigherFusion.Ribbon.sweep_reindex`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord

variable {k k' : Fin 3 → ℕ} {n l m : ℕ}

/-- How much the standard frame exceeds the gaps between the outer intervals on either side:
nothing where these are at least one apart. -/
def frameShift (J : IntSimplex n l) (p : ExtSimplex l) : ℝ :=
  (1 - Real.smoothTransition (2 * (J.a (Fin.last n) p - J.b 0 p) - 1)) *
    (J.b (Fin.last n) p - J.a 0 p)

/-- The lower end of the standard frame. -/
def frameLeft (J : IntSimplex n l) (p : ExtSimplex l) : ℝ :=
  J.b 0 p - frameShift J p

/-- The length of the standard frame. -/
def frameWidth (J : IntSimplex n l) (p : ExtSimplex l) : ℝ :=
  J.a (Fin.last n) p - J.b 0 p + 2 * frameShift J p

/-- The middle of an interval. -/
def middle (J : IntSimplex n l) (j : Fin (n + 1)) (p : ExtSimplex l) : ℝ :=
  (J.a j p + J.b j p) / 2

/-- The shift is not negative. -/
theorem frameShift_nonneg (J : IntSimplex n l) (p : ExtSimplex l) : 0 ≤ frameShift J p :=
  mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (sub_nonneg.2 (J.a_zero_lt_b_last p).le)

/-- The frame is not degenerate. -/
theorem frameWidth_pos (J : IntSimplex n l) (p : ExtSimplex l) : 0 < frameWidth J p := by
  have hL : 0 < J.b (Fin.last n) p - J.a 0 p := sub_pos.2 (J.a_zero_lt_b_last p)
  have h1 := J.a_mono 0 (Fin.last n) (Fin.zero_le _) p
  have h2 := J.b_mono 0 (Fin.last n) (Fin.zero_le _) p
  have h3 := frameShift_nonneg J p
  unfold frameWidth
  rcases le_or_gt (2 * (J.a (Fin.last n) p - J.b 0 p) - 1) 0 with h | h
  · rw [frameShift, Real.smoothTransition.zero_of_nonpos h]
    linarith
  · linarith

/-- The frame contains the gaps between the outer intervals. -/
theorem frame_contains (J : IntSimplex n l) (p : ExtSimplex l) :
    frameLeft J p ≤ J.b 0 p ∧ J.a (Fin.last n) p ≤ frameLeft J p + frameWidth J p := by
  have := frameShift_nonneg J p
  constructor <;> simp only [frameLeft, frameWidth] <;> linarith

/-- The end points of the frame and the middles are smooth. -/
theorem isSmooth_frame (J : IntSimplex n l) :
    ExtSimplex.IsSmooth (frameLeft J) ∧ ExtSimplex.IsSmooth (frameWidth J) ∧
      ∀ j, ExtSimplex.IsSmooth (middle J j) := by
  have ha := J.smooth_a
  have hb := J.smooth_b
  have hd := (ha (Fin.last n)).sub (hb 0)
  have hs : ExtSimplex.IsSmooth (frameShift J) :=
    ((ExtSimplex.isSmooth_const 1).sub ((((ExtSimplex.isSmooth_const 2).mul hd).sub
      (ExtSimplex.isSmooth_const 1)).comp_contDiff Real.smoothTransition.contDiff)).mul
      ((hb (Fin.last n)).sub (ha 0))
  exact ⟨(hb 0).sub hs, hd.add ((ExtSimplex.isSmooth_const 2).mul hs),
    fun j => ((ha j).add (hb j)).comp_contDiff (φ := fun x => x / 2) (contDiff_id.div_const 2)⟩

/-- A middle is inside the outer intervals. -/
theorem middle_mem (J : IntSimplex n l) (j : Fin (n + 1)) (p : ExtSimplex l) :
    middle J j p ∈ Icc (J.a j p) (J.b j p) ∧
      middle J j p ∈ Ioo (J.a 0 p) (J.b (Fin.last n) p) := by
  have h := J.lt j p
  have h0 := J.a_mono 0 j (Fin.zero_le _) p
  have h1 := J.b_mono j (Fin.last n) (Fin.le_last _) p
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [middle] <;> linarith

/-- The middles increase. -/
theorem middle_mono (J : IntSimplex n l) {i j : Fin (n + 1)} (h : i ≤ j) (p : ExtSimplex l) :
    middle J i p ≤ middle J j p := by
  simp only [middle]
  linarith [J.a_mono i j h p, J.b_mono i j h p]

/-- The sweep along the points `ρ` that climbs from the middle of the first of three intervals to
that of the second as `c 0` grows from zero to one, and on to that of the third with `c 1`. -/
def sweep (I : ∀ i, IntSimplex (k i) l) (i : Fin 3 → Fin (k 2 + 1))
    (ρ : ℝ × ℝ → ExtSimplex l) (c : Fin 2 → ℝ × ℝ → ℝ) : PathChart l where
  level q := middle (I 2) (i 0) (ρ q) +
    (middle (I 2) (i 1) (ρ q) - middle (I 2) (i 0) (ρ q)) * c 0 q +
    (middle (I 2) (i 2) (ρ q) - middle (I 2) (i 1) (ρ q)) * c 1 q
  speed q := (middle (I 2) (i 1) (ρ q) - middle (I 2) (i 0) (ρ q)) * fderiv ℝ (c 0) q (0, 1) +
    (middle (I 2) (i 2) (ρ q) - middle (I 2) (i 1) (ρ q)) * fderiv ℝ (c 1) q (0, 1)
  point := ρ
  left j q := frameLeft (I j.castSucc) (ρ q)
  width j q := frameWidth (I j.castSucc) (ρ q)

/-- The conditions on a sweep. -/
structure IsSweep (i : Fin 3 → Fin n) (ρ : ℝ × ℝ → ExtSimplex l)
    (c : Fin 2 → ℝ × ℝ → ℝ) : Prop where
  mono : i 0 ≤ i 1 ∧ i 1 ≤ i 2
  smooth_point : ContDiff ℝ ∞ fun q => (ρ q).1
  smooth : ∀ j, ContDiff ℝ ∞ (c j)
  deriv_nonneg : ∀ j q, 0 ≤ fderiv ℝ (c j) q (0, 1)
  flat : ∀ j q, fderiv ℝ (c j) q (0, 1) = 0 → c j q = 0 ∨ c j q = 1
  mem : ∀ j q, c j q ∈ Icc (0 : ℝ) 1
  second_le : ∀ q, c 1 q ≤ c 0 q
  moves : ∀ j q, fderiv ℝ (c j) q (0, 1) ≠ 0 → fderiv ℝ (fun q => (ρ q).1) q (0, 1) = 0
  bottom : ∀ u, ∀ t < (1 / 4 : ℝ),
    ρ (u, t) = ρ (0, 0) ∧ ∀ j, c j (u, t) = c j (0, 0) ∧ fderiv ℝ (c j) (u, t) (0, 1) = 0
  top : ∀ u, ∀ t, (3 / 4 : ℝ) < t →
    ρ (u, t) = ρ (0, 1) ∧ ∀ j, c j (u, t) = c j (0, 1) ∧ fderiv ℝ (c j) (u, t) (0, 1) = 0

/-- A function of a point of the simplex does not change where the point does not. -/
theorem fderiv_comp_point {f : ExtSimplex l → ℝ} (hf : ExtSimplex.IsSmooth f)
    {ρ : ℝ × ℝ → ExtSimplex l} (hρ : ContDiff ℝ ∞ fun q => (ρ q).1) {q e : ℝ × ℝ}
    (h : fderiv ℝ (fun q => (ρ q).1) q e = 0) : fderiv ℝ (fun q => f (ρ q)) q e = 0 := by
  obtain ⟨G, hG, hGf⟩ := hf
  have hd := ((hG.differentiable (by simp) _).hasFDerivAt.comp q
    (hρ.differentiable (by simp) q).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => (hGf (ρ q)).symm)
  rw [hd.fderiv]
  simp [h]

/-- The sweep at one place. -/
def restAt (I : ∀ i, IntSimplex (k i) l) (p : ExtSimplex l) (j : Fin (k 2 + 1)) : PathChart l where
  level _ := middle (I 2) j p
  speed _ := 0
  point _ := p
  left j _ := frameLeft (I j.castSucc) p
  width j _ := frameWidth (I j.castSucc) p

namespace IsSweep

variable {I : ∀ i, IntSimplex (k i) l} {i : Fin 3 → Fin (k 2 + 1)} {ρ : ℝ × ℝ → ExtSimplex l}
  {c : Fin 2 → ℝ × ℝ → ℝ} (hc : IsSweep i ρ c)
include hc

/-- A sweep is a reading. -/
theorem isReading : IsReading I (sweep I i ρ c) := by
  have hF := fun j : Fin 2 => isSmooth_frame (I j.castSucc)
  have hμ := (isSmooth_frame (I 2)).2.2
  have hm : ∀ j, ContDiff ℝ ∞ fun q => middle (I 2) j (ρ q) :=
    fun j => (hμ j).comp_curve hc.smooth_point
  have hd : ∀ j, Continuous fun q => fderiv ℝ (c j) q (0, 1) := fun j =>
    ((hc.smooth j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hd' := hd 0
  have hd'' := hd 1
  have hmc := fun j => (hm j).continuous
  have hw : ∀ u t, (sweep I i ρ c).speed (u, t) = 0 →
      ∃ j, (sweep I i ρ c).level (u, t) ∈
        Icc ((I 2).a j (ρ (u, t))) ((I 2).b j (ρ (u, t))) := by
    intro u t h0
    set q := (u, t)
    set p := ρ q
    have e0 : 0 ≤ middle (I 2) (i 1) p - middle (I 2) (i 0) p :=
      sub_nonneg.2 (middle_mono _ hc.mono.1 p)
    have e1 : 0 ≤ middle (I 2) (i 2) p - middle (I 2) (i 1) p :=
      sub_nonneg.2 (middle_mono _ hc.mono.2 p)
    obtain ⟨z0, z1⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg e0 (hc.deriv_nonneg 0 q))
      (mul_nonneg e1 (hc.deriv_nonneg 1 q))).1 h0
    suffices h : ∃ j : Fin 3, (sweep I i ρ c).level q = middle (I 2) (i j) p by
      obtain ⟨j, hj⟩ := h
      exact ⟨i j, hj ▸ (middle_mem _ _ p).1⟩
    have f0 : middle (I 2) (i 1) p - middle (I 2) (i 0) p = 0 ∨ c 0 q = 0 ∨ c 0 q = 1 :=
      (mul_eq_zero.1 z0).imp id (hc.flat 0 q)
    have f1 : middle (I 2) (i 2) p - middle (I 2) (i 1) p = 0 ∨ c 1 q = 0 ∨ c 1 q = 1 :=
      (mul_eq_zero.1 z1).imp id (hc.flat 1 q)
    have hle := hc.second_le q
    show ∃ j : Fin 3, middle (I 2) (i 0) p + (middle (I 2) (i 1) p - middle (I 2) (i 0) p) * c 0 q +
      (middle (I 2) (i 2) p - middle (I 2) (i 1) p) * c 1 q = middle (I 2) (i j) p
    rcases f1 with g | g | g <;> rw [g]
    · rcases f0 with e | e | e <;> rw [e]
      · exact ⟨0, by ring⟩
      · exact ⟨0, by ring⟩
      · exact ⟨1, by ring⟩
    · rcases f0 with e | e | e <;> rw [e]
      · exact ⟨0, by ring⟩
      · exact ⟨0, by ring⟩
      · exact ⟨1, by ring⟩
    · rcases f0 with e | e | e <;> rw [e]
      · exact ⟨2, by linarith⟩
      · rw [g, e] at hle
        linarith
      · exact ⟨2, by ring⟩
  have hend : ∀ u t, t < 1 / 4 ∨ 3 / 4 < t → (sweep I i ρ c).speed (u, t) = 0 := by
    intro u t h
    have e : ∀ j, fderiv ℝ (c j) (u, t) (0, 1) = 0 := fun j =>
      h.elim (fun h => ((hc.bottom u t h).2 j).2) fun h => ((hc.top u t h).2 j).2
    simp [sweep, e]
  refine
    { smooth := ((hm _).add (((hm _).sub (hm _)).mul (hc.smooth 0))).add
        (((hm _).sub (hm _)).mul (hc.smooth 1))
      smooth_point := hc.smooth_point
      smooth_left := fun j => (hF j).1.comp_curve hc.smooth_point
      smooth_width := fun j => (hF j).2.1.comp_curve hc.smooth_point
      continuous_speed := (((hmc _).sub (hmc _)).mul hd').add (((hmc _).sub (hmc _)).mul hd'')
      width_pos := fun j q => frameWidth_pos _ _
      contains := fun u t _ j => frame_contains _ _
      climb_or_wait := fun u t _ => ?_
      between := fun u t _ => ?_
      waits := fun u t _ ht => hw u t (hend u t ?_)
      bottom := fun u t ht => ?_
      top := fun u t ht => ?_ }
  · by_cases h0 : (sweep I i ρ c).speed (u, t) = 0
    · exact .inr ⟨h0, hw u t h0⟩
    have hρ : fderiv ℝ (fun q => (ρ q).1) (u, t) (0, 1) = 0 := by
      by_contra hne
      have e : ∀ j, fderiv ℝ (c j) (u, t) (0, 1) = 0 := fun j => by
        by_contra h
        exact hne (hc.moves j _ h)
      exact h0 (by simp [sweep, e])
    refine .inl ⟨lt_of_le_of_ne (add_nonneg
      (mul_nonneg (sub_nonneg.2 (middle_mono _ hc.mono.1 _)) (hc.deriv_nonneg 0 _))
      (mul_nonneg (sub_nonneg.2 (middle_mono _ hc.mono.2 _)) (hc.deriv_nonneg 1 _))) (Ne.symm h0),
      ?_, hρ, fun j => ⟨fderiv_comp_point (hF j).1 hc.smooth_point hρ,
        fderiv_comp_point (hF j).2.1 hc.smooth_point hρ⟩⟩
    have hμ' := fun j => fderiv_comp_point (hμ j) hc.smooth_point hρ
    have dm := fun j => ((hm j).differentiable (by simp) (u, t)).hasFDerivAt
    have dc := fun j => ((hc.smooth j).differentiable (by simp) (u, t)).hasFDerivAt
    refine (congrArg (fun L => L (0, 1)) ((dm (i 0)).add (((dm (i 1)).sub (dm (i 0))).mul (dc 0))
      |>.add (((dm (i 2)).sub (dm (i 1))).mul (dc 1))).fderiv).trans ?_
    simp [hμ', sweep]
  · set q := (u, t)
    set p := ρ q
    have m0 := (middle_mem (I 2) (i 0) p).2
    have m1 := (middle_mem (I 2) (i 1) p).2
    have m2 := (middle_mem (I 2) (i 2) p).2
    have c0 := hc.mem 0 q
    have c1 := hc.mem 1 q
    have hle := hc.second_le q
    show middle (I 2) (i 0) p + _ * _ + _ * _ ∈ _
    have e0 := middle_mono (I 2) hc.mono.1 p
    have e1 := middle_mono (I 2) hc.mono.2 p
    refine ⟨lt_of_lt_of_le m0.1 (show middle (I 2) (i 0) p ≤ _ from ?_), lt_of_le_of_lt ?_ m2.2⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 e0) c0.1, mul_nonneg (sub_nonneg.2 e1) c1.1]
    · nlinarith [mul_nonneg (sub_nonneg.2 e0) (sub_nonneg.2 c0.2),
        mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 c1.2)]
  · rcases not_and_or.1 ht with h | h
    · exact .inl (by linarith [not_lt.1 h])
    · exact .inr (by linarith [not_lt.1 h])
  · obtain ⟨e, e'⟩ := hc.bottom u t ht
    refine ⟨?_, e, hend u t (.inl ht), fun j => ⟨?_, ?_⟩⟩ <;> simp only [sweep, e, (e' _).1]
  · obtain ⟨e, e'⟩ := hc.top u t ht
    refine ⟨?_, e, hend u t (.inr ht), fun j => ⟨?_, ?_⟩⟩ <;> simp only [sweep, e, (e' _).1]

omit hc in
/-- A sweep rests at a place where it waits at a middle. -/
theorem _root_.HigherFusion.Ribbon.sweep_rest {q : ℝ × ℝ} {j : Fin (k 2 + 1)}
    (h : middle (I 2) (i 0) (ρ q) + (middle (I 2) (i 1) (ρ q) - middle (I 2) (i 0) (ρ q)) * c 0 q +
      (middle (I 2) (i 2) (ρ q) - middle (I 2) (i 1) (ρ q)) * c 1 q = middle (I 2) j (ρ q)) :
    (sweep I i ρ c).rest q = restAt I (ρ q) j := by
  simp only [PathChart.rest, sweep, restAt, h]

end IsSweep

/-- Waiting at one place is a reading. -/
theorem isReading_restAt (I : ∀ i, IntSimplex (k i) l) (p : ExtSimplex l) (j : Fin (k 2 + 1)) :
    IsReading I (restAt I p j) := by
  have h : IsSweep (fun _ => j) (fun _ => p) fun _ _ => 0 :=
    { mono := ⟨le_rfl, le_rfl⟩
      smooth_point := contDiff_const
      smooth := fun _ => contDiff_const
      deriv_nonneg := by simp
      flat := by simp
      mem := by simp
      second_le := by simp
      moves := by simp
      bottom := by simp
      top := by simp }
  convert h.isReading (I := I)
  simp [sweep, restAt]

/-- Selections that keep the outer intervals in the first two directions. -/
def KeepsFrame (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) : Prop :=
  ∀ j : Fin 2, g j.castSucc 0 = 0 ∧ g j.castSucc (Fin.last _) = Fin.last _

variable {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)} (I : ∀ i, IntSimplex (k i) l)
  (hg : KeepsFrame g)
include hg

/-- Selecting intervals keeps the frames. -/
theorem frame_reindex (j : Fin 2) :
    frameLeft ((I j.castSucc).reindex (g j.castSucc)) = frameLeft (I j.castSucc) ∧
      frameWidth ((I j.castSucc).reindex (g j.castSucc)) = frameWidth (I j.castSucc) := by
  constructor <;> funext p <;>
    simp only [frameLeft, frameWidth, frameShift, IntSimplex.reindex, (hg j).1, (hg j).2]

/-- A sweep of selected intervals is a sweep. -/
theorem sweep_reindex (i : Fin 3 → Fin (k' 2 + 1)) (ρ : ℝ × ℝ → ExtSimplex l)
    (c : Fin 2 → ℝ × ℝ → ℝ) :
    sweep (fun a => (I a).reindex (g a)) i ρ c = sweep I (g 2 ∘ i) ρ c := by
  simp only [sweep, (frame_reindex I hg _).1, (frame_reindex I hg _).2]
  rfl

/-- Waiting in a selected interval. -/
theorem restAt_reindex (p : ExtSimplex l) (j : Fin (k' 2 + 1)) :
    restAt (fun a => (I a).reindex (g a)) p j = restAt I p (g 2 j) := by
  simp only [restAt, (frame_reindex I hg _).1, (frame_reindex I hg _).2]
  rfl

omit hg in
/-- A family read along a path in the boxes of selected intervals stays in them. -/
theorem _root_.HigherFusion.Ribbon.IsReading.mem_reindex {σ : OrientedTangSimplex k l}
    {D : PathChart l} (hD : IsReading (σ.reindex g).I D)
    (hg : KeepsFrame g) {y : EuclideanThree × ℝ} (hy : y ∈ chartFamily D σ.M) :
    boxTotal D y ∈ (σ.reindex g).M := by
  refine ⟨hy.1, fun i => ?_⟩
  obtain rfl | hi := eq_or_ne i 2
  · exact hD.between y.2 _ hy.2
  have hb := σ.subset_box _ hy.1 i
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, j.castSucc = i :=
    ⟨⟨i.val, by have := i.isLt; have : i.val ≠ 2 := fun e => hi (Fin.ext e); omega⟩, Fin.ext rfl⟩
  show (σ.I _).a (g _ 0) _ < _ ∧ _ < (σ.I _).b (g _ (Fin.last _)) _
  rw [(hg j).1, (hg j).2]
  exact hb

end HigherFusion.Ribbon
