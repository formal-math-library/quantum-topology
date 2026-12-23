import Canon.HigherFusion.Ribbon.Proofs.EndsTensor
import Canon.HigherFusion.Ribbon.Proofs.PartReadings

/-!
# Readings split by an interval

If the middle of the rectangle of a path lies in an interval of the first direction at all times,
the halves of the path read the restrictions to the intervals up to and from that interval.  The
configurations in the rectangle are then juxtapositions of those in the halves, with half the
speeds, and the class read along the path is the tensor product of those read along the halves.

## Main definitions

* `HigherFusion.Ribbon.IsPartSelection`: a selection of intervals that fits a part of a path.
* `HigherFusion.Ribbon.IsSplit`: two selections for the halves.

## Main results

* `HigherFusion.Ribbon.IsPartSelection.isReading`, `HigherFusion.Ribbon.IsPartSelection.agrees`.
* `HigherFusion.Ribbon.IsSplit.isEndOf`: configurations are juxtapositions.
* `HigherFusion.Ribbon.IsSplit.heq_tensor`: classes are tensor products.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k k' k₁ k₂ : Fin 3 → ℕ} {l : ℕ}

/-- The selection `g` fits the part over `[a, a + r]` of the path: outside the first direction it
keeps the outer intervals and every interval of heights, and in the first direction each side of
the part lies in its outer selected interval unless that is an outer interval. -/
structure IsPartSelection (σ : OrientedTangSimplex k l)
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (D : PathChart l) (a r : ℝ) : Prop where
  pos : 0 < r
  nonneg : 0 ≤ a
  le_one : a + r ≤ 1
  keeps : ∀ i : Fin 3, i ≠ 0 → g i 0 = 0 ∧ g i (Fin.last _) = Fin.last _
  onto : Surjective (g 2)
  contains : ∀ z, D.left 0 z + a * D.width 0 z ≤ (σ.I 0).b (g 0 0) (D.point z) ∧
    (σ.I 0).a (g 0 (Fin.last _)) (D.point z) ≤ D.left 0 z + (a + r) * D.width 0 z
  lower : g 0 0 = 0 ∨ ∀ z, (σ.I 0).a (g 0 0) (D.point z) ≤ D.left 0 z + a * D.width 0 z
  upper : g 0 (Fin.last _) = Fin.last _ ∨
    ∀ z, D.left 0 z + (a + r) * D.width 0 z ≤ (σ.I 0).b (g 0 (Fin.last _)) (D.point z)

namespace IsPartSelection

variable {σ : OrientedTangSimplex k l} {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
  {D : PathChart l} {a r : ℝ}

/-- The conditions pass to a path that rests at a place. -/
theorem rest (h : IsPartSelection σ g D a r) (q : ℝ × ℝ) :
    IsPartSelection σ g (D.rest q) a r :=
  { h with
    contains := fun _ => h.contains q
    lower := h.lower.imp_right fun hl _ => hl q
    upper := h.upper.imp_right fun hu _ => hu q }

variable (h : IsPartSelection σ g D a r)
include h

/-- The selection has all intervals of heights. -/
theorem exists_interval {z : ℝ × ℝ}
    (hz : ∃ m, D.level z ∈ Icc ((σ.I 2).a m (D.point z)) ((σ.I 2).b m (D.point z))) :
    ∃ m, D.level z ∈ Icc (((σ.reindex g).I 2).a m (D.point z))
      (((σ.reindex g).I 2).b m (D.point z)) := by
  obtain ⟨m, hm⟩ := hz
  obtain ⟨m', rfl⟩ := h.onto m
  exact ⟨m', hm⟩

/-- A part of a path in the boxes is one in those of the selection. -/
theorem isPathChart (hD : IsPathChart σ.I D) :
    IsPathChart (σ.reindex g).I (D.part a r) ∧ IsPathChart (σ.reindex g).I D := by
  have keep : ∀ j : Fin 2, j ≠ 0 → ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2,
      D.left j (u, t) ≤ ((σ.reindex g).I j.castSucc).b 0 (D.point (u, t)) ∧
        ((σ.reindex g).I j.castSucc).a (Fin.last _) (D.point (u, t)) ≤
          D.left j (u, t) + D.width j (u, t) := fun j hj u t ht => by
    show _ ≤ (σ.I j.castSucc).b (g _ 0) _ ∧ (σ.I j.castSucc).a (g _ _) _ ≤ _
    obtain ⟨e0, e1⟩ := h.keeps j.castSucc fun e => hj (Fin.castSucc_eq_zero_iff.1 e)
    rw [e0, e1]
    exact hD.contains u t ht j
  have between : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2, D.level (u, t) ∈
      Ioo (((σ.reindex g).I 2).a 0 (D.point (u, t)))
        (((σ.reindex g).I 2).b (Fin.last _) (D.point (u, t))) := fun u t ht => by
    show _ ∈ Ioo ((σ.I 2).a (g 2 0) _) ((σ.I 2).b (g 2 _) _)
    rw [(h.keeps 2 (by decide)).1, (h.keeps 2 (by decide)).2]
    exact hD.between u t ht
  have waits : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2, t ∉ Ioo (0 : ℝ) 1 →
      ∃ m, D.level (u, t) ∈ Icc (((σ.reindex g).I 2).a m (D.point (u, t)))
        (((σ.reindex g).I 2).b m (D.point (u, t))) := fun u t ht ht' =>
    h.exists_interval (hD.waits u t ht ht')
  have w := fun j z => hD.width_pos j z
  constructor
  · exact
      { smooth := hD.smooth
        smooth_point := hD.smooth_point
        smooth_left := fun j => by
          simp only [PathChart.part]
          split_ifs
          exacts [(hD.smooth_left 0).add (contDiff_const.mul (hD.smooth_width 0)),
            hD.smooth_left j]
        smooth_width := fun j => by
          simp only [PathChart.part]
          split_ifs
          exacts [contDiff_const.mul (hD.smooth_width 0), hD.smooth_width j]
        continuous_speed := hD.continuous_speed
        width_pos := fun j z => by
          simp only [PathChart.part]
          split_ifs
          exacts [mul_pos h.pos (w 0 z), w j z]
        contains := fun u t ht j => by
          simp only [PathChart.part]
          split_ifs with hj
          · subst hj
            refine ⟨(h.contains _).1, (h.contains (u, t)).2.trans ?_⟩
            linarith
          · exact keep j hj u t ht
        climb_or_wait := fun u t ht => by
          rcases hD.climb_or_wait u t ht with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1⟩
          · refine .inl ⟨h0, h1, h2, fun j => ?_⟩
            simp only [PathChart.part]
            split_ifs
            · have dl := ((hD.smooth_left 0).differentiable (by simp) (u, t)).hasFDerivAt
              have dw := ((hD.smooth_width 0).differentiable (by simp) (u, t)).hasFDerivAt
              refine ⟨(congrArg (fun L => L (0, 1)) (dl.add (dw.const_mul a)).fderiv).trans ?_,
                (congrArg (fun L => L (0, 1)) (dw.const_mul r).fderiv).trans ?_⟩
              all_goals simp [(h3 0).1, (h3 0).2]
            · exact h3 j
          · exact .inr ⟨h0, h.exists_interval h1⟩
        between := between
        waits := waits }
  · exact
      { hD with
        contains := fun u t ht j => by
          by_cases hj : j = 0
          · subst hj
            obtain ⟨c1, c2⟩ := h.contains (u, t)
            have ha := mul_nonneg h.nonneg (w 0 (u, t)).le
            have hb := mul_le_mul_of_nonneg_right h.le_one (w 0 (u, t)).le
            refine ⟨le_trans ?_ c1, c2.trans ?_⟩ <;> linarith
          · exact keep j hj u t ht
        climb_or_wait := fun u t ht =>
          (hD.climb_or_wait u t ht).imp_right fun ⟨h0, h1⟩ => ⟨h0, h.exists_interval h1⟩
        between := between
        waits := waits }

/-- The family and its selection have the same curves and rows in the part. -/
theorem agrees (hD : IsPathChart σ.I D) : AgreesInPart σ (σ.reindex g) D a r := by
  have hmem : ∀ w : EuclideanThree × ℝ, w ∈ chartFamily D σ.M →
      (toBox w.1).1 ∈ Ioo a (a + r) → boxTotal D w ∈ (σ.reindex g).M := by
    intro w hw hx
    refine ⟨hw.1, fun i => ?_⟩
    show (σ.I i).a (g i 0) _ < _ ∧ _ < (σ.I i).b (g i (Fin.last _)) _
    have hb := σ.subset_box _ hw.1 i
    by_cases hi : i = 0
    · subst hi
      have e : (toBox w.1).1 = w.1 0 := rfl
      rw [e] at hx
      have hW := hD.width_pos 0 (paramHeight w)
      have l1 := mul_lt_mul_of_pos_left hx.1 hW
      have l2 := mul_lt_mul_of_pos_left hx.2 hW
      refine ⟨h.lower.elim (fun e0 => e0 ▸ hb.1) fun hl => ?_,
        h.upper.elim (fun e1 => e1 ▸ hb.2) fun hu => ?_⟩
      · have := hl (paramHeight w)
        simp only [boxTotal, boxCoord, Matrix.cons_val_zero]
        linarith
      · have := hu (paramHeight w)
        simp only [boxTotal, boxCoord, Matrix.cons_val_zero]
        linarith
    · obtain ⟨e0, e1⟩ := h.keeps i hi
      rw [e0, e1]
      exact hb
  exact ⟨h.pos, hD, (h.isPathChart hD).2, (h.isPathChart hD).1,
    fun w hx => ⟨fun hw => ⟨hw.1.1, hw.2⟩, fun hw => ⟨hmem w hw hx, hw.2⟩⟩,
    fun w hw hx => funext fun j => funext fun i => by
      simp only [chartRow, tangleRows_reindex g σ (hmem w hw hx)]⟩

end IsPartSelection

/-- Multiplying the speeds by two inverse numbers changes nothing. -/
theorem PointConfig.rescale_rescale {m : ℕ} (P : PointConfig m) {c d : ℝ} (hc : 0 < c)
    (hd : 0 < d) (h : d * c = 1) : (P.rescale hc).rescale hd = P := by
  cases P
  simp [PointConfig.rescale, ← mul_assoc, h]

/-- The halves of the path read the selections `g₁` and `g₂`, and the plane between them lies in
an interval of the first direction. -/
structure IsSplit (σ : OrientedTangSimplex k l)
    (g₁ : ∀ i : Fin 3, Fin (k₁ i + 1) →o Fin (k i + 1))
    (g₂ : ∀ i : Fin 3, Fin (k₂ i + 1) →o Fin (k i + 1)) (D : PathChart l) : Prop where
  left : IsPartSelection σ g₁ D 0 (1 / 2)
  right : IsPartSelection σ g₂ D (1 / 2) (1 / 2)
  cut : ∀ z, ∃ j, D.left 0 z + D.width 0 z / 2 ∈
    Icc ((σ.I 0).a j (D.point z)) ((σ.I 0).b j (D.point z))

namespace IsSplit

variable {σ : OrientedTangSimplex k l} {g₁ : ∀ i : Fin 3, Fin (k₁ i + 1) →o Fin (k i + 1)}
  {g₂ : ∀ i : Fin 3, Fin (k₂ i + 1) →o Fin (k i + 1)} {D : PathChart l}

/-- The conditions pass to a path that rests at a place. -/
theorem rest (h : IsSplit σ g₁ g₂ D) (q : ℝ × ℝ) : IsSplit σ g₁ g₂ (D.rest q) :=
  ⟨h.left.rest q, h.right.rest q, fun _ => h.cut q⟩

variable (h : IsSplit σ g₁ g₂ D)
include h

/-- The family avoids the plane between the halves. -/
theorem ne_half {y : EuclideanThree × ℝ} (hy : y ∈ chartFamily D σ.M) :
    (toBox y.1).1 ≠ 1 / 2 := by
  intro e
  have e' : y.1 0 = 1 / 2 := e
  obtain ⟨j, hj⟩ := h.cut (paramHeight y)
  refine not_mem_slab_of_ne_two σ.toPBordSimplex (i := 0) (by decide) hy.1 j ?_
  have hc : (boxTotal D y).2.1 0 = D.left 0 (paramHeight y) + D.width 0 (paramHeight y) / 2 := by
    simp [boxTotal, boxCoord, e']
    ring
  rw [hc]
  exact hj

/-- **Configurations are juxtapositions**, with half the speeds. -/
theorem isEndOf (hD : IsReading σ.I D) {q : ℝ × ℝ}
    (hq : ∃ m, D.level q ∈ Icc ((σ.I 2).a m (D.point q)) ((σ.I 2).b m (D.point q)))
    {m n : ℕ} {P : PointConfig m} {Q : PointConfig n}
    (hP : IsEndOf (σ.reindex g₁) (D.part 0 (1 / 2)) q P)
    (hQ : IsEndOf (σ.reindex g₂) (D.part (1 / 2) (1 / 2)) q Q) :
    IsEndOf σ D q ((P.juxtapose Q).rescale one_half_pos) := by
  set E := D.rest q
  have hE : IsPathChart σ.I E := (hD.rest hq).toIsPathChart
  have hP' : P.IsAlong (Ioo (-1) 2) (chartFamily (E.part 0 (1 / 2)) (σ.reindex g₁).M)
      (readTangent (σ.reindex g₁) (E.part 0 (1 / 2)))
      (readFraming (σ.reindex g₁) (E.part 0 (1 / 2))) := hP
  have hQ' : Q.IsAlong (Ioo (-1) 2) (chartFamily (E.part (1 / 2) (1 / 2)) (σ.reindex g₂).M)
      (readTangent (σ.reindex g₂) (E.part (1 / 2) (1 / 2)))
      (readFraming (σ.reindex g₂) (E.part (1 / 2) (1 / 2))) := hQ
  have hA := fun (x : EuclideanThree) (u : ℝ) hx =>
    ((h.rest q).left.agrees hE).isAlong hP' (x := x) (u := u) hx
  have hB := fun (x : EuclideanThree) (u : ℝ) hx =>
    ((h.rest q).right.agrees hE).isAlong hQ' (x := x) (u := u) hx
  have back : ∀ (a : ℝ) (x : EuclideanThree), x = inPart a (1 / 2)
      (toBox.symm (2 * ((toBox x).1 - a), (toBox x).2.1, height x)) := fun a x =>
    toBox.injective (by
      rw [toBox_inPart, toBox.apply_symm_apply, ← toBox_snd_snd (toBox.symm _),
        toBox.apply_symm_apply, ← toBox_snd_snd x]
      exact Prod.ext (by simp) rfl)
  have above : ∀ (a : ℝ) {j : ℕ} (R : PointConfig j) (i : Fin j) (t : ℝ),
      inPart a (1 / 2) (R.above i t) =
        toBox.symm (a + (R.point i).1 / 2, (R.point i).2, t) := fun a j R i t =>
    toBox.injective (by
      rw [toBox_inPart, PointConfig.above, toBox.apply_symm_apply, toBox.apply_symm_apply,
        ← toBox_snd_snd (toBox.symm _), toBox.apply_symm_apply]
      exact Prod.ext (by ring) rfl)
  have hab : ∀ (i : Fin m) t, ((P.juxtapose Q).rescale (c := 1 / 2) one_half_pos).above
      (Fin.castAdd n i) t = inPart 0 (1 / 2) (P.above i t) := fun i t => by
    rw [above]
    simp [PointConfig.above, PointConfig.rescale, PointConfig.juxtapose, halfPoint]
  have hab' : ∀ (i : Fin n) t, ((P.juxtapose Q).rescale (c := 1 / 2) one_half_pos).above
      (Fin.natAdd m i) t = inPart (1 / 2) (1 / 2) (Q.above i t) := fun i t => by
    rw [above]
    simp [PointConfig.above, PointConfig.rescale, PointConfig.juxtapose, halfPoint]
  have hh : ∀ {j : ℕ} (R : PointConfig j) i t, height (R.above i t) = t := fun R i t => by
    simp [PointConfig.above, ← toBox_snd_snd]
  refine ⟨fun y hy => ⟨fun hm => ?_, ?_⟩, fun y hm hy i hi => ?_⟩
  · obtain ⟨x, u⟩ := y
    have hb := (hE.inside rfl hm).1
    have hne := (h.rest q).ne_half hm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set x' := toBox.symm (2 * ((toBox x).1 - 0), (toBox x).2.1, height x)
      have hx' : height x' = height x := by simp [x', ← toBox_snd_snd]
      obtain ⟨i, hi⟩ := (hA x' u (hx' ▸ hy)).1.1 ⟨back 0 x ▸ hm,
        by simp [x']; constructor <;> linarith [hb.1]⟩
      refine ⟨Fin.castAdd n i, ?_⟩
      rw [hab, ← hx', ← hi]
      exact back 0 x
    · set x' := toBox.symm (2 * ((toBox x).1 - 1 / 2), (toBox x).2.1, height x)
      have hx' : height x' = height x := by simp [x', ← toBox_snd_snd]
      obtain ⟨i, hi⟩ := (hB x' u (hx' ▸ hy)).1.1 ⟨back (1 / 2) x ▸ hm,
        by simp [x']; constructor <;> linarith [hb.2]⟩
      refine ⟨Fin.natAdd m i, ?_⟩
      rw [hab', ← hx', ← hi]
      exact back (1 / 2) x
  · obtain ⟨x, u⟩ := y
    rintro ⟨i, hi⟩
    simp only at hi hy
    rw [hi]
    induction i using Fin.addCases with
    | left i =>
      rw [hab]
      exact ((hA (P.above i _) u (by rw [hh]; exact hy)).1.2
        ⟨i, by rw [hh]⟩).1
    | right i =>
      rw [hab']
      exact ((hB (Q.above i _) u (by rw [hh]; exact hy)).1.2
        ⟨i, by rw [hh]⟩).1
  · obtain ⟨x, u⟩ := y
    simp only at hi hy
    induction i using Fin.addCases with
    | left i =>
      rw [hab] at hi
      obtain ⟨e1, e2⟩ := (hA (P.above i (height x)) u (by rw [hh]; exact hy)).2
        rfl i (by rw [hh])
      rw [← hi] at e1 e2
      refine ⟨e1.trans ?_, e2.trans ?_⟩ <;>
        simp [PointConfig.rescale, PointConfig.juxtapose, halfPoint, div_eq_inv_mul]
    | right i =>
      rw [hab'] at hi
      obtain ⟨e1, e2⟩ := (hB (Q.above i (height x)) u (by rw [hh]; exact hy)).2
        rfl i (by rw [hh])
      rw [← hi] at e1 e2
      refine ⟨e1.trans ?_, e2.trans ?_⟩ <;>
        simp [PointConfig.rescale, PointConfig.juxtapose, halfPoint, div_eq_inv_mul]

variable {m n m' n' : ℕ} {P : PointConfig m} {Q : PointConfig n} {P' : PointConfig m'}
  {Q' : PointConfig n'} {S : Straightening P} {T : Straightening Q} {S' : Straightening P'}
  {T' : Straightening Q'}

/-- **Classes are tensor products** of the classes read along the halves. -/
theorem heq_tensor {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {f : FramedHom ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos).word
      ((S'.juxtapose T').rescale (c := 1 / 2) one_half_pos).word}
    (hf : ReadsAs σ D ((S.juxtapose T).rescale one_half_pos)
      ((S'.juxtapose T').rescale one_half_pos) u f)
    {f₁ : FramedHom S.word S'.word}
    (h₁ : ReadsAs (σ.reindex g₁) (D.part 0 (1 / 2)) S S' u f₁)
    {f₂ : FramedHom T.word T'.word}
    (h₂ : ReadsAs (σ.reindex g₂) (D.part (1 / 2) (1 / 2)) T T' u f₂) :
    HEq f (FramedHom.tensor f₁ f₂) := by
  obtain ⟨hD, hf⟩ := hf
  have hA := h.left.agrees hD.toIsPathChart
  have hB := h.right.agrees hD.toIsPathChart
  set M := chartFamily D σ.M
  set v := readTangent σ D
  set w : EuclideanThree × ℝ → EuclideanThree := fun y => (2 : ℝ) • v y
  have hw : IsEnded M w (readFraming σ D) (P.juxtapose Q) (P'.juxtapose Q') := by
    have := hf.1.rescale (g := fun _ => 2) continuous_const (fun _ => two_pos) two_pos two_pos
      (fun _ _ => rfl) fun _ _ => rfl
    rwa [PointConfig.rescale_rescale _ _ _ (by norm_num),
      PointConfig.rescale_rescale _ _ _ (by norm_num)] at this
  obtain ⟨f₀, hf₀⟩ := hw.exists_isEndsClass (S.juxtapose T) (S'.juxtapose T') hu
  obtain ⟨f', hf'⟩ : ∃ f' : FramedHom ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos).word
      ((S'.juxtapose T').rescale (c := 1 / 2) one_half_pos).word, HEq f' f₀ :=
    ⟨cast (by rw [Straightening.word_rescale, Straightening.word_rescale]) f₀, cast_heq _ _⟩
  have hback := hf₀.rescale (g := fun _ => 1 / 2) continuous_const (fun _ => one_half_pos)
    one_half_pos one_half_pos (fun _ _ => rfl) (fun _ _ => rfl) hf'
  have hv : (fun y : EuclideanThree × ℝ => (1 / 2 : ℝ) • w y) = v := funext fun y => by
    simp only [w, smul_smul]
    norm_num
  rw [hv] at hback
  obtain rfl := hf.unique hback
  refine hf'.trans (hf₀.eq_tensor (fun x hx _ => h.ne_half hx) h₁.2 h₂.2 (fun x hx hx1 => ?_)
    fun x hx hx1 => ?_)
  · have e : inPart 0 (1 / 2) x = boxScale (1 / 2) 1 x := by
      have h0 : toBox.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : EuclideanThree) :=
        map_zero toBox.symm
      rw [inPart, h0, add_zero]
    have hm := hA.mem_iff x u
    rw [e] at hm
    refine ⟨hm.trans (and_iff_left hx1), fun hx' => ?_⟩
    obtain ⟨⟨c, hc, e1⟩, ⟨s, e2⟩, -⟩ := hA.fields hx'
    rw [e] at e1 e2
    exact ⟨⟨2 * c, mul_pos two_pos hc, by simp only [w, v, e1, smul_smul]⟩, s, e2⟩
  · refine ⟨(hB.mem_iff x u).trans (and_iff_left hx1), fun hx' => ?_⟩
    obtain ⟨⟨c, hc, e1⟩, ⟨s, e2⟩, -⟩ := hB.fields hx'
    exact ⟨⟨2 * c, mul_pos two_pos hc, (congrArg ((2 : ℝ) • ·) e1).trans (smul_smul _ _ _)⟩,
      s, e2⟩

end IsSplit

end HigherFusion.Ribbon

end
