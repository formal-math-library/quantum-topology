import Canon.Lemmas.Blob.Evaluation
import Canon.Lemmas.Blob.HochschildLoop
import Canon.Lemmas.Blob.Shift

/-!
# The marking of a loop at cut points

Increasing cut points cut the circle into gaps, one for each morphism of a loop. A loop has a
marking with one marked point in the middle of each gap, and evaluating that marking at the cut
points gives the loop back.

## Main results

* `BlobComplex.Marking.loopArrow_toLoop`: the morphisms of the loop of a marking are its composites
  over the gaps.
* `BlobComplex.exists_marking_loop`: every loop has a marking at the middles of the gaps.
* `BlobComplex.Marking.ext_of_pts`: a marking with a marked point is determined by the arrows at
  its marked points.
-/

namespace Blob.CyclicBar

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {n : ℕ}

/-- A morphism of a loop as an arrow. -/
def slotArrow {u : Fin (n + 1) → C} : ∀ o : Option (Fin n), Slot u o → Arrow C
  | none, f => Arrow.mk f
  | some _, f => Arrow.mk f

/-- The morphisms of a loop as arrows. -/
def loopArrow (x : Loop C n) (o : Option (Fin n)) : Arrow C := slotArrow o (ofLoop x o)

theorem slotArrow_left {u : Fin (n + 1) → C} (o : Option (Fin n)) (f : Slot u o) :
    (slotArrow o f).left = u (slotSource o) := by
  cases o <;> rfl

theorem slotArrow_right {u : Fin (n + 1) → C} (o : Option (Fin n)) (f : Slot u o) :
    (slotArrow o f).right = u (slotTarget o) := by
  cases o <;> rfl

theorem slotWord_eq {u : Fin (n + 1) → C} (o : Option (Fin n)) (f : Slot u o) :
    slotWord o f = ArrowWord.of (slotArrow o f) := by
  cases o <;> rfl

theorem slotArrow_injective {u : Fin (n + 1) → C} (o : Option (Fin n)) :
    Function.Injective (slotArrow (u := u) o) := fun f g h => by
  cases o with
  | none => exact Arrow.mk_injective _ _ h
  | some r => exact Arrow.mk_injective _ _ h

theorem exists_slotSource_eq (i : Fin (n + 1)) : ∃ o : Option (Fin n), slotSource o = i :=
  Fin.lastCases ⟨none, rfl⟩ (fun r => ⟨some r, rfl⟩) i

theorem exists_slotTarget_eq (i : Fin (n + 1)) : ∃ o : Option (Fin n), slotTarget o = i :=
  Fin.cases ⟨none, rfl⟩ (fun r => ⟨some r, rfl⟩) i

/-- Loops with the same arrows are equal. -/
theorem loop_ext_arrow {x y : Loop C n} (h : ∀ o, loopArrow x o = loopArrow y o) : x = y := by
  refine loop_ext (fun i => ?_) fun o => ?_
  · obtain ⟨o, rfl⟩ := exists_slotSource_eq i
    rw [← slotArrow_left o (ofLoop x o), ← slotArrow_left o (ofLoop y o)]
    exact congrArg (fun f : Arrow C => f.left) (h o)
  · rw [slotWord_eq, slotWord_eq]
    exact congrArg ArrowWord.of (h o)

end Blob.CyclicBar

namespace BlobComplex

open CategoryTheory Set Blob.CyclicBar

universe w v

variable {C : Type w} [Category.{v} C] {n : ℕ} (t : Fin (n + 1) → ℝ)

/-- The start of a gap between cut points. -/
def gapStart (o : Option (Fin n)) : ℝ := t (slotSource o)

/-- The end of a gap between cut points. -/
def gapEnd : Option (Fin n) → ℝ
  | none => t 0 + 1
  | some r => t r.succ

/-- The middle of a gap. -/
noncomputable def gapMid (o : Option (Fin n)) : ℝ := (gapStart t o + gapEnd t o) / 2

/-- The end of a gap lies over the next cut point. -/
theorem coe_gapEnd (o : Option (Fin n)) :
    ((gapEnd t o : ℝ) : UnitAddCircle) = (t (slotTarget o) : UnitAddCircle) := by
  cases o with
  | none => exact AddCircle.coe_add_period (1 : ℝ) (t 0)
  | some r => rfl

/-- Gaps lie in the period after the first cut point. -/
theorem gap_subset {t : Fin (n + 1) → ℝ} (ht : Monotone t) (h1 : t (Fin.last n) ≤ t 0 + 1)
    (o : Option (Fin n)) :
    t 0 ≤ gapStart t o ∧ gapStart t o ≤ gapEnd t o ∧ gapEnd t o ≤ t 0 + 1 := by
  refine ⟨ht (Fin.zero_le _), ?_⟩
  cases o with
  | none => exact ⟨h1, le_rfl⟩
  | some r => exact ⟨ht Fin.castSucc_lt_succ.le, (ht (Fin.le_last _)).trans h1⟩

/-- The gaps cover the period after the first cut point. -/
theorem exists_mem_cutGap {y : ℝ} (hy : y ∈ Ioc (t 0) (t 0 + 1)) :
    ∃ o, y ∈ Ioc (gapStart t o) (gapEnd t o) := by
  by_cases hl : t (Fin.last n) < y
  · exact ⟨none, hl, hy.2⟩
  suffices key : ∀ i : Fin (n + 1), y ≤ t i → ∃ o, y ∈ Ioc (gapStart t o) (gapEnd t o) from
    key _ (not_lt.1 hl)
  intro i
  induction i using Fin.induction with
  | zero => exact fun h => absurd hy.1 h.not_gt
  | succ r ih =>
    intro h
    by_cases hr : y ≤ t r.castSucc
    · exact ih hr
    · exact ⟨some r, not_le.1 hr, h⟩

/-- A point lies in one gap only. -/
theorem gap_inj {t : Fin (n + 1) → ℝ} (ht : Monotone t) (h1 : t (Fin.last n) ≤ t 0 + 1)
    {o o' : Option (Fin n)} {y z : ℝ} (hy : y ∈ Ioc (gapStart t o) (gapEnd t o))
    (hz : z ∈ Ioc (gapStart t o') (gapEnd t o'))
    (h : (y : UnitAddCircle) = (z : UnitAddCircle)) : o = o' ∧ y = z := by
  have h2 : ∀ o {x}, x ∈ Ioc (gapStart t o) (gapEnd t o) → x ∈ Ioc (t 0) (t 0 + 1) := fun o x hx =>
    ⟨(gap_subset ht h1 o).1.trans_lt hx.1, hx.2.trans (gap_subset ht h1 o).2.2⟩
  obtain rfl : y = z := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (h2 o hy) (h2 o' hz)).1 h
  refine ⟨?_, rfl⟩
  have hle : ∀ {p q : Fin (n + 1)}, t p < t q → p < q := fun h =>
    lt_of_not_ge fun hge => (ht hge).not_gt h
  rcases o with - | r <;> rcases o' with - | r'
  · rfl
  · exact absurd ((hz.2.trans (ht (Fin.le_last _))).trans_lt hy.1) (lt_irrefl _)
  · exact absurd ((hy.2.trans (ht (Fin.le_last _))).trans_lt hz.1) (lt_irrefl _)
  · have e1 := Fin.lt_def.1 (hle (p := r.castSucc) (q := r'.succ) (hy.1.trans_le hz.2))
    have e2 := Fin.lt_def.1 (hle (p := r'.castSucc) (q := r.succ) (hz.1.trans_le hy.2))
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    exact congrArg some (Fin.ext (by omega))

/-- Gaps of strictly increasing cut points are not empty. -/
theorem gapStart_lt_gapEnd {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (h1 : t (Fin.last n) < t 0 + 1) (o : Option (Fin n)) : gapStart t o < gapEnd t o := by
  cases o with
  | none => exact h1
  | some r => exact ht Fin.castSucc_lt_succ

/-- The middle of a gap lies in it. -/
theorem gapMid_mem {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (h1 : t (Fin.last n) < t 0 + 1)
    (o : Option (Fin n)) : gapMid t o ∈ Ioo (gapStart t o) (gapEnd t o) := by
  have := gapStart_lt_gapEnd ht h1 o
  constructor <;> rw [gapMid] <;> linarith

/-- An interval inside a gap holds no cut point. -/
theorem isOutside_cut {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (h1 : t (Fin.last n) < t 0 + 1)
    {o : Option (Fin n)} {a b : ℝ} (ha : gapStart t o ≤ a) (hb : b ≤ gapEnd t o) (i : Fin (n + 1)) :
    IsOutside a b (t i : UnitAddCircle) := by
  intro y hy he
  obtain ⟨o', ho'⟩ := exists_slotTarget_eq i
  rw [← ho', ← coe_gapEnd] at he
  have := gap_inj ht.monotone h1.le (o := o) (o' := o') ⟨ha.trans_lt hy.1, hy.2.le.trans hb⟩
    ⟨gapStart_lt_gapEnd ht h1 o', le_rfl⟩ he
  obtain ⟨rfl, rfl⟩ := this
  linarith [hy.2]

namespace Marking

variable (X : Marking C)

/-- The morphisms of the loop of a marking are its composites over the gaps. -/
theorem loopArrow_toLoop (ht : Monotone t) (h1 : t (Fin.last n) ≤ t 0 + 1) (o : Option (Fin n)) :
    loopArrow (X.toLoop t ht h1) o = X.composite (gapStart t o) (gapEnd t o) := by
  cases o with
  | none =>
    have e : ∀ {a b b' : C} (f : a ⟶ b) (h : b = b'), Arrow.mk (f ≫ eqToHom h) = Arrow.mk f := by
      rintro a b b' f rfl
      simp
    exact (e _ _).trans (X.mk_compHom h1 (by linarith [ht (Fin.zero_le (Fin.last n))]))
  | some r =>
    exact X.mk_compHom (ht Fin.castSucc_lt_succ.le)
      (by linarith [ht (Fin.le_last r.succ), ht (Fin.zero_le r.castSucc)])

/-- The composite over an interval with one marked point inside is the arrow there. -/
theorem composite_eq_arr {u m v : ℝ} (hum : u < m) (hmv : m ≤ v) (hv : v ≤ u + 1)
    (h : ∀ w ∈ Ioc u v, w ≠ m → (w : UnitAddCircle) ∉ X.pts) : X.composite u v = X.arr m := by
  rw [X.composite_add hum.le hmv hv, X.composite_of_right_only hum (hmv.trans hv)
      fun w hw => h w ⟨hw.1, hw.2.le.trans hmv⟩ hw.2.ne,
    X.composite_of_no_pts (by linarith) fun w hw => h w ⟨hum.trans hw.1, hw.2⟩ hw.1.ne']
  exact arrowComp_id_right rfl

/-- Markings with the same points and the same objects before them have the same objects. -/
theorem left_eq_of_pts {Y : Marking C} (hne : X.pts.Nonempty) (hp : X.pts = Y.pts)
    (h : ∀ x ∈ X.pts, (X.arr x).left = (Y.arr x).left) (x : UnitAddCircle) :
    (X.arr x).left = (Y.arr x).left := by
  by_cases hx : x ∈ X.pts
  · exact h x hx
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hlift : (X.lifts u (u + 1)).Nonempty := by
    obtain ⟨p, hp'⟩ := hne
    refine ⟨AddCircle.equivIoc (1 : ℝ) u p,
      (X.mem_lifts le_rfl).2 ⟨(AddCircle.equivIoc (1 : ℝ) u p).2, ?_⟩⟩
    have he : ((AddCircle.equivIoc (1 : ℝ) u p : ℝ) : UnitAddCircle) = p :=
      (AddCircle.equivIoc (1 : ℝ) u).symm_apply_apply p
    rwa [he]
  have hv := (X.mem_lifts le_rfl).1 (Finset.min'_mem _ hlift)
  have hno : ∀ w ∈ Ioo u ((X.lifts u (u + 1)).min' hlift), (w : UnitAddCircle) ∉ X.pts :=
    fun w hw hw' => ((Finset.min'_le _ w ((X.mem_lifts le_rfl).2
      ⟨⟨hw.1, hw.2.le.trans hv.1.2⟩, hw'⟩)).trans_lt hw.2).false
  rw [← X.right_eq_left hx, ← Y.right_eq_left (hp ▸ hx), X.adjacent _ _ hv.1.1 hno,
    Y.adjacent _ _ hv.1.1 fun w hw => hp ▸ hno w hw]
  exact h _ hv.2

/-- Markings with the same points, one at least, agree away from the points where their objects
agree. -/
theorem arr_eq_of_left {Y : Marking C} (hne : X.pts.Nonempty) (hp : X.pts = Y.pts)
    (h : ∀ x ∈ X.pts, (X.arr x).left = (Y.arr x).left) {x : UnitAddCircle} (hx : x ∉ X.pts) :
    X.arr x = Y.arr x := by
  rw [X.arr_eq x hx, Y.arr_eq x (hp ▸ hx), X.left_eq_of_pts hne hp h x]

/-- A marking with a marked point is determined by the arrows at its points. -/
theorem ext_of_pts {Y : Marking C} (hne : X.pts.Nonempty) (hp : X.pts = Y.pts)
    (h : ∀ x ∈ X.pts, X.arr x = Y.arr x) : X = Y :=
  Marking.ext' X hp fun x => by
    by_cases hx : x ∈ X.pts
    · exact h x hx
    · exact X.arr_eq_of_left hne hp (fun x hx => by rw [h x hx]) hx

end Marking

open Classical in
/-- The marked points of the marking of a loop. -/
noncomputable def midPts : Finset UnitAddCircle :=
  Finset.univ.image fun o => (gapMid t o : UnitAddCircle)

theorem mem_midPts {x : UnitAddCircle} : x ∈ midPts t ↔ ∃ o, (gapMid t o : UnitAddCircle) = x := by
  simp [midPts]

theorem midPts_nonempty : (midPts t).Nonempty := ⟨_, (mem_midPts t).2 ⟨none, rfl⟩⟩

open Classical in
/-- Every loop has a marking at the middles of the gaps. -/
theorem exists_marking_loop {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (h1 : t (Fin.last n) < t 0 + 1) (x : Blob.Loop C n) :
    ∃ X : Marking C, X.pts = midPts t ∧
      ∀ o, X.arr (gapMid t o) = loopArrow x o := by
  let A := loopArrow x
  let pieceArr : Option (Fin n) → ℝ → Arrow C := fun o y =>
    if y < gapMid t o then Arrow.mk (𝟙 (A o).left)
    else if y = gapMid t o then A o else Arrow.mk (𝟙 (A o).right)
  let yOf : UnitAddCircle → ℝ := fun p => AddCircle.equivIoc (1 : ℝ) (t 0) p
  have hyOf : ∀ p, ((yOf p : ℝ) : UnitAddCircle) = p := fun p =>
    (AddCircle.equivIoc (1 : ℝ) (t 0)).symm_apply_apply p
  choose oOf hoOf using fun p : UnitAddCircle => exists_mem_cutGap t
    (y := yOf p) (AddCircle.equivIoc (1 : ℝ) (t 0) p).2
  have val : ∀ o y, y ∈ Ioc (gapStart t o) (gapEnd t o) →
      pieceArr (oOf (y : UnitAddCircle)) (yOf (y : UnitAddCircle)) = pieceArr o y :=
      fun o y hy => by
    obtain ⟨e, e'⟩ := gap_inj ht.monotone h1.le (hoOf (y : UnitAddCircle)) hy (hyOf _)
    rw [e, e']
  let arr : UnitAddCircle → Arrow C := fun p => pieceArr (oOf p) (yOf p)
  refine ⟨⟨midPts t, arr, fun p hp => ?_, fun u v huv hno => ?_⟩, rfl, fun o => ?_⟩
  · have hne : yOf p ≠ gapMid t (oOf p) := fun e =>
      hp ((mem_midPts t).2 ⟨oOf p, by rw [← e, hyOf]⟩)
    show pieceArr (oOf p) (yOf p) = Arrow.mk (𝟙 (pieceArr (oOf p) (yOf p)).left)
    have e : pieceArr (oOf p) (yOf p) = Arrow.mk (𝟙 (A (oOf p)).left) ∨
        pieceArr (oOf p) (yOf p) = Arrow.mk (𝟙 (A (oOf p)).right) := by
      by_cases h : yOf p < gapMid t (oOf p)
      · exact Or.inl (if_pos h)
      · exact Or.inr ((if_neg h).trans (if_neg hne))
    rcases e with e | e <;> rw [e] <;> rfl
  · obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc (by norm_num : (0 : ℝ) < 1) u (t 0)
    rw [zsmul_one] at hm
    obtain ⟨o, ho⟩ := exists_mem_cutGap t hm
    rw [← coe_add_intCast u m, ← coe_add_intCast v m]
    have hno' : ∀ z ∈ Ioo (u + m) (v + m), (z : UnitAddCircle) ∉ midPts t := fun z hz hp => by
      refine hno (z - m) ⟨by linarith [hz.1], by linarith [hz.2]⟩ ?_
      rwa [← coe_add_intCast (z - m) m, sub_add_cancel]
    have huv' : u + m < v + m := by linarith
    generalize u + (m : ℝ) = u' at ho hno' huv'
    generalize v + (m : ℝ) = v' at hno' huv'
    have hM := gapMid_mem ht h1 o
    show (pieceArr (oOf (u' : UnitAddCircle)) (yOf (u' : UnitAddCircle))).right =
      (pieceArr (oOf (v' : UnitAddCircle)) (yOf (v' : UnitAddCircle))).left
    rw [val o u' ho]
    by_cases hum : u' < gapMid t o
    · have hvm : v' ≤ gapMid t o := not_lt.1 fun h =>
        hno' _ ⟨hum, h⟩ ((mem_midPts t).2 ⟨o, rfl⟩)
      rw [val o v' ⟨ho.1.trans huv', hvm.trans hM.2.le⟩]
      simp only [pieceArr, if_pos hum]
      rcases hvm.eq_or_lt with e | e
      · rw [if_neg e.ge.not_gt, if_pos e]
        rfl
      · rw [if_pos e]
        rfl
    have hright : (pieceArr o u').right = (A o).right := by
      simp only [pieceArr, if_neg hum]
      split_ifs <;> rfl
    rw [hright]
    by_cases hve : v' ≤ gapEnd t o
    · rw [val o v' ⟨ho.1.trans huv', hve⟩]
      simp only [pieceArr, if_neg (show ¬v' < gapMid t o by linarith [not_lt.1 hum]),
        if_neg (show ¬v' = gapMid t o by linarith [not_lt.1 hum])]
      rfl
    obtain ⟨o', N, ho', hN⟩ : ∃ (o' : Option (Fin n)) (N : ℤ),
        slotSource o' = slotTarget o ∧ gapStart t o' + N = gapEnd t o := by
      obtain ⟨o', ho'⟩ := exists_slotSource_eq (slotTarget o)
      refine ⟨o', if o = none then 1 else 0, ho', ?_⟩
      rw [gapStart, ho']
      cases o with
      | none => simp [gapEnd, slotTarget]
      | some r => simp [gapEnd, slotTarget]
    have hM' := gapMid_mem ht h1 o'
    have hvm : v' ≤ gapMid t o' + N := not_lt.1 fun h => by
      refine hno' _ ⟨by linarith [ho.2, hM'.1], h⟩ ((mem_midPts t).2 ⟨o', ?_⟩)
      rw [coe_add_intCast]
    have e0 : (v' : UnitAddCircle) = ((v' - N : ℝ) : UnitAddCircle) := by
      rw [← coe_add_intCast (v' - N) N, sub_add_cancel]
    rw [e0, val o' (v' - N) ⟨by linarith [not_le.1 hve], by linarith [hM'.2]⟩]
    have hA : (A o).right = (A o').left := by
      show (slotArrow o _).right = (slotArrow o' _).left
      rw [slotArrow_right, slotArrow_left, ho']
    rw [hA]
    simp only [pieceArr]
    rcases (show v' - N ≤ gapMid t o' by linarith).eq_or_lt with e | e
    · rw [if_neg e.ge.not_gt, if_pos e]
    · rw [if_pos e]
      rfl
  · show pieceArr (oOf (gapMid t o : UnitAddCircle)) (yOf (gapMid t o : UnitAddCircle)) = A o
    rw [val o _ ⟨(gapMid_mem ht h1 o).1, (gapMid_mem ht h1 o).2.le⟩]
    simp [pieceArr]

/-- A marking at the middles of the gaps has its arrows there as composites over the gaps. -/
theorem Marking.composite_gap {t : Fin (n + 1) → ℝ} (X : Marking C) (ht : StrictMono t)
    (h1 : t (Fin.last n) < t 0 + 1) (hX : X.pts ⊆ midPts t) (o : Option (Fin n)) :
    X.composite (gapStart t o) (gapEnd t o) = X.arr (gapMid t o) := by
  have hM := gapMid_mem ht h1 o
  have hg := gap_subset ht.monotone h1.le o
  refine X.composite_eq_arr hM.1 hM.2.le (by linarith) fun w hw hne hp => ?_
  obtain ⟨o', ho'⟩ := (mem_midPts t).1 (hX hp)
  obtain ⟨rfl, e⟩ := gap_inj ht.monotone h1.le hw
    ⟨(gapMid_mem ht h1 o').1, (gapMid_mem ht h1 o').2.le⟩ ho'.symm
  exact hne e

/-- Evaluating at the cut points the marking of a loop gives the loop back. -/
theorem Marking.toLoop_eq_of_arr {t : Fin (n + 1) → ℝ} (X : Marking C) (ht : StrictMono t)
    (h1 : t (Fin.last n) < t 0 + 1) (hX : X.pts ⊆ midPts t) {x : Blob.Loop C n}
    (hx : ∀ o, X.arr (gapMid t o) = loopArrow x o) : X.toLoop t ht.monotone h1.le = x :=
  loop_ext_arrow fun o => by
    rw [X.loopArrow_toLoop t, X.composite_gap ht h1 hX, hx]

end BlobComplex
