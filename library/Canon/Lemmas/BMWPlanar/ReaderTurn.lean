/-
A box of a network turned by quarter turns.
-/
import Canon.Lemmas.BMWPlanar.ReaderLoop
import Canon.Lemmas.Diagram.TriangleSmoothings

/-!
# A box turned by quarter turns

A list of slices with boxes labelled by `R` and `Q` is followed by the states of
`Canon.Lemmas.BMWPlanar.Model`.  A box between a cap on one side and a cup on the other is the
box after a quarter turn.  This file shows that the state read off a box after several quarter
turns is the state read off the box itself, carried along by a permutation of the points that
turns the darts of the box:

* `PlanarAlgebraB.BMW.Model.runWord_turnWord`: the state read off a turned box.
* `PlanarAlgebraB.BMW.Model.Presents.iso_turnWord`: an even number of quarter turns of a box
  changes the code by a relabelling.
* `PlanarAlgebraB.BMW.Model.Presents.iso_halfTurn`, `PlanarAlgebraB.BMW.Model.Presents.iso_rotation`:
  a half turn and the two full turns.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### States carried along by a permutation -/

/-- The state whose pairing and row are those of `S` carried along by the permutation `P` of the
points. -/
def image (P : Equiv.Perm Pt) (S : St) : St :=
  ⟨fun x => P (S.e (P.symm x)), S.row.map P, S.loops⟩

theorem image_one (S : St) : image 1 S = S :=
  St.ext rfl (List.map_id _) rfl

theorem image_mul (P Q : Equiv.Perm Pt) (S : St) : image (P * Q) S = image P (image Q S) := by
  refine St.ext rfl ?_ rfl
  show S.row.map (P * Q) = (S.row.map Q).map P
  rw [List.map_map]
  rfl

/-- Reading a slice commutes with carrying the state along by a permutation that fixes the
points that carry the name of the slice. -/
theorem step_image {S : St} {P : Equiv.Perm Pt} {ng : ℕ × Slice Label}
    (hn : ∀ x ∈ named ng, P x = x) : step (image P S) ng = image P (step S ng) := by
  obtain ⟨ν, i, (_ | _) | ⟨j, lab⟩⟩ := ng
  · have e : ∀ T : St, step T (ν, i, Sum.inl false) = cupStep i T := fun _ => rfl
    rw [e, e]
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hrow' : (image P S).row = l.map P ++ P p :: P q :: r.map P := by
        show S.row.map P = _
        rw [hrow]
        simp
      rw [cupStep_of_row hrow hl, cupStep_of_row hrow' (by simpa using hl)]
      refine St.ext (detach_conj_perm P S.e p q) (by simp [image]) ?_
      show S.loops + (if P (S.e (P.symm (P p))) = P q then 1 else 0) =
        S.loops + (if S.e p = q then 1 else 0)
      rw [Equiv.symm_apply_apply, if_congr P.injective.eq_iff rfl rfl]
    · rw [cupStep_of_length_lt (S := S) (by omega),
        cupStep_of_length_lt (S := image P S)
          (by show (S.row.map P).length < _; rw [List.length_map]; omega)]
  · have e : ∀ T : St, step T (ν, i, Sum.inl true) = capStep ν i T := fun _ => rfl
    rw [e, e]
    refine St.ext rfl ?_ rfl
    show (S.row.map P).take i ++ Pt.leg ν false :: Pt.leg ν true :: (S.row.map P).drop i =
      (S.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S.row.drop i).map P
    rw [List.map_append, List.map_cons, List.map_cons, List.map_take, List.map_drop,
      hn _ ⟨false, rfl⟩, hn _ ⟨true, rfl⟩]
  · have e : ∀ T : St, step T (ν, i, Sum.inr ⟨j, lab⟩) = boxStep ν i T := fun _ => rfl
    rw [e, e]
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hrow' : (image P S).row = l.map P ++ P p :: P q :: r.map P := by
        show S.row.map P = _
        rw [hrow]
        simp
      rw [boxStep_of_row ν hrow hl, boxStep_of_row ν hrow' (by simpa using hl)]
      refine St.ext ?_ ?_ rfl
      · have k1 := detach_conj_perm P S.e p (Pt.mark ν 0)
        rw [hn _ ⟨0, rfl⟩] at k1
        have k2 := detach_conj_perm P (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3)
        rw [hn _ ⟨3, rfl⟩] at k2
        show detach (detach (fun x => P (S.e (P.symm x))) (P p) (Pt.mark ν 0)) (P q)
          (Pt.mark ν 3) = _
        rw [k1]
        exact k2
      · show l.map P ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r.map P =
          (l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r).map P
        rw [List.map_append, List.map_cons, List.map_cons, hn _ ⟨1, rfl⟩, hn _ ⟨2, rfl⟩]
    · rw [boxStep_of_length_lt (S := S) ν (by omega),
        boxStep_of_length_lt (S := image P S) ν
          (by show (S.row.map P).length < _; rw [List.length_map]; omega)]

/-- Reading named slices commutes with carrying the state along by a permutation that fixes the
points that carry their names. -/
theorem runWord_image {S : St} {P : Equiv.Perm Pt} {nw : List (ℕ × Slice Label)}
    (hn : ∀ ng ∈ nw, ∀ x ∈ named ng, P x = x) :
    runWord nw (image P S) = image P (runWord nw S) := by
  induction nw generalizing S with
  | nil => rfl
  | cons ng nw ih =>
    rw [runWord_cons, runWord_cons, step_image (hn ng List.mem_cons_self)]
    exact ih fun ng' h' => hn ng' (List.mem_cons_of_mem _ h')

/-! ### Turning a box -/

/-- The permutation of the points that turns the box named `ν` by `t` quarter turns: its dart
`k` becomes its dart `k + t`, and likewise for the marks of its darts. -/
def rotPerm (ν : ℕ) (t : ZMod 4) : Equiv.Perm Pt where
  toFun
    | .dart c k => if c = ν then .dart c (k + t) else .dart c k
    | .mark c k => if c = ν then .mark c (k + t) else .mark c k
    | .leg m b => .leg m b
  invFun
    | .dart c k => if c = ν then .dart c (k - t) else .dart c k
    | .mark c k => if c = ν then .mark c (k - t) else .mark c k
    | .leg m b => .leg m b
  left_inv x := by
    rcases x with ⟨c, k⟩ | ⟨c, k⟩ | ⟨m, b⟩
    · by_cases h : c = ν <;> simp [h]
    · by_cases h : c = ν <;> simp [h]
    · rfl
  right_inv x := by
    rcases x with ⟨c, k⟩ | ⟨c, k⟩ | ⟨m, b⟩
    · by_cases h : c = ν <;> simp [h]
    · by_cases h : c = ν <;> simp [h]
    · rfl

theorem rotPerm_dart (ν : ℕ) (t k : ZMod 4) : rotPerm ν t (Pt.dart ν k) = Pt.dart ν (k + t) := by
  simp [rotPerm]

theorem rotPerm_mark (ν : ℕ) (t k : ZMod 4) : rotPerm ν t (Pt.mark ν k) = Pt.mark ν (k + t) := by
  simp [rotPerm]

theorem rotPerm_symm_dart (ν : ℕ) (t k : ZMod 4) :
    (rotPerm ν t).symm (Pt.dart ν k) = Pt.dart ν (k - t) := by
  simp [rotPerm]

theorem rotPerm_symm_mark (ν : ℕ) (t k : ZMod 4) :
    (rotPerm ν t).symm (Pt.mark ν k) = Pt.mark ν (k - t) := by
  simp [rotPerm]

/-- A point that is neither a dart of the box nor the mark of one is not moved. -/
theorem rotPerm_apply_of_ne {ν : ℕ} (t : ZMod 4) {x : Pt} (h1 : ∀ k, x ≠ Pt.mark ν k)
    (h2 : ∀ k, x ≠ Pt.dart ν k) : rotPerm ν t x = x := by
  rcases x with ⟨c, k⟩ | ⟨c, k⟩ | ⟨m, b⟩
  · have h : c ≠ ν := fun h => h2 k (by rw [h])
    simp [rotPerm, h]
  · have h : c ≠ ν := fun h => h1 k (by rw [h])
    simp [rotPerm, h]
  · rfl

/-- A pairing in which every dart of the box is paired with its mark is not changed when it is
carried along by a turn of the box. -/
theorem rotPerm_conj {e : Pt → Pt} (he : Function.Involutive e) {ν : ℕ}
    (hν : ∀ k, e (Pt.mark ν k) = Pt.dart ν k) (t : ZMod 4) :
    (fun x => rotPerm ν t (e ((rotPerm ν t).symm x))) = e := by
  have hd : ∀ k, e (Pt.dart ν k) = Pt.mark ν k := fun k => by rw [← hν k, he]
  funext x
  by_cases h1 : ∃ k, x = Pt.mark ν k
  · obtain ⟨k, rfl⟩ := h1
    rw [rotPerm_symm_mark, hν, rotPerm_dart, hν, sub_add_cancel]
  by_cases h2 : ∃ k, x = Pt.dart ν k
  · obtain ⟨k, rfl⟩ := h2
    rw [rotPerm_symm_dart, hd, rotPerm_mark, hd, sub_add_cancel]
  have h1' : ∀ k, x ≠ Pt.mark ν k := fun k h => h1 ⟨k, h⟩
  have h2' : ∀ k, x ≠ Pt.dart ν k := fun k h => h2 ⟨k, h⟩
  have hx : (rotPerm ν t).symm x = x := by
    rw [Equiv.symm_apply_eq, rotPerm_apply_of_ne t h1' h2']
  rw [hx]
  refine rotPerm_apply_of_ne t (fun k h => h2' k ?_) (fun k h => h1' k ?_)
  · rw [← he x, h, hν]
  · rw [← he x, h, hd]

/-! ### A quarter turn -/

/-- **A quarter turn anticlockwise.**  A box between a cap on its left and a cup on its right:
the state read off these three slices is the state read off the box alone, carried along by the
permutation that turns the box by a quarter turn and lets the free leg of the cap hang in the
place of the mark of the dart `1`. -/
theorem runWord_quarter_left {S : St} (hS : WF S) {ν m m' i k : ℕ} (lab : Label k)
    (hν : Fresh S (ν, Slice.box i lab)) (hm : Fresh S (m, (Slice.cap i : Slice Label)))
    {l r : List Pt} {p q : Pt} (hrow : S.row = l ++ p :: q :: r) (hl : l.length = i) :
    runWord [(m, Slice.cap i), (ν, Slice.box (i + 1) lab), (m', Slice.cup (i + 2))] S =
      image (Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1)) (boxStep ν i S) := by
  have he := hS.pairing.1
  have hne := hS.pairing.2
  have hmk : ∀ t, S.e (Pt.mark ν t) = Pt.dart ν t ∧ Pt.mark ν t ∉ S.row := fun t => hν _ ⟨t, rfl⟩
  have hleg : ∀ b, S.e (Pt.leg m b) = Pt.leg m (!b) ∧ Pt.leg m b ∉ S.row := fun b => hm _ ⟨b, rfl⟩
  have hp : p ∈ S.row := by rw [hrow]; simp
  have hq : q ∈ S.row := by rw [hrow]; simp
  have hpm : ∀ t, p ≠ Pt.mark ν t := fun t h => (hmk t).2 (h ▸ hp)
  have hqm : ∀ t, q ≠ Pt.mark ν t := fun t h => (hmk t).2 (h ▸ hq)
  have hpl : ∀ b, p ≠ Pt.leg m b := fun b h => (hleg b).2 (h ▸ hp)
  have hql : ∀ b, q ≠ Pt.leg m b := fun b h => (hleg b).2 (h ▸ hq)
  have hpd := hS.marker p hp
  have hqd := hS.marker q hq
  have h1 : runWord [(m, Slice.cap i), (ν, Slice.box (i + 1) lab), (m', Slice.cup (i + 2))] S =
      cupStep (i + 2) (boxStep ν (i + 1) (capStep m i S)) := rfl
  rw [h1, capStep_of_row (l := l) (r := p :: q :: r) m hrow hl,
    boxStep_of_row (l := l ++ [Pt.leg m false]) (p := Pt.leg m true) (q := p) (r := q :: r) ν
      (by simp) (by simp [hl]),
    cupStep_of_row (l := l ++ [Pt.leg m false, Pt.mark ν 1]) (p := Pt.mark ν 2) (q := q) (r := r)
      (by simp) (by simp [hl]),
    boxStep_of_row ν hrow hl]
  -- the pairing with the pair of the leg of the cap and the mark of the dart `0` cut out
  have hA : detach S.e (Pt.leg m true) (Pt.mark ν 0) =
      fun d => Equiv.swap (Pt.mark ν 0) (Pt.leg m false)
        (S.e ((Equiv.swap (Pt.mark ν 0) (Pt.leg m false)).symm d)) := by
    rw [detach_comm he hne (a := Pt.leg m true) (b := Pt.mark ν 0) (by simp)]
    exact detach_eq_conj_swap S.e (Pt.mark ν 0) (hleg true).1
  have hρ : ∀ x, x ≠ Pt.mark ν 0 → x ≠ Pt.leg m false →
      Equiv.swap (Pt.mark ν 0) (Pt.leg m false) x = x :=
    fun x h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hrot : ∀ x, (∀ t, x ≠ Pt.mark ν t) → (∀ t, x ≠ Pt.dart ν t) → rotPerm ν (-1) x = x :=
    fun x h1 h2 => rotPerm_apply_of_ne (-1) h1 h2
  have hB : detach (detach S.e p (Pt.mark ν 3)) (Pt.mark ν 2) q =
      fun d => rotPerm ν (-1) (detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3)
        ((rotPerm ν (-1)).symm d)) := by
    have k1 := detach_conj_perm (rotPerm ν (-1)) S.e p (Pt.mark ν 0)
    rw [rotPerm_conj he (fun t => (hmk t).1), hrot p hpm (hpd ν), rotPerm_mark] at k1
    have k2 := detach_conj_perm (rotPerm ν (-1)) (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3)
    rw [← k1, hrot q hqm (hqd ν), rotPerm_mark] at k2
    rw [← k2, detach_comm (hS.pairing.detach _ _).1 (hS.pairing.detach _ _).2
      (a := Pt.mark ν 2) (b := q) (fun h => hqm 2 h.symm)]
    rfl
  refine St.ext ?_ ?_ ?_
  · show detach (detach (detach S.e (Pt.leg m true) (Pt.mark ν 0)) p (Pt.mark ν 3))
        (Pt.mark ν 2) q =
      fun x => (Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1))
        (detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3)
          ((Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1)).symm x))
    rw [hA, detach_conj _ S.e (hρ p (hpm 0) (hpl false))
        (hρ (Pt.mark ν 3) (by simp; decide) (by simp)),
      detach_conj _ _ (hρ (Pt.mark ν 2) (by simp; decide) (by simp))
        (hρ q (hqm 0) (hql false)), hB]
    rfl
  · show (l ++ [Pt.leg m false, Pt.mark ν 1]) ++ r =
      (l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r).map
        (Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1))
    have hfix : ∀ y ∈ S.row,
        (Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1)) y = y := by
      intro y hy
      have h1 : ∀ t, y ≠ Pt.mark ν t := fun t h => (hmk t).2 (h ▸ hy)
      rw [Equiv.Perm.mul_apply, hrot y h1 (hS.marker y hy ν),
        hρ y (h1 0) (fun h => (hleg false).2 (h ▸ hy))]
    have hl' : l.map (Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1)) = l := by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun y hy => hfix y (by rw [hrow]; simp [hy])
    have hr' : r.map (Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1)) = r := by
      conv_rhs => rw [← List.map_id r]
      exact List.map_congr_left fun y hy => hfix y (by rw [hrow]; simp [hy])
    have h1 : (Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1)) (Pt.mark ν 1) =
        Pt.leg m false := by
      rw [Equiv.Perm.mul_apply, rotPerm_mark]
      exact Equiv.swap_apply_left _ _
    have h2 : (Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1)) (Pt.mark ν 2) =
        Pt.mark ν 1 := by
      rw [Equiv.Perm.mul_apply, rotPerm_mark]
      exact hρ _ (by simp; decide) (by simp)
    rw [List.map_append, List.map_cons, List.map_cons, hl', hr', h1, h2]
    simp
  · show S.loops + (if detach (detach S.e (Pt.leg m true) (Pt.mark ν 0)) p (Pt.mark ν 3)
        (Pt.mark ν 2) = q then 1 else 0) = S.loops
    have e1 : detach S.e (Pt.leg m true) (Pt.mark ν 0) (Pt.mark ν 2) = Pt.dart ν 2 :=
      detach_of_pair he (hmk 2).1 (by simp) (by simp) (by simp; decide) (by simp)
    have e2 : detach (detach S.e (Pt.leg m true) (Pt.mark ν 0)) p (Pt.mark ν 3) (Pt.mark ν 2) =
        Pt.dart ν 2 :=
      detach_of_pair (hS.pairing.detach _ _).1 e1 (fun h => hpm 2 h.symm)
        (fun h => hpd ν 2 h.symm) (by simp; decide) (by simp)
    rw [e2, if_neg (fun h => hqd ν 2 h.symm), Nat.add_zero]

/-- **A quarter turn clockwise.**  A box between a cap on its right and a cup on its left: the
state read off these three slices is the state read off the box alone, carried along by the
permutation that turns the box by a quarter turn and lets the free leg of the cap hang in the
place of the mark of the dart `2`. -/
theorem runWord_quarter_right {S : St} (hS : WF S) {ν m m' i k : ℕ} (lab : Label k)
    (hν : Fresh S (ν, Slice.box i lab)) (hm : Fresh S (m, (Slice.cap i : Slice Label)))
    {l r : List Pt} {p q : Pt} (hrow : S.row = l ++ p :: q :: r) (hl : l.length = i) :
    runWord [(m, Slice.cap (i + 2)), (ν, Slice.box (i + 1) lab), (m', Slice.cup i)] S =
      image (Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1) (boxStep ν i S) := by
  have he := hS.pairing.1
  have hne := hS.pairing.2
  have hmk : ∀ t, S.e (Pt.mark ν t) = Pt.dart ν t ∧ Pt.mark ν t ∉ S.row := fun t => hν _ ⟨t, rfl⟩
  have hleg : ∀ b, S.e (Pt.leg m b) = Pt.leg m (!b) ∧ Pt.leg m b ∉ S.row := fun b => hm _ ⟨b, rfl⟩
  have hp : p ∈ S.row := by rw [hrow]; simp
  have hq : q ∈ S.row := by rw [hrow]; simp
  have hnd := hS.nodup
  rw [hrow] at hnd
  have hpq : p ≠ q := by
    intro hpq
    have := (List.nodup_append.1 hnd).2.1
    rw [hpq] at this
    exact (List.nodup_cons.1 this).1 (by simp)
  have hpm : ∀ t, p ≠ Pt.mark ν t := fun t h => (hmk t).2 (h ▸ hp)
  have hqm : ∀ t, q ≠ Pt.mark ν t := fun t h => (hmk t).2 (h ▸ hq)
  have hpl : ∀ b, p ≠ Pt.leg m b := fun b h => (hleg b).2 (h ▸ hp)
  have hql : ∀ b, q ≠ Pt.leg m b := fun b h => (hleg b).2 (h ▸ hq)
  have hpd := hS.marker p hp
  have hqd := hS.marker q hq
  have P1 := hS.pairing.detach q (Pt.mark ν 0)
  have h1 : runWord [(m, Slice.cap (i + 2)), (ν, Slice.box (i + 1) lab), (m', Slice.cup i)] S =
      cupStep i (boxStep ν (i + 1) (capStep m (i + 2) S)) := rfl
  rw [h1, capStep_of_row (l := l ++ [p, q]) (r := r) m (by simp [hrow]) (by simp [hl]),
    boxStep_of_row (l := l ++ [p]) (p := q) (q := Pt.leg m false) (r := Pt.leg m true :: r) ν
      (by simp) (by simp [hl]),
    cupStep_of_row (l := l) (p := p) (q := Pt.mark ν 1) (r := Pt.mark ν 2 :: Pt.leg m true :: r)
      (by simp) hl,
    boxStep_of_row ν hrow hl]
  have e0 : detach S.e q (Pt.mark ν 0) (Pt.leg m false) = Pt.leg m true :=
    detach_of_pair he (hleg false).1 (fun h => hql false h.symm) (fun h => hql true h.symm)
      (by simp) (by simp)
  have hA : detach (detach S.e q (Pt.mark ν 0)) (Pt.leg m false) (Pt.mark ν 3) =
      fun d => Equiv.swap (Pt.mark ν 3) (Pt.leg m true)
        (detach S.e q (Pt.mark ν 0) ((Equiv.swap (Pt.mark ν 3) (Pt.leg m true)).symm d)) := by
    rw [detach_comm P1.1 P1.2 (a := Pt.leg m false) (b := Pt.mark ν 3) (by simp)]
    exact detach_eq_conj_swap _ (Pt.mark ν 3) e0
  have hρ : ∀ x, x ≠ Pt.mark ν 3 → x ≠ Pt.leg m true →
      Equiv.swap (Pt.mark ν 3) (Pt.leg m true) x = x :=
    fun x h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hrot : ∀ x, (∀ t, x ≠ Pt.mark ν t) → (∀ t, x ≠ Pt.dart ν t) → rotPerm ν 1 x = x :=
    fun x h1 h2 => rotPerm_apply_of_ne 1 h1 h2
  have hB : detach (detach S.e q (Pt.mark ν 0)) p (Pt.mark ν 1) =
      fun d => rotPerm ν 1 (detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3)
        ((rotPerm ν 1).symm d)) := by
    have k1 := detach_conj_perm (rotPerm ν 1) S.e p (Pt.mark ν 0)
    rw [rotPerm_conj he (fun t => (hmk t).1), hrot p hpm (hpd ν), rotPerm_mark] at k1
    have k2 := detach_conj_perm (rotPerm ν 1) (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3)
    rw [← k1, hrot q hqm (hqd ν), rotPerm_mark] at k2
    rw [← k2, detach_detach_comm he hne (a := q) (b := Pt.mark ν 0) (a' := p)
      (b' := Pt.mark ν 1) (hqm 0) (hpm 1) (fun h => hpq h.symm) (hqm 1)
      (fun h => hpm 0 h.symm) (by simp; decide)]
    rfl
  refine St.ext ?_ ?_ ?_
  · show detach (detach (detach S.e q (Pt.mark ν 0)) (Pt.leg m false) (Pt.mark ν 3)) p
        (Pt.mark ν 1) =
      fun x => (Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1)
        (detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3)
          ((Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1).symm x))
    rw [hA, detach_conj _ _ (hρ p (hpm 3) (hpl true))
      (hρ (Pt.mark ν 1) (by simp; decide) (by simp)), hB]
    rfl
  · show l ++ Pt.mark ν 2 :: Pt.leg m true :: r =
      (l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r).map
        (Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1)
    have hfix : ∀ y ∈ S.row,
        (Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1) y = y := by
      intro y hy
      have h1 : ∀ t, y ≠ Pt.mark ν t := fun t h => (hmk t).2 (h ▸ hy)
      rw [Equiv.Perm.mul_apply, hrot y h1 (hS.marker y hy ν),
        hρ y (h1 3) (fun h => (hleg true).2 (h ▸ hy))]
    have hl' : l.map (Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1) = l := by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun y hy => hfix y (by rw [hrow]; simp [hy])
    have hr' : r.map (Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1) = r := by
      conv_rhs => rw [← List.map_id r]
      exact List.map_congr_left fun y hy => hfix y (by rw [hrow]; simp [hy])
    have h1 : (Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1) (Pt.mark ν 1) =
        Pt.mark ν 2 := by
      rw [Equiv.Perm.mul_apply, rotPerm_mark]
      exact hρ _ (by simp; decide) (by simp)
    have h2 : (Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1) (Pt.mark ν 2) =
        Pt.leg m true := by
      rw [Equiv.Perm.mul_apply, rotPerm_mark]
      exact Equiv.swap_apply_left _ _
    rw [List.map_append, List.map_cons, List.map_cons, hl', hr', h1, h2]
  · show S.loops + (if detach (detach S.e q (Pt.mark ν 0)) (Pt.leg m false) (Pt.mark ν 3) p =
        Pt.mark ν 1 then 1 else 0) = S.loops
    have e1 : detach S.e q (Pt.mark ν 0) (Pt.mark ν 1) = Pt.dart ν 1 :=
      detach_of_pair he (hmk 1).1 (fun h => hqm 1 h.symm) (fun h => hqd ν 1 h.symm)
        (by simp; decide) (by simp)
    have e2 : detach (detach S.e q (Pt.mark ν 0)) (Pt.leg m false) (Pt.mark ν 3) (Pt.mark ν 1) =
        Pt.dart ν 1 :=
      detach_of_pair P1.1 e1 (by simp) (by simp) (by simp; decide) (by simp)
    have hcon : detach (detach S.e q (Pt.mark ν 0)) (Pt.leg m false) (Pt.mark ν 3) p ≠
        Pt.mark ν 1 := by
      intro h
      have h' := (P1.detach (Pt.leg m false) (Pt.mark ν 3)).1 p
      rw [h, e2] at h'
      exact hpd ν 1 h'.symm
    rw [if_neg hcon, Nat.add_zero]

/-! ### Several quarter turns -/

/-- The named slices of the box named `ν` after one quarter turn for each cap name of the list:
anticlockwise (`b = false`), the caps on the left of the box and the cups on its right, or
clockwise (`b = true`).  The first cap of the list is the outermost; the cups carry the
name `0`. -/
def turnWord (b : Bool) (ν : ℕ) {k : ℕ} (lab : Label k) : List ℕ → ℕ → List (ℕ × Slice Label)
  | [], i => [(ν, Slice.box i lab)]
  | m :: ms, i => (m, Slice.cap (if b then i + 2 else i)) :: turnWord b ν lab ms (i + 1) ++
      [(0, Slice.cup (if b then i else i + 2))]

/-- The permutation of the points of one quarter turn of the box named `ν` with the cap
named `m`. -/
def quarterPerm (b : Bool) (ν m : ℕ) : Equiv.Perm Pt :=
  if b then Equiv.swap (Pt.mark ν 3) (Pt.leg m true) * rotPerm ν 1
  else Equiv.swap (Pt.mark ν 0) (Pt.leg m false) * rotPerm ν (-1)

/-- The permutation of the points of the quarter turns of `turnWord`. -/
def turnPerm (b : Bool) (ν : ℕ) : List ℕ → Equiv.Perm Pt
  | [] => 1
  | m :: ms => turnPerm b ν ms * quarterPerm b ν m

/-- A quarter turn, in either direction. -/
theorem runWord_quarter (b : Bool) {S : St} (hS : WF S) {ν m i k : ℕ} (lab : Label k)
    (hν : Fresh S (ν, Slice.box i lab)) (hm : Fresh S (m, (Slice.cap i : Slice Label)))
    (hi : i + 2 ≤ S.row.length) :
    runWord [(m, Slice.cap (if b then i + 2 else i)), (ν, Slice.box (i + 1) lab),
      (0, Slice.cup (if b then i else i + 2))] S = image (quarterPerm b ν m) (boxStep ν i S) := by
  obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
  cases b
  · exact runWord_quarter_left hS lab hν hm hrow hl
  · exact runWord_quarter_right hS lab hν hm hrow hl

/-- **The state read off a turned box** is the state read off the box, carried along by the
permutation of the quarter turns. -/
theorem runWord_turnWord (b : Bool) {ν k : ℕ} (lab : Label k) (ms : List ℕ) {S : St} {i : ℕ}
    (hS : WF S) (hi : i + 2 ≤ S.row.length) (hν : Fresh S (ν, Slice.box i lab))
    (hm : ∀ m ∈ ms, Fresh S (m, (Slice.cap i : Slice Label))) (hnd : ms.Nodup) :
    runWord (turnWord b ν lab ms i) S = image (turnPerm b ν ms) (boxStep ν i S) := by
  induction ms generalizing S i with
  | nil => exact (image_one _).symm
  | cons m ms ih =>
    have hm0 := hm m List.mem_cons_self
    have hT : WF (step S (m, (Slice.cap (if b then i + 2 else i) : Slice Label))) :=
      hS.step fun x hx => (hm0 x hx).2
    have hTν : Fresh (step S (m, (Slice.cap (if b then i + 2 else i) : Slice Label)))
        (ν, Slice.box (i + 1) lab) := by
      refine Fresh.step hS hν (Set.disjoint_left.2 ?_)
      rintro x ⟨b', rfl⟩ ⟨t, ht⟩
      exact nomatch ht
    have hTm : ∀ m' ∈ ms, Fresh (step S (m, (Slice.cap (if b then i + 2 else i) : Slice Label)))
        (m', (Slice.cap (i + 1) : Slice Label)) := by
      intro m' h'
      refine Fresh.step hS (hm m' (List.mem_cons_of_mem _ h')) (Set.disjoint_left.2 ?_)
      rintro x ⟨b', rfl⟩ ⟨b'', hb⟩
      have hmm : m = m' := by injection hb
      exact (List.nodup_cons.1 hnd).1 (hmm ▸ h')
    have hlen : (step S (m, (Slice.cap (if b then i + 2 else i) : Slice Label))).row.length =
        S.row.length + 2 :=
      length_row_step (s := false) (m, (Slice.cap (if b then i + 2 else i) : Slice Label))
        (show (if b then i + 2 else i) ≤ S.row.length by split_ifs <;> omega) rfl
    have key := ih hT (by omega) hTν hTm (List.nodup_cons.1 hnd).2
    show runWord ((m, Slice.cap (if b then i + 2 else i)) :: turnWord b ν lab ms (i + 1) ++
      [(0, Slice.cup (if b then i else i + 2))]) S = image (turnPerm b ν ms * quarterPerm b ν m) _
    rw [List.cons_append, runWord_cons, runWord_append, key,
      runWord_image (fun ng hng x hx => by
        rw [List.mem_singleton.1 hng] at hx
        exact absurd hx (Set.notMem_empty x)),
      image_mul, ← runWord_quarter b hS lab hν hm0 hi]
    rfl

theorem quarterPerm_dart (b : Bool) (ν m c : ℕ) (k : ZMod 4) :
    quarterPerm b ν m (Pt.dart c k) =
      Pt.dart c (k + if c = ν then (if b then 1 else -1) else 0) := by
  have hsw : ∀ (x y : Pt) (c' : ℕ) (k' : ZMod 4), x ≠ Pt.dart c' k' → y ≠ Pt.dart c' k' →
      Equiv.swap x y (Pt.dart c' k') = Pt.dart c' k' :=
    fun x y c' k' h1 h2 => Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm
  by_cases h : c = ν
  · subst h
    cases b
    · simp only [quarterPerm, Bool.false_eq_true, if_false, if_true, Equiv.Perm.mul_apply,
        rotPerm_dart]
      exact hsw _ _ _ _ (by simp) (by simp)
    · simp only [quarterPerm, if_true, Equiv.Perm.mul_apply, rotPerm_dart]
      exact hsw _ _ _ _ (by simp) (by simp)
  · have hr : ∀ t, rotPerm ν t (Pt.dart c k) = Pt.dart c k := fun t =>
      rotPerm_apply_of_ne t (fun _ hh => nomatch hh) (fun _ hh => h (by injection hh))
    cases b
    · simp only [quarterPerm, Bool.false_eq_true, if_false, Equiv.Perm.mul_apply, hr, h,
        add_zero]
      exact hsw _ _ _ _ (by simp) (by simp)
    · simp only [quarterPerm, if_true, Equiv.Perm.mul_apply, hr, h, if_false, add_zero]
      exact hsw _ _ _ _ (by simp) (by simp)

/-- The quarter turns of `turnWord` turn the darts of the box and fix all other darts. -/
theorem turnPerm_dart (b : Bool) (ν : ℕ) (ms : List ℕ) (c : ℕ) (k : ZMod 4) :
    turnPerm b ν ms (Pt.dart c k) =
      Pt.dart c (k + if c = ν then (ms.length : ZMod 4) * (if b then 1 else -1) else 0) := by
  induction ms generalizing k with
  | nil => simp [turnPerm]
  | cons m ms ih =>
    rw [turnPerm, Equiv.Perm.mul_apply, quarterPerm_dart, ih]
    congr 1
    by_cases h : c = ν
    · simp only [h, if_true, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    · simp [h]

theorem quarterPerm_mark_of_ne (b : Bool) {ν c : ℕ} (m : ℕ) (h : c ≠ ν) (k : ZMod 4) :
    quarterPerm b ν m (Pt.mark c k) = Pt.mark c k := by
  have hr : ∀ t, rotPerm ν t (Pt.mark c k) = Pt.mark c k := fun t =>
    rotPerm_apply_of_ne t (fun _ hh => h (by injection hh)) (fun _ hh => nomatch hh)
  have h' : ∀ j, Pt.mark c k ≠ Pt.mark ν j := fun j hh => h (by injection hh)
  cases b
  · simp only [quarterPerm, Bool.false_eq_true, if_false, Equiv.Perm.mul_apply, hr]
    exact Equiv.swap_apply_of_ne_of_ne (h' 0) (by simp)
  · simp only [quarterPerm, if_true, Equiv.Perm.mul_apply, hr]
    exact Equiv.swap_apply_of_ne_of_ne (h' 3) (by simp)

theorem quarterPerm_leg_of_ne (b : Bool) (ν : ℕ) {m m' : ℕ} (h : m' ≠ m) (b' : Bool) :
    quarterPerm b ν m (Pt.leg m' b') = Pt.leg m' b' := by
  have hr : ∀ t, rotPerm ν t (Pt.leg m' b') = Pt.leg m' b' := fun t => rfl
  have h' : ∀ j, Pt.leg m' b' ≠ Pt.leg m j := fun j hh => h (by injection hh)
  cases b
  · simp only [quarterPerm, Bool.false_eq_true, if_false, Equiv.Perm.mul_apply, hr]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (h' false)
  · simp only [quarterPerm, if_true, Equiv.Perm.mul_apply, hr]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (h' true)

theorem turnPerm_mark_of_ne (b : Bool) {ν c : ℕ} (ms : List ℕ) (h : c ≠ ν) (k : ZMod 4) :
    turnPerm b ν ms (Pt.mark c k) = Pt.mark c k := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [turnPerm, Equiv.Perm.mul_apply, quarterPerm_mark_of_ne b m h, ih]

theorem turnPerm_leg_of_notMem (b : Bool) (ν : ℕ) {ms : List ℕ} {m' : ℕ} (h : m' ∉ ms)
    (b' : Bool) : turnPerm b ν ms (Pt.leg m' b') = Pt.leg m' b' := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.mem_cons, not_or] at h
    rw [turnPerm, Equiv.Perm.mul_apply, quarterPerm_leg_of_ne b ν h.1, ih h.2]

theorem boxNames_turnWord (b : Bool) (ν : ℕ) {k : ℕ} (lab : Label k) (ms : List ℕ) (i : ℕ) :
    boxNames (turnWord b ν lab ms i) = [ν] := by
  induction ms generalizing i with
  | nil => rfl
  | cons m ms ih =>
    show boxNames ((m, Slice.cap (if b then i + 2 else i)) :: turnWord b ν lab ms (i + 1) ++
      [(0, Slice.cup (if b then i else i + 2))]) = [ν]
    rw [List.cons_append]
    show boxNames (turnWord b ν lab ms (i + 1) ++ [(0, Slice.cup (if b then i else i + 2))]) = _
    rw [boxNames_append, ih]
    rfl

theorem boxFlags_turnWord (b : Bool) (ν : ℕ) {k : ℕ} (lab : Label k) (ms : List ℕ) (i : ℕ) :
    boxFlags ((turnWord b ν lab ms i).map Prod.snd) =
      boxFlags [(Slice.box i lab : Slice Label)] := by
  induction ms generalizing i with
  | nil => cases lab <;> rfl
  | cons m ms ih =>
    show boxFlags (((m, Slice.cap (if b then i + 2 else i)) :: turnWord b ν lab ms (i + 1) ++
      [(0, Slice.cup (if b then i else i + 2))]).map Prod.snd) = _
    rw [List.cons_append, List.map_cons]
    show boxFlags ((turnWord b ν lab ms (i + 1) ++
      [(0, Slice.cup (if b then i else i + 2))]).map Prod.snd) = _
    rw [List.map_append, boxFlags_append, ih]
    cases lab <;> rfl

theorem exists_box_mem_turnWord (b : Bool) (ν : ℕ) {k : ℕ} (lab : Label k) (ms : List ℕ)
    (i : ℕ) : ∃ j, (ν, Slice.box j lab) ∈ turnWord b ν lab ms i := by
  induction ms generalizing i with
  | nil => exact ⟨i, List.mem_singleton_self _⟩
  | cons m ms ih =>
    obtain ⟨j, hj⟩ := ih (i + 1)
    exact ⟨j, List.mem_cons_of_mem _ (List.mem_append_left _ hj)⟩

theorem exists_cap_mem_turnWord (b : Bool) (ν : ℕ) {k : ℕ} (lab : Label k) {ms : List ℕ}
    (i : ℕ) {m : ℕ} (h : m ∈ ms) :
    ∃ j, (m, (Slice.cap j : Slice Label)) ∈ turnWord b ν lab ms i := by
  induction ms generalizing i with
  | nil => exact absurd h (List.not_mem_nil)
  | cons m' ms ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨j, hj⟩ := ih (i + 1) h
      exact ⟨j, List.mem_cons_of_mem _ (List.mem_append_left _ hj)⟩

/-- The caps of an admissible turned box have different names. -/
theorem nodup_of_admissible_turnWord {b : Bool} {ν k : ℕ} {lab : Label k} {ms : List ℕ} {i : ℕ}
    (h : Admissible (turnWord b ν lab ms i)) : ms.Nodup := by
  induction ms generalizing i with
  | nil => exact List.nodup_nil
  | cons m ms ih =>
    have h' : Admissible ((m, Slice.cap (if b then i + 2 else i)) ::
        (turnWord b ν lab ms (i + 1) ++ [(0, Slice.cup (if b then i else i + 2))])) := h
    rw [Admissible, List.pairwise_cons] at h'
    refine List.nodup_cons.2 ⟨fun hmem => ?_, ih (Admissible.left h'.2)⟩
    obtain ⟨j, hj⟩ := exists_cap_mem_turnWord b ν lab (i + 1) hmem
    exact Set.disjoint_left.1 (h'.1 _ (List.mem_append_left _ hj)) ⟨false, rfl⟩ ⟨false, rfl⟩

/-! ### The codes -/

/-- **An even number of quarter turns of a box changes the code by a relabelling.**  Codes that
have the arcs of the states read off a list of named slices with a box, and off the list with
the box turned by an even number of quarter turns, differ by a relabelling. -/
theorem Presents.iso_turnWord {nu nv : List (ℕ × Slice Label)} (b : Bool) {ν k i : ℕ}
    (lab : Label k) (ms : List ℕ) (hms : Even ms.length)
    (hadm : Admissible (nu ++ turnWord b ν lab ms i ++ nv))
    (hrow : i + 2 ≤ (runWord nu init).row.length) {D D' : PD}
    (hD : Presents (boxNames (nu ++ [(ν, Slice.box i lab)] ++ nv))
      (boxFlags ((nu ++ [(ν, Slice.box i lab)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν, Slice.box i lab)] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ turnWord b ν lab ms i ++ nv))
      (boxFlags ((nu ++ turnWord b ν lab ms i ++ nv).map Prod.snd))
      (runWord (nu ++ turnWord b ν lab ms i ++ nv) init) D') : D.Iso D' := by
  have hS₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  obtain ⟨jb, hjb⟩ := exists_box_mem_turnWord b ν lab ms i
  have hν : Fresh (runWord nu init) (ν, Slice.box i lab) :=
    fun x hx => fresh_runWord_init hadm.left hjb x hx
  have hm : ∀ m ∈ ms, Fresh (runWord nu init) (m, (Slice.cap i : Slice Label)) := by
    intro m h x hx
    obtain ⟨j, hj⟩ := exists_cap_mem_turnWord b ν lab i h
    exact fresh_runWord_init hadm.left hj x hx
  have hnd : ms.Nodup := nodup_of_admissible_turnWord hadm.left.right
  have hfix : ∀ ng ∈ nv, ∀ x ∈ named ng, turnPerm b ν ms x = x := by
    intro ng hng x hx
    obtain ⟨ν', j, (_ | _) | ⟨k', lab'⟩⟩ := ng
    · exact absurd hx (Set.notMem_empty x)
    · obtain ⟨b', rfl⟩ := hx
      refine turnPerm_leg_of_notMem b ν (fun hmem => ?_) b'
      obtain ⟨j', hj'⟩ := exists_cap_mem_turnWord b ν lab i hmem
      exact Set.disjoint_left.1 (hadm.disjoint (List.mem_append_right _ hj') hng) ⟨b', rfl⟩
        ⟨b', rfl⟩
    · obtain ⟨t, rfl⟩ := hx
      refine turnPerm_mark_of_ne b ms (fun h => ?_) t
      subst h
      exact Set.disjoint_left.1 (hadm.disjoint (List.mem_append_right _ hjb) hng) ⟨t, rfl⟩
        ⟨t, rfl⟩
  have hrun : runWord (nu ++ turnWord b ν lab ms i ++ nv) init =
      image (turnPerm b ν ms) (runWord (nu ++ [(ν, Slice.box i lab)] ++ nv) init) := by
    rw [runWord_append, runWord_append, runWord_turnWord b lab ms hS₀ hrow hν hm hnd,
      runWord_image hfix, runWord_append, runWord_append]
    rfl
  have hbn : boxNames (nu ++ turnWord b ν lab ms i ++ nv) =
      boxNames (nu ++ [(ν, Slice.box i lab)] ++ nv) := by
    rw [boxNames_append, boxNames_append, boxNames_append, boxNames_append, boxNames_turnWord]
    rfl
  have hfl : boxFlags ((nu ++ turnWord b ν lab ms i ++ nv).map Prod.snd) =
      boxFlags ((nu ++ [(ν, Slice.box i lab)] ++ nv).map Prod.snd) := by
    rw [List.map_append, List.map_append, List.map_append, List.map_append, boxFlags_append,
      boxFlags_append, boxFlags_append, boxFlags_append, boxFlags_turnWord]
    rfl
  have hndb : (boxNames (nu ++ [(ν, Slice.box i lab)] ++ nv)).Nodup := by
    rw [← hbn]
    exact nodup_boxNames hadm
  rw [hbn, hfl, hrun] at hD'
  have ht2 : (ms.length : ZMod 4) * (if b then 1 else -1) = 0 ∨
      (ms.length : ZMod 4) * (if b then 1 else -1) = 2 := by
    obtain ⟨a, ha⟩ := hms
    have key : ∀ x : ZMod 4, (x + x) * 1 = 0 ∨ (x + x) * 1 = 2 := by decide
    have key' : ∀ x : ZMod 4, (x + x) * (-1) = 0 ∨ (x + x) * (-1) = 2 := by decide
    rw [ha, Nat.cast_add]
    cases b
    · exact key' _
    · exact key _
  have hturn : ∀ (c' : ℕ) (k' : ZMod 4),
      turn (fun c => if c = ν then (ms.length : ZMod 4) * (if b then 1 else -1) else 0)
        (Pt.dart c' k') = turnPerm b ν ms (Pt.dart c' k') := by
    intro c' k'
    rw [turnPerm_dart]
    rfl
  refine hD.iso hD' hndb (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (fun c => if c = ν then (ms.length : ZMod 4) * (if b then 1 else -1) else 0)
    (fun c => ?_) (fun c k => ?_) rfl
  · by_cases h : c = ν
    · rw [if_pos h]
      exact ht2
    · rw [if_neg h]
      exact Or.inl rfl
  · have h2 := hD.edge (finCongr hD.num.symm c, k)
    simp only [finCongr_apply, Fin.val_cast] at h2
    rw [hturn, h2, hturn]
    show turnPerm b ν ms ((runWord (nu ++ [(ν, Slice.box i lab)] ++ nv) init).e
      ((turnPerm b ν ms).symm (turnPerm b ν ms _))) = _
    rw [Equiv.symm_apply_apply, h2]

/-- **A half turn of a box changes the code by a relabelling.**  The box between two caps on its
left and two cups on its right is the box after a half turn. -/
theorem Presents.iso_halfTurn {nu nv : List (ℕ × Slice Label)} {ν μ₁ μ₂ i : ℕ} (l : Label 2)
    (hadm : Admissible (nu ++ [(μ₁, Slice.cap i), (μ₂, Slice.cap (i + 1)),
      (ν, Slice.box (i + 2) l), (0, Slice.cup (i + 3)), (0, Slice.cup (i + 2))] ++ nv))
    (hrow : i + 2 ≤ (runWord nu init).row.length) {D D' : PD}
    (hD : Presents (boxNames (nu ++ [(ν, Slice.box i l)] ++ nv))
      (boxFlags ((nu ++ [(ν, Slice.box i l)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν, Slice.box i l)] ++ nv) init) D)
    (hD' : Presents
      (boxNames (nu ++ [(μ₁, Slice.cap i), (μ₂, Slice.cap (i + 1)), (ν, Slice.box (i + 2) l),
        (0, Slice.cup (i + 3)), (0, Slice.cup (i + 2))] ++ nv))
      (boxFlags ((nu ++ [(μ₁, Slice.cap i), (μ₂, Slice.cap (i + 1)), (ν, Slice.box (i + 2) l),
        (0, Slice.cup (i + 3)), (0, Slice.cup (i + 2))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ₁, Slice.cap i), (μ₂, Slice.cap (i + 1)), (ν, Slice.box (i + 2) l),
        (0, Slice.cup (i + 3)), (0, Slice.cup (i + 2))] ++ nv) init) D') : D.Iso D' :=
  Presents.iso_turnWord false l [μ₁, μ₂] ⟨1, rfl⟩ hadm hrow hD hD'

/-- **A full turn of a box changes the code by a relabelling.**  The four strings of the box are
led around it on the left (`b = false`) or on the right (`b = true`); the caps carry the names
`μ`, `μ + 1`, `μ + 2`, `μ + 3`. -/
theorem Presents.iso_rotation {nu nv : List (ℕ × Slice Label)} {ν μ i : ℕ} (l : Label 2)
    (b : Bool) {nl : List (ℕ × Slice Label)}
    (hnl : nl = (List.range 4).map (fun t => (μ + t,
        (Slice.cap (if b then i + 2 + t else i + t) : Slice Label))) ++
      (ν, Slice.box (i + 4) l) :: (List.range 4).reverse.map (fun t =>
        (0, (Slice.cup (if b then i + t else i + 2 + t) : Slice Label))))
    (hadm : Admissible (nu ++ nl ++ nv)) (hrow : i + 2 ≤ (runWord nu init).row.length)
    {D D' : PD}
    (hD : Presents (boxNames (nu ++ [(ν, Slice.box i l)] ++ nv))
      (boxFlags ((nu ++ [(ν, Slice.box i l)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν, Slice.box i l)] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nl ++ nv)) (boxFlags ((nu ++ nl ++ nv).map Prod.snd))
      (runWord (nu ++ nl ++ nv) init) D') : D.Iso D' := by
  have hnl' : nl = turnWord b ν l [μ, μ + 1, μ + 2, μ + 3] i := by
    rw [hnl]
    cases b <;> rfl
  subst hnl'
  exact Presents.iso_turnWord b l [μ, μ + 1, μ + 2, μ + 3] ⟨2, rfl⟩ hadm hrow hD hD'

end Model

end BMW

end PlanarAlgebraB
