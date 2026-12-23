/-
Cancelling, inside the cube of a diagram, the part in which a crossing cuts off a circle.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialSquared
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify

/-!
# Cancellation at a small circle inside one cube

The crossings of a set `S` are resolved as `E` says; this is a part of the cube with a complex of
its own.  Let the crossing `a` cut off a circle of resolved crossings when it gets the
`1`-smoothing and `b` the `0`-smoothing, as at a bigon.  A chain that bounds in the part and is
corrected so that it vanishes where that circle carries `x` bounds in the smaller part in which
`a` has the `0`- and `b` the `1`-smoothing.  So no diagram with fewer crossings is needed.

## Main definitions

* `FarFloer.HaydenSundberg.IsPartBoundary`.
* `FarFloer.HaydenSundberg.CutsCircle`.

## Main results

* `FarFloer.HaydenSundberg.CutsCircle.isPartBoundary_sub`.
-/

noncomputable section

open Canon Canon.LinkHomology Canon.UnorientedDiagram Function
open Canon.LinkHomology.KhovanovGenerator (differentialCoeff edgeCoeff AgreeAwayFrom)

namespace FarFloer.HaydenSundberg

variable {R : Type*} [CommRing R] {D : UnorientedDiagram}

/-- The state resolves the crossings of `S` as `E` does. -/
def InPart {α : Type*} (S E B : Finset α) : Prop :=
  ∀ c ∈ S, (c ∈ B ↔ c ∈ E)

/-- The chain agrees on the part with the differential of a chain of the part. -/
def IsPartBoundary (R : Type*) [CommRing R] (D : UnorientedDiagram)
    (S E : Finset (Fin D.numCrossings)) (z : KhovanovGenerator D → R) : Prop :=
  ∃ w : KhovanovGenerator D → R, (∀ g, ¬ InPart S E g.state → w g = 0) ∧
    ∀ g, InPart S E g.state → bracketDifferential R D 0 0 w g = z g

theorem bracketDifferential_apply (w : KhovanovGenerator D → R) (g' : KhovanovGenerator D) :
    bracketDifferential R D 0 0 w g' = ∑ g, differentialCoeff (0 : R) 0 g g' * w g :=
  rfl

theorem exists_eq_insert_of_differentialCoeff_ne_zero {g k : KhovanovGenerator D}
    (h : differentialCoeff (0 : R) 0 g k ≠ 0) :
    ∃ c, c ∉ g.state ∧ k.state = insert c g.state ∧ edgeCoeff (0 : R) 0 c g k ≠ 0 := by
  by_contra H
  refine h (Finset.sum_eq_zero fun c _ => ?_)
  split_ifs with hc
  · rw [not_not.1 fun he => H ⟨c, hc.1, hc.2, he⟩, mul_zero]
  · rfl

theorem agreeAwayFrom_of_edgeCoeff_ne_zero {c : Fin D.numCrossings} {g k : KhovanovGenerator D}
    (h : edgeCoeff (0 : R) 0 c g k ≠ 0) : AgreeAwayFrom c g k := by
  by_contra H
  exact h (by simp [edgeCoeff, H])

theorem generator_ext {g k : KhovanovGenerator D} (hs : g.state = k.state)
    (hl : ∀ z, g.label (D.circleOf g.state z) = k.label (D.circleOf k.state z)) : g = k := by
  obtain ⟨B, l⟩ := g
  obtain ⟨B', l'⟩ := k
  obtain rfl : B = B' := hs
  obtain rfl : l = l' := funext fun C => by
    obtain ⟨z, rfl⟩ := D.circleOf_surjective B C
    exact hl z
  rfl

/-- A boundary of the cube is one in the part with nothing resolved. -/
theorem isPartBoundary_empty {z : KhovanovGenerator D → R}
    (h : z ∈ LinearMap.range (bracketDifferential R D 0 0)) : IsPartBoundary R D ∅ ∅ z := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, fun g hg => absurd (fun c hc => absurd hc (Finset.notMem_empty c)) hg,
    fun _ _ => rfl⟩

theorem IsPartBoundary.congr {S E : Finset (Fin D.numCrossings)} {z z' : KhovanovGenerator D → R}
    (h : IsPartBoundary R D S E z) (hz : ∀ g, InPart S E g.state → z g = z' g) :
    IsPartBoundary R D S E z' :=
  let ⟨w, hw, hd⟩ := h
  ⟨w, hw, fun g hg => (hd g hg).trans (hz g hg)⟩

/-- With `S` resolved as in `E`, the `1`-smoothing of `a` and the `0`-smoothing of `b` cut off,
among resolved crossings, the circle through `p`, and `q` is the other arc at `a`. -/
structure CutsCircle (S E : Finset (Fin D.numCrossings)) (a b : Fin D.numCrossings)
    (p q : Fin D.numCrossings × Fin 4) : Prop where
  /-- The crossing `a` is not yet resolved. -/
  notMem_a : a ∉ S ∧ a ∉ E
  /-- The crossing `b` is not yet resolved. -/
  notMem_b : b ∉ S ∧ b ∉ E
  /-- The crossings differ. -/
  ne : a ≠ b
  /-- The points are the two ends of the edge of the cube at `a`. -/
  ends : p = (a, 0) ∧ q = (a, 2) ∨ p = (a, 2) ∧ q = (a, 0)
  /-- The circle through `p` stays among resolved crossings. -/
  resolved : ∀ x, D.circleThrough (insert a E) x = D.circleThrough (insert a E) p →
    x.1 ∈ insert a (insert b S)
  /-- The other arc is on another circle. -/
  apart : D.circleThrough (insert a E) q ≠ D.circleThrough (insert a E) p

/-- The labels of a generator and of one with the small circle agree off that circle. -/
def LiftsOff (p : Fin D.numCrossings × Fin 4) (y z : KhovanovGenerator D) : Prop :=
  ∀ w, D.circleOf z.state w ≠ D.circleOf z.state (.inl p) →
    z.label (D.circleOf z.state w) = y.label (D.circleOf y.state w)

namespace CutsCircle

variable {S E : Finset (Fin D.numCrossings)} {a b : Fin D.numCrossings}
  {p q : Fin D.numCrossings × Fin 4} (C : CutsCircle S E a b p q)
include C

/-- The circle is the same in every state of the part. -/
theorem circleThrough_eq_iff_of_inPart {B : Finset (Fin D.numCrossings)} (hB : InPart S E B)
    (ha : a ∈ B) (hb : b ∉ B) (x : Fin D.numCrossings × Fin 4) :
    D.circleThrough B x = D.circleThrough B p ↔
      D.circleThrough (insert a E) x = D.circleThrough (insert a E) p := by
  classical
  set B₀ := insert a E
  have hpart : ∀ u, D.circleThrough B₀ u = D.circleThrough B₀ p →
      D.smoothPartner B u = D.smoothPartner B₀ u := fun u hu => by
    refine D.smoothPartner_of_iff ?_
    rcases Finset.mem_insert.1 (C.resolved u hu) with h | h
    · simp [B₀, h, ha]
    rcases Finset.mem_insert.1 h with h | h
    · simp [B₀, h, hb, C.notMem_b.2, C.ne.symm]
    · have hne : u.1 ≠ a := fun e => C.notMem_a.1 (e ▸ h)
      simp [B₀, hB _ h, hne]
  constructor
  · intro h
    suffices key : ∀ u v, D.stateSetoid B u v →
        (D.circleThrough B₀ u = D.circleThrough B₀ p ↔
          D.circleThrough B₀ v = D.circleThrough B₀ p) from
      (key _ _ ((D.circleThrough_eq_iff B).1 h)).2 rfl
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · rw [D.circleThrough_edge]
      · constructor <;> intro hu
        · rw [hpart u hu, D.circleThrough_smoothPartner, hu]
        · have e := hpart _ hu
          rw [D.smoothPartner_involutive B u] at e
          rw [e, D.circleThrough_smoothPartner, hu]
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  · intro h
    suffices key : ∀ u v, D.stateSetoid B₀ u v →
        (D.circleThrough B₀ u = D.circleThrough B₀ p →
          D.circleThrough B u = D.circleThrough B v) ∧
        (D.circleThrough B₀ v = D.circleThrough B₀ p →
          D.circleThrough B u = D.circleThrough B v) from
      (key _ _ ((D.circleThrough_eq_iff B₀).1 h)).1 h
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨fun _ => (D.circleThrough_edge B u).symm,
          fun _ => (D.circleThrough_edge B u).symm⟩
      · refine ⟨fun hu => ?_, fun hu => ?_⟩
        · rw [← hpart u hu, D.circleThrough_smoothPartner]
        · rw [D.circleThrough_smoothPartner B₀] at hu
          rw [← hpart u hu, D.circleThrough_smoothPartner]
    | refl u => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm u v _ ih => exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
    | trans u v w huv hvw ih ih' =>
      have e : D.circleThrough B₀ u = D.circleThrough B₀ v :=
        (D.circleThrough_eq_iff B₀).2 huv
      have e' : D.circleThrough B₀ v = D.circleThrough B₀ w :=
        (D.circleThrough_eq_iff B₀).2 hvw
      exact ⟨fun h => (ih.1 h).trans (ih'.1 (e ▸ h)),
        fun h => (ih.2 (e'.trans h)).trans (ih'.2 h)⟩

theorem circleThrough_apart {B : Finset (Fin D.numCrossings)} (hB : InPart S E B) (ha : a ∈ B)
    (hb : b ∉ B) : D.circleThrough B q ≠ D.circleThrough B p :=
  fun h => C.apart ((C.circleThrough_eq_iff_of_inPart hB ha hb q).1 h)

/-- Giving `a` the `0`-smoothing joins the small circle to the one at the other arc. -/
theorem isMerge (hD : D.IsPlanar) {B B' : Finset (Fin D.numCrossings)} (hB : InPart S E B')
    (hb : b ∉ B') (ha : a ∉ B) (h : B' = insert a B) :
    IsMerge (D.circleSetoid B') (D.circleSetoid B) (.inl p) (.inl q) := by
  subst h
  have hne := C.circleThrough_apart hB (Finset.mem_insert_self a B) hb
  rcases hD.isMerge_or_isMerge ha with ⟨-, hm⟩ | ⟨-, hm⟩
  · refine absurd ((D.circleThrough_eq_iff _).2 hm.rel) fun e => hne ?_
    rcases C.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.symm
    · exact e
  · rcases C.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact isMerge_circleSetoid hm
    · exact isMerge_circleSetoid hm.symm

section Lift

variable (hD : D.IsPlanar) {y z : KhovanovGenerator D} (hz : InPart S E z.state)
  (hb : b ∉ z.state) (ha : a ∉ y.state) (hs : z.state = insert a y.state)
include hD hz hb ha hs

/-- The coefficient of the edge to a generator with `x` on the small circle. -/
theorem edgeCoeff_eq (hx : z.label (D.circleThrough z.state p) = .x) [Decidable (LiftsOff p y z)] :
    edgeCoeff (0 : R) 0 a y z = if LiftsOff p y z then 1 else 0 := by
  classical
  have hm := C.isMerge hD hz hb ha hs
  have hne : D.circleThrough z.state q ≠ D.circleThrough z.state p :=
    fun h => hm.not_rel h.symm
  have hpq : D.circleThrough y.state p = D.circleThrough y.state q := hm.rel
  have hzne : D.circleThrough z.state (a, 0) ≠ D.circleThrough z.state (a, 2) := by
    rcases C.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hne.symm, hne]
  have hyeq : D.circleThrough y.state (a, 0) = D.circleThrough y.state (a, 2) := by
    rcases C.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hpq, hpq.symm]
  have hy0 : D.circleThrough y.state (a, 0) = D.circleThrough y.state p := by
    rcases C.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, hyeq]
  have hiff : LiftsOff p y z ↔ AgreeAwayFrom a y z ∧
      z.label (D.circleThrough z.state q) = y.label (D.circleThrough y.state q) := by
    constructor
    · intro H
      refine ⟨⟨fun x hx0 _ => (H (.inl x) fun e => hx0 ?_).symm,
        fun i => (H (.inr i) ?_).symm⟩,
        H (.inl q) hne⟩
      · rw [hy0]
        exact hm.le e
      · exact fun e => Sum.inr_ne_inl e
    · rintro ⟨⟨hx', hi⟩, hq⟩ (x | i) hw
      · by_cases hyp : D.circleThrough y.state x = D.circleThrough y.state p
        · have hzq : D.circleThrough z.state x = D.circleThrough z.state q :=
            (hm.rel_left_iff.1
              (show D.circleSetoid y.state (.inl x) (.inl p) from hyp)).resolve_left hw
          show z.label (D.circleThrough z.state x) = y.label (D.circleThrough y.state x)
          rw [hzq, hq, hyp, hpq]
        · exact (hx' x (hy0 ▸ hyp) (by rw [← hyeq, hy0]; exact hyp)).symm
      · exact (hi i).symm
  simp only [edgeCoeff, hyeq, hzne, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false]
  by_cases hA : AgreeAwayFrom a y z
  swap
  · rw [if_neg hA, if_neg fun H => hA (hiff.1 H).1]
  rw [if_pos hA, if_congr (hiff.trans (and_iff_right hA)) rfl rfl]
  rcases C.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hx]
    cases y.label (D.circleThrough y.state (a, 2)) <;>
      cases z.label (D.circleThrough z.state (a, 2)) <;> simp [frobeniusComul]
  · rw [hx, ← hyeq]
    cases y.label (D.circleThrough y.state (a, 0)) <;>
      cases z.label (D.circleThrough z.state (a, 0)) <;> simp [frobeniusComul]

theorem eq_of_liftsOff {y' : KhovanovGenerator D} (hs' : y'.state = y.state)
    (h : LiftsOff p y z) (h' : LiftsOff p y' z) : y' = y := by
  have hm := C.isMerge hD hz hb ha hs
  refine generator_ext hs' fun w => ?_
  by_cases hw : D.circleOf z.state w = D.circleOf z.state (.inl p)
  · have hwq : D.circleOf y.state w = D.circleOf y.state (.inl q) :=
      hm.rel_iff.2 (.inr ⟨.inl hw, .inr rfl⟩)
    have hq : D.circleOf z.state (.inl q) ≠ D.circleOf z.state (.inl p) :=
      fun e => hm.not_rel e.symm
    have e := congrArg y'.label (show D.circleOf y'.state w = D.circleOf y'.state (.inl q) by
      rw [hs']; exact hwq)
    rw [e, hwq, ← h' _ hq, ← h _ hq]
  · rw [← h' w hw, ← h w hw]

end Lift

theorem exists_lift (hD : D.IsPlanar) {y : KhovanovGenerator D} (hy : InPart S E y.state)
    (ha : a ∉ y.state) (hb : b ∉ y.state) :
    ∃ z : KhovanovGenerator D, z.state = insert a y.state ∧
      z.label (D.circleThrough z.state p) = .x ∧ LiftsOff p y z := by
  classical
  have hz : InPart S E (insert a y.state) := fun c hc => by
    have hne : c ≠ a := fun e => C.notMem_a.1 (e ▸ hc)
    simp [hne, hy c hc]
  have hb' : b ∉ insert a y.state := by simp [C.ne.symm, hb]
  have hm := C.isMerge hD hz hb' ha rfl
  set B := insert a y.state
  let l : D.Circle B → KhovanovLabel := fun K =>
    if K = D.circleOf B (.inl p) then .x
    else y.label (D.circleOf y.state (surjInv (D.circleOf_surjective B) K))
  refine ⟨⟨B, l⟩, rfl, if_pos rfl, fun w hw => ?_⟩
  show l (D.circleOf B w) = _
  have he := surjInv_eq (D.circleOf_surjective B) (D.circleOf B w)
  simp only [l, if_neg hw]
  exact congrArg y.label (hm.le he)

theorem exists_lower (hD : D.IsPlanar) {z : KhovanovGenerator D} (hz : InPart S E z.state)
    (ha : a ∈ z.state) (hb : b ∉ z.state) :
    ∃ y : KhovanovGenerator D, y.state = z.state.erase a ∧ LiftsOff p y z := by
  classical
  have hm := C.isMerge hD hz hb (Finset.notMem_erase a z.state) (Finset.insert_erase ha).symm
  set B := z.state.erase a
  have hq : D.circleOf z.state (.inl q) ≠ D.circleOf z.state (.inl p) :=
    fun e => hm.not_rel e.symm
  let v : MarkedPoint D → KhovanovLabel := fun w => z.label
    (if D.circleOf z.state w = D.circleOf z.state (.inl p) then D.circleOf z.state (.inl q)
      else D.circleOf z.state w)
  refine ⟨⟨B, fun K => v (surjInv (D.circleOf_surjective B) K)⟩, rfl, fun w hw => ?_⟩
  show _ = v (surjInv (D.circleOf_surjective B) (D.circleOf B w))
  have he := surjInv_eq (D.circleOf_surjective B) (D.circleOf B w)
  set w' := surjInv (D.circleOf_surjective B) (D.circleOf B w)
  refine congrArg z.label ?_
  rcases hm.rel_iff.1 (show D.circleSetoid B w' w from he) with h | ⟨h', h⟩
  · have h : D.circleOf z.state w' = D.circleOf z.state w := h
    rw [h, if_neg hw]
  · have h : D.circleOf z.state w = D.circleOf z.state (.inl q) := h.resolve_left hw
    split_ifs with hp
    · exact h
    · exact h.trans (h'.resolve_left hp).symm

/-- An edge at another crossing keeps the label of the small circle. -/
theorem label_eq_of_edgeCoeff_ne_zero {g k : KhovanovGenerator D} {c : Fin D.numCrossings}
    (hg : InPart S E g.state) (hag : a ∈ g.state) (hbg : b ∉ g.state)
    (hc : c ∉ insert a (insert b S)) (h : edgeCoeff (0 : R) 0 c g k ≠ 0) :
    g.label (D.circleThrough g.state p) = k.label (D.circleThrough k.state p) := by
  refine (agreeAwayFrom_of_edgeCoeff_ne_zero h).1 p (fun e => ?_) fun e => ?_ <;>
    exact hc (C.resolved (c, _) ((C.circleThrough_eq_iff_of_inPart hg hag hbg _).1 e.symm))

/-- **Cancellation.**  If `z` bounds in the part and agrees with `d u` where `a` and `b` cut off
the circle and it carries `x`, then `z - d u` bounds where `b` alone has the `1`-smoothing. -/
theorem isPartBoundary_sub (hD : D.IsPlanar) {z u : KhovanovGenerator D → R}
    (hz : IsPartBoundary R D S E z) (hu : ∀ g, ¬ InPart S E g.state → u g = 0)
    (hr : ∀ g, InPart S E g.state → a ∈ g.state → b ∉ g.state →
      g.label (D.circleThrough g.state p) = .x → z g = bracketDifferential R D 0 0 u g) :
    IsPartBoundary R D (insert a (insert b S)) (insert b E)
      (fun g => z g - bracketDifferential R D 0 0 u g) := by
  classical
  obtain ⟨w, hw, hdw⟩ := hz
  let d := bracketDifferential R D 0 0
  let sgn : Finset (Fin D.numCrossings) → R := fun B => (-1) ^ (B.filter fun c => a < c).card
  have hsgn : ∀ B, sgn B * sgn B = 1 := fun B => by
    simp only [sgn, ← pow_add, ← two_mul, pow_mul]
    simp
  -- a chain on the states with two `0`-smoothings that cancels the part with `x` on the circle
  let c : KhovanovGenerator D → R := fun y =>
    if h : InPart S E y.state ∧ a ∉ y.state ∧ b ∉ y.state then
      sgn y.state * ((w - u) (C.exists_lift hD h.1 h.2.1 h.2.2).choose) else 0
  have hc : ∀ y, ¬ InPart S E y.state → c y = 0 := fun y hy => dif_neg fun h => hy h.1
  have hdc : ∀ g, InPart S E g.state → a ∈ g.state → b ∉ g.state →
      g.label (D.circleThrough g.state p) = .x → d c g = (w - u) g := by
    intro g hg hag hbg hx
    obtain ⟨y, hys, hyl⟩ := C.exists_lower hD hg hag hbg
    have hay : a ∉ y.state := hys ▸ Finset.notMem_erase a g.state
    have hgs : g.state = insert a y.state := by rw [hys, Finset.insert_erase hag]
    have hy : InPart S E y.state ∧ a ∉ y.state ∧ b ∉ y.state := by
      refine ⟨fun e he => ?_, hay, fun h => hbg (hgs ▸ Finset.mem_insert_of_mem h)⟩
      have hne : e ≠ a := fun e' => C.notMem_a.1 (e' ▸ he)
      rw [hys, Finset.mem_erase, hg e he]
      simp [hne]
    rw [show d c g = ∑ h, differentialCoeff (0 : R) 0 h g * c h from rfl,
      Finset.sum_eq_single y ?_ (by simp)]
    · obtain ⟨hzs, hzx, hzl⟩ := (C.exists_lift hD hy.1 hy.2.1 hy.2.2).choose_spec
      have hlift : (C.exists_lift hD hy.1 hy.2.1 hy.2.2).choose = g := by
        refine generator_ext (hzs.trans hgs.symm) fun v => ?_
        by_cases hv : D.circleOf g.state v = D.circleOf g.state (.inl p)
        · have hv' := hv
          rw [show g.state = _ from hgs, ← hzs] at hv'
          rw [hv, hv']
          exact hzx.trans hx.symm
        · have hv' := hv
          rw [show g.state = _ from hgs, ← hzs] at hv'
          rw [hyl v hv, hzl v hv']
      rw [differentialCoeff_of_insert hay hgs, C.edgeCoeff_eq hD hg hbg hay hgs hx, if_pos hyl,
        mul_one, show c y = sgn y.state * (w - u) g by simp only [c, dif_pos hy, hlift],
        ← mul_assoc, show (-1 : R) ^ _ * sgn y.state = 1 from hsgn y.state, one_mul]
    · intro h _ hne
      by_contra H
      obtain ⟨e, heh, hes, -⟩ := exists_eq_insert_of_differentialCoeff_ne_zero
        (left_ne_zero_of_mul H)
      have hch := right_ne_zero_of_mul H
      simp only [c] at hch
      split_ifs at hch with hh
      swap
      · exact hch rfl
      obtain rfl : e = a := ((Finset.mem_insert.1 (hes ▸ hag)).resolve_right hh.2.1).symm
      have hhs : h.state = y.state := by rw [hys, hes, Finset.erase_insert heh]
      have hnl : ¬ LiftsOff p h g := fun hl =>
        hne (C.eq_of_liftsOff hD hg hbg hay hgs hhs hyl hl)
      refine left_ne_zero_of_mul H ?_
      rw [differentialCoeff_of_insert heh hes, C.edgeCoeff_eq hD hg hbg heh hes hx, if_neg hnl,
        mul_zero]
  -- the boundary of that chain, cut down to the part, bounds nothing there
  let dc : KhovanovGenerator D → R := fun g => if InPart S E g.state then d c g else 0
  have hddc : ∀ g, InPart S E g.state → d dc g = 0 := by
    intro g hg
    have h0 : d (d c) g = 0 := congrFun (LinearMap.congr_fun
      (bracketDifferential_comp_self (R := R) (h := 0) (t := 0) hD) c) g
    refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) h0
    show differentialCoeff (0 : R) 0 h g * dc h = differentialCoeff (0 : R) 0 h g * d c h
    by_cases hh : InPart S E h.state
    · simp only [dc, if_pos hh]
    simp only [dc, if_neg hh, mul_zero]
    symm
    by_contra H
    obtain ⟨e, -, hes, -⟩ :=
      exists_eq_insert_of_differentialCoeff_ne_zero (left_ne_zero_of_mul H)
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul H :
      ∑ y, differentialCoeff (0 : R) 0 y h * c y ≠ 0)
    obtain ⟨e', -, hes', -⟩ :=
      exists_eq_insert_of_differentialCoeff_ne_zero (left_ne_zero_of_mul hy)
    have hyP : InPart S E y.state := not_not.1 fun hy' => right_ne_zero_of_mul hy (hc y hy')
    exact hh fun i hi => ⟨fun hi' => (hg i hi).1 (hes ▸ Finset.mem_insert_of_mem hi'),
      fun hi' => hes' ▸ Finset.mem_insert_of_mem ((hyP i hi).2 hi')⟩
  let v := w - u - dc
  have hv : ∀ g, ¬ InPart S E g.state → v g = 0 := fun g hg => by
    simp [v, dc, hw g hg, hu g hg, hg]
  have hdv : ∀ g, InPart S E g.state → d v g = z g - d u g := fun g hg => by
    simp only [v, map_sub, Pi.sub_apply, hddc g hg, sub_zero, d, hdw g hg]
  have hv₁ : ∀ g, InPart S E g.state → a ∈ g.state → b ∉ g.state →
      g.label (D.circleThrough g.state p) = .x → v g = 0 := fun g hg hag hbg hx => by
    show (w - u) g - dc g = 0
    rw [show dc g = (w - u) g from (if_pos hg).trans (hdc g hg hag hbg hx), sub_self]
  have hv₀ : ∀ y, InPart S E y.state → a ∉ y.state → b ∉ y.state → v y = 0 := by
    intro y hy hay hby
    obtain ⟨g, hgs, hgx, hgl⟩ := C.exists_lift hD hy hay hby
    have hg : InPart S E g.state := fun e he => by
      have hne : e ≠ a := fun e' => C.notMem_a.1 (e' ▸ he)
      simp [hgs, hne, hy e he]
    have hag : a ∈ g.state := hgs ▸ Finset.mem_insert_self a _
    have hbg : b ∉ g.state := by simp [hgs, C.ne.symm, hby]
    have h0 : d v g = 0 := by
      rw [hdv g hg, hr g hg hag hbg hgx]
      exact sub_self _
    rw [show d v g = ∑ h, differentialCoeff (0 : R) 0 h g * v h from rfl,
      Finset.sum_eq_single y ?_ (by simp), differentialCoeff_of_insert hay hgs,
      C.edgeCoeff_eq hD hg hbg hay hgs hgx, if_pos hgl, mul_one] at h0
    · calc v y = sgn y.state * sgn y.state * v y := by rw [hsgn, one_mul]
        _ = sgn y.state * ((-1) ^ (y.state.filter fun c => a < c).card * v y) := mul_assoc _ _ _
        _ = 0 := by rw [h0, mul_zero]
    intro h _ hne
    by_contra H
    obtain ⟨e, heh, hes, hne0⟩ :=
      exists_eq_insert_of_differentialCoeff_ne_zero (left_ne_zero_of_mul H)
    have hh : InPart S E h.state := not_not.1 fun hh => right_ne_zero_of_mul H (hv h hh)
    by_cases hea : e = a
    · subst hea
      have hhs : h.state = y.state := by
        rw [← Finset.erase_insert heh, ← hes, hgs, Finset.erase_insert hay]
      have hnl : ¬ LiftsOff p h g := fun hl =>
        hne (C.eq_of_liftsOff hD hg hbg hay hgs hhs hgl hl)
      refine left_ne_zero_of_mul H ?_
      rw [differentialCoeff_of_insert heh hes, C.edgeCoeff_eq hD hg hbg heh hes hgx, if_neg hnl,
        mul_zero]
    · have hah : a ∈ h.state := (Finset.mem_insert.1 (hes ▸ hag)).resolve_left (Ne.symm hea)
      have hbh : b ∉ h.state := fun h' => hbg (hes ▸ Finset.mem_insert_of_mem h')
      have he : e ∉ insert a (insert b S) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨hea, fun h' => hbg (h' ▸ hes ▸ Finset.mem_insert_self e _),
          fun h' => heh ?_⟩
        exact (hh e h').2 ((hg e h').1 (hes ▸ Finset.mem_insert_self e _))
      refine right_ne_zero_of_mul H (hv₁ h hh hah hbh ?_)
      rw [C.label_eq_of_edgeCoeff_ne_zero hh hah hbh he hne0, hgx]
  have hpart : ∀ g, InPart (insert a (insert b S)) (insert b E) g ↔
      InPart S E g ∧ a ∉ g ∧ b ∈ g := fun g => by
    constructor
    · intro h
      refine ⟨fun e he => ?_, fun ha => ?_, (h b (by simp)).2 (by simp)⟩
      · have hne : e ≠ b := fun e' => C.notMem_b.1 (e' ▸ he)
        simpa [hne] using h e (by simp [he])
      · simpa [C.ne, C.notMem_a.2] using (h a (by simp)).1 ha
    · rintro ⟨h, ha, hb⟩ e he
      rcases Finset.mem_insert.1 he with rfl | he
      · simp [ha, C.ne, C.notMem_a.2]
      rcases Finset.mem_insert.1 he with rfl | he
      · simp [hb]
      · have hne : e ≠ b := fun e' => C.notMem_b.1 (e' ▸ he)
        simp [hne, h e he]
  refine ⟨fun g => if InPart (insert a (insert b S)) (insert b E) g.state then v g else 0,
    fun g hg => if_neg hg, fun g hg => ?_⟩
  obtain ⟨hgP, hag, hbg⟩ := (hpart g.state).1 hg
  show _ = z g - d u g
  rw [← hdv g hgP]
  refine Finset.sum_congr rfl fun h _ => ?_
  show differentialCoeff (0 : R) 0 h g * (if _ then v h else 0) =
    differentialCoeff (0 : R) 0 h g * v h
  split_ifs with hh
  · rfl
  rw [mul_zero]
  symm
  by_contra H
  obtain ⟨e, -, hes, -⟩ := exists_eq_insert_of_differentialCoeff_ne_zero (left_ne_zero_of_mul H)
  have hhP : InPart S E h.state := not_not.1 fun h' => right_ne_zero_of_mul H (hv h h')
  have hah : a ∉ h.state := fun h' => hag (hes ▸ Finset.mem_insert_of_mem h')
  refine hh ((hpart h.state).2 ⟨hhP, hah, ?_⟩)
  exact not_not.1 fun hb => right_ne_zero_of_mul H (hv₀ h hhP hah hb)

end CutsCircle

end FarFloer.HaydenSundberg

end
