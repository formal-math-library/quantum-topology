/-
The weights of the arcs of an annular diagram and the windings of the circles of its states.
-/
import Canon.Diagram.AnnularCode
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.CircleWinding
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.PunctureWalk
import Canon.Lemmas.Khovanov.CircleWeight
import Mathlib.Data.List.GetD

/-!
# The weights of the arcs of an annular diagram

A generic path from `X` to `O` passes from one colour of the checkerboard colouring of the sphere
to the other at every meeting with the diagram, so the sign `(-1) ^ i` of its `i`-th meeting is
its sign in the direction in which the colouring runs the arc.  The weight `arcSign` of an arc is
the sum of these signs over the meetings on it.  The weight of a circle of a state is then its
sign `ε` if it is essential and zero otherwise; in particular it is `-1`, `0` or `1`.

## Main definitions and results

* `Diagram.AnnularPD.arcSign`: the weight of an arc.
* `Diagram.AnnularPD.circleWeight_arcSign`: the weight of a circle.
* `Diagram.AnnularPD.abs_circleWeight_arcSign_le_one`: its consequence.
-/

open KhovanovB.CircleWeight

namespace Diagram

/-- The far side of the arc at a dart faces one region with the next dart at the crossing. -/
theorem PD.sameFace_edge_rot (D : PD) (d : D.Dart) :
    D.SameFace (.inl (D.edge d)) (.inl (D.rot d)) := by
  refine ⟨1, ?_⟩
  rw [zpow_one]
  exact congrArg D.rot (D.edge_edge d)

/-- To face one region is an equivalence relation between the sides. -/
theorem PD.equivalence_sameFace (D : PD) : Equivalence D.SameFace where
  refl := by
    rintro (d | p)
    · exact Equiv.Perm.SameCycle.refl _ d
    · rfl
  symm := by
    rintro (d | p) (d' | q) h
    · exact Equiv.Perm.SameCycle.symm h
    · exact h.elim
    · exact h.elim
    · exact Eq.symm h
  trans := by
    rintro (d | p) (d' | q) (d'' | s) h h'
    · exact Equiv.Perm.SameCycle.trans h h'
    all_goals first | exact h.elim | exact h'.elim | exact Eq.trans h h'

namespace AnnularPD

variable (A : AnnularPD)

/-- The weight of an arc: the sum of `(-1) ^ i` over the indices `i` of the meetings on it. -/
def arcSign (a : A.toPD.Edge) : ℤ :=
  ∑ i : Fin A.gamma.length, if A.toPD.sideEdge (A.gamma.get i) = a then (-1) ^ (i : ℕ) else 0

/-- The weight of a circle is the alternating sum over the meetings with it. -/
theorem circleWeight_arcSign_eq_sum (s : A.toPD.State) (C : A.toPD.Circle s) :
    circleWeight (A.toPD.circleOf s) A.arcSign C =
      ∑ i : Fin A.gamma.length, if A.meetingCircle s i = C then (-1) ^ (i : ℕ) else 0 := by
  classical
  unfold circleWeight arcSign meetingCircle
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (A.toPD.sideEdge (A.gamma.get i))]
  · simp
  · intro a _ ha
    rw [if_neg (Ne.symm ha), ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

section Walk

variable (s : A.toPD.State)

/-- The two sides of a circle: a function on the sides, constant along the faces, which changes
exactly across the arcs of the circle and is constant along every other circle. -/
theorem exists_side (C : A.toPD.Circle s) : ∃ g : A.toPD.Side → ZMod 2,
    (∀ a b, A.toPD.SameFace a b → g a = g b) ∧
    (∀ a, g (A.toPD.otherSide a) =
      g a + if A.toPD.circleOf s (A.toPD.sideEdge a) = C then 1 else 0) ∧
    ∀ a b, A.toPD.circleOf s (A.toPD.sideEdge a) = A.toPD.circleOf s (A.toPD.sideEdge b) →
      A.toPD.circleOf s (A.toPD.sideEdge a) ≠ C → g a = g b := by
  classical
  obtain ⟨χ, h1, h2⟩ := A.toPD.isPlanar.exists_checkerboard
  obtain ⟨g, hg, hbd, hjump⟩ := A.toPD.isPlanar.exists_circle_side h1 h2 s C
  set b : A.toPD.Dart → ZMod 2 := fun d => if g d = 1 then 1 else 0 with hb
  have hbface : ∀ d, b (A.toPD.rot (A.toPD.edge d)) = b d := fun d => by simp only [hb, hg]
  have hbedge : ∀ d, b (A.toPD.edge d) =
      b d + if A.toPD.dartCircle s d = C then 1 else 0 := by
    intro d
    have h := hjump d
    obtain ⟨l1, u1⟩ := hbd d
    obtain ⟨l2, u2⟩ := hbd (A.toPD.edge d)
    simp only [hb]
    by_cases hd : A.toPD.dartCircle s d = C
    · rw [if_pos hd] at h ⊢
      by_cases hχ : χ d = true
      · rw [if_pos hχ] at h
        rw [if_neg (by linarith), if_pos (by linarith : g d = 1)]
        decide
      · rw [if_neg hχ] at h
        rw [if_pos (by linarith), if_neg (by linarith : g d ≠ 1), zero_add]
    · rw [if_neg hd] at h ⊢
      rw [show g (A.toPD.edge d) = g d by linarith, add_zero]
  have hbrot : ∀ d, A.toPD.dartCircle s d ≠ C → b (A.toPD.rot d) = b d := by
    intro d hd
    have h := hbface (A.toPD.edge d)
    rw [A.toPD.edge_edge] at h
    rw [h, hbedge, if_neg hd, add_zero]
  have hcirc : ∀ d d', A.toPD.dartCircle s d = A.toPD.dartCircle s d' →
      A.toPD.dartCircle s d ≠ C → b d = b d' := by
    intro d d' hdd' hd
    let inv : A.toPD.Dart → Option (ZMod 2) := fun x =>
      if A.toPD.dartCircle s x = C then none else some (b x)
    have key : ∀ x y, StateCircles.circleSetoid A.toPD.edge (A.toPD.smooth s) x y →
        inv x = inv y := by
      intro x y hxy
      induction hxy with
      | rel a c hac =>
        rcases hac with rfl | rfl
        · simp only [inv, A.toPD.dartCircle_edge, hbedge]
          split_ifs with h <;> simp
        · simp only [inv, A.toPD.dartCircle_smooth]
          split_ifs with h
          · rfl
          · rcases A.toPD.smooth_eq_rot_or s a with hr | hr
            · rw [hr, hbrot a h]
            · have hne : A.toPD.dartCircle s (A.toPD.smooth s a) ≠ C := by
                rwa [A.toPD.dartCircle_smooth]
              have h' := hbrot _ hne
              rw [hr] at h'
              rw [h']
      | refl a => rfl
      | symm a c _ ih => exact ih.symm
      | trans a c e _ _ ih ih' => exact ih.trans ih'
    have h := key d d' ((A.toPD.dartCircle_eq_iff_circleSetoid s d d').1 hdd')
    simp only [inv, if_neg hd, if_neg (hdd' ▸ hd), Option.some.injEq] at h
    exact h
  refine ⟨Sum.elim b fun p => if A.toPD.loopCircle s p.1 = C ∧ p.2 = true then 1 else 0,
    ?_, ?_, ?_⟩
  · rintro (d | p) (d' | q) h
    · obtain ⟨i, rfl⟩ : A.toPD.nextCorner.SameCycle d d' := h
      change b d = b ((A.toPD.nextCorner ^ i) d)
      induction i using Int.induction_on generalizing d with
      | zero => rfl
      | succ i ih =>
        rw [zpow_add_one, Equiv.Perm.mul_apply]
        exact (hbface d).symm.trans (ih (A.toPD.nextCorner d))
      | pred i ih =>
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        have h := hbface (A.toPD.nextCorner⁻¹ d)
        rw [show A.toPD.rot (A.toPD.edge (A.toPD.nextCorner⁻¹ d)) = d from
          A.toPD.nextCorner.apply_symm_apply d] at h
        exact h.trans (ih _)
    · exact h.elim
    · exact h.elim
    · rw [show p = q from h]
  · rintro (d | ⟨l, c⟩)
    · exact hbedge d
    · change (if A.toPD.loopCircle s l = C ∧ (!c) = true then (1 : ZMod 2) else 0) =
        (if A.toPD.loopCircle s l = C ∧ c = true then 1 else 0) +
          if A.toPD.loopCircle s l = C then 1 else 0
      by_cases hl : A.toPD.loopCircle s l = C <;> cases c <;> simp [hl]
      all_goals decide
  · rintro (d | ⟨l, c⟩) (d' | ⟨l', c'⟩) h hne
    · exact hcirc d d' h hne
    · exact absurd h (A.toPD.dartCircle_ne_loopCircle s d l')
    · exact absurd h.symm (A.toPD.dartCircle_ne_loopCircle s d' l)
    · have hl : A.toPD.loopCircle s l = A.toPD.loopCircle s l' := h
      have hl' : A.toPD.loopCircle s l ≠ C := hne
      change (if A.toPD.loopCircle s l = C ∧ c = true then (1 : ZMod 2) else 0) =
        if A.toPD.loopCircle s l' = C ∧ c' = true then 1 else 0
      rw [if_neg fun h => hl' h.1, if_neg fun h => hl' (hl.trans h.1)]

/-- The connected piece of a side: the crossings of its piece, or its loop. -/
def sidePiece : A.toPD.Side → Finset A.toPD.Crossing ⊕ Fin A.toPD.loops :=
  Sum.map (fun d => A.toPD.ball d.1 A.toPD.numCrossings) Prod.fst

/-- Two sides belong to one piece exactly when they have the same piece. -/
theorem samePiece_iff (a b : A.toPD.Side) :
    A.toPD.SamePiece a b ↔ A.sidePiece a = A.sidePiece b := by
  rcases a with d | p <;> rcases b with d' | q
  · change d'.1 ∈ _ ↔ Sum.inl _ = Sum.inl _
    rw [Sum.inl.injEq, A.toPD.mem_ball_iff, A.toPD.ball_eq_ball_iff]
  · exact iff_of_false (fun h => h) fun h => Sum.inl_ne_inr h
  · exact iff_of_false (fun h => h) fun h => Sum.inr_ne_inl h
  · exact (Sum.inr.injEq p.1 q.1).to_iff.symm

/-- The two sides of an arc belong to one piece. -/
theorem sidePiece_otherSide (a : A.toPD.Side) :
    A.sidePiece (A.toPD.otherSide a) = A.sidePiece a := by
  rcases a with d | p
  · exact congrArg Sum.inl
      ((A.toPD.ball_eq_ball_iff d.1 _).2 (Relation.ReflTransGen.single ⟨d.2, rfl⟩)).symm
  · rfl

/-- The path as a walk of faces through the circles of a state. -/
noncomputable def faceWalk (x₀ : A.toPD.Side) : FaceWalk A.toPD.Side
    (Finset A.toPD.Crossing ⊕ Fin A.toPD.loops) (A.toPD.Circle s) where
  other := A.toPD.otherSide
  piece := A.sidePiece
  circ a := A.toPD.circleOf s (A.toPD.sideEdge a)
  same := A.toPD.SameFace
  side C := (A.exists_side s C).choose
  n := A.gamma.length
  h := (A.gamma.getD · x₀)
  piece_of_circ := by
    rintro (d | ⟨l, c⟩) (d' | ⟨l', c'⟩) h
    · refine congrArg Sum.inl ?_
      have hrel := (A.toPD.dartCircle_eq_iff_circleSetoid s d d').1 h
      clear h
      induction hrel with
      | rel a c hac =>
        rcases hac with rfl | rfl
        · rw [A.toPD.ball_eq_ball_iff]
          exact Relation.ReflTransGen.single ⟨a.2, rfl⟩
        · simp only [A.toPD.smooth_fst s a]
      | refl a => rfl
      | symm a c _ ih => exact ih.symm
      | trans a c e _ _ ih ih' => exact ih.trans ih'
    · exact absurd h (A.toPD.dartCircle_ne_loopCircle s d l')
    · exact absurd h.symm (A.toPD.dartCircle_ne_loopCircle s d' l)
    · exact congrArg Sum.inr (A.toPD.loopCircle_injective s h)
  side_same C := (A.exists_side s C).choose_spec.1
  side_other C := (A.exists_side s C).choose_spec.2.1
  side_circ C := (A.exists_side s C).choose_spec.2.2
  successive i j hij hj hp hs := by
    have hi : i < A.gamma.length := hij.trans hj
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hp ⊢
    refine (A.isPuncturePath ⟨i, hi⟩ ⟨j, hj⟩ hij ((A.samePiece_iff _ _).2 hp) fun l h1 h2 h => ?_).1
    refine hs l h1 h2 ?_
    rw [List.getD_eq_getElem _ _ l.isLt, List.getD_eq_getElem _ _ hi]
    exact ((A.samePiece_iff _ _).1 h).symm
  between i j hij hj hp hs a b ha hab hb hpab hfst hlst := by
    have hi : i < A.gamma.length := hij.trans hj
    have ha' : a < A.gamma.length := by omega
    have hb' : b < A.gamma.length := hb.trans hj
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hp
    simp only [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hpab ⊢
    refine (A.isPuncturePath ⟨i, hi⟩ ⟨j, hj⟩ hij ((A.samePiece_iff _ _).2 hp) fun l h1 h2 h => ?_).2
      ⟨a, ha'⟩ ⟨b, hb'⟩ ha hab hb ((A.samePiece_iff _ _).2 hpab) fun l h1 h2 h => ?_
    · refine hs l h1 h2 ?_
      rw [List.getD_eq_getElem _ _ l.isLt, List.getD_eq_getElem _ _ hi]
      exact ((A.samePiece_iff _ _).1 h).symm
    · have hl : A.sidePiece (A.gamma.getD l.1 x₀) = A.sidePiece (A.gamma.getD a x₀) := by
        rw [List.getD_eq_getElem _ _ l.isLt, List.getD_eq_getElem _ _ ha']
        exact ((A.samePiece_iff _ _).1 h).symm
      exact ⟨not_lt.1 fun hla => hfst l h1 hla hl, not_lt.1 fun hbl => hlst l hbl h2 hl⟩

/-- The walk of faces meets at its `i`-th step the circle of the `i`-th meeting of the path. -/
theorem circ_faceWalk (x₀ : A.toPD.Side) (i : Fin A.gamma.length) :
    (A.faceWalk s x₀).circ ((A.faceWalk s x₀).h i) = A.meetingCircle s i := by
  simp [faceWalk, meetingCircle]

/-- The walk of faces meets a circle as often as the path does. -/
theorem count_faceWalk (x₀ : A.toPD.Side) (C : A.toPD.Circle s) :
    (A.faceWalk s x₀).count C (A.faceWalk s x₀).n =
      (Finset.univ.filter fun i => A.meetingCircle s i = C).card := by
  change ((Finset.range A.gamma.length).filter fun t =>
    (A.faceWalk s x₀).circ ((A.faceWalk s x₀).h t) = C).card = _
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨ht, h⟩
    exact ⟨⟨t, ht⟩, (A.circ_faceWalk s x₀ ⟨t, ht⟩).symm.trans h, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, (A.circ_faceWalk s x₀ i).trans hi⟩

/-- The weight of a circle is the alternating sum over the steps of the walk that meet it. -/
theorem sum_faceWalk (x₀ : A.toPD.Side) (C : A.toPD.Circle s) :
    circleWeight (A.toPD.circleOf s) A.arcSign C =
      ∑ t ∈ Finset.range (A.faceWalk s x₀).n,
        if (A.faceWalk s x₀).circ ((A.faceWalk s x₀).h t) = C then (-1) ^ t else 0 := by
  rw [A.circleWeight_arcSign_eq_sum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [← A.circ_faceWalk s x₀ i]

end Walk

/-- **The weight of a circle**: the sign `ε` of an essential circle, zero of a trivial one. -/
theorem circleWeight_arcSign (s : A.toPD.State) (C : A.toPD.Circle s) :
    circleWeight (A.toPD.circleOf s) A.arcSign C =
      if A.IsEssential s C then A.circleSign s C else 0 := by
  classical
  by_cases hex : ∃ i, A.meetingCircle s i = C
  swap
  · push Not at hex
    rw [A.circleWeight_arcSign_eq_sum, Finset.sum_eq_zero fun i _ => if_neg (hex i), if_neg]
    unfold IsEssential
    rw [Finset.filter_false_of_mem fun i _ => hex i]
    simp
  obtain ⟨i₀, hi₀⟩ := hex
  set x₀ := A.gamma.get i₀ with hx₀
  set W := A.faceWalk s x₀ with hW
  have hne : (Finset.univ.filter fun i => A.meetingCircle s i = C).Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  set f := (Finset.univ.filter fun i => A.meetingCircle s i = C).min' hne with hf
  have hfC : A.meetingCircle s f = C :=
    (Finset.mem_filter.1 ((Finset.univ.filter fun i => A.meetingCircle s i = C).min'_mem hne)).2
  have hWf : W.circ (W.h f) = C := (A.circ_faceWalk s x₀ f).trans hfC
  have hfirst : ∀ t, t < (f : ℕ) → W.circ (W.h t) ≠ W.circ (W.h f) := by
    intro t ht h
    have htn : t < A.gamma.length := ht.trans f.isLt
    have h' : A.meetingCircle s ⟨t, htn⟩ = C :=
      (A.circ_faceWalk s x₀ ⟨t, htn⟩).symm.trans (h.trans hWf)
    have hle : f ≤ ⟨t, htn⟩ :=
      Finset.min'_le (Finset.univ.filter fun i => A.meetingCircle s i = C) _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    rw [Fin.le_def] at hle
    simp only at hle
    omega
  have hsum := W.sum_neg_one_pow hfirst
  rw [hWf, hW, ← A.sum_faceWalk s x₀ C, A.count_faceWalk] at hsum
  rw [hsum]
  by_cases hess : A.IsEssential s C
  swap
  · rw [if_neg hess, if_neg]
    exact hess
  rw [if_pos hess, if_pos (show Odd _ from hess)]
  have hpar := W.natCast_first f.isLt hfirst
    (by rw [hWf, hW, A.count_faceWalk]; exact hess)
  have hset : (Finset.univ.filter fun C' : A.toPD.Circle s =>
      Odd (W.count C' W.n) ∧ ∃ t, t < (f : ℕ) ∧ W.circ (W.h t) = C') =
        A.innerEssentialCircles s C := by
    ext C'
    simp only [innerEssentialCircles, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hW, A.count_faceWalk]
    constructor
    · rintro ⟨h1, t, ht, h2⟩
      have htn : t < A.gamma.length := ht.trans f.isLt
      have h2' : A.meetingCircle s ⟨t, htn⟩ = C' := (A.circ_faceWalk s x₀ ⟨t, htn⟩).symm.trans h2
      refine ⟨h1, fun h => hfirst t ht (h2.trans (h.trans hWf.symm)), ⟨t, htn⟩, h2', fun j hj => ?_⟩
      have hle : f ≤ j :=
        Finset.min'_le (Finset.univ.filter fun i => A.meetingCircle s i = C) _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
      exact lt_of_lt_of_le (show (⟨t, htn⟩ : Fin A.gamma.length) < f from ht) hle
    · rintro ⟨h1, -, i, hi, hj⟩
      exact ⟨h1, i, hj f hfC, (A.circ_faceWalk s x₀ i).trans hi⟩
  rw [hset] at hpar
  unfold circleSign
  rw [ZMod.natCast_eq_natCast_iff'] at hpar
  rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]

/-- The weight of a circle is `-1`, `0` or `1`. -/
theorem abs_circleWeight_arcSign_le_one (s : A.toPD.State) (C : A.toPD.Circle s) :
    |circleWeight (A.toPD.circleOf s) A.arcSign C| ≤ 1 := by
  rw [A.circleWeight_arcSign]
  split_ifs
  · unfold circleSign
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

/-- The absolute value of the weight of a circle is one if it is essential and zero otherwise. -/
theorem abs_circleWeight_arcSign (s : A.toPD.State) (C : A.toPD.Circle s) :
    |circleWeight (A.toPD.circleOf s) A.arcSign C| = if A.IsEssential s C then 1 else 0 := by
  rw [A.circleWeight_arcSign]
  split_ifs
  · unfold circleSign
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

end AnnularPD

end Diagram
