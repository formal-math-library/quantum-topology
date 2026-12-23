import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.OneStrand
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Stacks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Twist

/-!
# The two sides of every relation have the same value

For an associator that is group-like the diagrams of the two sides of every relation between
crossings, maxima and minima have the same value; a curl is a vertical strand twisted by the
exponential of half a chord, so two opposite curls cancel.

## Main results

* `FiniteTypeFoundations.Relations.sameValue_doubleCrossing`, `sameValue_braid`,
  `sameValue_cupSlideOver`, `sameValue_cupSlideUnder`, `sameValue_capSlideOver`,
  `sameValue_capSlideUnder`, `sameValue_zig`, `sameValue_zag`.
* `FiniteTypeFoundations.Relations.sameValue_curl`: the curls on the two sides.
* `FiniteTypeFoundations.Relations.twistValue_curlRight`: a curl as a twisted strand.
* `FiniteTypeFoundations.Relations.sameValue_opposite_curls`.
-/

noncomputable section

namespace FiniteTypeFoundations.Relations

open StrandChord
open QTangleDecomposition (SameValue TwistValue IsMatching)

variable {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}

/-- Two diagrams on the same components with the same boundary, ends and values have the same
value. -/
theorem sameValue_of_withNu_eq {X : Type} [Fintype X] [DecidableEq X]
    {D D' : QTangleDecomposition X} (ht : D.top = D'.top) (hb : D.bottom = D'.bottom)
    (hc : D.closed = D'.closed) (hm : D.IsMatching D' (Equiv.refl X))
    (hv : D.withNu Φ D.numMinima = D'.withNu Φ D'.numMinima) : SameValue Φ D D' := by
  refine ⟨ht, hb, Equiv.refl X, hm, fun d => ?_⟩
  have key : ∀ (cl : X → Bool) (hj : Jacobi.IsJoining (Jacobi.skeletonKinds cl)
      (Jacobi.skeletonKinds D'.closed) fun y => [(Equiv.refl X) y]), cl = D'.closed →
      (completedChordsToJacobi K D'.closed (D'.withNu Φ D'.numMinima)).1 d =
        Jacobi.TangleSpace.join K _ _ _ hj
          ((completedChordsToJacobi K cl (D'.withNu Φ D'.numMinima)).1 d) := by
    rintro cl hj rfl
    exact (Jacobi.TangleSpace.join_refl K _ _).symm
  unfold QTangleDecomposition.integral
  rw [hv]
  exact key D.closed hm.isJoining hc

/-- The same composite and the same numbers of minima give the same value with powers of `ν`. -/
theorem withNu_congr {X : Type} [Fintype X] [DecidableEq X] {D D' : QTangleDecomposition X}
    (hn : ∀ x, D.numMinima x = D'.numMinima x)
    (hv : D.compositeValue Φ = D'.compositeValue Φ) :
    D.withNu Φ D.numMinima = D'.withNu Φ D'.numMinima := by
  simp only [QTangleDecomposition.withNu, hv, hn]

/-- A crossing and the opposite one cancel. -/
theorem sameValue_doubleCrossing (p a b : Bool) :
    SameValue Φ (doubleCrossing p a b) (pair a b) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_ (withNu_congr ?_ ?_)
  · cases p <;> cases a <;> cases b <;> exact ⟨by decide, by decide, by decide⟩
  · cases p <;> cases a <;> cases b <;> decide
  · rw [compositeValue_doubleCrossing, compositeValue_eq_one Φ (pair a b) fun j => j.elim0]

/-- The braid relation. -/
theorem sameValue_braid (h : IsAssociator K Φ) (a b c : Bool) :
    SameValue Φ (braidLeft a b c) (braidRight a b c) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_ (withNu_congr ?_ (compositeValue_braid h a b c))
  · cases a <;> cases b <;> cases c <;> exact ⟨by decide, by decide, by decide⟩
  · cases a <;> cases b <;> cases c <;> decide

/-- A strand passes over a minimum. -/
theorem sameValue_cupSlideOver (h : IsAssociator K Φ) (a c : Bool) :
    SameValue Φ (cupSlideOver a c) (cupBeforeStrand a c) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_ (withNu_congr ?_ ?_)
  · cases a <;> cases c <;> exact ⟨by decide, by decide, by decide⟩
  · cases a <;> cases c <;> decide
  · rw [compositeValue_cupSlideOver h, compositeValue_eq_one Φ (cupBeforeStrand a c)
      fun j => by obtain ⟨j, hj⟩ := j; obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl]

/-- A strand passes under a minimum. -/
theorem sameValue_cupSlideUnder (h : IsAssociator K Φ) (a c : Bool) :
    SameValue Φ (cupSlideUnder a c) (cupAfterStrand a c) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_ (withNu_congr ?_ ?_)
  · cases a <;> cases c <;> exact ⟨by decide, by decide, by decide⟩
  · cases a <;> cases c <;> decide
  · rw [compositeValue_cupSlideUnder h, compositeValue_eq_one Φ (cupAfterStrand a c)
      fun j => by obtain ⟨j, hj⟩ := j; obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl]

/-- A strand passes over a maximum. -/
theorem sameValue_capSlideOver (h : IsAssociator K Φ) (a c : Bool) :
    SameValue Φ (capSlideOver a c) (capAfterStrand a c) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_ (withNu_congr ?_ ?_)
  · cases a <;> cases c <;> exact ⟨by decide, by decide, by decide⟩
  · cases a <;> cases c <;> decide
  · rw [compositeValue_capSlideOver h, compositeValue_eq_one Φ (capAfterStrand a c)
      fun j => by obtain ⟨j, hj⟩ := j; obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl]

/-- A strand passes under a maximum. -/
theorem sameValue_capSlideUnder (h : IsAssociator K Φ) (a c : Bool) :
    SameValue Φ (capSlideUnder a c) (capBeforeStrand a c) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_ (withNu_congr ?_ ?_)
  · cases a <;> cases c <;> exact ⟨by decide, by decide, by decide⟩
  · cases a <;> cases c <;> decide
  · rw [compositeValue_capSlideUnder h, compositeValue_eq_one Φ (capBeforeStrand a c)
      fun j => by obtain ⟨j, hj⟩ := j; obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl]

/-- The value of a vertical strand. -/
theorem withNu_strand (a : Bool) : (strand a).withNu Φ (strand a).numMinima = 1 := by
  rw [withNu_one, compositeValue_eq_one Φ (strand a) fun j => j.elim0,
    show (strand a).numMinima 0 = 0 from rfl, pow_zero, one_mul]

/-- A minimum and a maximum straighten. -/
theorem sameValue_zig (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (a : Bool) :
    SameValue Φ (zig a) (strand a) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_ (by rw [withNu_zig h hG, withNu_strand])
  cases a <;> exact ⟨by decide, by decide, by decide⟩

/-- A maximum and a minimum straighten. -/
theorem sameValue_zag (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (a : Bool) :
    SameValue Φ (zag a) (strand a) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_ (by rw [withNu_zag h hG, withNu_strand])
  cases a <;> exact ⟨by decide, by decide, by decide⟩

/-- The curls on the two sides of a strand agree. -/
theorem sameValue_curl (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (p a : Bool) :
    SameValue Φ (curlLeft p a) (curlRight p a) := by
  refine sameValue_of_withNu_eq rfl rfl rfl ?_
    (by rw [withNu_curlLeft h hG, withNu_curlRight h hG])
  cases p <;> cases a <;> exact ⟨by decide, by decide, by decide⟩

/-- A curl has the value of a strand twisted by its frame. -/
theorem twistValue_curlRight (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (p a : Bool) :
    TwistValue Φ (fun _ => frame p) (strand a) (curlRight p a) := by
  have hm : (strand a).IsMatching (curlRight p a) (Equiv.refl (Fin 1)) := by
    cases p <;> cases a <;> exact ⟨by decide, by decide, by decide⟩
  refine ⟨rfl, rfl, Equiv.refl _, hm, fun d => ?_⟩
  have e : singles (fun _ : Fin 1 => frame p) = (frame p : CompletedChordAlgebra K _) := by
    rw [singles, Finset.univ_unique, Finset.toList_singleton, List.map_singleton,
      List.prod_singleton, show singleStrand (default : Fin 1) = some from
        funext fun k => by rw [singleStrand, if_pos (Subsingleton.elim _ _), Fin.eq_zero k],
      CompletedChordAlgebra.pull_some]
  unfold QTangleDecomposition.twisted QTangleDecomposition.integral
  rw [withNu_curlRight h hG, withNu_strand, mul_one, e]
  exact (Jacobi.TangleSpace.join_refl K _ _).symm

/-- A curl above the opposite curl has the value of the strand. -/
theorem sameValue_opposite_curls (h : IsAssociator K Φ) (hG : IsGroupLike Φ) (p a : Bool)
    {X : Type} [Fintype X] [DecidableEq X] {E : QTangleDecomposition X}
    (hl : E.levels = (curlRight (!p) a).levels ++ (curlRight p a).levels)
    (ht : E.top = .of a) (hb : E.bottom = .of a) : SameValue Φ (strand a) E := by
  obtain ⟨c, hs⟩ := QTangleDecomposition.exists_isLinkedStack (D := strand a) (A := strand a)
    (B := strand a) rfl rfl rfl rfl
  obtain ⟨c', hs'⟩ := QTangleDecomposition.exists_isLinkedStack (D := E) (A := curlRight (!p) a)
    (B := curlRight p a) hl ht rfl hb
  have key := (twistValue_curlRight h hG (!p) a).stack hs hs' (twistValue_curlRight h hG p a)
  refine QTangleDecomposition.TwistValue.sameValue ?_
  convert key using 1
  funext x
  have hnd := hs.joining.toIsCutting.nodup x
  have hall : ∀ t : Fin 1 ⊕ Fin 1, t ∈ c x := fun t => by
    obtain ⟨x', hx'⟩ := hs.joining.toIsCutting.cover t
    rwa [Subsingleton.elim x x']
  have hperm : (c x).Perm [Sum.inl 0, Sum.inr 0] := by
    refine (List.perm_ext_iff_of_nodup hnd (by decide)).mpr fun t => iff_of_true (hall t) ?_
    rcases t with i | i <;> simp [Subsingleton.elim i 0]
  rw [Pi.one_apply]
  refine Eq.symm (((hperm.map _).prod_eq' (List.pairwise_of_forall_mem_list ?_)).trans ?_)
  · intro u hu w _
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hu
    rcases t with i | i <;> exact commute_frame _ w
  · have e := frame_mul_frame (K := K) (!p)
    rw [Bool.not_not] at e
    simpa using e

end FiniteTypeFoundations.Relations

end
