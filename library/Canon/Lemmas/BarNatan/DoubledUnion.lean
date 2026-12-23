/-
Disjoint unions with two copies of the circles.
-/
import Canon.Lemmas.BarNatan.RenamingCoherence
import Mathlib.Tactic.Abel

/-!
# Disjoint unions in which the circles are doubled

Two copies of some circles beside a smoothing regroup coherently, so circles also act on
smoothings by putting two copies of them beside.  This action differs from the disjoint union.

## Main results

* `BarNatan.Cobordism.twiceAssoc_natural`, `BarNatan.Cobordism.twice_pentagon`,
  `BarNatan.Cobordism.twice_triangle`: naturality and coherence of the regrouping.
-/

namespace BarNatan

/-- Two copies of some circles. -/
abbrev Smoothing.twice (A : Smoothing 0) : Smoothing 0 := A.union A

/-- Two copies of a surface. -/
abbrev Cobordism.twice {A A' : Smoothing 0} (C : Cobordism A A') :
    Cobordism (Smoothing.twice A) (Smoothing.twice A') :=
  C.disjointUnion C

/-- The regrouping of two copies of a disjoint union. -/
def Smoothing.twiceAssoc (A B : Smoothing 0) {k : ℕ} (X : Smoothing k) :
    ((Smoothing.twice (A.union B)).union X).Iso
      ((Smoothing.twice A).union ((Smoothing.twice B).union X)) :=
  ⟨fun _ => rfl,
    { toFun
        | Sum.inl (Sum.inl (Sum.inl l)) => Sum.inl (Sum.inl l)
        | Sum.inl (Sum.inl (Sum.inr l)) => Sum.inr (Sum.inl (Sum.inl l))
        | Sum.inl (Sum.inr (Sum.inl l)) => Sum.inl (Sum.inr l)
        | Sum.inl (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inl (Sum.inr l))
        | Sum.inr l => Sum.inr (Sum.inr l)
      invFun
        | Sum.inl (Sum.inl l) => Sum.inl (Sum.inl (Sum.inl l))
        | Sum.inl (Sum.inr l) => Sum.inl (Sum.inr (Sum.inl l))
        | Sum.inr (Sum.inl (Sum.inl l)) => Sum.inl (Sum.inl (Sum.inr l))
        | Sum.inr (Sum.inl (Sum.inr l)) => Sum.inl (Sum.inr (Sum.inr l))
        | Sum.inr (Sum.inr l) => Sum.inr l
      left_inv x := by rcases x with ((l | l) | l | l) | l <;> rfl
      right_inv x := by rcases x with (l | l) | ((l | l) | l) <;> rfl }⟩

/-- Two copies of no circles can be forgotten. -/
def Smoothing.twiceEmpty {k : ℕ} (X : Smoothing k) :
    ((Smoothing.twice (Smoothing.circles 0)).union X).Iso X :=
  ((Smoothing.emptyUnion (Smoothing.circles 0)).union (Smoothing.Iso.refl X)).trans
    (Smoothing.emptyUnion X)

/-- Regrouping two copies of a disjoint union commutes with surfaces. -/
theorem Cobordism.twiceAssoc_natural {A A' B B' : Smoothing 0} {k : ℕ} {X X' : Smoothing k}
    (C : Cobordism A A') (D : Cobordism B B') (E : Cobordism X X') :
    ((Cobordism.twice (C.disjointUnion D)).disjointUnion E).comp
        (Cobordism.ofIso (Smoothing.twiceAssoc A' B' X')) =
      (Cobordism.ofIso (Smoothing.twiceAssoc A B X)).comp
        ((Cobordism.twice C).disjointUnion ((Cobordism.twice D).disjointUnion E)) := by
  refine (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ ?_).symm
  refine (Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_)
  · rcases x with i | ((l | l) | ((l | l) | l)) | ((l | l) | ((l | l) | l)) <;>
      rcases y with j | ((m | m) | ((m | m) | m)) | ((m | m) | ((m | m) | m)) <;> exact Iff.rfl
  · rcases x with i | ((l | l) | ((l | l) | l)) | ((l | l) | ((l | l) | l)) <;> rfl
  · show C.closed + C.closed + (D.closed + D.closed + E.closed) =
      C.closed + D.closed + (C.closed + D.closed) + E.closed
    abel

/-- Forgetting two copies of no circles commutes with surfaces. -/
theorem Cobordism.twiceEmpty_natural {k : ℕ} {X X' : Smoothing k} (D : Cobordism X X') :
    ((Cobordism.id (Smoothing.twice (Smoothing.circles 0))).disjointUnion D).comp
        (Cobordism.ofIso (Smoothing.twiceEmpty X')) =
      (Cobordism.ofIso (Smoothing.twiceEmpty X)).comp D := by
  refine (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ ?_).symm
  refine (Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_)
  · rcases x with i | l | l <;> rcases y with j | m | m <;> exact Iff.rfl
  · rcases x with i | l | l <;> rfl
  · exact (zero_add D.closed).symm

/-- The pentagon for regrouping two copies. -/
theorem Cobordism.twice_pentagon (A B C : Smoothing 0) {k : ℕ} (X : Smoothing k) :
    ((Cobordism.twice (Cobordism.ofIso (Smoothing.unionAssoc A B C))).disjointUnion
        (Cobordism.id X)).comp
        ((Cobordism.ofIso (Smoothing.twiceAssoc A (B.union C) X)).comp
          ((Cobordism.id (Smoothing.twice A)).disjointUnion
            (Cobordism.ofIso (Smoothing.twiceAssoc B C X)))) =
      (Cobordism.ofIso (Smoothing.twiceAssoc (A.union B) C X)).comp
        (Cobordism.ofIso (Smoothing.twiceAssoc A B ((Smoothing.twice C).union X))) := by
  rw [← Cobordism.ofIso_refl X, ← Cobordism.ofIso_refl (Smoothing.twice A), Cobordism.twice,
    Cobordism.ofIso_disjointUnion, Cobordism.ofIso_disjointUnion, Cobordism.ofIso_disjointUnion,
    Cobordism.ofIso_trans, Cobordism.ofIso_trans, Cobordism.ofIso_trans]
  refine congrArg Cobordism.ofIso (Smoothing.Iso.ext (Equiv.ext fun l => ?_))
  rcases l with ((((l | l) | l)) | ((l | l) | l)) | l <;> rfl

/-- Two copies of an empty first part can be forgotten before or after regrouping. -/
theorem Cobordism.twiceEmpty_assoc (A : Smoothing 0) {k : ℕ} (X : Smoothing k) :
    (Cobordism.ofIso (Smoothing.twiceAssoc (Smoothing.circles 0) A X)).comp
        (Cobordism.ofIso (Smoothing.twiceEmpty ((Smoothing.twice A).union X))) =
      (Cobordism.twice (Cobordism.ofIso (Smoothing.emptyUnion A))).disjointUnion
        (Cobordism.id X) := by
  rw [← Cobordism.ofIso_refl X, Cobordism.twice, Cobordism.ofIso_disjointUnion,
    Cobordism.ofIso_disjointUnion, Cobordism.ofIso_trans]
  refine congrArg Cobordism.ofIso (Smoothing.Iso.ext (Equiv.ext fun l => ?_))
  rcases l with ((l | l) | (l | l)) | l
  all_goals first | rfl | exact (l : Fin 0).elim0

/-- The triangle for forgetting two copies of an empty middle part. -/
theorem Cobordism.twice_triangle (A : Smoothing 0) {k : ℕ} (X : Smoothing k) :
    (Cobordism.ofIso (Smoothing.twiceAssoc A (Smoothing.circles 0) X)).comp
        ((Cobordism.id (Smoothing.twice A)).disjointUnion
          (Cobordism.ofIso (Smoothing.twiceEmpty X))) =
      (Cobordism.twice (Cobordism.ofIso (Smoothing.unionEmpty A))).disjointUnion
        (Cobordism.id X) := by
  rw [← Cobordism.ofIso_refl X, ← Cobordism.ofIso_refl (Smoothing.twice A), Cobordism.twice,
    Cobordism.ofIso_disjointUnion, Cobordism.ofIso_disjointUnion,
    Cobordism.ofIso_disjointUnion, Cobordism.ofIso_trans]
  refine congrArg Cobordism.ofIso (Smoothing.Iso.ext (Equiv.ext fun l => ?_))
  rcases l with ((l | l) | (l | l)) | l
  all_goals first | rfl | exact (l : Fin 0).elim0

end BarNatan
