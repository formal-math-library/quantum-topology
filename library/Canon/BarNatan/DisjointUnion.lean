/-
The disjoint union of a cobordism between circles with a cobordism between smoothings.
-/
import Canon.BarNatan.Cobordism

/-!
# Disjoint unions of cobordisms

A collection of circles can be put beside a smoothing with `k` boundary points, and a surface
between two collections of circles beside a surface between two such smoothings.

## Main definitions

* `BarNatan.Smoothing.union`: circles beside a smoothing.
* `BarNatan.Cobordism.disjointUnion`: a cobordism between circles beside a cobordism.
-/

namespace BarNatan

variable {k : ℕ}

/-- The disjoint union of a collection of circles `A` and a smoothing `B`: it has the arcs of `B`
and the loops of both. -/
def Smoothing.union (A : Smoothing 0) (B : Smoothing k) : Smoothing k :=
  ⟨B.pair, B.pair_pair, B.pair_ne, B.noncrossing, A.Loop ⊕ B.Loop⟩

/-- A port of a cobordism between two disjoint unions is a port between the first parts or a port
between the second parts. -/
def unionSide (A A' : Smoothing 0) (B B' : Smoothing k) :
    Port (A.union B) (A'.union B') ≃ Port A A' ⊕ Port B B' where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl (Sum.inl l)) => Sum.inl (Sum.inr (Sum.inl l))
    | Sum.inr (Sum.inl (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inl l))
    | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inl (Sum.inr (Sum.inr l))
    | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inr l))
  invFun
    | Sum.inl (Sum.inl i) => i.elim0
    | Sum.inl (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inl (Sum.inl l))
    | Sum.inl (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inl l))
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inl (Sum.inr l))
    | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inr l))
  left_inv x := by rcases x with i | (l | l) | (l | l) <;> rfl
  right_inv x := by
    rcases x with (i | l | l) | i | l | l
    · exact i.elim0
    all_goals rfl

/-- Equivalence relations on two types give one on their sum, in which nothing of the one type is
related to anything of the other. -/
def sumSetoid {α β : Type} (r : Setoid α) (s : Setoid β) : Setoid (α ⊕ β) where
  r
    | Sum.inl a, Sum.inl b => r.r a b
    | Sum.inr a, Sum.inr b => s.r a b
    | _, _ => False
  iseqv :=
    ⟨fun x => by rcases x with a | a; exacts [r.refl a, s.refl a],
      fun {x y} h => by
        rcases x with a | a <;> rcases y with b | b
        exacts [r.symm h, h.elim, h.elim, s.symm h],
      fun {x y z} h h' => by
        rcases x with a | a <;> rcases y with b | b <;> rcases z with c | c
        exacts [r.trans h h', h'.elim, h.elim, h.elim, h.elim, h.elim, h'.elim, s.trans h h']⟩

namespace Cobordism

/-- The disjoint union `C ⊔ D` of a surface `C` between collections of circles and a surface `D`
between smoothings, a cobordism between the disjoint unions of their ends: every component of
either surface is a component of the union, with its genus, and the components without boundary are
those of both.

See more: kock-frobenius-algebras-2d-tqft-notes p.11
Convention: surfaces are taken up to homeomorphism, as in `BarNatan.Cobordism`; the ends of `D` may have arcs besides circles, and for `k = 0` they are closed, as on the page. -/
def disjointUnion {A A' : Smoothing 0} {B B' : Smoothing k} (C : Cobordism A A')
    (D : Cobordism B B') : Cobordism (A.union B) (A'.union B') where
  rel := Setoid.comap (unionSide A A' B B') (sumSetoid C.rel D.rel)
  decRel := fun x y => by
    change Decidable ((sumSetoid C.rel D.rel).r (unionSide A A' B B' x) (unionSide A A' B B' y))
    generalize unionSide A A' B B' x = u
    generalize unionSide A A' B B' y = v
    exact match u, v with
      | Sum.inl a, Sum.inl b => C.decRel a b
      | Sum.inr a, Sum.inr b => D.decRel a b
      | Sum.inl _, Sum.inr _ => isFalse id
      | Sum.inr _, Sum.inl _ => isFalse id
  rel_pair i := D.rel_pair i
  rel_pair' i := D.rel_pair' i
  genus x := Sum.elim C.genus D.genus (unionSide A A' B B' x)
  genus_congr x y h := by
    change (sumSetoid C.rel D.rel).r _ _ at h
    generalize unionSide A A' B B' x = u at h ⊢
    generalize unionSide A A' B B' y = v at h ⊢
    rcases u with p | p <;> rcases v with q | q
    exacts [C.genus_congr p q h, h.elim, h.elim, D.genus_congr p q h]
  closed := C.closed + D.closed

end Cobordism

end BarNatan
