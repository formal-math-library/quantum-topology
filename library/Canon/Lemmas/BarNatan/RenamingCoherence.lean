/-
Renamings of circles compose, and coherence of the disjoint union.
-/
import Canon.Lemmas.BarNatan.DisjointUnion

/-!
# Coherence of the disjoint union

The product cobordisms to renamed copies compose as the renamings do, so the coherence of the
disjoint union reduces to identities between bijections of loops.

## Main results

* `BarNatan.Cobordism.ofIso_trans`: the product cobordisms of two renamings compose to that of
  the composite renaming.
* `BarNatan.Cobordism.unionAssoc_pentagon`, `BarNatan.Cobordism.union_triangle`: the coherence
  identities.
-/

namespace BarNatan

namespace Cobordism

variable {k : ℕ}

theorem ofIso_refl (X : Smoothing k) : ofIso (Smoothing.Iso.refl X) = Cobordism.id X :=
  transport_refl _

theorem ofIso_trans {O₁ O₂ O₃ : Smoothing k} (a : O₁.Iso O₂) (b : O₂.Iso O₃) :
    (ofIso a).comp (ofIso b) = ofIso (a.trans b) := by
  rw [comp_ofIso, ofIso, ofIso, transport_transport, Smoothing.Iso.refl_trans]

theorem disjointUnion_assoc_natural {A A' B B' : Smoothing 0} {X X' : Smoothing k}
    (C : Cobordism A A') (D : Cobordism B B') (E : Cobordism X X') :
    ((C.disjointUnion D).disjointUnion E).comp (ofIso (Smoothing.unionAssoc A' B' X')) =
      (ofIso (Smoothing.unionAssoc A B X)).comp (C.disjointUnion (D.disjointUnion E)) :=
  (ofIso_comp_eq_comp_ofIso _ _ _ _ (transport_unionAssoc C D E).symm).symm

theorem emptyUnion_natural {X X' : Smoothing k} (D : Cobordism X X') :
    ((Cobordism.id (Smoothing.circles 0)).disjointUnion D).comp
        (ofIso (Smoothing.emptyUnion X')) =
      (ofIso (Smoothing.emptyUnion X)).comp D :=
  (ofIso_comp_eq_comp_ofIso _ _ _ _ (transport_emptyUnion D).symm).symm

theorem unionEmpty_natural {A A' : Smoothing 0} (C : Cobordism A A') :
    (C.disjointUnion (Cobordism.id (Smoothing.circles 0))).comp
        (ofIso (Smoothing.unionEmpty A')) =
      (ofIso (Smoothing.unionEmpty A)).comp C :=
  (ofIso_comp_eq_comp_ofIso _ _ _ _ (transport_unionEmpty C).symm).symm

/-- The pentagon for regrouping disjoint unions. -/
theorem unionAssoc_pentagon (A B C : Smoothing 0) (X : Smoothing k) :
    ((ofIso (Smoothing.unionAssoc A B C)).disjointUnion (Cobordism.id X)).comp
        ((ofIso (Smoothing.unionAssoc A (B.union C) X)).comp
          ((Cobordism.id A).disjointUnion (ofIso (Smoothing.unionAssoc B C X)))) =
      (ofIso (Smoothing.unionAssoc (A.union B) C X)).comp
        (ofIso (Smoothing.unionAssoc A B (C.union X))) := by
  rw [← ofIso_refl X, ← ofIso_refl A, ofIso_disjointUnion, ofIso_disjointUnion, ofIso_trans,
    ofIso_trans, ofIso_trans]
  refine congrArg ofIso (Smoothing.Iso.ext (Equiv.ext fun l => ?_))
  rcases l with ((l | l) | l) | l <;> rfl

/-- The triangle for forgetting an empty middle part. -/
theorem union_triangle (A : Smoothing 0) (X : Smoothing k) :
    (ofIso (Smoothing.unionAssoc A (Smoothing.circles 0) X)).comp
        ((Cobordism.id A).disjointUnion (ofIso (Smoothing.emptyUnion X))) =
      (ofIso (Smoothing.unionEmpty A)).disjointUnion (Cobordism.id X) := by
  rw [← ofIso_refl X, ← ofIso_refl A, ofIso_disjointUnion, ofIso_disjointUnion, ofIso_trans]
  refine congrArg ofIso (Smoothing.Iso.ext (Equiv.ext fun l => ?_))
  rcases l with (l | l) | l
  · rfl
  · exact (l : Fin 0).elim0
  · rfl

/-- An empty first part of a disjoint union of three can be forgotten before or after
regrouping. -/
theorem emptyUnion_assoc (A : Smoothing 0) (X : Smoothing k) :
    (ofIso (Smoothing.unionAssoc (Smoothing.circles 0) A X)).comp
        (ofIso (Smoothing.emptyUnion (A.union X))) =
      (ofIso (Smoothing.emptyUnion A)).disjointUnion (Cobordism.id X) := by
  rw [← ofIso_refl X, ofIso_disjointUnion, ofIso_trans]
  refine congrArg ofIso (Smoothing.Iso.ext (Equiv.ext fun l => ?_))
  rcases l with (l | l) | l
  · exact (l : Fin 0).elim0
  · rfl
  · rfl

end Cobordism

end BarNatan
