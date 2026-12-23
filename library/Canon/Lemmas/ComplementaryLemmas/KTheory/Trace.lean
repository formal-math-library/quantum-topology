/-
Ring homomorphisms to nonzero commutative rings are not trivial on the K-group of degree zero.
-/
import Canon.Lemmas.ComplementaryLemmas.KTheory.ObjectClass

/-!
# The trace detects the class of the free module of rank one

The trace of idempotent matrices over a commutative ring is additive and constant on isomorphism
classes.  So the class of the free module of rank one in the K-group of degree zero of a ring goes
to a class that is not trivial under every ring homomorphism to a nonzero commutative ring.

## Main results

All names are in `ComplementaryLemmas.RingKTheory`.

* `isAdditive_trace`: the trace is additive.
* `groupMap_unitClass_ne_one`: the image of the class of the free module of rank one.
-/

open CategoryTheory MonoidalCategory Idempotents Matrix Matrix.BlockCategory

noncomputable section

namespace ComplementaryLemmas.RingKTheory

open AdditiveCocycle ObjectClass

section Trace

variable {S : Type} [CommRing S]

/-- The trace of an idempotent matrix. -/
def idempotentTrace (P : IdempotentCategory S) : S :=
  (toMatrix P.obj.p).trace

/-- The trace of a block sum. -/
theorem trace_blockSum {a b : ℕ} (A : Matrix (Fin a) (Fin a) S) (B : Matrix (Fin b) (Fin b) S) :
    (blockSum A B).trace = A.trace + B.trace :=
  (finSumFinEquiv.symm.sum_comp fun i => fromBlocks A 0 0 B i i).trans (Fintype.sum_sum_type _)

/-- **The trace of idempotent matrices is additive and constant on isomorphism classes**. -/
theorem isAdditive_trace : IsAdditive (idempotentTrace (S := S)) where
  of_hom {P Q} f := by
    have : IsIso f.hom := f.property
    have h1 : toMatrix f.hom.f * toMatrix (inv f.hom).f = toMatrix P.obj.p :=
      congrArg (fun g : P.obj ⟶ P.obj => toMatrix g.f) (IsIso.hom_inv_id f.hom)
    have h2 : toMatrix (inv f.hom).f * toMatrix f.hom.f = toMatrix Q.obj.p :=
      congrArg (fun g : Q.obj ⟶ Q.obj => toMatrix g.f) (IsIso.inv_hom_id f.hom)
    rw [idempotentTrace, idempotentTrace, ← h1, ← h2, trace_mul_comm]
  tensor P Q := trace_blockSum (toMatrix P.obj.p) (toMatrix Q.obj.p)

end Trace

variable (R : Type) [Ring R]

/-- The free module of rank one, as an idempotent matrix. -/
def freeOne : IdempotentCategory R := ⟨⟨⟨1⟩, 𝟙 _, Category.id_comp _⟩⟩

/-- **The class of the free module of rank one** in the K-group of degree zero. -/
def unitClass : LevelGroup (Ring.kTheory R) 2 0 :=
  objectClass (freeOne R)

variable {R} {S : Type} [CommRing S] [Nontrivial S]

/-- **The class of the free module of rank one goes to a class that is not trivial**, under every
ring homomorphism to a nonzero commutative ring. -/
theorem groupMap_unitClass_ne_one (φ : R →+* S) : groupMap φ 0 (unitClass R) ≠ 1 := by
  refine levelGroupMap_objectClass_ne_one (isStrict_idempotentMap φ) isAdditive_trace ?_
  change ((1 : Matrix (Fin 1) (Fin 1) R).map φ).trace ≠ 0
  rw [Matrix.map_one _ (map_zero φ) (map_one φ), trace_one, Fintype.card_fin, Nat.cast_one]
  exact one_ne_zero

end ComplementaryLemmas.RingKTheory
