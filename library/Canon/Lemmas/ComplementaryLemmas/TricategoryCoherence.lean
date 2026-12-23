/-
Associators and unitors for the composition of a tricategory.
-/
import Canon.StatementNotions.Dicategory.Tricategory.Pentagonator
import Canon.StatementNotions.Dicategory.Tricategory.TwoUnitors

/-!
# Coherence of the composition of a tricategory

The associators and the unitors of a tricategory, with the cells that make them coherent, are more
data than its composition functors and its identities. They may be identities in some choice, where
composition is associative and unital for 1-morphisms, and not in another.

## Main definitions

* `ComplementaryLemmas.TricategoryCoherence.Coherence comp id`: the choices for given composition functors
  and identities.
* `ComplementaryLemmas.TricategoryCoherence.Coherence.IsStrict`: all associators and unitors are
  identities.
-/

universe w v u u₀

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory StatementNotions
open scoped Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.TricategoryCoherence

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]

/-- Associators and unitors for the composition functors `comp` and the identities `id` of a
tricategory, with the cells that make them coherent. -/
structure Coherence (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c)
    (id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a) where
  /-- The associators. -/
  associator (a b c d : Obj) : assocSource comp a b c d ≌ assocTarget comp a b c d
  /-- The left unitors. -/
  leftUnitor (a b : Obj) : idComp comp id a b ≌ Pseudofunctor.id (Hom a b)
  /-- The right unitors. -/
  rightUnitor (a b : Obj) : compId comp id a b ≌ Pseudofunctor.id (Hom a b)
  /-- The pentagonator. -/
  pentagonator : TricategoryPentagonator associator
  /-- The 2-unitors. -/
  twoUnitors : TricategoryTwoUnitors associator leftUnitor rightUnitor
  associahedron : Associahedron (comp := comp) (associator := associator) pentagonator.app
  unitPrisms : UnitPrisms (comp := comp) (id := id) (associator := associator)
    (leftUnitor := leftUnitor) (rightUnitor := rightUnitor) pentagonator.app
    (fun A B => (twoUnitors.middle A B).symm) (fun A B => (twoUnitors.left A B).symm)
    fun A B => (twoUnitors.right A B).symm

variable {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}

/-- The associators and the unitors are identities. -/
def Coherence.IsStrict (s : Coherence comp id) : Prop :=
  (∀ {a b c d : Obj} (A : Hom a b) (B : Hom b c) (D : Hom c d),
      ∃ p, assocApp s.associator A B D = eqToHom p) ∧
    ∀ {a b : Obj} (A : Hom a b),
      (∃ p, lApp s.leftUnitor A = eqToHom p) ∧ ∃ p, rApp s.rightUnitor A = eqToHom p

end ComplementaryLemmas.TricategoryCoherence

end
