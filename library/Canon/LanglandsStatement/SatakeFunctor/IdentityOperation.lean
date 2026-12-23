import Canon.LanglandsStatement.SatakeFunctor.ChainNode

/-!
# The identity operations

## Main definitions

* `LanglandsStatement.FactorisationOperad.single c`: the tuple of one colour.
* `LanglandsStatement.FactorisationOperation.identity c`: the identity of a colour.
-/

universe w

open CategoryTheory InfinityCat

noncomputable section

namespace LanglandsStatement

/-- The tuple of one colour. -/
def FactorisationOperad.single (c : FactorisationColour.{w}) : FactorisationOperad.{w} where
  index := FinPtd.of 1
  colour _ := c

namespace FactorisationOperation

/-- The identity operation of a colour. -/
def identity (c : FactorisationColour.{w}) : FactorisationOperation.{w} where
  src := FactorisationOperad.single c
  tgt := FactorisationOperad.single c
  hom := 𝟙 _
  root := (0 : Fin 1)

/-- No input of an identity comes before another. -/
lemma not_precedes_identity (c : FactorisationColour.{w}) (a b : Fin (identity c).src.index.card) :
    ¬ Precedes (identity c) a b :=
  fun ⟨_, h⟩ => h

/-- Without steps in order nothing precedes a set. -/
lemma predecessors_eq_empty {ρ : FactorisationOperation.{w}} (h : ∀ a b, ¬ Precedes ρ a b)
    (D : Set (Fin ρ.src.index.card)) : predecessors ρ D = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, ha⟩ =>
    (Relation.TransGen.head'_iff.1 ha).elim fun _ ha => h _ _ ha.1

end FactorisationOperation

end LanglandsStatement
