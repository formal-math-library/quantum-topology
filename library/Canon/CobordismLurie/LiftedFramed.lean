import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.FibrewiseBounded
import Canon.CobordismLurie.FunctorMaps
import Canon.HigherCat.HomSpace

/-!
# Evaluation at the framed point, for targets in any universe

The fibrewise bounded framed bordisms are small, and the target of a field theory may lie in any
universe `w`. Theories on the lifted bordisms are evaluated at the lift of the framed point. A
completion of the lifted bordisms is the framed bordism `(∞, n)`-category, and theories on it are
evaluated by restricting them to the bordisms first.

## Main definitions

* `CobordismLurie.liftedEvalFibPoint n C`: evaluation at the lifted framed point of theories on
  the lifted fibrewise bounded framed bordisms, before completion.
* `CobordismLurie.liftedEvalFramedPointAlong k hk C`: evaluation at the framed point of theories
  on the completion given by `k`.
-/

universe w

open CategoryTheory Opposite

namespace CobordismLurie

open HigherCat HigherCat.NUpleSimplicialSpace

/-- The evaluation `ev_∗` at the framed point of the theories on the framed bordism category
before univalent completion, the lifted fibrewise bounded framed bordisms, with values in a
`Γ`-object `C` of any universe: the map from the space of theories to the space of objects that
sends `Z` to its value at the lift of the point with its standard framing.  The evaluation on a
completion is restriction followed by this one (`CobordismLurie.liftedEvalFramedPointAlong`).

See more: ayala-francis-cobordism-hypothesis p.28
See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: ev_∗ of Theorem 4.5 on spaces of objects, levels (0, …, 0), for the bordisms before univalent completion (Definition 4.6), presented as those of Calaque–Scheimbauer bounded member by member; C is any Γ-object, so its spaces need not be the underlying ∞-groupoids. -/
noncomputable def liftedEvalFibPoint (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core ⟶ (C.obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj C
    (ULift.up (objMap ((PBordFrGamma.toFib n n).app (1 : ℕ)) (HigherBord.PBordFrGamma.point n)))

/-- The evaluation `Z ↦ Z(∗)` of functors on the framed bordism `(∞, n)`-category, as a map from
their space to the space of objects. That category is `B`, with the map `k` exhibiting it as a
completion of the lifted fibrewise bounded framed bordisms; a functor `Z : B → C` is restricted
along `k` and takes its value at the point with the standard framing.

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: ayala-francis-cobordism-hypothesis p.28
Convention: the map ev_∗ of Corollary 4.7, φ of Remark 2.4.7, alone: on spaces of objects, levels (0, …, 0), no equivalence asserted; Bord^fr_n is, by its definition, a completion of the lifted fibrewise bounded framed bordisms, so B is any such; C is any Γ-object, as evaluation needs nothing of it. -/
noncomputable def liftedEvalFramedPointAlong {n : ℕ}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B) (_hk : IsCompletionOfGamma k)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun B C).core ⟶ (C.obj (1 : ℕ)).core :=
  (funPrecomp k C).app (op (zeroIndex n)) ≫ liftedEvalFibPoint n C

end CobordismLurie
