/-
The matrix entries of combinations of cobordisms beside a fixed one, between states of unions.
-/
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.Union.DisjointHom
import Canon.Lemmas.BarNatan.Union.Smoothing

/-!
# Matrix entries beside a fixed cobordism

Between states of unions, the matrix of a combination of cobordisms with a fixed one beside it is
the product of the matrix of the combination and that of the fixed cobordism.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.khovanovCoeff_mapDomain_disjointUnion`.
-/

noncomputable section

namespace BarNatan.OrientedTangleDiagram.Union

variable {X Y Z X' Y' Z' : OrientedTangleDiagram []} (u : Union X Y Z) (u' : Union X' Y' Z')
  {a : X.State} {a' : X'.State} {t : Y.State} {t' : Y'.State}

/-- **The matrix of a combination beside a fixed cobordism** is the product of the matrices. -/
theorem khovanovCoeff_mapDomain_disjointUnion (E : Cobordism (Y.smoothing t) (Y'.smoothing t'))
    (z : Cobordism (X.smoothing a) (X'.smoothing a') →₀ ℤ) (S : Finset (X.smoothing a).Loop)
    (T : Finset (Y.smoothing t).Loop) (S' : Finset (X'.smoothing a').Loop)
    (T' : Finset (Y'.smoothing t').Loop) :
    Cob3l.khovanovCoeff ((CategoryTheory.Quotient.functor (localRel 0)).map
        (X := Cob3.freeOf (Z.smoothing (u.state a t)))
        (Y := Cob3.freeOf (Z'.smoothing (u'.state a' t')))
        (z.mapDomain fun C => (C.disjointUnion E).transport (u.smoothingIso a t)
          (u'.smoothingIso a' t'))) (u.loops S T) (u'.loops S' T') =
      Cob3l.khovanovCoeff ((CategoryTheory.Quotient.functor (localRel 0)).map
          (X := Cob3.freeOf (X.smoothing a)) (Y := Cob3.freeOf (X'.smoothing a')) z) S S' *
        E.khovanovEntry T T' := by
  obtain ⟨Φ, hΦ⟩ := Cob3l.exists_disjointUnion_hom E (u.smoothingIso a t) (u'.smoothingIso a' t')
  have key : ∀ g, Cob3l.khovanovCoeff (Φ g) (u.loops S T) (u'.loops S' T') =
      Cob3l.khovanovCoeff g S S' * E.khovanovEntry T T' := by
    intro g
    induction g using Cob3l.hom_induction with
    | zero => rw [map_zero, Cob3l.khovanovCoeff_zero, Cob3l.khovanovCoeff_zero, zero_mul]
    | add g g' hg hg' =>
      rw [map_add, Cob3l.khovanovCoeff_add, Cob3l.khovanovCoeff_add, hg, hg', add_mul]
    | neg g hg => rw [map_neg, Cob3l.khovanovCoeff_neg, Cob3l.khovanovCoeff_neg, hg, neg_mul]
    | homMk C =>
      rw [hΦ, Cob3l.khovanovCoeff_homMk, Cob3l.khovanovCoeff_homMk]
      exact (Cobordism.khovanovEntry_transport (u.smoothingIso a t) (u'.smoothingIso a' t')
        (C.disjointUnion E) _ _).trans (Cobordism.khovanovEntry_disjointUnion _ _ S T S' T')
  exact (congrArg (fun g => Cob3l.khovanovCoeff g (u.loops S T) (u'.loops S' T'))
    (Cob3l.map_mapDomain Φ _ hΦ z)).trans (key _)

end BarNatan.OrientedTangleDiagram.Union

end
