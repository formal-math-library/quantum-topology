/-
Duals of oriented Pachner moves.
-/
import Canon.DefectTQFT.Orbifold.OrbifoldDatum

/-!
# Duals of oriented Pachner moves

Labels decorate the dual of every oriented complex with ordered vertices. Two bordisms on such
decorated duals differ by the dual of an oriented Pachner move when one arises from the other by
exchanging the decorated duals of the two sides of the boundary of a simplex.

## Main definitions

* `DefectTQFT.OrbifoldLabels.IsDual`: the classes of decorated duals.
* `DefectTQFT.OrbifoldLabels.Move`: the dual of an oriented Pachner move.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT

universe u

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) {M N : DefectObj D}

/-- The morphism `f` is the class of the decorated dual of a complex with ordered vertices and with
signs on its top simplices. -/
def IsDual (f : M ⟶ N) : Prop :=
  ∃ (W : DefectBordism M N) (v : ℕ) (K : PreAbstractSimplicialComplex (Fin v))
    (σ : Finset (Fin v) → ℤˣ), W.complex = A.dualComplex 0 K σ ∧ W.toHom = f

/-- The decorated duals `f` and `f'` differ by the dual of an oriented Pachner move: for a set `S`
of facets of the boundary of the simplex on `n + 2` ordered vertices and a sign `ε` of that simplex,
`f'` arises from `f` when the decorated dual of the side `S` is cut out and the decorated dual of
the opposite side is glued in. -/
def Move (f f' : M ⟶ N) : Prop :=
  A.IsDual f ∧ A.IsDual f' ∧ ∃ (S : Finset (Fin (n + 2))) (ε : ℤˣ) (E : DefectObj D)
    (B B' : DefectBordism (𝟙_ (DefectObj D)) E) (U : M ⊗ E ⟶ N),
    S.Nonempty ∧ S ≠ Finset.univ ∧ E.complex = A.seamComplex S ε ∧
    B.complex = A.ballComplex S ε ∧ Set.EqOn B.outMap id E.complex.vertices ∧
    B'.complex = A.ballComplex Sᶜ (-ε) ∧ Set.EqOn B'.outMap id E.complex.vertices ∧
    f = (ρ_ M).inv ≫ M ◁ B.toHom ≫ U ∧ f' = (ρ_ M).inv ≫ M ◁ B'.toHom ≫ U

end OrbifoldLabels

end DefectTQFT

end
