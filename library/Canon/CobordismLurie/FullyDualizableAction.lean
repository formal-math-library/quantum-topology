/-
The action of the orthogonal group on fully dualizable objects.
-/
import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.EquivariantWeakEquivalence

/-!
# The action of `O(n)` on the fully dualizable objects

The orthogonal group changes the framings of framed bordisms, so it acts on the space of framed
field theories with values in a symmetric monoidal `(∞, n)`-category `C`. Evaluation at the point
identifies this space with the space of fully dualizable objects of `C` up to weak equivalence,
and the action is carried over. What results is a space with an action and a weak equivalence to
the fully dualizable objects.

## Main definitions

* `CobordismLurie.IsFullyDualizableAction C hC A e`: the `O(n)`-space `A`, with `e` to the fully
  dualizable objects of `C`, is the action on them transported from framed theories.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherBord

namespace CobordismLurie

/-- The space of framed theories with values in `C` as a space with an action of `O(n)`: the
group acts on the bordisms by changing their framings, and so on the theories. -/
noncomputable def framedTheoriesMod (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    Mod SSet.{w}
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ))) :=
  ⟨(symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core⟩

/-- Two spaces with an action of a simplicial monoid `G`, each with a map to a space `Y` that need
not respect the action, are equivalent over `Y` when a finite row of equivariant weak equivalences,
in either direction, joins them by way of other such spaces, and each of these maps commutes with
the maps to `Y`. -/
def AreEquivalentOver {G Y : SSet.{w}} [MonObj G] (P Q : Σ A : Mod SSet.{w} G, A.X ⟶ Y) : Prop :=
  Relation.EqvGen (fun P Q : Σ A : Mod SSet.{w} G, A.X ⟶ Y =>
    ∃ f : P.1 ⟶ Q.1, IsEquivariantWeakEquivalence f ∧ f.hom ≫ Q.2 = P.2) P Q

/-- For `n ≥ 1` and a symmetric monoidal `(∞, n)`-category `C`, the space `A` with an action of
`O(n)` and the map `e` to the `∞`-groupoid of fully dualizable objects of `C` are the action of
`O(n)` on that groupoid: `e` is a weak equivalence, and over the objects of `C` the space `A` is
equivalent, by equivariant weak equivalences, to the framed theories with evaluation at the framed
point, on which `O(n)` acts by precomposition with its action on framings. So the action is the one
on theories, carried over along the equivalence of the cobordism hypothesis.

See more: standard textbooks
See more: schommer-pries-dualizability-low-dimensional p.23
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: an action on a space is given up to weak equivalence, on a space A with a weak equivalence e to it, as evaluation has no strict inverse; (∞,n)-categories are symmetric monoidal complete n-fold Segal spaces, bordisms the uncompleted ones lifted to C's universe; the predicate is false for n = 0. -/
def IsFullyDualizableAction {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (hC : IsSymmetricMonoidalComplete C)
    (A : Mod SSet.{w}
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ))))
    (e : A.X ⟶ (fullyDualizableCore C hC : SSet.{w})) : Prop :=
  1 ≤ n ∧ IsWeakEquivalence e ∧
    AreEquivalentOver ⟨framedTheoriesMod n C, liftedEvalPoint n C⟩
      ⟨A, e ≫ (fullyDualizableCore C hC).ι⟩

end CobordismLurie
