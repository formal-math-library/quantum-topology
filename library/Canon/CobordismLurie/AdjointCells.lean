import Canon.CobordismLurie.OneMorphism

/-!
# Adjoints of a 1-morphism given by cells

## Main definitions

* `CobordismLurie.HasLeftAdjointCell X f`, `CobordismLurie.HasRightAdjointCell X f`: the
  1-morphism `f` of `X` has a left, or right, adjoint given by a 4-simplex of 1-morphisms with a
  unit, a counit and the two triangle identities.

For a complete 2-fold Segal space these are the adjoints in the homotopy bicategory
(`CobordismLurie.homotopyBicategory_adjoints_iff_isAdjointPair`).
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

/-- A 1-morphism `f` has a left adjoint given by cells: some `l` and `f` form an adjoint pair
(`AdmitsAdjoints.IsAdjointPair`) in the bisimplicial space of 1- and 2-morphisms, `l` on the
left. So there are a 4-simplex of composable 1-morphisms, a unit, a counit and the two triangle
identities.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: ayala-francis-cobordism-hypothesis p.16
Convention: stated for every n-uple simplicial space with n ≥ 1; an adjoint is given by cells (unit, counit and two triangle identities on a 4-simplex of 1-morphisms), not by definition an adjunction in the homotopy bicategory; for n = 1 the 2-morphisms are paths. -/
def HasLeftAdjointCell {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) (f : OneMorphism X) : Prop :=
  ∃ l, AdmitsAdjoints.IsAdjointPair (X.cells 1) l f

/-- A 1-morphism `f` has a right adjoint given by cells: `f` and some `r` form an adjoint pair
(`AdmitsAdjoints.IsAdjointPair`) in the bisimplicial space of 1- and 2-morphisms, `f` on the
left.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: ayala-francis-cobordism-hypothesis p.16
Convention: stated for every n-uple simplicial space with n ≥ 1; an adjoint is given by cells (unit, counit and two triangle identities on a 4-simplex of 1-morphisms), not by definition an adjunction in the homotopy bicategory; for n = 1 the 2-morphisms are paths. -/
def HasRightAdjointCell {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) (f : OneMorphism X) : Prop :=
  ∃ r, AdmitsAdjoints.IsAdjointPair (X.cells 1) f r

end CobordismLurie
