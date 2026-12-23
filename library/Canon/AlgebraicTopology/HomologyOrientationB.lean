/-
Homology orientations of a pair of spaces.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.DirectSum.Module

/-!
# Homology orientations

A homology orientation of a pair `(X, Y)` with finite-dimensional real homology is an orientation
of the real vector space `H_*(X, Y; ℝ) = ⨁ i, H_i(X, Y; ℝ)`.  The homology is the relative
singular homology `AlgebraicTopology.relativeHomology` with real coefficients, the direct sum is
Mathlib's `DirectSum`, and an orientation is Mathlib's `Orientation`: a ray of non-zero
alternating forms of top degree.  The opposite orientation `-ω` is Mathlib's negation of rays.
A homology orientation of a space `X` is one of the pair `(X, ∅)`.

## Main definitions

* `AlgebraicTopology.HomologyOrientation X Y`: the homology orientations of the pair `(X, Y)`;
  `AlgebraicTopology.HomologyOrientation X` is the case of the empty subset.
* `AlgebraicTopology.HomologyOrientation.IsPairPositive ω h`: the graded basis `h` of
  `H_*(X, Y; ℝ)` determines the homology orientation `ω`.
* `AlgebraicTopology.HomologyOrientation.absoluteEquiv X i`: the isomorphism of the singular
  homology `H_i(X; ℝ)` with `H_i(X, ∅; ℝ)`.
* `AlgebraicTopology.HomologyOrientation.IsPositive ω h`: the graded basis `h` of `H_*(X; ℝ)`
  determines the homology orientation `ω` of the space `X`.
-/

universe u

open CategoryTheory DirectSum

namespace AlgebraicTopology

/-- A homology orientation of the pair `(X, Y)`, a space `X` with a subset `Y`: an orientation
of the real vector space `H_*(X, Y; ℝ) = ⨁ i, H_i(X, Y; ℝ)`, the direct sum of the relative
singular homology groups of the pair with real coefficients.  The alternating forms are indexed
by the pairs `(i, j)` with `j` below the dimension of `H_i(X, Y; ℝ)`, so that they have top
degree when `H_*(X, Y; ℝ)` is finite dimensional.  When the subset is not given it is empty:
`HomologyOrientation X` is the type of homology orientations of the space `X`.

See more: turaev-surgery-formula-torsions-sw p.11
Convention: the pair is a space with an arbitrary subset, the pair of the source being a finite complex with a subcomplex; for a pair whose total real homology is not finite dimensional the type has no meaning. -/
abbrev HomologyOrientation (X : Type u) [TopologicalSpace X] (Y : Set X := ∅) : Type u :=
  Orientation ℝ (⨁ i : ℕ, relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)
    (Σ i : ℕ, Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)))

variable {X : Type u} [TopologicalSpace X]

/-- The graded basis `h` of the real homology of the pair `(X, Y)`, a basis `h i` of
`H_i(X, Y; ℝ)` for every degree `i`, determines the homology orientation `ω`: only finitely many
`H_i(X, Y; ℝ)` are non-zero, and `ω` is the orientation of the basis of `⨁ i, H_i(X, Y; ℝ)`
formed by all the vectors of all the `h i`.  (The orientation of a basis does not depend on an
ordering of the index set; it changes when two basis vectors are exchanged.) -/
def HomologyOrientation.IsPairPositive {Y : Set X} (ω : HomologyOrientation X Y) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)) : Prop :=
  ∃ (hk : ∀ i, k i = Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
    (_ : Fintype (Σ i : ℕ, Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)))),
    ((DFinsupp.basis h).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk i))).orientation = ω

/-- The isomorphism of the real singular homology `H_i(X; ℝ)` of a space, in Mathlib's form,
with the relative homology `H_i(X, ∅; ℝ)` of the pair `(X, ∅)`: the map induced by the
homeomorphism of `X` with its subset `Set.univ`, followed by the map from the homology of that
subset to its homology relative to the empty subset. -/
noncomputable def HomologyOrientation.absoluteEquiv (X : Type u) [TopologicalSpace X] (i : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) ≃ₗ[ℝ]
      relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i :=
  (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℝ (ULift.{u} ℝ)) i
      (Homeomorph.Set.univ X).symm).trans
    (LinearEquiv.ofBijective
      (relativeHomology.fromAbsolute ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i).hom
      (relativeHomology.bijective_fromAbsolute_of_isEmpty ℝ (Set.subset_univ ∅) i))

/-- The graded basis `h` of the real homology of the space `X`, a basis `h i` of `H_i(X; ℝ)` for
every degree `i`, determines the homology orientation `ω` of `X`: the basis of `H_*(X, ∅; ℝ)`
that corresponds to `h` under the isomorphisms `H_i(X; ℝ) ≅ H_i(X, ∅; ℝ)` determines `ω`. -/
def HomologyOrientation.IsPositive (ω : HomologyOrientation X) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))) : Prop :=
  ω.IsPairPositive fun i => (h i).map (HomologyOrientation.absoluteEquiv X i)

end AlgebraicTopology
