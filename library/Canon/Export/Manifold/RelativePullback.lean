import Canon.AlgebraicTopology.RelativePath

/-!
# Pull-back of relative cohomology

A continuous map of pairs `(X, S) → (Y, T)` induces a homomorphism of relative singular cohomology
in the opposite direction.

## Main definitions

* `Export.relativePullback`: the induced homomorphism `H^n(Y, T; A) → H^n(X, S; A)`.
-/

universe u v w

noncomputable section

namespace Export

open AlgebraicTopology

/-- The homomorphism `f^* : H^n(Y, T; A) → H^n(X, S; A)` of a continuous map of pairs
`f : (X, S) → (Y, T)`: the class of a relative cocycle goes to the class of its composite with
`f` on singular simplices.

See more: standard textbooks -/
def relativePullback (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A] {S : Set X} {T : Set Y}
    (n : ℕ) (f : C(X, Y)) (hf : Set.MapsTo f S T) :
    relativeCohomology R Y A T n → relativeCohomology R X A S n :=
  relativeCohomology.map R A n f hf

/-- The pull-back of relative cohomology is `R`-linear. -/
theorem isLinearMap_relativePullback (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A] {S : Set X} {T : Set Y}
    (n : ℕ) (f : C(X, Y)) (hf : Set.MapsTo f S T) :
    IsLinearMap R (relativePullback R A (S := S) (T := T) n f hf) :=
  (relativeCohomology.map R A n f hf).isLinear

end Export
