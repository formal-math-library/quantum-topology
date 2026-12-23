import Canon.Algebra.Lie.Graded.IntGraded

universe u v v'

namespace GradedLie

variable {R : Type u} {L : Type v} {L' : Type v'} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L']

/-- A *morphism of (graded) Lie algebras* `(L, ℒ, b) → (L', ℒ', b')` in May–Ponto's sense. Both
source and target are graded Lie algebras (`GradedLie.IsGradedLieAlgebra`, graded over `ℤ`), and
`f : L →ₗ[R] L'` is a morphism of graded `R`-modules, so it sends `L_i` into `L'_i`, and it
commutes with the bracket: `f [x, y] = [f x, f y]`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 22.1.1.
See more: May, Hopf algebra notes, Ch. 3, Definition 1.1.
Catalogue: qt-def-morphism-of-graded-lie-algebras.

See more: May, Hopf algebra notes, Ch. 3, Definition 1.1
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.481.
See more: May, Hopf algebra notes, Ch. 3, Definition 1.1 -/
structure IsLieHom (ℒ : ℤ → Submodule R L) (b : L →ₗ[R] L →ₗ[R] L) (ℒ' : ℤ → Submodule R L')
    (b' : L' →ₗ[R] L' →ₗ[R] L') (f : L →ₗ[R] L') : Prop where
  /-- The source `(L, ℒ, b)` is a graded Lie algebra. -/
  isLieAlgebra_source : IsGradedLieAlgebra ℒ b
  /-- The target `(L', ℒ', b')` is a graded Lie algebra. -/
  isLieAlgebra_target : IsGradedLieAlgebra ℒ' b'
  /-- `f` is a morphism of graded modules: it preserves degrees, `f (L_i) ⊆ L'_i`. -/
  map_mem : ∀ i, ∀ x ∈ ℒ i, f x ∈ ℒ' i
  /-- `f` commutes with the bracket: `f [x, y] = [f x, f y]`. -/
  map_bracket : ∀ x y, f (b x y) = b' (f x) (f y)

end GradedLie
