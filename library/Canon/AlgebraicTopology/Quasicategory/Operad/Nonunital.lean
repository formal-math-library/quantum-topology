import Canon.AlgebraicTopology.Quasicategory.DoldKan
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.Unit
import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.RingTheory.Bialgebra.Basic
/-!
# Nonunital operads, iterated coproducts and units

The nonunital commutative operad, the category of active maps into `⟨n⟩`, the iterated coproduct of
a bialgebra, and the grouplike monoids over an operad with the functor of units that they define.
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite TensorProduct

noncomputable section

namespace SSet

/-- `Comm^⊗_nu`: the part of `N(Fin∗)` on the surjections `⟨m⟩ → ⟨n⟩`, i.e. `(Comm^⊗)_nu`, the
nonunital suboperad of `Comm^⊗ = N(Fin∗)`.
See more: Lurie, Higher Algebra, Variant 4.1.1.9.
Catalogue: qt-def-nonunital-commutative-operad. -/
def commNonunital : finPointedNerve.{u}.Subcomplex :=
  nonunitalSuboperad (𝟙 finPointedNerve.{u})

end SSet

namespace CategoryTheory.FinPointed

/-- `Tup_n ⊆ Fin∗/⟨n⟩`: the active maps `⟨m⟩ → ⟨n⟩` (all `m`) and the isomorphisms over `⟨n⟩`.
See more: Lurie, Higher Algebra, p. 774, prose.
Catalogue: qt-not-tupn-the-category-of-active-maps-into-n. -/
abbrev Tup (n : ℕ) : Type :=
  Core (ObjectProperty.FullSubcategory fun X : Over (FinPointed.of n) => IsActive X.hom)

end CategoryTheory.FinPointed

namespace Bialgebra

variable (R : Type u) [CommRing R] (G : Type v) [Ring G] [Bialgebra R G]

/-- `G^{⊗(n+1)}`, nested to the right: `G`, `G ⊗ G`, `G ⊗ (G ⊗ G)`, ….
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, equation (5.2), unnumbered shorthand introduced in §5.1.
Catalogue: qt-not-iterated-coproduct-and-iterated-g-g-element-notation. -/
def tensorTower (n : ℕ) : AlgCat.{v} R := match n with
  | 0 => AlgCat.of R G
  | n + 1 => AlgCat.of R (G ⊗[R] tensorTower n)

/-- `id^{⊗n} ⊗ Δ : G^{⊗(n+1)} → G^{⊗(n+2)}`, `Δ` on the last factor.
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, equation (5.2), unnumbered shorthand introduced in §5.1.
Catalogue: qt-not-iterated-coproduct-and-iterated-g-g-element-notation. -/
def comulLast (n : ℕ) : tensorTower R G n →ₐ[R] tensorTower R G (n + 1) := match n with
  | 0 => comulAlgHom R G
  | n + 1 => Algebra.TensorProduct.map (AlgHom.id R G) (comulLast n)

/-- The iterated coproduct `Δ^{(n)} : G → G^{⊗(n+1)}`: `Δ^{(0)} = id`,
`Δ^{(n+1)} = (id^{⊗n} ⊗ Δ) ∘ Δ^{(n)}` (so `Δ^{(1)} = Δ`).
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, equation (5.2), unnumbered shorthand introduced in §5.1.
Catalogue: qt-not-iterated-coproduct-and-iterated-g-g-element-notation. -/
def iterComul (n : ℕ) : G →ₐ[R] tensorTower R G n := match n with
  | 0 => AlgHom.id R G
  | n + 1 => (comulLast R G n).comp (iterComul n)

variable {R G} in
/-- `A^{(n)} ∈ G^{⊗(n+1)}` for `A ∈ G ⊗ G`: `A^{(0)} = 1`,
`A^{(n+1)} = (id ⊗ Δ^{(n)})(A) (1 ⊗ A^{(n)})` (so `A^{(1)} = A`).
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, equation (5.2), unnumbered shorthand introduced in §5.1.
Catalogue: qt-not-iterated-coproduct-and-iterated-g-g-element-notation. -/
def iterElement (A : G ⊗[R] G) (n : ℕ) : tensorTower R G n := match n with
  | 0 => 1
  | n + 1 => show G ⊗[R] tensorTower R G n from
      Algebra.TensorProduct.map (AlgHom.id R G) (iterComul R G n) A * (1 ⊗ₜ iterElement A n)

end Bialgebra

namespace SSet

variable {E X : SSet.{u}}

/-- An `E_k`-monoid `M : E_k^⊗ ⟶ X` is *grouplike*: its restriction along the `E₁`-restriction
`r : N(Δᵒᵖ) ⟶ E_k^⊗` (`Cut`, then `Assoc^⊗ ≃ E₁^⊗ ↪ E_k^⊗`) is a grouplike `E₁`-monoid, i.e.
a Segal monoid whose two shear maps are equivalences (`SSet.IsSegalGroup`).
See more: Lurie, Higher Algebra, Definition 5.2.6.6.
Catalogue: qt-def-grouplike-ek-space-grouplike-ek-algebra. -/
def IsGrouplikeMonoid (r : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ E) (M : E ⟶ X) : Prop :=
  IsSegalGroup (r ≫ M)

/-- `Mon^gp_{E_k}(X) ⊆ Mon_{E_k}(X)`: the full subcategory of the `E_k`-monoids `mon ⊆ Fun(E, X)`
on the grouplike ones.
See more: Lurie, Higher Algebra, Definition 5.2.6.6.
Catalogue: qt-def-grouplike-ek-space-grouplike-ek-algebra. -/
def grouplikeMonoids (r : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ E)
    (mon : ((ihom E).obj X).Subcomplex) :
    ((ihom E).obj X).Subcomplex :=
  mon ⊓ fullSubcomplex _ fun v => IsGrouplikeMonoid r (homOfVertex v)

variable {Alg Mon : SSet.{u}}

/-- `ε : U → M` exhibits `U` as the grouplike coreflection `G(M)` (the value at `M` of the right
adjoint of `Mon^gp ⊆ Mon`): `U` is grouplike (`P`), and `ε ∘ - : [V, U] → [V, M]` is bijective in
`hMon` for every grouplike `V`.
See more: Lurie, Higher Algebra, Definition 5.3.2.4.
Catalogue: qt-def-units-of-an-ek-ring-gl-1. -/
def IsGrouplikeCoreflection (P : Mon _⦋0⦌ → Prop) {U M : Mon _⦋0⦌} (ε : Edge U M) : Prop :=
  P U ∧ ∀ V, P V → Function.Bijective fun g : hoObj V ⟶ hoObj U =>
    g ≫ Truncated.HomotopyCategory.homMk ε.toTruncated

open MonoidalCategory in
/-- `GL₁ : Alg_{E_k}(C) → Mon^gp_{E_k}(S)`, `A ↦ A×`: `χ_*` (composition with `χ_C`) followed
by the grouplike coreflection `G`, recorded as a functor `obj` with a counit `obj ⇒ χ_*`, a
natural transformation of ∞-functors (a homotopy `Alg × Δ¹ → Mon` from `obj` to `χ`), whose
component `A× → χ_*(A)` at each `A` exhibits `A×` as `G(χ_* A)`. For `k = 0` take `P` true, so
`A× ≃ χ_* A`.
See more: Lurie, Higher Algebra, Definition 5.3.2.4.
Catalogue: qt-def-units-of-an-ek-ring-gl-1. -/
structure UnitsFunctor (χ : Alg ⟶ Mon) (P : Mon _⦋0⦌ → Prop) where
  /-- The functor `GL₁`, `A ↦ A×`. -/
  obj : Alg ⟶ Mon
  /-- The counit `GL₁ ⇒ χ_*`, an edge of `Fun(Alg, Mon)`: a map `Alg × Δ¹ → Mon`. -/
  counit : Alg ⊗ Δ[1] ⟶ Mon
  /-- The counit starts at `GL₁`. -/
  counit_zero : ι₀ ≫ counit = obj
  /-- The counit ends at `χ_*`. -/
  counit_one : ι₁ ≫ counit = χ
  /-- Each component `A× → χ_*(A)`, the image of the edge `(s₀ A, 0 → 1)` of `Alg × Δ¹` (its
  faces are `obj A` and `χ A` by `counit_zero`, `counit_one`), is the grouplike coreflection. -/
  isCoreflection (A : Alg _⦋0⦌) : IsGrouplikeCoreflection P
    (Edge.mk' (counit.app _ (Alg.σ 0 A, stdSimplex.edge 1 0 1 (by decide))))

end SSet
