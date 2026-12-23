import Canon.RingTheory.Frobenius.Basic
import Canon.RingTheory.Frobenius.Comultiplication
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.RingTheory.AdjoinRoot

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Polynomial
open scoped TensorProduct

noncomputable section

universe u v w u₁ v₁

namespace KhovanovSl3

/-- The trace `ε : ℤ[X]/(X³) → ℤ` of Khovanov's sl(3) Frobenius algebra: minus the coefficient of
`X²` in the representative of degree `< 3`, so `ε(X²) = -1` and `ε(X) = ε(1) = 0`.
See more: Khovanov, sl(3) link homology, §3.1, unnumbered, prose.
Catalogue: qt-def-truncated-polynomial-frobenius-algebra-z-x-x-3. -/
def trace : AdjoinRoot (X ^ 3 : ℤ[X]) →ₗ[ℤ] ℤ :=
  -(lcoeff ℤ 2 ∘ₗ AdjoinRoot.modByMonicHom (monic_X_pow 3))

/-- The grading of `ℤ[X]/(X³)` with `deg 1 = -2`, `deg X = 0`, `deg X² = 2`: the degree-`i` part is
the `ℤ`-span of the `Xʲ` (`j < 3`) with `2j - 2 = i`. The product has degree `2` and the unit and
the trace have degree `-2`, so this is not a grading of the ring in Mathlib's sense.
See more: Khovanov, sl(3) link homology, §3.1, unnumbered, prose.
Catalogue: qt-def-truncated-polynomial-frobenius-algebra-z-x-x-3. -/
def grading (i : ℤ) : Submodule ℤ (AdjoinRoot (X ^ 3 : ℤ[X])) :=
  Submodule.span ℤ {a | ∃ j : ℕ, j < 3 ∧ 2 * (j : ℤ) - 2 = i ∧ a = AdjoinRoot.root _ ^ j}

end KhovanovSl3
namespace CategoryTheory.Functor

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] {D : Type v} [Category.{w} D]
  [MonoidalCategory D] (F : V ⥤ D) [F.Monoidal] {Y : V}

/-- The comultiplication `Δ : A → A ⊗ A`, `A = F(Y)`, of a monoidal functor `F` on a monoidal
category `V` of bordisms: `F` of the reversed pair of pants `copants : Y → Y ⊔ Y`, then the
comparison `δ : F(Y ⊔ Y) → F(Y) ⊗ F(Y)`. With `mulOf`, `unitOf` and `traceOf` it is one of the
four generating maps. In the source `Y` is the circle and `copants` is the sphere minus one
incoming and two outgoing discs; the statement names them in its bordism category (on Kock's
skeleton the circle `1` and `TwoCobSkel.comul`).
See more: Freed, Remarks on Chern–Simons theory, §3, p. 13 (the generating bordisms of a
2-dimensional TQFT).
Catalogue: qt-con-generators-and-relations-presentation-of-a-2-dimensional-tqf. -/
def comulOf (copants : Y ⟶ Y ⊗ Y) : F.obj Y ⟶ F.obj Y ⊗ F.obj Y :=
  F.map copants ≫ δ F Y Y

end CategoryTheory.Functor

namespace CategoryTheory.MonoidalCategory

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] [SymmetricCategory V] {Y : V}

/-- The bordisms built from the four generators: the smallest family of morphisms of the
symmetric monoidal category `V` containing the pair of pants, the cap, the cup and the reversed
pair of pants, the identities and the structure isomorphisms of `V` (associators, unitors and
symmetries, with their inverses), closed under composition (gluing) and tensor product (disjoint
union). Freed's decomposition of a bordism into basic bordisms is a witness of membership. The
statement names `V` and the four bordisms; on Kock's skeleton of `2Cob`, with `TwoCobSkel.mul`,
`birth`, `death`, `comul`, the generating morphisms are Kock's six.
On the smooth category this family is smaller than the family of bordisms built from the four
and the cylinders of all diffeomorphisms: see the module docstring.
See more: Freed, Remarks on Chern–Simons theory, §3, p. 13 (the decomposition of a bordism into
basic bordisms).
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), §1.3.1,
p. 13 (the generators of `2Cob`).
Catalogue: qt-con-generators-and-relations-presentation-of-a-2-dimensional-tqf. -/
inductive FrobeniusGenerates (pants : Y ⊗ Y ⟶ Y) (cap : 𝟙_ V ⟶ Y) (cup : Y ⟶ 𝟙_ V)
    (copants : Y ⟶ Y ⊗ Y) : ∀ {Y₀ Y₁ : V}, (Y₀ ⟶ Y₁) → Prop
  | pants : FrobeniusGenerates pants cap cup copants pants
  | cap : FrobeniusGenerates pants cap cup copants cap
  | cup : FrobeniusGenerates pants cap cup copants cup
  | copants : FrobeniusGenerates pants cap cup copants copants
  | id (X : V) : FrobeniusGenerates pants cap cup copants (𝟙 X)
  | associator_hom (X₁ X₂ X₃ : V) : FrobeniusGenerates pants cap cup copants (α_ X₁ X₂ X₃).hom
  | associator_inv (X₁ X₂ X₃ : V) : FrobeniusGenerates pants cap cup copants (α_ X₁ X₂ X₃).inv
  | leftUnitor_hom (X : V) : FrobeniusGenerates pants cap cup copants (λ_ X).hom
  | leftUnitor_inv (X : V) : FrobeniusGenerates pants cap cup copants (λ_ X).inv
  | rightUnitor_hom (X : V) : FrobeniusGenerates pants cap cup copants (ρ_ X).hom
  | rightUnitor_inv (X : V) : FrobeniusGenerates pants cap cup copants (ρ_ X).inv
  | braiding_hom (X₁ X₂ : V) : FrobeniusGenerates pants cap cup copants (β_ X₁ X₂).hom
  | braiding_inv (X₁ X₂ : V) : FrobeniusGenerates pants cap cup copants (β_ X₁ X₂).inv
  | comp {Y₀ Y₁ Y₂ : V} {f : Y₀ ⟶ Y₁} {g : Y₁ ⟶ Y₂} :
      FrobeniusGenerates pants cap cup copants f → FrobeniusGenerates pants cap cup copants g →
        FrobeniusGenerates pants cap cup copants (f ≫ g)
  | tensor {Y₀ Y₁ Y₀' Y₁' : V} {f : Y₀ ⟶ Y₁} {g : Y₀' ⟶ Y₁'} :
      FrobeniusGenerates pants cap cup copants f → FrobeniusGenerates pants cap cup copants g →
        FrobeniusGenerates pants cap cup copants (f ⊗ₘ g)

end CategoryTheory.MonoidalCategory
