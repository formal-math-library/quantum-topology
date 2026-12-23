import Canon.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.RingTheory.Finiteness.Defs

universe w v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {S : ShortComplex (CochainComplex C ℤ)}

/-- The distinguished triangle `C[-1] --w--> A --u--> B --v--> C` in the derived category
attached to a short exact sequence `0 → A --u--> B --v--> C → 0` of cochain complexes: the
inverse rotation of Mathlib's `triangleOfSES` `A ⟶ B ⟶ C ⟶ A[1]`. With `q : C(u) ⟶ C` the
quasi-isomorphism (`v` on `B`, `0` on `A[1]`) and `p : C(u) ⟶ A[1]` the plain projection
(cone differential `(a, b) ↦ (-da, ua + db)`), `w = (p ∘ q⁻¹)[-1]`; the source prints
`(-p) ∘ q⁻¹[-1]`, which with these conventions is the anti-distinguished triangle.
See more: Milne, Arithmetic Duality Theorems, Chapter II §0, unnumbered, 'Mapping cones' (p. 147).
Catalogue: nt-con-distinguished-triangle-associated-to-a-short-exact-sequence. -/
noncomputable def invRotateTriangleOfSES (hS : S.ShortExact) : Triangle (DerivedCategory C) :=
  (triangleOfSES hS).invRotate

end DerivedCategory

namespace CochainComplex

section KFlat

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- A cochain complex `K` is K-flat if, for every acyclic cochain complex `L`, the total complex
`Tot(K ⊗ L)` of the tensor product (with Koszul signs) is acyclic. The condition is quantified
over those `L` for which the total complex exists (all `L` when `C` has countable coproducts,
as for `O_T`-modules or `R`-modules).
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, §6.1, prose ([Stacks, Tag 06YN]),
p. 49, where K-flatness is defined for complexes of 𝒪_T-modules.
Differences from the source, each a convention of this library. WIDER carrier: the source fixes a
ringed topos (T, 𝒪_T) and takes complexes of 𝒪_T-modules with the tensor product ⊗_{𝒪_T}; here
`K` and `L` are cochain complexes in any monoidal preadditive category `C` with a zero object.
The acyclic complexes of the source are here the acyclic `L` for which the total complex
exists (`HasTensor K L`), a restriction the source does not have. The source writes
C^• ∈ K(𝒪_T); here `K` is a complex, not a homotopy class.
Catalogue: nt-def-k-flat-complex. -/
def IsKFlat (K : CochainComplex C ℤ) : Prop :=
  ∀ (L : CochainComplex C ℤ) [HomologicalComplex.HasTensor K L], L.Acyclic →
    (HomologicalComplex.tensorObj K L).Acyclic

/-- A cochain complex `K` is strongly K-flat if it is K-flat and each `K^n` is flat: tensoring
with `K^n` preserves monomorphisms (for `R`-modules and `O_T`-modules, where `K^n ⊗ -` is right
exact, this says that `K^n ⊗ -` is exact). Not invariant under homotopy equivalence, so it is a
property of complexes rather than of objects of the homotopy category.
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, §6.1, prose ([Stacks, Tag 06YN]),
p. 49.
Differences from the source: the carrier is WIDER, as said at `IsKFlat` (the source has complexes
of 𝒪_T-modules on a ringed topos (T, 𝒪_T); here any monoidal preadditive category with a zero
object), and the source's "flat 𝒪_T-module" is read as the clause on monomorphisms above, a
convention of this library.
Catalogue: nt-def-k-flat-complex. -/
def IsStronglyKFlat (K : CochainComplex C ℤ) : Prop :=
  K.IsKFlat ∧ ∀ n : ℤ, (tensorLeft (K.X n)).PreservesMonomorphisms

end KFlat

section Perfect

variable {R : Type u} [Ring R]

/-- A cochain complex `⋯ → M^r → M^{r+1} → ⋯` of `R`-modules is perfect if it is bounded (the
`M^r` vanish outside a finite range of degrees) and every `M^r` is a finitely generated
projective `R`-module. The usual standing Noetherian hypothesis on `R` is not needed to state
the definition and is not imposed.
Original citation: Milne, Lectures on Étale Cohomology, p. 169.
See more: Stacks Project, Tag 03TH; Malkiewich, Spectra and stable homotopy theory; Christensen,
Ideals in triangulated categories: phantoms, ghosts and skeleta, arXiv:math/9807071.
Catalogue: nt-def-perfect-complex. -/
def IsPerfect (K : CochainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  CochainComplex.bounded (ModuleCat.{v} R) K ∧
    ∀ r : ℤ, Module.Finite R (K.X r) ∧ Module.Projective R (K.X r)

end Perfect

section TorsionFree

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C] {I : C}

/-- For an ideal `ι : I ⟶ 𝟙_ C` of the unit object (an ideal sheaf `I ⊂ O_T`), the multiplication
map `I ⊗ K^n ⟶ K^n`, `x ⊗ k ↦ x k`, that is `ι ⊗ 𝟙` followed by the left unitor. Its image is
the subobject `I · K^n` of `K^n` (`Limits.imageSubobject (idealMul ι K n)`).
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, p. 49, prose.
Catalogue: nt-def-i-torsion-free-complex. -/
def idealMul (ι : I ⟶ 𝟙_ C) (K : CochainComplex C ℤ) (n : ℤ) : I ⊗ K.X n ⟶ K.X n :=
  ι ▷ K.X n ≫ (λ_ (K.X n)).hom

/-- A cochain complex `K` is `I`-torsion-free, for an ideal `ι : I ⟶ 𝟙_ C` of the unit object,
if the multiplication map `I ⊗ K^n ⟶ K^n` is a monomorphism (injective) for every `n`. The
source's ideal is an invertible ideal sheaf on a ringed topos; neither invertibility nor
`ι` being a monomorphism is needed to state the definition, and neither is imposed.
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, p. 49, prose.
Catalogue: nt-def-i-torsion-free-complex. -/
def IsIdealTorsionFree (ι : I ⟶ 𝟙_ C) (K : CochainComplex C ℤ) : Prop :=
  ∀ n : ℤ, Mono (idealMul ι K n)

end TorsionFree

end CochainComplex
