import Canon.AlgebraicGeometry.Spectral.AffineLine
import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Mathlib.Algebra.Category.CommHopfAlgCat

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {D S : SSet.{w}}

/-- The value `X(A) : N(Fin∗) ⟶ S` at a vertex `A` of `D` of a functor `X : D → Mon_{E∞}(S)`:
the `E∞`-space (commutative monoid object, Segal Γ-object) `X(A)` of `S`.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.1.
Catalogue: ht-def-grouplike-e-infinity-space. -/
noncomputable def commMonoidAt (X : D ⟶ (commMonoidObjects S : SSet.{w})) (A : D _⦋0⦌) :
    nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ S :=
  homOfVertex ((X ≫ (commMonoidObjects S).ι).app _ A)

/-- A functor `X : D → CMon` (in the source `D = CAlg(C)` for a symmetric monoidal ∞-category `C`,
and `CMon` the ∞-category of `E∞`-spaces) is *grouplike*: for every object `A` of `D` the
`E∞`-space `X(A)` is grouplike, i.e. its shear map is an equivalence (for spaces: the commutative
monoid `π₀X(A)` is an abelian group). Equivalently, `X` factors through `CMon^gp`
(`SSet.commGroupObjects S`).
See more: Lurie, Elliptic Cohomology I, Definition 3.9.1.
Catalogue: ht-def-grouplike-e-infinity-space. -/
def IsGrouplikeFunctor (X : D ⟶ (commMonoidObjects S : SSet.{w})) : Prop :=
  ∀ A : D _⦋0⦌, IsGrouplike (commMonoidAt X A)

variable (D S) in
/-- The ∞-category `Fun^gp(D, CMon)` of grouplike functors: the full simplicial subset of
`Fun(D, Mon_{E∞}(S))` on the vertices `X` that are grouplike functors.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.1.
Catalogue: ht-def-grouplike-e-infinity-space. -/
def grouplikeFunctors : ((ihom D).obj (commMonoidObjects S : SSet.{w})).Subcomplex :=
  fullSubcomplex _ fun X => IsGrouplikeFunctor (homOfVertex X)

/-- An unstraightened functor `p : T ⟶ Q × N(Fin∗)` from `Q` (in the source `Q = CAlg(C)`) to
`CMon` (as `Spec_C(H)`, `A¹` and `GL₁` of `Canon.AlgebraicGeometry.Spectral.AffineLine`) is
*grouplike*: for every object `B` of `Q`, the `E∞`-space `X(B)` (the fibre of `p` over `B`) is
grouplike, i.e. every vertex `v` of `T` over `(B, ⟨1⟩)` is invertible in the commutative monoid
`π₀X(B)` (`SSet.IsInvertibleVertex`, read on edges over `id_B`): the `π₀` shear condition.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.1.
Catalogue: ht-def-grouplike-e-infinity-space. -/
def IsFiberwiseGrouplike {Q T : SSet.{w}} (p : T ⟶ Q ⊗ nerve (AsSmall.{w} FinBasedSet.Skel)) :
    Prop :=
  ∀ v : T _⦋0⦌, (p ≫ snd _ _).app _ v = finPointedVertex 1 → IsInvertibleVertex p v

end SSet

/-- The category `Hopf_κ` of *Hopf algebras over a field* `κ` in the sense of Hopkins–Lurie:
Hopf algebras over `κ` that are commutative as algebras and cocommutative as coalgebras
(`Δ = τ ∘ Δ` for the swap `τ` of `H ⊗_κ H`), with the maps of bialgebras as morphisms. The counit
and comultiplication `ε : H → κ`, `Δ : H → H ⊗_κ H` are `Coalgebra.counit`, `Coalgebra.comul`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered
(opening paragraph).
Catalogue: ht-def-hopf-algebra-4. -/
abbrev CommCocommHopfAlgCat (κ : Type u) [Field κ] :=
  ObjectProperty.FullSubcategory fun H : CommHopfAlgCat.{v} κ => Coalgebra.IsCocomm κ H
