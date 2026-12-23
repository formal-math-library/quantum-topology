import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Presentable.DGCategory.TStructure
import Canon.CategoryTheory.Presentable.DGCategory.Dualizable
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.InfinityOne.Spaces
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

universe w t v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

/-- `ι : C ⟶ X` *exhibits `X` as the ind-completion* `Ind(C)`: `C` and `X` are ∞-categories, `X`
has colimits of small filtered diagrams, `ι` is fully faithful, every `ι c` is compact, and every
object of `X` is a colimit of a small filtered diagram with vertices in the image of `ι`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.2, unnumbered.
Catalogue: rt-con-ind-completion. -/
def IsIndCompletion.{w', u'} {C X : SSet.{u'}} (ι : C ⟶ X) : Prop :=
  C.Quasicategory ∧ X.Quasicategory ∧
    (∀ (K : SSet.{u'}) (_ : ∀ n, Small.{w'} (K.obj n)) (p : K ⟶ X),
      IsCardinalFiltered.{w'} Cardinal.aleph0 K → ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c) ∧
    (∀ a b : C _⦋0⦌, IsWeakEquivalence (homSpace.map ι a b)) ∧
    (∀ c : C _⦋0⦌, IsCompactObject.{w'} (ι.app _ c)) ∧
    ∀ x : X _⦋0⦌, ∃ (K : SSet.{u'}) (_ : ∀ n, Small.{w'} (K.obj n)) (p : K ⟶ X)
      (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{w'} Cardinal.aleph0 K ∧
        (∀ k : K _⦋0⦌, ∃ c' : C _⦋0⦌, ι.app _ c' = p.app _ k) ∧ IsColimitCocone c ∧
          coconeApex c = x

section

universe w' u'

/-- The *ind-completion* `Ind(C)` of an ∞-category `C`, obtained by formally adjoining filtered
colimits: an ∞-category with a functor `C ⟶ Ind(C)` exhibiting it as the ind-completion.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.2, unnumbered.
Catalogue: rt-con-ind-completion. -/
structure IndCompletion (C : SSet.{u'}) where
  /-- The underlying ∞-category `Ind(C)`. -/
  carrier : SSet.{u'}
  /-- The embedding `C ⟶ Ind(C)`. -/
  ι : C ⟶ carrier
  isIndCompletion : IsIndCompletion.{w'} ι

end

/-- A cocomplete stable ∞-category `X` is *compactly generated* if it is the ind-completion of its
full subcategory `X^c` of compact objects, which is essentially small: `X` is also the
ind-completion of the full subcategory on some small set `S` of objects.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §0.6.6, unnumbered.
Catalogue: rt-def-compactly-generated-category-4. -/
def IsIndCompactlyGenerated.{w', u'} (X : SSet.{u'}) : Prop :=
  IsStable X ∧ IsCocomplete.{w'} X ∧ IsIndCompletion.{w'} (compactObjects.{w'} X).ι ∧
    ∃ S : Set (X _⦋0⦌), Small.{w'} S ∧ IsIndCompletion.{w'} (fullSubcomplex X (· ∈ S)).ι

namespace SymmetricMonoidalDGCat

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- A symmetric monoidal DG category `A` over `(V, μ)` is *proper* if Hom's between compact
objects are finite: for compact `a`, `b`, the functor `v ↦ v · a` has a right adjoint
`Hom(a, -)` and `Hom(a, b)` is a compact object of `V` (for `V = Vect_e`: finite-dimensional
total cohomology).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §§2.3.3–2.3.4, unnumbered.
Catalogue: rt-def-proper-compactly-generated-rigid-symmetric-monoidal-category. -/
def IsProper (A : SymmetricMonoidalDGCat.{w} V μ) : Prop :=
  ∀ a b : A.carrier _⦋0⦌, IsCompactObject.{w} a → IsCompactObject.{w} b →
    ∃ (hV : V.Quasicategory) (G : A.carrier ⟶ V),
      Nonempty (Bicategory.Adjunction (ObjectProperty.homMk (A.action.actOn a) :
        (⟨V, hV⟩ : QCat) ⟶ ⟨A.carrier, A.isStable.1⟩) (ObjectProperty.homMk G)) ∧
      IsCompactObject.{w} (G.app _ b)

/-- A *proper compactly generated rigid* symmetric monoidal DG category: proper, with compactly
generated underlying ∞-category, and rigid.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §§2.3.3–2.3.4, unnumbered.
Catalogue: rt-def-proper-compactly-generated-rigid-symmetric-monoidal-category. -/
def IsProperCompactlyGeneratedRigid (A : SymmetricMonoidalDGCat.{w} V μ) : Prop :=
  A.IsProper ∧ IsCompactlyGenerated.{w} A.carrier ∧ IsCompactObject.{w} A.monoidal.unit ∧
    ∀ a : A.carrier _⦋0⦌, IsCompactObject.{w} a → A.monoidal.IsDualizable a

end SymmetricMonoidalDGCat

end SSet

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object `X` of `D(C)` is *quasi-perfect* if it lies in `D^-(C)` and, for every `i`, the
functor `Y ↦ Hom_{D(C)}(X, Y[i])` on the core `C` of `D(C)` commutes with direct sums.
This is the source's special case of p. 120: the derived category of an
abelian category with its canonical t-structure, whose core is `C` through the single complexes
in degree `0`. The wide form, wider than the source's `D(C)`, is
`CategoryTheory.Triangulated.TStructure.IsQuasiPerfect`, which agrees with this one at
`DerivedCategory.TStructure.t`. Direct sums are taken in `C` and are not assumed to exist: where
`C` lacks them the clause is vacuous. The universe `t'` of the index types is free.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.9, prose.
Catalogue: rt-def-quasi-perfect-object-d. -/
def IsQuasiPerfect.{t'} (X : DerivedCategory C) : Prop :=
  (∃ n : ℤ, X.IsLE n) ∧ ∀ (i : ℤ) (J : Type t'), PreservesColimitsOfShape (Discrete J)
    (singleFunctor C 0 ⋙ shiftFunctor (DerivedCategory C) i ⋙ preadditiveCoyoneda.obj (op X))

end DerivedCategory
