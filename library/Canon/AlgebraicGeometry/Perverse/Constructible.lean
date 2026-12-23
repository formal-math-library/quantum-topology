import Canon.AlgebraicGeometry.Analytic.Comparison
import Canon.Topology.Sheaves.Constructible
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Simple
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.Constructible
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

/-!
# Constructible sheaves

Local systems on subsets of a space, and the sheaves and complexes that are local systems along a
stratification: on the complex points of a scheme, on a complex manifold, and on a topological space
with a given stratification, also with a given choice of simple local systems.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set
open scoped Manifold

noncomputable section

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {R : Type u} [Ring R]

/-- The restriction of a sheaf to a subset, as the pull-back along the inclusion. -/
abbrev restrictSubset (F : X.Sheaf (ModuleCat.{u} R)) (S : Set X) :
    (TopCat.of S).Sheaf (ModuleCat.{u} R) :=
  (pullback (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of S ⟶ X)).obj F

/-- The restriction of `F` to `S` is locally constant with finitely generated stalks. -/
def IsLocalSystemOn (F : X.Sheaf (ModuleCat.{u} R)) (S : Set X) : Prop :=
  (F.restrictSubset S).IsLocallyConstant ∧
    ∀ x : S, Module.Finite R ((F.restrictSubset S).presheaf.stalk x)

end TopCat.Sheaf

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) {k : Type} [Field k]

/-- The complex points that lie in `S`. -/
def analyticPreimage (S : Set X) : Set (ComplexPoints X s) :=
  {p | ∀ x, p.1 x ∈ S}

/-- The scheme is a finite disjoint union of locally closed subsets such that `F` is a local system
on the complex points of each. -/
def IsConstructibleSheaf (F : (TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (S : ι → Set X), (∀ i, IsLocallyClosed (S i)) ∧
    (Pairwise fun i j => Disjoint (S i) (S j)) ∧ ⋃ i, S i = univ ∧
      ∀ i, F.IsLocalSystemOn (analyticPreimage s (S i))

variable (k) in
/-- The complexes with constructible cohomology sheaves. -/
def constructibleComplexes
    [HasDerivedCategory.{w} ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k))] :
    ObjectProperty (DerivedCategory ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k))) :=
  fun K => ∀ n : ℤ, IsConstructibleSheaf s ((DerivedCategory.homologyFunctor _ n).obj K)

variable (k) in
/-- The full subcategory of the bounded complexes with constructible cohomology sheaves in the
derived category of sheaves on the complex points. -/
abbrev BoundedAnalyticConstructibleDerivedCategory
    [HasDerivedCategory.{w} ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k))] :=
  ObjectProperty.FullSubcategory
    fun K : DerivedCategory ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k)) =>
      DerivedCategory.TStructure.t.bounded K ∧ constructibleComplexes s k K

/-- The scheme is a finite disjoint union of constructible subsets such that all cohomology sheaves
of `K` are local systems on the complex points of each. -/
def HasConstructibleCohomology
    (K : CochainComplex ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k)) ℤ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set X), (∀ α, Topology.IsConstructible (Z α)) ∧
    (Pairwise fun α β => Disjoint (Z α) (Z β)) ∧ ⋃ α, Z α = univ ∧
      ∀ (i : ℤ) (α : ι), (K.homology i).IsLocalSystemOn (analyticPreimage s (Z α))

end AlgebraicGeometry.Scheme

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Around every point of the manifold the set `Z` is the common zero set of finitely many
holomorphic functions. -/
def IsClosedAnalyticSubset (Z : Set M) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ (n : ℕ) (f : Fin n → M → ℂ),
    (∀ i, MDifferentiableOn I 𝓘(ℂ, ℂ) (f i) U) ∧ Z ∩ U = {y ∈ U | ∀ i, f i y = 0}

/-- There is a locally finite decreasing sequence of closed analytic subsets, beginning with the
whole manifold, such that `F` is a local system on every difference of two successive ones. -/
def TopCat.Sheaf.IsCConstructible {k : Type u} [Field k]
    (F : (TopCat.of M).Sheaf (ModuleCat.{u} k)) : Prop :=
  ∃ Z : ℕ → Set M, Z 0 = univ ∧ Antitone Z ∧ (∀ i, IsClosedAnalyticSubset I (Z i)) ∧
    LocallyFinite Z ∧ ∀ i, F.IsLocalSystemOn (Z i \ Z (i + 1))

/-- The objects that are built from zero objects by finitely many extensions with quotients in `P`.
-/
inductive CategoryTheory.ObjectProperty.IsIteratedExtension {C : Type*} [Category C] [Abelian C]
    (P : ObjectProperty C) : C → Prop
  /-- Zero objects. -/
  | zero {A : C} (hA : IsZero A) : IsIteratedExtension P A
  /-- An extension of an object of `P` by an object built before. -/
  | extension (S : ShortComplex C) (hS : S.ShortExact) (h₁ : IsIteratedExtension P S.X₁)
      (h₃ : P S.X₃) : IsIteratedExtension P S.X₂

namespace TopCat

/-- A locally finite partition of a space into locally closed subsets, the strata. They may be
empty. -/
structure Stratification (X : TopCat.{u}) where
  /-- The names of the strata. -/
  ι : Type u
  /-- The strata. -/
  stratum : ι → Set X
  isLocallyClosed : ∀ i, IsLocallyClosed (stratum i)
  pairwise_disjoint : Pairwise fun i j => Disjoint (stratum i) (stratum j)
  iUnion_eq : ⋃ i, stratum i = univ
  locallyFinite : LocallyFinite stratum

/-- There are finitely many strata, none is empty, and the closure of each is a union of strata. -/
def Stratification.IsBBD {X : TopCat.{u}} (S : X.Stratification) : Prop :=
  Finite S.ι ∧ (∀ i, (S.stratum i).Nonempty) ∧
    ∀ i, ∃ J : Set S.ι, closure (S.stratum i) = ⋃ j ∈ J, S.stratum j

/-- A pair `(S, L)` on the topological space `X`: a finite partition `S` into locally closed strata,
the closure of each being a union of strata, and for every stratum a finite family `L` of local
systems of `R`-modules (locally constant sheaves with finitely generated stalks) which are simple
among all locally constant sheaves of `R`-modules on the stratum.

The source works on the étale site of a scheme with `R = ℤ/ℓ`, where simple locally constant sheaves
on the strata have finite stalks by themselves. On a topological space this is a condition of its
own: on the circle `ℚ₂` with monodromy `2` is simple over `ℤ₂`. The source also asks that the strata
are smooth of pure dimension, which is not part of this structure.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.2.10 (a), (b). -/
structure ConstructibilityPair (R : Type u) [Ring R] (X : TopCat.{u})
    extends Stratification X where
  finite_ι : Finite ι
  closure_eq_iUnion : ∀ i, ∃ J : Set ι, closure (stratum i) = ⋃ j ∈ J, stratum j
  /-- The names of the local systems of a stratum. -/
  L : ι → Type u
  finite_L : ∀ i, Finite (L i)
  /-- The local systems of a stratum. -/
  sheaf : ∀ i, L i → (TopCat.of (stratum i)).Sheaf (ModuleCat.{u} R)
  isLocallyConstant : ∀ i l, (sheaf i l).IsLocallyConstant
  finite_stalk : ∀ i l (x : stratum i), Module.Finite R ((sheaf i l).presheaf.stalk x)
  simple : ∀ i l, Simple (C := ObjectProperty.FullSubcategory
    (fun G : (TopCat.of (stratum i)).Sheaf (ModuleCat.{u} R) => G.IsLocallyConstant))
      ⟨sheaf i l, isLocallyConstant i l⟩

namespace ConstructibilityPair

variable {R : Type u} [Ring R] {X : TopCat.{u}}

/-- A sheaf on the stratum `i` which is locally constant and an iterated extension of local systems
of the pair. -/
def IsAdapted (D : ConstructibilityPair R X) (i : D.ι)
    (G : (TopCat.of (D.stratum i)).Sheaf (ModuleCat.{u} R)) : Prop :=
  G.IsLocallyConstant ∧
    ObjectProperty.IsIteratedExtension (fun G' => ∃ l, Nonempty (G' ≅ D.sheaf i l)) G

/-- The sheaf `F` is `(S, L)`-constructible: its restriction to every stratum is locally constant and
an iterated extension of local systems of the pair. -/
def IsConstructible (D : ConstructibilityPair R X) (F : X.Sheaf (ModuleCat.{u} R)) : Prop :=
  ∀ i, D.IsAdapted i (F.restrictSubset (D.stratum i))

/-- The pair `D'` refines `D`: the strata of `D` are unions of strata of `D'`, and the local systems
of `D` are constructible for `D'`. -/
def Refines (D' D : ConstructibilityPair R X) : Prop :=
  (∀ i, ∃ J : Set D'.ι, D.stratum i = ⋃ j ∈ J, D'.stratum j) ∧
    ∀ i (l : D.L i) j (h : D'.stratum j ⊆ D.stratum i), D'.IsAdapted j
      ((Sheaf.pullback (ModuleCat.{u} R) (TopCat.ofHom ⟨inclusion h, continuous_inclusion h⟩ :
        TopCat.of (D'.stratum j) ⟶ TopCat.of (D.stratum i))).obj (D.sheaf i l))

end ConstructibilityPair

/-- A pair `(S, L)` for which the higher direct images to `X` of the local systems of all strata are
`(S, L)`-constructible. So a nonempty stratum in the closure of one that carries a constant sheaf
carries a local system too.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.2.10 (a), (b), (c). -/
structure ConstructibilityDatum (R : Type u) [Ring R] (X : TopCat.{u})
    extends ConstructibilityPair R X where
  isConstructible_rightDerived : ∀ i l (n : ℕ), toConstructibilityPair.IsConstructible
    (((Sheaf.pushforward (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (stratum i) ⟶ X)).rightDerived n).obj (sheaf i l))

namespace Stratification

variable {X : TopCat.{u}} (S : X.Stratification) (R : Type u) [Ring R]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]

/-- The complexes whose cohomology sheaves are local systems on every stratum. -/
def constructibleComplexes : ObjectProperty (DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :=
  fun K => ∀ (n : ℤ) (i : S.ι),
    ((DerivedCategory.homologyFunctor _ n).obj K).IsLocalSystemOn (S.stratum i)

/-- The full subcategory of the bounded complexes among them in the derived category. -/
abbrev BoundedConstructibleDerivedCategory :=
  ObjectProperty.FullSubcategory fun K : DerivedCategory (X.Sheaf (ModuleCat.{u} R)) =>
    DerivedCategory.TStructure.t.bounded K ∧ S.constructibleComplexes R K

end Stratification

end TopCat
