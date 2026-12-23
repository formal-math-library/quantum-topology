import Canon.AlgebraicGeometry.DModule.Holonomic
import Canon.AlgebraicGeometry.DModule.RegularSingularity
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
import Mathlib.Topology.Sheaves.Functors

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Pretriangulated

universe w w' v u

namespace DModule

open Algebra

section Bernstein

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- `RS(D_X)` on `X = 𝔸ⁿ`: the holonomic `D_X`-modules that are RS (Bernstein's (a)–(c), in the
curve-test form `IsRegularDModule`).
See more: Bernstein, *Algebraic theory of D-modules*, §4.2, unnumbered.
Catalogue: rt-not-category-regular-holonomic-d-modules. -/
def regularHolonomic : ObjectProperty (ModuleCat.{u} (diffOp k (MvPolynomial (Fin n) k))) :=
  fun F => holonomic k n F ∧ IsRegularDModule F

/-- The category `RS(D_X)` on `X = 𝔸ⁿ`, a full subcategory of `Hol(D_X)`.
See more: Bernstein, *Algebraic theory of D-modules*, §4.2, unnumbered.
Catalogue: rt-not-category-regular-holonomic-d-modules. -/
abbrev RS : Type _ := (regularHolonomic k n).FullSubcategory

/-- `D_RS(D_X)` on `X = 𝔸ⁿ`: the RS `D_X`-complexes, i.e. the bounded complexes all of whose
cohomology modules `H^i` are RS holonomic (Bernstein's (d)), a full subcategory of `D(D_X)`.
See more: Bernstein, *Algebraic theory of D-modules*, §4.2, unnumbered.
Catalogue: rt-not-category-regular-holonomic-d-modules. -/
def derivedRegularHolonomic
    [HasDerivedCategory.{w} (ModuleCat.{u} (diffOp k (MvPolynomial (Fin n) k)))] :
    ObjectProperty (DerivedCategory (ModuleCat.{u} (diffOp k (MvPolynomial (Fin n) k)))) :=
  DerivedCategory.boundedWith (regularHolonomic k n)

end Bernstein

section Mebkhout

open Pretriangulated.Opposite

variable (𝒟 : Type v) [Category.{w} 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟] (X : TopCat.{u}) (k : Type u)
  [Field k] [HasDerivedCategory.{w'} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))]

/-- Mebkhout's dévissage data on a complex manifold with underlying space `X`, over a triangulated
category `𝒟` of `D_X`-complexes (`D(D_X)_h`): the solution complex `S(M) = RHom_{D_X}(M, O_X)` in
the derived category of sheaves of `k`-modules on `X` (a contravariant triangulated functor),
the closed analytic subsets of `X` (a family containing `∅`, `X`, every `supp M`, the singular
locus of each of its members and every point closure, closed under finite unions and arbitrary
intersections), the support `supp M` (invariant under isomorphism; `S(M)` vanishes on
`X ∖ supp M`, as `RHom(M, O_X)|_U = RHom(M|_U, O_U) = 0` there), the singular locus `Sing Y ⊆ Y`
of a closed analytic `Y`
(nowhere dense in `Y`), the dimension of closed subsets (monotone; finite, as `X` is
finite-dimensional; `dim ∅ = ⊥`; a nowhere dense closed analytic subset of a closed analytic
`Y ≠ ∅` has smaller dimension), algebraic local cohomology `RΓ_[Z] ⟶ 𝟭` (triangulated; for
analytic `Z`, `RΓ_[Z](M)` is supported in `Z` and `RΓ_[Z](M) ≅ M` when `supp M ⊆ Z`), and the
localisation `RΓ_[X|Z]` with, for analytic `Z`, the distinguished triangle
`RΓ_[Z](M) → M → RΓ_[X|Z](M) → RΓ_[Z](M)[1]`. Constructibility of `S(M)` (Mebkhout,
Prop. 1.2.1) enters as: every `ℋ^i(S(M))` is locally constant on a dense open `Y ∖ Z` of
`Y = supp M`, `Z` closed analytic with `Sing Y ⊆ Z` (equivalently, on the complement of some
nowhere dense closed analytic subset of `Y`: enlarge it by the nowhere dense `Sing Y`). The laws
on `Sing`, `dim` and `RΓ_[Z]` are those of the source, which takes them for closed analytic
subsets only. None of these exists in Mathlib.
See more: Mebkhout, *Une autre équivalence de catégories*, Remarque 2.3.2, p. 75.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
structure SolutionData where
  /-- The solution complex `S(M)`. -/
  solution : 𝒟ᵒᵖ ⥤ DerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))
  /-- `S` commutes with the shifts. -/
  solutionCommShift : solution.CommShift ℤ
  /-- `S` is a triangulated functor. -/
  solution_isTriangulated : solution.IsTriangulated
  /-- The support `supp M`, a closed subset of `X`. -/
  support : 𝒟 → Closeds X
  /-- The support is invariant under isomorphism: `M ≅ N → supp M = supp N`. -/
  support_congr {M N : 𝒟} (e : M ≅ N) : support M = support N
  /-- `S(M)` vanishes off `supp M`: every `ℋ^i(S(M))` is zero on `X ∖ supp M`. -/
  solution_vanishing (M : 𝒟) (i : ℤ) : IsZero ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of ↥((support M : Set X)ᶜ) ⟶ X)).obj
    ((DerivedCategory.homologyFunctor
      (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)) i).obj (solution.obj (op M))))
  /-- The singular locus `Sing Y` of a closed analytic subset `Y`. -/
  singularLocus : Closeds X → Closeds X
  /-- The closed analytic subsets of `X`. -/
  analytic : Closeds X → Prop
  /-- `∅` is analytic. -/
  analytic_bot : analytic ⊥
  /-- `X` is analytic. -/
  analytic_top : analytic ⊤
  /-- The support of a complex is analytic. -/
  analytic_support (M : 𝒟) : analytic (support M)
  /-- The singular locus of a closed analytic subset is analytic. -/
  analytic_singularLocus (Y : Closeds X) (hY : analytic Y) : analytic (singularLocus Y)
  /-- The closure of a point is analytic. -/
  analytic_closure_singleton (x : X) : analytic (Closeds.closure {x})
  /-- A union of two closed analytic subsets is analytic. -/
  analytic_sup (Y Z : Closeds X) (hY : analytic Y) (hZ : analytic Z) : analytic (Y ⊔ Z)
  /-- An intersection of closed analytic subsets is analytic. -/
  analytic_sInf (s : Set (Closeds X)) (hs : ∀ Z ∈ s, analytic Z) : analytic (sInf s)
  /-- `Sing Y ⊆ Y`. -/
  singularLocus_le (Y : Closeds X) (hY : analytic Y) : singularLocus Y ≤ Y
  /-- `Sing Y` is nowhere dense in `Y`: `Y ∖ Sing Y` is dense in `Y`. -/
  closure_sdiff_singularLocus (Y : Closeds X) (hY : analytic Y) :
    closure ((Y : Set X) \ singularLocus Y) = Y
  /-- The dimension of a closed subset (`⊥` for `∅`; finite since `X` is). -/
  dimension : Closeds X → WithBot ℕ
  /-- The dimension is monotone. -/
  dimension_mono : Monotone dimension
  /-- A nowhere dense closed analytic subset `Z` of a nonempty closed analytic `Y` has smaller
  dimension. -/
  dimension_lt (Y Z : Closeds X) (hY' : analytic Y) (hZ' : analytic Z) (hZY : Z ≤ Y)
    (hZ : closure ((Y : Set X) \ Z) = Y) (hY : Y ≠ ⊥) : dimension Z < dimension Y
  /-- Constructibility: every `ℋ^i(S(M))` is locally constant on a dense open `Y ∖ Z` of
  `Y = supp M`, with `Z` closed analytic and `Sing Y ⊆ Z`. -/
  constructible (M : 𝒟) : ∃ Z : Closeds X, analytic Z ∧ singularLocus (support M) ≤ Z ∧
    Z ≤ support M ∧ closure ((support M : Set X) \ Z) = support M ∧ ∀ i : ℤ,
    TopCat.Sheaf.IsLocallyConstant ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ↥((support M : Set X) \ (Z : Set X)) ⟶ X)).obj
      ((DerivedCategory.homologyFunctor
        (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)) i).obj (solution.obj (op M))))
  /-- Algebraic local cohomology `RΓ_[Z]`. -/
  localCohomology : Closeds X → 𝒟 ⥤ 𝒟
  /-- `RΓ_[Z]` commutes with the shifts. -/
  localCohomologyCommShift (Z : Closeds X) : (localCohomology Z).CommShift ℤ
  /-- `RΓ_[Z]` is a triangulated functor. -/
  localCohomology_isTriangulated (Z : Closeds X) : (localCohomology Z).IsTriangulated
  /-- The natural map `RΓ_[Z](M) → M`. -/
  localCohomologyι (Z : Closeds X) : localCohomology Z ⟶ 𝟭 𝒟
  /-- `RΓ_[Z](M)` is supported in `Z`, for `Z` closed analytic. -/
  support_localCohomology_le (Z : Closeds X) (hZ : analytic Z) (M : 𝒟) :
    support ((localCohomology Z).obj M) ≤ Z
  /-- `RΓ_[Z](M) → M` is an isomorphism when `supp M ⊆ Z`, for `Z` closed analytic. -/
  isIso_localCohomologyι (Z : Closeds X) (hZ : analytic Z) (M : 𝒟) (h : support M ≤ Z) :
    IsIso ((localCohomologyι Z).app M)
  /-- The localisation `RΓ_[X|Z]` (`M` restricted to `X ∖ Z`, extended back to `X`). -/
  localization : Closeds X → 𝒟 ⥤ 𝒟
  /-- The natural map `M → RΓ_[X|Z](M)`. -/
  localizationπ (Z : Closeds X) : 𝟭 𝒟 ⟶ localization Z
  /-- The connecting map `RΓ_[X|Z](M) → RΓ_[Z](M)[1]`. -/
  localizationδ (Z : Closeds X) : localization Z ⟶ localCohomology Z ⋙ shiftFunctor 𝒟 (1 : ℤ)
  /-- `RΓ_[Z](M) → M → RΓ_[X|Z](M) → RΓ_[Z](M)[1]` is distinguished, for `Z` closed analytic. -/
  localization_distinguished (Z : Closeds X) (hZ : analytic Z) (M : 𝒟) :
    Triangle.mk ((localCohomologyι Z).app M) ((localizationπ Z).app M) ((localizationδ Z).app M)
      ∈ distTriang 𝒟

namespace SolutionData

attribute [instance] solutionCommShift solution_isTriangulated localCohomologyCommShift
  localCohomology_isTriangulated

variable {𝒟 X k} (S : SolutionData 𝒟 X k)

/-- The `i`-th cohomology sheaf `ℋ^i(S(M))` of the solution complex.
See more: Mebkhout, *Une autre équivalence de catégories*, Remarque 2.3.2, p. 75.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
def solutionCohomology (M : 𝒟) (i : ℤ) : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) :=
  (DerivedCategory.homologyFunctor _ i).obj (S.solution.obj (op M))

/-- `Z` is a singular support of `M`: `Z` is a closed analytic subset with `Sing Y ⊆ Z ⊆ Y` for
`Y = supp M`, and the inverse image of every `ℋ^i(S(M))` on `W = Y ∖ Z` is a locally constant
sheaf.
See more: Mebkhout, *Une autre équivalence de catégories*, Remarque 2.3.2, p. 75.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
def IsSingularSupport (M : 𝒟) (Z : Closeds X) : Prop :=
  S.analytic Z ∧ S.singularLocus (S.support M) ≤ Z ∧ Z ≤ S.support M ∧ ∀ i : ℤ,
    TopCat.Sheaf.IsLocallyConstant ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ↥((S.support M : Set X) \ (Z : Set X)) ⟶ X)).obj (S.solutionCohomology M i))

/-- The singular support `sing(M)`: the smallest singular support of `M` (the intersection of all,
closed analytic since the closed analytic subsets are closed under intersections; `Z = supp M` is
one, with `W = ∅`).
See more: Mebkhout, *Une autre équivalence de catégories*, Remarque 2.3.2, p. 75.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
def singularSupport (M : 𝒟) : Closeds X :=
  sInf {Z | S.IsSingularSupport M Z}

/-- The singular filtration `supp M = Z₀ ⊇ Z₁ ⊇ ⋯` of `M`: `Z_{l+1} = sing(RΓ_[Z_l](M))`.
See more: Mebkhout, *Une autre équivalence de catégories*, Remarque 2.3.3, p. 76.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
def singularFiltration (M : 𝒟) : ℕ → Closeds X
  | 0 => S.support M
  | l + 1 => S.singularSupport ((S.localCohomology (singularFiltration M l)).obj M)

/-- The dévissage triangle of `M` along `Z = sing(M)`: the distinguished triangle
`RΓ_[Z](M) → M → RΓ_[X|Z](M) → RΓ_[Z](M)[1]` of local cohomology and localisation along `Z`.
See more: Mebkhout, *Une autre équivalence de catégories*, Remarque 2.3.2, p. 75-76.
Catalogue: rt-con-d-vissage-triangle-regular-holonomic-complex-along-singular-. -/
def devissageTriangle (M : 𝒟) : Triangle 𝒟 :=
  Triangle.mk ((S.localCohomologyι (S.singularSupport M)).app M)
    ((S.localizationπ (S.singularSupport M)).app M) ((S.localizationδ (S.singularSupport M)).app M)

end SolutionData

end Mebkhout

end DModule
