import Canon.FactorizationHomology.CollarGluing
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.FactorizationHomology.IntervalLocallyConstant
import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.Localization
import Canon.FurtherNotions.CollarPreimages
import Canon.FurtherNotions.IntervalBar
import Canon.FurtherNotions.IsotopyEquivalences

/-!
# Relative tensor products as colimits over the disks in an interval

The relative tensor product `M ⊗_A N` of a right and a left module over an algebra is the geometric
realisation of their two-sided bar construction.  In factorization homology it is formed over the
interval instead: the algebra and the modules are the values of one functor `T` on the disc-like
open subsets of `[-1, 1]`, and the relative tensor product is the colimit of all these values.  The
theorem of this file says that the two agree.

* `ComparisonTheorems.IntervalModules.colimit_discs_iff_isRelativeTensorProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology
  ComparisonTheorems.IntervalAlgebra FurtherTheory

namespace ComparisonTheorems.IntervalModules

/-- **The relative tensor product over an interval.**  Let `q : V ⟶ N(Fin_*)` be a symmetric
monoidal ∞-category.  No colimits are asked of `V`.  Let `J` be the interval `[-1, 1]`, and `P` the
partially ordered set of its disc-like open subsets, the finite disjoint unions of intervals
`[-1, a)`, `(a, b)` and `(b, 1]`.

Let `T` be a symmetric monoidal functor from the finite families of such subsets to `V` that is
locally constant.  Then `Claim T` holds.  First, `T` yields an associative algebra `A`, its value on
an open interval, with a unital right module `M`, its value on `[-1, 1)`, and a unital left module
`N`, its value on `(-1, 1]`.  They form an algebra `E` over `AssocRL`, and the products and actions
are the values of `T` on the inclusions of disjoint intervals, in increasing order: `T` is the
algebra on `[-1, 1]` that `E` gives.  Moreover, for every such `E`:

* an object `X` is a colimit of `U ↦ T(U)` over `P` if and only if it is a relative tensor product
  `M ⊗_A N`, a geometric realisation of the two-sided bar construction; so one exists if and only if
  the other does, and they are equivalent, as a colimit is unique up to equivalence;
* the bar construction `S = Bar(M, A, N)` exists, with the value `M ⊗ A ⊗ ⋯ ⊗ A ⊗ N` at `[a]`, and
  `T` on the subsets that contain both end points is naturally equivalent to `S` composed with the
  functor that counts gaps;
* let `c` be a cocone under `U ↦ T(U)` over `P` with vertex `X`.  It is a colimit cocone if and only
  if its restriction to the subsets that contain both end points is one.  It induces a cocone `h`
  under `S` with the same vertex, one whose pullback along the count of gaps is naturally equivalent
  to that restriction, and `c` is a colimit cocone if and only if `h` is one.

The subsets that contain both end points are cofinal among all disc-like open subsets up to isotopy:
their inclusion in `P`, followed by any localization of `P` at the isotopy equivalences, is cofinal.
In the partially ordered set `P` itself they are cofinal among the subsets that lie in one of them,
which are all but `(-1, 1)`, `[-1, 1)` and `(-1, 1]`.  The count of gaps is a cofinal functor from
them to `Δᵒᵖ`.

Let `f` be a collar-gluing of a manifold `W`, and let `F` be a symmetric monoidal functor to `V` on
the finitary manifolds of dimension `n`.  The pieces `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]` and the
collar `W₀ × ℝ`, for `W₀ = f ⁻¹' {0}`, are assumed to be finitary, as `F` has no value on other
manifolds.  Then `U ↦ F(f ⁻¹' U)` is a functor `T` as above, a pair of modules over the `E₁`-algebra
`F(W₀ × ℝ)`, and `Claim T` holds for it: the relative tensor product of the modules
`F(f ⁻¹' [-1, 1))` and `F(f ⁻¹' (-1, 1])` over `F(W₀ × ℝ)` is the colimit of the `F(f ⁻¹' U)`.

Catalogue: qt-thm-w-std-bridge-2-38-adjoint-equivalence-alg-disk-homology-theory

First proved or stated (we believe): Ayala, Francis (2015), Factorization homology of topological manifolds.
See more: ayala-francis-factorization-homology p.18 ; lurie-ha p.576
Convention: no subset with both end points contains (-1, 1), so that these are cofinal only below such subsets, not in all of `P`, until isotopy equivalences are inverted, as `T` does. `V` need not have colimits. Manifolds are finitary, without tangential structure. `IsModulePair` lists sides from 1 to -1. -/
theorem colimit_discs_iff_isRelativeTensorProduct {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    [InfinityCat.IsSymmetricMonoidal q] :
    let J : Set ℝ := Set.Icc (-1) 1
    let P : SSet.{u + 1} := nerve (IntervalOp.Disc.{u} J)
    let ends : nerve BothEnds.{u}.FullSubcategory ⟶ P := nerveMap BothEnds.ι
    let Below : ObjectProperty (IntervalOp.Disc.{u} J) := fun U =>
      ∃ U', BothEnds U' ∧ Nonempty (U ⟶ U')
    let Claim : ∀ T : (IntervalOp.{u} J).1 ⟶ V, IsSymMonFunctor (IntervalOp J).2 q T → Prop :=
      fun T hT => (∃ E, IsAlgebraOf J q E T) ∧ ∀ E, IsAlgebraOf J q E T →
        (∀ X, (∃ c : P ⊗ Δ[1] ⟶ _, ι₀ ≫ c = valueDiagram hT ∧ IsColimitCocone c X) ↔
          IsRelativeTensorProduct q E X) ∧
        (∃ S, IsBarConstruction q E S) ∧
        ∀ S, IsBarConstruction q E S →
          AreEquivalentFunctors (ends ≫ valueDiagram hT) (gaps ≫ S) ∧
          ∀ (c : P ⊗ Δ[1] ⟶ _) X, ι₀ ≫ c = valueDiagram hT → ι₁ ≫ c = SSet.const X →
            (IsColimitCocone c X ↔ IsColimitCocone (ends ▷ Δ[1] ≫ c) X) ∧
            (∃ h, ι₀ ≫ h = S ∧ ι₁ ≫ h = SSet.const X ∧
              AreEquivalentFunctors (ends ▷ Δ[1] ≫ c) (gaps ▷ Δ[1] ≫ h)) ∧
            ∀ h, ι₀ ≫ h = S → ι₁ ≫ h = SSet.const X →
              AreEquivalentFunctors (ends ▷ Δ[1] ≫ c) (gaps ▷ Δ[1] ≫ h) →
                (IsColimitCocone c X ↔ IsColimitCocone h X)
    (∀ (D : SSet.{u + 1}) (L : P ⟶ D), InfinityCat.IsLocalization L (isotopyEquivalences J) →
      InfinityCat.IsCofinal (ends ≫ L)) ∧
    (∃ h : BothEnds.{u} ≤ Below, InfinityCat.IsCofinal (nerveMap (ObjectProperty.ιOfLE h))) ∧
    InfinityCat.IsCofinal gaps.{u} ∧
    (∀ T (hT : IsSymMonFunctor (IntervalOp J).2 q T), IntervalOp.IsLocallyConstant J T →
      Claim T hT) ∧
    ∀ (n : ℕ) (W : Type u) [TopologicalSpace W] (f : C(W, ℝ)), IsCollarGluing n f →
      IsGluedManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) → IsGluedManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
      IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) → ∃ R c R₀ c₀, IsPreimageFunctor n J f R c ∧
        IsPreimageFunctor n Set.univ (ContinuousMap.snd : C((f ⁻¹' {(0 : ℝ)}) × ℝ, ℝ)) R₀ c₀ ∧
        ∀ F : (GluedMfldOp.{u} n).1 ⟶ V, IsSymMonFunctor (GluedMfldOp n).2 q F →
          IsModulePair q (R₀ ≫ F) (R ≫ F) ∧
            ∃ hT : IsSymMonFunctor (IntervalOp J).2 q (R ≫ F), Claim (R ≫ F) hT :=
  sorry

end ComparisonTheorems.IntervalModules
