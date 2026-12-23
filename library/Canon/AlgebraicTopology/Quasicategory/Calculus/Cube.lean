import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf
import Mathlib.Data.Sign.Defs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace Finset

/-- `P≤i(S)`: the subsets of `S` with at most `i` elements, for an integer `i`.
See more: Lurie, Higher Algebra, Notation 6.1.1.1.
Catalogue: ht-not-poset-of-subsets-of-a-finite-set. -/
def subsetsLE.{v} (S : Type v) (i : ℤ) : Set (Finset S) := {U | (U.card : ℤ) ≤ i}

/-- `P>i(S)`: the subsets of `S` with more than `i` elements, for an integer `i`.
See more: Lurie, Higher Algebra, Notation 6.1.1.1.
Catalogue: ht-not-poset-of-subsets-of-a-finite-set. -/
def subsetsGT.{v} (S : Type v) (i : ℤ) : Set (Finset S) := {U | i < (U.card : ℤ)}

end Finset

namespace SSet

/-- The nerve `N(P(S))` of the poset of subsets of a finite set `S`: an `S`-cube in `X` is a map
`cubeOn S ⟶ X`.
See more: Lurie, Higher Algebra, Definition 6.1.1.2.
Catalogue: ht-def-n-cube-cubical-diagram. -/
abbrev cubeOn.{u, v} (S : Type v) [Finite S] : SSet.{max v u} := nerve (ULift.{u} (Finset S))

/-- `Cb^S_X = Fun(N(P(S)), X)`, the ∞-category of `S`-cubes in `X`.
See more: Lurie, Higher Algebra, Definition 6.1.1.2.
Catalogue: ht-def-n-cube-cubical-diagram. -/
abbrev cubeCategory.{u, v} (S : Type v) [Finite S] (X : SSet.{max v u}) : SSet.{max v u} :=
  (ihom (cubeOn.{u, v} S)).obj X

/-- The `T`-face of an `S`-cube `q` for the decomposition `S = T₋ ⊔ T ⊔ T₊` given by `d`: the
`T`-cube `T₀ ↦ q(T₋ ⊔ T₀)`.
See more: Lurie, Higher Algebra, Definition 6.1.1.12.
Catalogue: ht-def-face-of-a-cubical-diagram. -/
def cubeFace.{u, v} {S : Type v} [Fintype S] [DecidableEq S] (d : S → SignType)
    {X : SSet.{max v u}} (q : cubeOn.{u, v} S ⟶ X) : cubeOn.{u, v} {s // d s = .zero} ⟶ X :=
  nerveMap (Monotone.functor (f := fun U : ULift.{u} (Finset {s // d s = .zero}) ↦
    (⟨(Finset.univ.filter fun s ↦ d s = .neg) ∪ U.down.map (Function.Embedding.subtype _)⟩ :
      ULift.{u} (Finset S)))
    fun _ _ h ↦ Finset.union_subset_union subset_rfl (Finset.map_subset_map.2 h)) ≫ q

/-- An `S`-cube is *cartesian*: a limit diagram over the nonempty subsets, with cone point `∅`
(`X(∅) ≃ lim_{∅ ≠ S' ⊆ S} X(S')`).
See more: Lurie, Higher Algebra, Definition 6.1.1.2.
Catalogue: ht-def-cartesian-cube. -/
def IsCartesianCubeOn.{u, v} {S : Type v} [Finite S] {X : SSet.{max v u}}
    (q : cubeOn.{u, v} S ⟶ X) : Prop :=
  IsLimitOver q {U | U.down.Nonempty} ⟨∅⟩ fun U _ ↦ Finset.empty_subset U.down

/-- An `S`-cube is *strongly cocartesian*: a left Kan extension of its restriction to `P≤1(S)`,
i.e. each `X(T)` is the colimit of `X` over the subsets of `T` with at most one element.
See more: Lurie, Higher Algebra, Definition 6.1.1.2.
Catalogue: ht-def-strongly-cocartesian-cube. -/
def IsStronglyCocartesianCubeOn.{u, v} {S : Type v} [Finite S] {X : SSet.{max v u}}
    (q : cubeOn.{u, v} S ⟶ X) : Prop :=
  ∀ T, IsColimitOver q {U | U ≤ T ∧ U.down ∈ Finset.subsetsLE S 1} T fun _ h ↦ h.1

/-- `Exc_n(C, D)`: the full subcategory of `Fun(C, D)` on the `n`-excisive functors.
See more: Lurie, Higher Algebra, Definition 6.1.1.3.
Catalogue: ht-def-n-excisive-functor. -/
noncomputable def exc.{u} (n : ℕ) (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦ IsNExcisive n (homOfVertex F)

/-- The monomial functor `Q_m(X) = X^{⊗m}` of an ∞-category with tensor map `μ` and unit `e`:
`Q_0` is constant at `e`, `Q_1 = id`, `Q_{m+2}(X) = Q_{m+1}(X) ⊗ X`.
See more: Lurie, Higher Algebra, §6.1, unnumbered, prose preceding Definition 6.1.0.2.
See more: Lurie, Higher Algebra, §6.1, prose before Definition 6.1.0.2.
Catalogue: ht-con-monomial-functors-q-m-on-spectra. -/
noncomputable def monomialFunctor.{u} {C : SSet.{u}} (μ : C ⊗ C ⟶ C) (e : C _⦋0⦌) (m : ℕ) :
    C ⟶ C :=
  if m = 0 then const e else (fun Q ↦ lift Q (𝟙 C) ≫ μ)^[m - 1] (𝟙 C)

/-- `G : C ⟶ C` is *polynomial of degree `≤ n`*: it lies in every class of functors that contains
`Q_0, …, Q_n`, is closed under the translations `G ↦ Σ ∘ G`, `G ↦ Ω ∘ G`, and is closed under
small colimits in `Fun(C, C)` (the smallest such full subcategory). *Small* is `w`-small: the
index simplicial set `K` has `w`-small levels, as in `SSet.PreservesSmallColimits.{w}`.
See more: Lurie, Higher Algebra, Definition 6.1.0.2.
Catalogue: ht-def-polynomial-functor-goodwillie-calculus. -/
def IsPolynomialOfDegree.{w, u} {C : SSet.{u}} (μ : C ⊗ C ⟶ C) (e : C _⦋0⦌) (σ ω : C ⟶ C)
    (n : ℕ) (G : C ⟶ C) : Prop :=
  ∀ P : (C ⟶ C) → Prop, (∀ m ≤ n, P (monomialFunctor μ e m)) →
    (∀ F, P F → P (F ≫ σ) ∧ P (F ≫ ω)) →
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ (ihom C).obj C)
      (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c →
      (∀ k : K _⦋0⦌, P (homOfVertex (p.app _ k))) → P (homOfVertex (coconeApex c))) → P G

/-- `Poly_n(C, C)`: the full subcategory of `Fun(C, C)` on the functors polynomial of degree
`≤ n` (colimits indexed by `w`-small simplicial sets).
See more: Lurie, Higher Algebra, Definition 6.1.0.2.
Catalogue: ht-def-polynomial-functor-goodwillie-calculus. -/
noncomputable def poly.{w, u} {C : SSet.{u}} (μ : C ⊗ C ⟶ C) (e : C _⦋0⦌) (σ ω : C ⟶ C) (n : ℕ) :
    ((ihom C).obj C).Subcomplex :=
  fullSubcomplex _ fun G ↦ IsPolynomialOfDegree.{w} μ e σ ω n (homOfVertex G)

end SSet
