/-
The solvable filtration of the knot concordance group: statements.
-/
import Canon.GroupTheory.Metabolizer
import Canon.Knot.AlgebraicallySlice
import Canon.Knot.CassonGordonTau
import Canon.Manifold3.LinkingPairing
import Canon.Knot.Concordance
import Canon.Knot.ConcordanceGroup
import Canon.GroupTheory.PolyTorsionFreeAbelian
import Canon.DehnSurgery.Knot
import Canon.Knot.Solvable
import Canon.Knot.Solvable.Statements.HalfSolution
import Canon.Knot.Solvable.Statements.LevineHomomorphism
import Canon.Knot.Solvable.TopologicalConcordanceGroup
import Canon.Knot.TameLink
import Canon.TopManifold.FlatDisc
import Canon.TopManifold.RhoInvariant
import Canon.Topology.Knot.Concordance.Topological
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# The solvable filtration of the knot concordance group

Statements of the theorems of Cochran, Orr and Teichner, and of Cochran, Harvey and Leidy, on the
filtration of the knot concordance group by solvability.  The level is counted in halves: the
subgroup of the classes of the `(m/2)`-solvable knots is the `m`-th one, so that the even indices
give `F_(n)` and the odd ones `F_(n.5)`.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory AlgebraicTopology

namespace Knot

/-- **The solvable filtration.**  Solvability of each level, integral or half-integral, is
preserved by concordance; the connected sum makes the concordance classes an abelian group, in
which the classes of the `(m/2)`-solvable knots form a subgroup `F m` for every `m`; and these
subgroups are nested, the next one contained in the one before.

Catalogue: qt-thm-w-the-n-solvable-filtration-of-the-knot-concordanc
First proved or stated (we believe): Cochran, Orr, Teichner (2003; preprint 1999), Knot concordance, Whitney towers and L^2-signatures. -/
theorem exists_solvable_filtration :
    (∀ (m : ℕ) (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsSolvable m K → Concordant K J → IsSolvable m J) ∧
    ∃ (G : Type) (_ : AddCommGroup G) (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c ∧ ∃ F : ℕ → AddSubgroup G,
      (∀ m, (F m : Set G) = c '' {K | IsSolvable m K}) ∧
        ∀ m, F (m + 1) ≤ F m := sorry

/-- **Half-solvable knots.**  A knot is `(0.5)`-solvable exactly when it is algebraically slice,
that is, has a metabolic Seifert form.  Here a `(0.5)`-solution is given by classes in the second
homology of its infinite cyclic cover on which the equivariant intersection form vanishes, with
duals; the solutions of level one half in the solvable filtration give the same knots.
Thus `(0.5)`-solvability depends only on the class of the knot up to topological, locally flat
concordance.  Levine's homomorphism, on the smooth concordance group `G`, comes from a homomorphism
`ψ` on the topological concordance group `C`, and the classes of the `(0.5)`-solvable knots, which
are those of the algebraically slice knots, form the kernel of `ψ`.

Catalogue: qt-thm-w-half-solvable-knots-are-precisely-the-algebraica
Convention: concordance is topological and locally flat; knots are smooth, as every tame knot is isotopic to a smooth one.
First proved or stated (we believe): Levine (1969), Knot cobordism groups in codimension two [basis of folklore equivalence]; Cappell, Shaneson (1974), The codimension two placement problem and homology equivalent manifolds [basis of folklore equivalence]; Cochran, Orr, Teichner (2003), Knot concordance, Whitney towers and L^2-signatures [(0.5)-solvability formulation; preprint 1999]. -/
theorem isSolvable_one_iff_isAlgebraicallySlice :
    (∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (MixedLemmas.IsHalfSolvable K ↔ IsAlgebraicallySlice K) ∧
        (IsSolvable 1 K ↔ IsAlgebraicallySlice K)) ∧
    (∀ (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (k j : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i t, k (i, Circle.exp t) = K i t) → (∀ i t, j (i, Circle.exp t) = J i t) →
        TopologicallyConcordant k j →
          (MixedLemmas.IsHalfSolvable K ↔ MixedLemmas.IsHalfSolvable J)) ∧
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G)
      (φ : G →+ AlgebraicConcordanceGroup)
      (C : Type) (_ : AddCommGroup C)
      (d : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → C)
      (ψ : C →+ AlgebraicConcordanceGroup),
      MixedLemmas.IsLevineHomomorphism c φ ∧ IsTopologicalConcordanceGroup C d ∧
        (∀ K, ψ (d K) = φ (c K)) ∧
        (ψ.ker : Set C) = d '' {K | MixedLemmas.IsHalfSolvable K} ∧
        ∀ K, IsAlgebraicallySlice K ↔ d K ∈ ψ.ker :=
  sorry

/-- **Infinite rank of the quotients of the filtration.**  For every `n` the classes of the
`(n)`-solvable and of the `(n.5)`-solvable knots form subgroups `F` and `F'` of the concordance
group with `F' ≤ F`, solvability depending only on the concordance class, and the abelian group
`F / F'` has infinite rank: some sequence of `(n)`-solvable knots is linearly independent modulo
`F'`, so spans a free abelian subgroup of countably infinite rank of the quotient.  The knots that
bound flat discs in the 4-ball have their classes in `F'`, so `F / F'` is also the quotient of the
filtration of the topological concordance group.

Catalogue: qt-thm-w-infinite-rank-of-the-quotients-f-n-f-n-5-in-the
Convention: `G` is the smooth concordance group; the source's topological one is its quotient by the classes of the knots that bound flat discs, which lie in `F'`, so `F / F'` is the same group.
First proved or stated (we believe): Cochran, Harvey, Leidy (2009; preprint 2007), Knot concordance and higher-order Blanchfield duality [infinite rank for all n]; Cochran, Orr, Teichner (2003; preprint 1999), Knot concordance, Whitney towers and L^2-signatures [basic properties of the filtration]. -/
theorem exists_solvable_quotient_infinite_rank (n : ℕ) :
    (∀ (m : ℕ) (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      m = 2 * n ∨ m = 2 * n + 1 → Concordant K J → (IsSolvable m K ↔ IsSolvable m J)) ∧
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c ∧ ∃ F F' : AddSubgroup G,
      (F : Set G) = c '' {K | IsSolvable (2 * n) K} ∧
      (F' : Set G) = c '' {K | IsSolvable (2 * n + 1) K} ∧
      (∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (B : Type) [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
        (b : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → B),
        TopManifold.IsFlatDiscEmbedding e →
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ∃ p, p.2 = 0 ∧ (b (e p) : EuclideanSpace ℝ (Fin 4)) = x} = K.carrier → c K ∈ F') ∧
      F' ≤ F ∧ Cardinal.aleph0 ≤ Module.rank ℤ (F ⧸ F'.addSubgroupOf F) ∧
      ∃ e : (ℕ →₀ ℤ) →+ F ⧸ F'.addSubgroupOf F, Function.Injective e := sorry

/-- **Rho invariants of `(n.5)`-solvable knots vanish.**  Let `L` be an oriented tame knot.  It
is ambient isotopic, orientation included, to a smooth knot, and for every such smooth model `K`
of it: let `W`, a compact spin 4-manifold, be an `(n.5)`-solution of the knot, with boundary `M`
the zero surgery on `K`, let `Γ` be a PTFA group with `Γ^(n+1) = 1` and let `φ : π₁(M) → Γ` extend over `π₁(W)`.  Then the
rho invariant `ρ(M, φ)` is defined, for either orientation of `M`, and it is zero.

Catalogue: qt-thm-w-vanishing-of-von-neumann-rho-invariants-for-n-5
Convention: a tame knot enters through every smooth knot ambient isotopic to it, one of which is asserted to exist, as the zero surgery is formed from a smooth tube.
First proved or stated (we believe): Cochran, Orr, Teichner (2003; preprint 1999), Knot concordance, Whitney towers and L^2-signatures. -/
theorem isRhoInvariant_eq_zero_of_isSolution (n : ℕ)
    (L : Fin 1 → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : IsTameLink L) :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      OrientedLinkAmbientIsotopic K.toFun L) ∧
    ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      OrientedLinkAmbientIsotopic K.toFun L → ∀ (T : Tube K)
      (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M], DehnSurgery.IsKnotFilling T 0 1 M →
      ∀ (W : Type) [TopologicalSpace W] [CompactSpace W] (i : C(M, W)),
        TopManifold.IsSolution (2 * n + 1) i →
      ∀ (Γ : Type) [Group Γ], Group.IsPolyTorsionFreeAbelian Γ → derivedSeries Γ (n + 1) = ⊥ →
      ∀ (x : M) (φ : FundamentalGroup M x →* Γ),
      (∃ ψ : FundamentalGroup W (i x) →* Γ, φ = ψ.comp (FundamentalGroup.map i x)) →
      ∀ o : Manifold.Orientation (𝓡 3) M,
        (∃ ρ : ℝ, TopManifold.IsRhoInvariant o φ ρ) ∧
          ∀ ρ : ℝ, TopManifold.IsRhoInvariant o φ ρ → ρ = 0 := sorry

/-- **Casson–Gordon invariants of `(1.5)`-solvable knots vanish.**  Let `L` be an oriented tame
knot.  It is ambient isotopic, orientation included, to a smooth knot, and for every such smooth
model `K` of it: if the class of `K` up to topological, locally flat concordance contains a
`(1.5)`-solvable knot and `q` is a prime power, then the `q`-fold cyclic cover `M` of the 3-sphere
branched along `K` exists, and on every model of it the first homology is finite, with a
nonsingular linking pairing that has a metaboliser `P` such that `τ(K, χ) = 0` for every
character `χ` of prime power order that vanishes on `P`.

Catalogue: qt-thm-w-knots-in-the-1-5-solvable-stratum-have-vanishing
Convention: tame knots enter through all smooth knots isotopic to them, one asserted to exist, likewise the solvable knot, losing nothing; concordance is topological, locally flat; models of the branched cover are smooth; the finite first homology is its own torsion group, carrying the linking pairing.
First proved or stated (we believe): Cochran, Orr, Teichner (2003; preprint 1999), Knot concordance, Whitney towers and L^2-signatures. -/
theorem exists_isMetabolizer_hasZeroCassonGordonTau
    (L : Fin 1 → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : IsTameLink L) :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      OrientedLinkAmbientIsotopic K.toFun L) ∧
    ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      OrientedLinkAmbientIsotopic K.toFun L →
      (∃ (J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (j k : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ i t, j (i, Circle.exp t) = J i t) ∧ (∀ i t, k (i, Circle.exp t) = K i t) ∧
          TopologicallyConcordant j k ∧ IsSolvable 3 J) →
      ∀ q : ℕ, IsPrimePow q →
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p) ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p →
        Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ∧
        ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
          Manifold3.IsLinkingPairing o l ∧ Function.Bijective l ∧
          ∃ P, AddMonoidHom.IsMetabolizer l P ∧
            ∀ s : ℕ, IsPrimePow s → ∀ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod s,
              (∀ x ∈ P, χ x.1 = 0) → HasZeroCassonGordonTau K o p χ := sorry

end Knot
