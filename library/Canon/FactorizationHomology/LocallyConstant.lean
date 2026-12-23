/-
Factorization algebras and locally constant factorization algebras.
-/
import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.QuantisationTheory.FactorizationManifolds
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Locally constant factorization algebras

A factorization algebra on a space `X` with values in a symmetric monoidal ∞-category is an
algebra over the operad of open subsets of `X` that is multiplicative and has Weiss codescent.
On a topological manifold of dimension `n` it is locally constant when it inverts the inclusions
of disks, that is of open subsets each homeomorphic to `ℝⁿ`.

## Main definitions

* `FactorizationHomology.IsFactorizationAlgebra`: factorization algebras.
* `FactorizationHomology.IsLocallyConstantFactorizationAlgebra`: the locally constant ones.
* `FactorizationHomology.locallyConstantFactorizationAlgebras`: their ∞-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat

namespace FactorizationHomology

variable {X : Type u} [TopologicalSpace X]

/-- A map `A` from the ∞-operad of open subsets of `X` to a symmetric monoidal ∞-category `C`
is a *factorization algebra* on `X` with values in `C` if:

* `A` is a map of ∞-operads: it assigns an object `A(U)` to each open `U` and coherent maps
  `A(U_1) ⊗ ⋯ ⊗ A(U_k) → A(V)` to pairwise disjoint opens `U_i` in `V`;
* multiplicativity: for pairwise disjoint opens the map `⊗ A(U_i) → A(⨆ U_i)` is an
  equivalence, that is its edge is coCartesian; for the empty family `A(∅)` is the unit;
* Weiss codescent: for every family `S` of opens in `U` such that each finite subset of `U` lies
  in a member, `A(U)` is the colimit of `A(W)` over the opens `W` contained in members of `S`.

See more: brochier-jordan-snyder-dualizability p.30
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, 6.1)
Convention: codescent for a family is taken over the sieve that it generates, which for a family closed under finite intersections has the same colimit as the family. -/
def IsFactorizationAlgebra (C : SymmetricMonoidalInfinityCategory.{u})
    (A : nerve (OpenFam X) ⟶ C.total) : Prop :=
  IsOperadMap (OpenFam.proj X) C.proj A ∧
  (∀ (U : OpenFam X) (hU : Pairwise fun a a' => Disjoint (U.mem a : Set X) (U.mem a')),
    IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ (U.toUnion hU)))) ∧
  ∀ (U : Opens X) (S : Set (Opens X)) (hS : ∀ W ∈ S, W ≤ U),
    (∀ t : Finset X, (t : Set X) ⊆ U → ∃ W ∈ S, (t : Set X) ⊆ W) →
    ∃ (h : nerve (OpenFam.Sieve S) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u}))
      (c : (underlying C.proj : SSet.{u}) _⦋0⦌),
      h ≫ (underlying C.proj).ι = nerveHomotopy (OpenFam.toTop hS) ≫ A ∧
        c.1 = A.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧
        IsColimitCocone h c

/-- Let `X` be a topological manifold of dimension `n`: a second countable Hausdorff space
locally homeomorphic to `ℝⁿ`.  A disk in `X` is an open subset homeomorphic to `ℝⁿ`.  A
factorization algebra `A` on `X` is *locally constant* if for all disks `U ≤ W` the map
`A(U) → A(W)` is an equivalence.

See more: brochier-jordan-snyder-dualizability p.30
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, 6.4; Lurie, Higher Algebra, 5.4.5)
Convention: the dimension is that of the manifold `X`, which is a hypothesis, so the notion is not defined for another number or for a space that is no manifold; local constancy is asked of inclusions of disks, as in Lurie, and not of every inclusion that is a retract. -/
def IsLocallyConstantFactorizationAlgebra (n : ℕ)
    [Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
    (C : SymmetricMonoidalInfinityCategory.{u})
    (A : nerve (OpenFam X) ⟶ C.total) : Prop :=
  IsFactorizationAlgebra C A ∧
    ∀ (U W : Opens X) (hUW : U ≤ W), Nonempty (U ≃ₜ (Fin n → ℝ)) →
      Nonempty (W ≃ₜ (Fin n → ℝ)) →
      IsInvertibleEdge
        (Edge.mk' (A.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE hUW)))))

variable (X) in
/-- For a topological manifold `X` of dimension `n`, the ∞-category `FA^lc_X(C)` of locally
constant factorization algebras on `X` with values in `C`: the full subcategory of the algebras
over the ∞-operad of open subsets of `X` in `C` spanned by them.

See more: brochier-jordan-snyder-dualizability p.30
Convention: a full simplicial subset of the simplicial set of maps over `N(Fin_*)`, so that its morphisms are the natural transformations over `N(Fin_*)`. -/
noncomputable def locallyConstantFactorizationAlgebras (n : ℕ)
    [Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
    (C : SymmetricMonoidalInfinityCategory.{u}) :
    ((ihom (nerve (OpenFam X))).obj C.total).Subcomplex :=
  operadAlgebras (OpenFam.proj X) C.proj ⊓
    fullSubcomplex ((ihom (nerve (OpenFam X))).obj C.total)
      {x | IsLocallyConstantFactorizationAlgebra n C ((homVertexEquiv _ C.total).symm x)}

end FactorizationHomology
