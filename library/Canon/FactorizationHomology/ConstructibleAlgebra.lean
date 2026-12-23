/-
Constructible factorization algebras on stratified spaces.
-/
import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Topology.Stratified.Filtered

/-!
# Constructible factorization algebras

The open subsets of a space `X` are the colours of an operad: an operation from `U_1, …, U_k`
to `V` exists, and is then unique, when the `U_i` are pairwise disjoint and contained in `V`.
A factorization algebra on `X` with values in a symmetric monoidal ∞-category is an algebra
over this operad that takes disjoint unions to tensor products and has Weiss codescent.  It is
constructible when the inclusions of basic neighbourhoods centred at points of one stratum go
to equivalences.

## Main definitions

* `FactorizationHomology.IsConstructibleFactorizationAlgebra`: constructible factorization
  algebras on a stratified space.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat

namespace FactorizationHomology

/-- A map `A` from the ∞-operad of open subsets of `X` to a symmetric monoidal ∞-category `C`
is a *constructible factorization algebra* on the space `X` stratified by `s`, with strata of
dimensions less than `m`, if:

* `X` with `s` is a stratified space, with closed filtration `{x | s x ≤ p}`, strata of
  dimension `p` and conical basic neighbourhoods;
* `A` is a map of ∞-operads, so that it assigns an object `A(U)` to each open `U` and
  compatible structure maps `⊗ A(U_i) → A(V)` to disjoint opens `U_i` in `V`;
* for pairwise disjoint opens the map `⊗ A(U_i) → A(⨆ U_i)` is an equivalence: its edge is
  coCartesian; the empty family gives the unit;
* Weiss codescent: for every family `S` of opens in `U` such that each finite subset of `U`
  lies in a member, `A(U)` is the colimit in `C` of `A(W)` over the opens `W` contained in
  members of `S`;
* for basic neighbourhoods `U ≤ W` centred at points of one stratum, the edge `A(U) → A(W)` is
  an equivalence.

See more: ayala-francis-primer p.18
See more: ayala-francis-primer p.18
Convention: an ∞-category is a quasicategory; a stratum is `{x | s x = p}`; local constancy along a stratum is read on basic neighbourhoods; codescent for a cover is taken over the sieve it generates. -/
def IsConstructibleFactorizationAlgebra {X : Type u} [TopologicalSpace X] (m : ℕ) (s : X → ℕ)
    (C : SymmetricMonoidalInfinityCategory.{u}) (A : nerve (OpenFam X) ⟶ C.total) : Prop :=
  Topology.IsFilteredStratification m X s ∧
  IsOperadMap (OpenFam.proj X) C.proj A ∧
  (∀ (U : OpenFam X) (hU : Pairwise fun a a' => Disjoint (U.mem a : Set X) (U.mem a')),
    IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ (U.toUnion hU)))) ∧
  (∀ (U : Opens X) (S : Set (Opens X)) (hS : ∀ W ∈ S, W ≤ U),
    (∀ t : Finset X, (t : Set X) ⊆ U → ∃ W ∈ S, (t : Set X) ⊆ W) →
    ∃ (h : nerve (OpenFam.Sieve S) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u}))
      (c : (underlying C.proj : SSet.{u}) _⦋0⦌),
      h ≫ (underlying C.proj).ι = nerveHomotopy (OpenFam.toTop hS) ≫ A ∧
        c.1 = A.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧
        IsColimitCocone h c) ∧
  ∀ (x y : X) (U W : Opens X) (hUW : U ≤ W), s x = s y →
    Topology.IsStratifiedBasicNbhd m s U x → Topology.IsStratifiedBasicNbhd m s W y →
    IsInvertibleEdge
      (Edge.mk' (A.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE hUW)))))

end FactorizationHomology
