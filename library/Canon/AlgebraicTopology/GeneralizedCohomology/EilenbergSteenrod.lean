import Mathlib.Algebra.Category.ModuleCat.Basic
import Canon.AlgebraicTopology.GeneralizedCohomology.Theory


/-!
# The axioms of Eilenberg and Steenrod for ordinary cohomology

`TopPair.EilenbergSteenrodCohomology R`: contravariant functors from Mathlib's category of pairs
of spaces to `R`-modules in the degrees `q ≥ 0`, with connecting homomorphisms, subject to
exactness, homotopy invariance, excision and the dimension axiom.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Topology

namespace TopPair

/-- An ordinary cohomology theory with coefficients in a ring `R`, by the axioms of Eilenberg and
Steenrod: for every `q ≥ 0` a contravariant functor `H q` from the pairs of spaces to the
`R`-modules, and connecting homomorphisms `δ q i hi`, natural in the pair, from `H q` of the subspace
to `H (q + 1)` of the pair, such that the long sequence of every pair is exact and begins with an
injection, homotopic maps of pairs induce the same maps, the inclusion
`(X - U, A - U) → (X, A)` induces isomorphisms when the closure of `U` lies in the interior of
`A`, and `H q` of a point is zero for `q ≠ 0`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.32.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), Theorem 2.11.1; Sossinsky, Topology-2,
9.2; Miller, Lectures on Algebraic Topology
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.33.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), Theorem 2.11.1; Sossinsky, Topology-2,
9.2; Miller, Lectures on Algebraic Topology
Convention: pairs are Mathlib's `TopPair`: `(X, A)` is `TopPair.of i hi`, `i : A → X` the subspace embedding; a map of pairs is a continuous `f : X → Y` with its restriction `A → B` (so `f A ⊆ B`); `H^q(X)` is `H q` of `incl.obj X = (X, ∅)`. One universe. -/
structure EilenbergSteenrodCohomology (R : Type u) [Ring R] where
  /-- The functor `H q` from pairs of spaces to `R`-modules; `(H q).map f.op` is `f^*`. -/
  H : ℕ → TopPair.{u}ᵒᵖ ⥤ ModuleCat.{u} R
  /-- The connecting homomorphism from `H^q(A)` to `H^{q+1}(X, A)`, for an embedded subspace
  `i : A → X`. -/
  δ (q : ℕ) {A X : TopCat.{u}} (i : A ⟶ X) (hi : IsEmbedding i) :
    (H q).obj (op (incl.obj A)) ⟶ (H (q + 1)).obj (op (TopPair.of i hi))
  /-- For a map of pairs `(X, A) → (Y, B)`, that is a map `f : X → Y` with its restriction
  `g : A → B`, one has `δ ∘ g^* = f^* ∘ δ`. -/
  δ_naturality (q : ℕ) {A X B Y : TopCat.{u}} {i : A ⟶ X} {k : B ⟶ Y} (hi : IsEmbedding i)
    (hk : IsEmbedding k) (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ k = i ≫ f) :
    (H q).map (incl.map g).op ≫ δ q i hi =
      δ q k hk ≫
        (H (q + 1)).map (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of k hk) f g w).op
  /-- `j^* : H^0(X, A) → H^0(X)` is injective, for an embedded subspace `i : A → X`. -/
  exact_zero {A X : TopCat.{u}} (i : A ⟶ X) (hi : IsEmbedding i) :
    Function.Injective ((H 0).map (j (TopPair.of i hi)).op).hom
  /-- Exactness at `H^q(X)`. -/
  exact_left (q : ℕ) {A X : TopCat.{u}} (i : A ⟶ X) (hi : IsEmbedding i) :
    Function.Exact ((H q).map (j (TopPair.of i hi)).op).hom ((H q).map (incl.map i).op).hom
  /-- Exactness at `H^q(A)`. -/
  exact_mid (q : ℕ) {A X : TopCat.{u}} (i : A ⟶ X) (hi : IsEmbedding i) :
    Function.Exact ((H q).map (incl.map i).op).hom (δ q i hi).hom
  /-- Exactness at `H^{q+1}(X, A)`. -/
  exact_right (q : ℕ) {A X : TopCat.{u}} (i : A ⟶ X) (hi : IsEmbedding i) :
    Function.Exact (δ q i hi).hom ((H (q + 1)).map (j (TopPair.of i hi)).op).hom
  /-- Maps of pairs `f, g : (X, A) → (Y, B)` that are connected by a homotopy `F : I × X → Y`
  with `F(t, A) ⊆ B` for every `t` induce the same map. -/
  homotopy (q : ℕ) {A X B Y : TopCat.{u}} {i : A ⟶ X} {k : B ⟶ Y} {hi : IsEmbedding i}
    {hk : IsEmbedding k} {f g : TopPair.of i hi ⟶ TopPair.of k hk}
    (F : ContinuousMap.Homotopy (Hom.fst f).hom (Hom.fst g).hom) :
    (∀ (t : unitInterval) (a : A), F (t, i a) ∈ Set.range k) → (H q).map f.op = (H q).map g.op
  /-- The inclusion `(X - U, A - U) → (X, A)` induces an isomorphism when the closure of `U` lies
  in the interior of `A`. -/
  excision (q : ℕ) (X : TopCat.{u}) (A U : Set X) :
    closure U ⊆ interior A →
      IsIso ((H q).map (GeneralizedCohomologyTheory.excisionMap X A U).op)
  /-- `H^q` of a point vanishes for `q ≠ 0`. -/
  dimension (q : ℕ) : q ≠ 0 → IsZero ((H q).obj (op (incl.obj (TopCat.of PUnit.{u + 1}))))

end TopPair
