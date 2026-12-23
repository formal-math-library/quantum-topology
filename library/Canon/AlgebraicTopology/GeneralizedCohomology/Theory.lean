/-
Cohomology theories in the generalized sense, defined on pairs of spaces.
-/
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Category.TopPair

/-!
# Generalized cohomology theories

A generalized cohomology theory satisfies the Eilenberg–Steenrod axioms except possibly the
dimension axiom.  It assigns abelian groups `Aⁿ(R, Q)` to pairs, contravariantly and for every
integer `n`, and has a connecting homomorphism `δⁿ : Aⁿ(Q, P) ⟶ Aⁿ⁺¹(R, Q)` for each triple
`P ⊆ Q ⊆ R`.  The axioms are invariance under weak homotopy equivalences, exactness, excision
and additivity.

Pairs are objects of Mathlib's category `TopPair`, that is, embeddings between two spaces.  A
triple is thus given by embeddings `a : P ⟶ Q` and `b : Q ⟶ R`, and has three associated pairs:

* `(Q, P)`, which is `TopPair.of a`;
* `(R, Q)`, which is `TopPair.of b`;
* `(R, P)`, which is `TopPair.of (a ≫ b)`.

A single space `R` counts as the pair `(R, ∅)`, written `TopPair.incl.obj R`; such pairs arise
from triples in which `P` is empty.

## Main definitions

* `TopPair.GeneralizedCohomologyTheory`: the structure of a generalized cohomology theory.
* `TopPair.GeneralizedCohomologyTheory.excisionMap E S D`: the map of pairs from
  `(E − D, S − D)` to `(E, S)`.
* `TopPair.GeneralizedCohomologyTheory.tripleIncl₁ a b ha hb`: the map of pairs from `(Q, P)` to
  `(R, P)`.
* `TopPair.GeneralizedCohomologyTheory.tripleIncl₂ a b ha hb`: the map of pairs from `(R, P)` to
  `(R, Q)`.
-/

universe u

open CategoryTheory Topology Opposite

namespace TopPair.GeneralizedCohomologyTheory

/-- For subsets `S` and `D` of a space `E`, the inclusion of pairs `(E − D, S − D) ⟶ (E, S)`.
Here `E − D` is the subspace `Dᶜ` of `E`, and `S − D` is the preimage of `S` in it. -/
def excisionMap (E : TopCat.{u}) (S D : Set E) :
    ofSubset (X := TopCat.of ↥Dᶜ) (Subtype.val ⁻¹' S) ⟶
      ofSubset S :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun z => ⟨z.1.1, z.2⟩,
      continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _⟩)

variable {P Q R : TopCat.{u}} (a : P ⟶ Q) (b : Q ⟶ R)
  (ha : IsEmbedding a) (hb : IsEmbedding b)

/-- For a triple with embeddings `a : P ⟶ Q` and `b : Q ⟶ R`, the map of pairs
`(Q, P) ⟶ (R, P)` that is `b` on ambient spaces and the identity on the subspace `P`. -/
def tripleIncl₁ : TopPair.of a ha ⟶ TopPair.of (a ≫ b) (hb.comp ha) :=
  TopPair.ofHom b (𝟙 P)

/-- For a triple with embeddings `a : P ⟶ Q` and `b : Q ⟶ R`, the map of pairs
`(R, P) ⟶ (R, Q)` that is the identity on the ambient space `R` and `a` on subspaces. -/
def tripleIncl₂ : TopPair.of (a ≫ b) (hb.comp ha) ⟶ TopPair.of b hb :=
  TopPair.ofHom (𝟙 R) a

end TopPair.GeneralizedCohomologyTheory

namespace TopPair

open TopPair.GeneralizedCohomologyTheory (tripleIncl₁ tripleIncl₂ excisionMap) in
/-- A **generalized cohomology theory**, also called simply a cohomology theory.  The data are a
contravariant functor `Aⁿ` from pairs of spaces to abelian groups for each integer `n`, and a
connecting homomorphism `δⁿ : Aⁿ(Y, Z) ⟶ Aⁿ⁺¹(X, Y)` for each triple `Z ⊆ Y ⊆ X`, natural in the
triple.  Writing `Aⁿ(X)` for `Aⁿ(X, ∅)`, the following are required.

* *Weak equivalences*: if `f : X' ⟶ X` is a weak homotopy equivalence, then the induced map
  `Aⁿ(X) ⟶ Aⁿ(X')` is an isomorphism.
* *Exactness*: each triple gives a long exact sequence
  `⋯ ⟶ Aⁿ(X, Y) ⟶ Aⁿ(X, Z) ⟶ Aⁿ(Y, Z) ⟶ Aⁿ⁺¹(X, Y) ⟶ ⋯`, whose maps are those induced by the
  inclusions of pairs and the connecting homomorphisms.
* *Excision*: if `U ⊆ Y ⊆ X` and the interior of `Y` contains the closure of `U`, then
  restriction `Aⁿ(X, Y) ⟶ Aⁿ(X − U, Y − U)` is an isomorphism.
* *Additivity*: if `X` is the disjoint union of spaces `X_α`, then restriction to the summands
  identifies `Aⁿ(X)` with the product of the `Aⁿ(X_α)`.

Of the Eilenberg–Steenrod axioms only the dimension axiom is missing, so the groups of a point
may be arbitrary.

See more: lurie-elliptic-survey p.1
See more: lurie-elliptic-survey p.2
See more: lurie-elliptic-survey p.1
See more: lurie-elliptic-survey p.2
Convention: pairs are Mathlib's `TopPair`, embeddings of a space in a space, so a triple is a pair of composable embeddings `i : Z ⟶ Y`, `k : Y ⟶ X`; subspaces with their inclusions are the case that the source names; `Aⁿ(X)` is `Aⁿ` of `TopPair.incl.obj X`; groups lie in the universe of the spaces. -/
structure GeneralizedCohomologyTheory : Type (u + 1) where
  /-- The cohomology functor in degree `m`, contravariant on pairs and valued in abelian
  groups. -/
  A (m : ℤ) : TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}
  /-- The connecting homomorphism of a triple `P ⊆ Q ⊆ X`, from the degree `n` cohomology of
  `(Q, P)` to the degree `n + 1` cohomology of `(X, Q)`. -/
  δ (n : ℤ) {P Q X : TopCat.{u}} (i : P ⟶ Q) (b : Q ⟶ X)
    (ha : IsEmbedding i) (hb : IsEmbedding b) :
    (A n).obj (op (TopPair.of i ha)) ⟶
      (A (n + 1)).obj (op (TopPair.of b hb))
  /-- The connecting homomorphisms commute with every map of triples, here with components `s`,
  `t` and `v`. -/
  δ_naturality (m : ℤ) {P Q R P' Q' R' : TopCat.{u}}
    {i : P ⟶ Q} {k : Q ⟶ R} {i' : P' ⟶ Q'} {k' : Q' ⟶ R'}
    (ha : IsEmbedding i) (hb : IsEmbedding k)
    (ha' : IsEmbedding i') (hb' : IsEmbedding k')
    (s : P ⟶ P') (t : Q ⟶ Q') (v : R ⟶ R')
    (hst : s ≫ i' = i ≫ t) (htv : t ≫ k' = k ≫ v) :
    (A m).map
          (TopPair.ofHom (X := TopPair.of i ha) (Y := TopPair.of i' ha') t s hst).op ≫
        δ m i k ha hb =
      δ m i' k' ha' hb' ≫
        (A (m + 1)).map
          (TopPair.ofHom (X := TopPair.of k hb) (Y := TopPair.of k' hb') v t htv).op
  /-- A weak homotopy equivalence of spaces induces an isomorphism in each degree. -/
  weakEquiv (m : ℤ) {E F : TopCat.{u}} (g : E ⟶ F)
    (hg : g.hom.IsWeakHomotopyEquiv) :
    IsIso ((A m).map (incl.map g).op)
  /-- Exactness of the sequence of a triple `P ⊆ Q ⊆ R` at the cohomology of `(R, P)`. -/
  exact₁ (m : ℤ) {P Q R : TopCat.{u}} (a : P ⟶ Q) (b : Q ⟶ R)
    (ha : IsEmbedding a) (hb : IsEmbedding b) :
    Function.Exact
      ((A m).map (tripleIncl₂ a b ha hb).op).hom
      ((A m).map (tripleIncl₁ a b ha hb).op).hom
  /-- Exactness of the sequence of a triple `P ⊆ Q ⊆ R` at the cohomology of `(Q, P)`. -/
  exact₂ (m : ℤ) {P Q R : TopCat.{u}} (a : P ⟶ Q) (b : Q ⟶ R)
    (ha : IsEmbedding a) (hb : IsEmbedding b) :
    Function.Exact
      ((A m).map (tripleIncl₁ a b ha hb).op).hom
      (δ m a b ha hb).hom
  /-- Exactness of the sequence of a triple `P ⊆ Q ⊆ R` at the cohomology of `(R, Q)`, in degree
  `m + 1`. -/
  exact₃ (m : ℤ) {P Q R : TopCat.{u}} (a : P ⟶ Q) (b : Q ⟶ R)
    (ha : IsEmbedding a) (hb : IsEmbedding b) :
    Function.Exact
      (δ m a b ha hb).hom
      ((A (m + 1)).map (tripleIncl₂ a b ha hb).op).hom
  /-- The cohomology of the pair `(E, S)` is unchanged when a set `D` with closure interior to
  `S` is cut out. -/
  excision (m : ℤ) (E : TopCat.{u}) (S D : Set E)
    (hD : D ⊆ S) (hcl : closure D ⊆ interior S) :
    IsIso ((A m).map (excisionMap E S D).op)
  /-- Restriction to the summands identifies the cohomology of a disjoint union with the product
  of their cohomologies. -/
  additive (m : ℤ) (I : Type u) (F : I → TopCat.{u}) :
    Function.Bijective
      fun (x : (A m).obj (op (incl.obj (TopCat.of (Σ s, F s))))) s =>
        ((A m).map (incl.map (TopCat.sigmaι.{u, u} F s)).op).hom x

end TopPair
