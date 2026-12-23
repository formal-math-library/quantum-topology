/-
Generalized cohomology in terms of pairs of spaces, with cup products only on absolute classes.
-/
import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Cohomology theories described by pairs

The general notion of a cohomology theory is `TopPair.GeneralizedCohomologyTheory`, which carries
connecting homomorphisms and exact sequences for all triples of spaces. Where only pairs matter, a
lighter description suffices, and this file provides it. The structure `CohomologyTheory` records
the connecting homomorphisms of pairs and takes homotopy invariance as a separate axiom; the
version for triples is recovered by `TopPair.GeneralizedCohomologyTheory.ofCohomologyTheory`.
In the same spirit, `MultiplicativeCohomologyTheory` has products of absolute classes only, with
the law that ties them to the connecting homomorphisms, while the relative products belong to
`TopPair.MultiplicativeCohomologyTheory`.

The absolute group `Eⁿ(X)` of a theory `E` is obtained by evaluating `E.A n` on `(X, ∅)`; in Lean
it reads `(incl.op ⋙ E.A n).obj (op X)`.

## Main definitions

* `CohomologyTheory`: contravariant functors on pairs, with a long exact sequence for each pair.
* `OrdinaryCohomologyTheory G`: a theory for which a point has group `G` in degree `0` and trivial
  groups elsewhere.
* `MultiplicativeCohomologyTheory`: a theory with natural graded-commutative ring structures on
  the absolute groups, compatible with the connecting homomorphisms.
* `MultiplicativeCohomologyTheory.IsEven` and `MultiplicativeCohomologyTheory.IsPeriodic`: two
  hypotheses on coefficients that occur in the study of complex oriented theories.
* `StableOperation E F n`: degree-`n` natural transformations compatible with the connecting
  homomorphisms.
-/

universe u

open CategoryTheory Opposite
open TopPair Topology

namespace TopCat

/-- `g` is a weak homotopy equivalence: it is bijective on path components and, for every choice of
base point, an isomorphism on each higher homotopy group. -/
abbrev IsWeakHomotopyEquivalence {Z W : TopCat.{u}} (g : Z ⟶ W) : Prop :=
  g.hom.IsWeakHomotopyEquiv

end TopCat

/-- A cohomology theory described by its values on pairs. It consists of contravariant groups
`Aⁿ(X, K)` for all integers `n`, together with homomorphisms `δ : Aⁿ(K) ⟶ Aⁿ⁺¹(X, K)` that fit into
an exact sequence for each pair. The axioms are invariance under homotopies and under weak
equivalences of spaces, excision, and the product formula for disjoint unions. Nothing is required
of the groups of a point.

Convention: pairs are Mathlib's `TopPair`s, embeddings `Y ↪ X`, with maps of pairs; the axioms in Eilenberg–Steenrod's equivalent form for pairs; the connecting map of `Z ⊆ Y ⊆ X` is `Aⁿ(Y, Z) ⟶ Aⁿ(Y)` then `δ` of `(X, Y)`, by which `GeneralizedCohomologyTheory.ofCohomologyTheory` serves triples. -/
structure CohomologyTheory where
  /-- The cohomology functor in each degree, contravariant on pairs. -/
  A (m : ℤ) : TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}
  /-- The natural coboundary, from classes on the subspace to relative classes one degree up. -/
  δ : ∀ n : ℤ,
    proj₂.op ⋙ incl.op ⋙ A n ⟶ A (n + 1)
  /-- The homomorphism induced by a map of pairs depends only on its homotopy class. -/
  homotopy (m : ℤ) {Q R : TopPair.{u}} {g₀ g₁ : Q ⟶ R} (hg : TopPair.Homotopic g₀ g₁) :
    (A m).map g₀.op = (A m).map g₁.op
  /-- A class on the total space restricts to zero on the subspace exactly when it comes from a
  relative class. -/
  exact_left : ∀ (m : ℤ) (Q : TopPair.{u}),
    Function.Exact
      ((A m).map (j Q).op).hom
      ((A m).map (incl.map Q.map).op).hom
  /-- A class on the subspace has zero coboundary exactly when it extends to the total space. -/
  exact_mid : ∀ (m : ℤ) (Q : TopPair.{u}),
    Function.Exact
      ((A m).map (incl.map Q.map).op).hom
      ((δ m).app (op Q)).hom
  /-- A relative class vanishes on the total space exactly when it is a coboundary. -/
  exact_right : ∀ (m : ℤ) (Q : TopPair.{u}),
    Function.Exact
      ((δ m).app (op Q)).hom
      ((A (m + 1)).map (j Q).op).hom
  /-- Absolute groups do not distinguish weakly equivalent spaces. -/
  weakEquiv (m : ℤ) {Z W : TopCat.{u}} (g : Z ⟶ W) (hg : TopCat.IsWeakHomotopyEquivalence g) :
    IsIso ((A m).map (incl.map g).op)
  /-- Excision: one may cut out `V` from a pair when the interior of the subspace contains the
  closure of `V`. -/
  excision (m : ℤ) (Z : TopCat.{u}) (S V : Set Z) (hV : closure V ⊆ interior S) :
    IsIso ((A m).map (GeneralizedCohomologyTheory.excisionMap Z S V).op)
  /-- A class on a disjoint union amounts to a family of classes, one on each summand. -/
  additive (m : ℤ) (I : Type u) (Z : I → TopCat.{u}) :
    Function.Bijective fun c : (A m).obj (op (incl.obj (TopCat.of (Σ k, Z k)))) =>
      fun k => ((A m).map (incl.map (TopCat.sigmaι.{u, u} Z k)).op).hom c

/-- Ordinary cohomology with coefficients in `G`: a cohomology theory subject to the dimension
axiom, so that a point has cohomology `G` in degree `0` and none in the remaining degrees. -/
structure OrdinaryCohomologyTheory (G : Type u) [AddCommGroup G]
    extends CohomologyTheory.{u} where
  /-- The identification of the degree-zero group of a point with `G`. -/
  coeffEquiv :
    (incl.op ⋙ A 0).obj (op <| TopCat.of PUnit.{u + 1}) ≃+ G
  /-- In nonzero degrees a point has trivial cohomology. -/
  subsingleton_coeff (m : ℤ) (hm : m ≠ 0) :
    Subsingleton ((incl.op ⋙ A m).obj (op (TopCat.of PUnit)))

/-- A cohomology theory whose absolute groups form, for each space, a graded ring that is
associative, unital and commutative up to the sign of Koszul, with induced maps ring
homomorphisms. The products are compatible with the connecting homomorphisms,
`δ(x · i*(y)) = δ(x) · y`: as relative classes are not multiplied here, some class of the pair is
asked to pull back and to restrict as the product `δ(x) · y` would.

See more: lurie-elliptic-survey p.2
Convention: no product of relative classes is part of the data, as none is named there; `TopPair.MultiplicativeCohomologyTheory` has them, with their law for `δ`, and restricts to this notion. -/
structure MultiplicativeCohomologyTheory
    extends CohomologyTheory.{u} where
  /-- Multiplication of absolute classes, additive in each factor. The target degree is free, with
  a proof that it equals the sum. -/
  mul (X : TopCat.{u}) {a q r : ℤ} (e : a + q = r) :
    (incl.op ⋙ A a).obj (op X) →+ (incl.op ⋙ A q).obj (op X) →+ (incl.op ⋙ A r).obj (op X)
  /-- The multiplicative identity, in degree zero. -/
  one (X : TopCat.{u}) :
    (incl.op ⋙ A 0).obj (op X)
  /-- Multiplying by the identity from the left has no effect. -/
  one_mul (Z : TopCat.{u}) {a : ℤ} (e : 0 + a = a) (x) : mul Z e (one Z) x = x
  /-- Multiplying by the identity from the right has no effect. -/
  mul_one (Z : TopCat.{u}) {a : ℤ} (e : a + 0 = a) (x) : mul Z e x (one Z) = x
  /-- Triple products do not depend on the bracketing. -/
  mul_assoc (Z : TopCat.{u}) {a b c ab bc d : ℤ} (e₁ : a + b = ab) (e₂ : ab + c = d)
    (e₃ : b + c = bc) (e₄ : a + bc = d) (x y z) :
    mul Z e₂ (mul Z e₁ x y) z = mul Z e₄ x (mul Z e₃ y z)
  /-- Exchanging factors of degrees `a` and `b` introduces the sign `(-1)^(ab)`. -/
  mul_comm (Z : TopCat.{u}) {a b c : ℤ} (e : a + b = c) (e' : b + a = c) (x y) :
    mul Z e x y = ((a * b).negOnePow : ℤ) • mul Z e' y x
  /-- Pulling back a product gives the product of the pullbacks. -/
  map_mul {Z W : TopCat.{u}} (f : Z ⟶ W) {a b c : ℤ} (h : a + b = c) (x y) :
    ((incl.op ⋙ A c).map f.op).hom (mul W h x y) =
      mul Z h (((incl.op ⋙ A a).map f.op).hom x) (((incl.op ⋙ A b).map f.op).hom y)
  /-- The identity class pulls back to the identity class. -/
  map_one {Z W : TopCat.{u}} (g : Z ⟶ W) : ((incl.op ⋙ A 0).map g.op).hom (one W) = one Z
  /-- Compatibility with the connecting homomorphisms, `δ(x · i*(y)) = δ(x) · y`: if a map of pairs
  `P ⟶ Q` pulls the class `z` of `Q` back to `δ(x)`, then `Q` has a class `w`, the product `z · y`,
  that it pulls back to `δ(x · i*(y))` and whose restriction to the space of `Q` is the product of
  the restriction of `z` and `y`. The default proof takes `w = 0`, for theories without classes. -/
  δ_mul {P Q : TopPair.{u}} (f : P ⟶ Q) {n m k : ℤ} (h : n + m = k) (h' : n + 1 + m = k + 1)
    (x : (incl.op ⋙ A n).obj (op P.snd)) (y : (incl.op ⋙ A m).obj (op Q.fst))
    (z : (A (n + 1)).obj (op Q)) :
    ((A (n + 1)).map f.op).hom z = ((δ n).app (op P)).hom x →
      ∃ w : (A (k + 1)).obj (op Q),
        ((A (k + 1)).map f.op).hom w = ((δ k).app (op P)).hom
          (mul P.snd h x (((incl.op ⋙ A m).map (P.map ≫ Hom.fst f).op).hom y)) ∧
        ((A (k + 1)).map (j Q).op).hom w = mul Q.fst h' (((A (n + 1)).map (j Q).op).hom z) y := by
    intros; exact ⟨0, rfl, rfl⟩

namespace MultiplicativeCohomologyTheory

/-- `T` is *even* when a point has no cohomology in odd degrees. -/
def IsEven (T : MultiplicativeCohomologyTheory.{u}) : Prop :=
  ∀ m : ℤ, Odd m → Subsingleton ((incl.op ⋙ T.A m).obj (op (TopCat.of PUnit)))

/-- `T` is *periodic* when its coefficient ring has an invertible element of degree `-2`: there is
a class of degree `2` whose products with it, in both orders, are the identity. -/
def IsPeriodic (T : MultiplicativeCohomologyTheory.{u}) : Prop :=
  ∃ (x : (incl.op ⋙ T.A (-2)).obj (op (TopCat.of PUnit)))
    (y : (incl.op ⋙ T.A 2).obj (op (TopCat.of PUnit))),
    T.mul _ (show (-2 : ℤ) + 2 = 0 by norm_num) x y = T.one _ ∧
      T.mul _ (show (2 : ℤ) + -2 = 0 by norm_num) y x = T.one _

end MultiplicativeCohomologyTheory

/-- A stable operation `E → F` of degree `n`. It assigns to each pair `Q` and each degree `a` a
function `Eᵃ(Q) → Fᵃ⁺ⁿ(Q)`, natural in `Q` and strictly commuting with the connecting homomorphisms
(no sign is inserted). The functions are not assumed to be additive. -/
structure StableOperation (E F : CohomologyTheory.{u})
    (n : ℤ) where
  /-- The underlying functions; `h` identifies the degree `r` of the values as `p + n`. -/
  φ (p r : ℤ) (h : p + n = r) (P : TopPair.{u}) :
    (E.A p).obj (op P) → (F.A r).obj (op P)
  /-- The operation commutes with pullback along maps of pairs. -/
  natural (a b : ℤ) (e : a + n = b) {Q R : TopPair.{u}} (f : Q ⟶ R) (x) :
    φ a b e Q (((E.A a).map f.op).hom x) = ((F.A b).map f.op).hom (φ a b e R x)
  /-- The operation is compatible with the coboundaries of `E` and `F`. -/
  comm_δ (a b : ℤ) (e : a + n = b) (e' : a + 1 + n = b + 1) (Q : TopPair.{u}) (x) :
    φ (a + 1) (b + 1) e' Q (((E.δ a).app (op Q)).hom x) =
      ((F.δ b).app (op Q)).hom (φ a b e (incl.obj Q.snd) x)
