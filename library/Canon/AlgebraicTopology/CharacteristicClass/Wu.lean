import Canon.Geometry.Manifold.TubularNeighborhood
import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney

universe u

open CategoryTheory Opposite TopPair Topology AlgebraicTopology
open scoped Manifold ContDiff

namespace OrdinaryCohomologyTheory

variable {Λ : Type u} [AddCommGroup Λ]

/-- The *constant class* `c ∈ A⁰(X)` of a coefficient `c ∈ Λ`: the pullback of
`c ∈ A⁰(∗) ≅ Λ` along `X → ∗`. `c ↦ c ∪ u` is how coefficients act on `Aⁿ(X, Y)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §11.
See more: Friedl, Algebraic topology I-VI, Proposition 73.11.
Catalogue: ht-con-preferred-generator-u-x-and-canonical-embedding-j-x-m-m-x-m. -/
noncomputable def constClass (T : OrdinaryCohomologyTheory.{u} Λ) (X : TopCat.{u}) (c : Λ) :
    (incl.op ⋙ T.A 0).obj (op X) :=
  ((incl.op ⋙ T.A 0).map (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩ :
    X ⟶ TopCat.of PUnit.{u + 1}).op).hom (T.coeffEquiv.symm c)

end OrdinaryCohomologyTheory

namespace Manifold

/-- The *canonical embedding* `j_x : (M, M − x) → (M × M, M × M − Δ(M))`, `j_x(y) = (x, y)`.
It is a map of pairs because `(x, y) ∈ Δ(M)` forces `y = x`.
Original citation: Milnor, Stasheff, Characteristic Classes, §11.
See more: Friedl, Algebraic topology I-VI, Proposition 73.11.
Catalogue: ht-con-preferred-generator-u-x-and-canonical-embedding-j-x-m-m-x-m. -/
def diagonalSlice {M : Type u} [TopologicalSpace M] (x : M) :
    TopPair.ofSubset (X := TopCat.of M) {x}ᶜ ⟶ complementPair (Function.diag : M → M × M) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun y => (x, y), continuous_const.prodMk continuous_id⟩)
    (TopCat.ofHom ⟨fun y => ⟨(x, y.1), fun ⟨_, hz⟩ =>
        y.2 ((Prod.ext_iff.1 hz).2.symm.trans (Prod.ext_iff.1 hz).1)⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

variable {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ) (n : ℕ)
  (M : Type u) [TopologicalSpace M]

/-- A *`Λ`-orientation* in degree `n` of a space `M` (usually an `n`-manifold), in
cohomology: a *preferred generator*
`u_x ∈ Aⁿ(M, M − x; Λ)` for each `x`, such that `c ↦ c ∪ u_x` is a bijection `Λ → Aⁿ(M, M − x)`,
and the `u_x` agree locally: each `x` has a neighbourhood `U` with every restriction
`Aⁿ(M, M − y) → Aⁿ(M, M − U)`, `y ∈ U`, bijective and sending `u_y` to one class `u_U`. This is
the cohomological form of Milnor–Stasheff's orientation by local generators `μ_x`, with
`⟨u_x, μ_x⟩ = 1`. For `Λ = ℤ/2`, `u_x` is the unique nonzero element of `Aⁿ(M, M − x)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §11.
See more: Friedl, Algebraic topology I-VI, Proposition 73.11.
Catalogue: ht-con-preferred-generator-u-x-and-canonical-embedding-j-x-m-m-x-m. -/
structure CohomologyOrientation where
  /-- The preferred generator `u_x ∈ Aⁿ(M, M − x)`. -/
  gen (x : M) : (T.A n).obj (op (TopPair.ofSubset (X := TopCat.of M) {x}ᶜ))
  /-- `c ↦ c ∪ u_x` is a bijection `Λ → Aⁿ(M, M − x)`. -/
  bijective_gen (x : M) : Function.Bijective fun c : Λ =>
    T.relCup (TopPair.ofSubset (X := TopCat.of M) {x}ᶜ) (zero_add (n : ℤ))
      (T.constClass (TopCat.of M) c) (gen x)
  /-- Local consistency of the `u_x` near every point. -/
  locally_consistent (x : M) : ∃ U ∈ 𝓝 x,
    ∃ uU : (T.A n).obj (op (TopPair.ofSubset (X := TopCat.of M) Uᶜ)),
    ∀ (y : M) (hy : y ∈ U),
      let r : TopPair.ofSubset (X := TopCat.of M) Uᶜ ⟶ TopPair.ofSubset (X := TopCat.of M) {y}ᶜ :=
        TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun z => ⟨z.1, fun hz => z.2
          (Set.mem_singleton_iff.1 hz ▸ hy)⟩, continuous_subtype_val.subtype_mk _⟩) (by ext; rfl)
      Function.Bijective ((T.A n).map r.op).hom ∧ ((T.A n).map r.op).hom (gen y) = uU

variable {T n M}

/-- `u' ∈ Aⁿ(M × M, M × M − Δ(M); Λ)` is the *fundamental class of the diagonal* for the
orientation `o`: `j_x*u' = u_x` for every `x ∈ M` (Lemma 11.7). Milnor–Stasheff obtain `u'` from
Corollary 11.2 (`IsDualClass` for `Δ`); it exists and is unique.
Original citation: Milnor, Stasheff, Characteristic Classes, §11.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-con-fundamental-cohomology-class-u-h-n-m-m-m-m-m. -/
def IsDiagonalFundamentalClass (o : CohomologyOrientation T n M)
    (u' : (T.A n).obj (op (complementPair (Function.diag : M → M × M)))) : Prop :=
  ∀ x : M, ((T.A n).map (diagonalSlice x).op).hom u' = o.gen x

variable (T) in
/-- The *diagonal cohomology class* `u'|M × M ∈ Aⁿ(M × M; Λ)`, dual to `Δ(M) ⊂ M × M`: the
restriction of the fundamental class `u'` of the diagonal (`IsDiagonalFundamentalClass`) along
`(M × M, ∅) → (M × M, M × M − Δ(M))`, i.e. `poincareDual` for `Function.diag`.
Original citation: Milnor, Stasheff, Characteristic Classes, §11.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-def-diagonal-cohomology-class. -/
def diagonalClass (u' : (T.A n).obj (op (complementPair (Function.diag : M → M × M)))) :
    (T.A n).obj (op (incl.obj (TopCat.of (M × M)))) :=
  poincareDual T Function.diag u'

end Manifold

/-- *Steenrod squares* on `H*(−; ℤ/2)` of pairs: additive `Sqⁱ : Hⁿ(X, Y) → Hⁿ⁺ⁱ(X, Y)`, `i ≥ 0`,
for every pair `Q = (X, Y)`, natural in maps of pairs, with `Sq⁰ = id` and `Sqⁱx = 0` (`i > n`) for
`x ∈ Hⁿ(X, Y)`, `Sqⁿx = x ∪ x` for `x ∈ Hⁿ(X, Y)`, and the Cartan formula
`Sqᵏ(x ∪ y) = Σ_{i+j=k} Sqⁱx ∪ Sqʲy`, for the absolute product and for the relative cup product
`Hⁿ(X) × Hᵐ(X, Y) → Hⁿ⁺ᵐ(X, Y)`. The absolute operations are those at `Q = incl.obj X = (X, ∅)`.
The cup of two relative classes `a, b ∈ H*(X, Y)` is `(a|X) ∪ b` (`T.relCup` after `TopPair.j Q`),
so `Sqⁿx = x ∪ x` is stated on every pair (`sq_self_rel`) and for the absolute product (`sq_self`).
Original citation: Milnor, Stasheff, Characteristic Classes, §8.
See more: Friedl, Algebraic topology I-VI, Theorem 109.2; Notation on p. 2579 (§109.1); Cohen,
Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 292.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Theorem 109.2; Cohen, Bundles, Manifolds,
and Homotopy; Cohen, Bundles, Homotopy, and Manifolds, 10.9.2.
See more: Friedl, Algebraic Topology I–VI, §109.1, Theorem 109.2; total square: Møller, From singular
chains to Alexander duality, Ch. 5 §2, after Lemma 5.15; Cohen, Bundles, Manifolds, and Homotopy;
Cohen, Bundles, Homotopy, and Manifolds, 10.9.2.
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 192).
Catalogue: ht-not-total-steenrod-square. -/
structure SteenrodSquares (T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))) where
  /-- `Sqⁱ : Hⁿ(X, Y; ℤ/2) → Hᵐ(X, Y; ℤ/2)`, `n + i = m`, on the pair `Q = (X, Y)`. -/
  sq (i : ℕ) {n m : ℤ} (h : n + i = m) (Q : TopPair.{0}) : (T.A n).obj (op Q) →+ (T.A m).obj (op Q)
  /-- Naturality in maps of pairs: `f*Sqⁱ = Sqⁱf*`. -/
  map_sq (i : ℕ) {n m : ℤ} (h : n + i = m) {P Q : TopPair.{0}} (f : P ⟶ Q) (x) :
    ((T.A m).map f.op).hom (sq i h Q x) = sq i h P (((T.A n).map f.op).hom x)
  /-- `Sq⁰ = id`. -/
  sq_zero {n : ℤ} (h : n + (0 : ℕ) = n) (Q : TopPair.{0}) (x) : sq 0 h Q x = x
  /-- `Sqⁿx = x ∪ x` for an absolute class `x ∈ Hⁿ(X)`, with the absolute product `T.mul`. -/
  sq_self (i : ℕ) {n m : ℤ} (h : n + i = m) (hi : (i : ℤ) = n) (X : TopCat.{0}) (x) :
    sq i h (incl.obj X) x = T.mul X (by omega) x x
  /-- `Sqⁿx = x ∪ x` for a relative class `x ∈ Hⁿ(X, Y)`: the relative product is `(x|X) ∪ x`. -/
  sq_self_rel (i : ℕ) {n m : ℤ} (h : n + i = m) (hi : (i : ℤ) = n) (Q : TopPair.{0})
    (x : (T.A n).obj (op Q)) :
    sq i h Q x = T.relCup Q (by omega) (((T.A n).map (TopPair.j Q).op).hom x) x
  /-- `Sqⁱx = 0` for `x ∈ Hⁿ(X, Y)`, `i > n`. -/
  sq_eq_zero (i : ℕ) {n m : ℤ} (h : n + i = m) (hi : n < i) (Q : TopPair.{0}) (x) : sq i h Q x = 0
  /-- The Cartan formula for the absolute product. -/
  sq_mul (k : ℕ) {n m p q : ℤ} (h : n + m = p) (h' : p + k = q) (X : TopCat.{0}) (x y) :
    sq k h' (incl.obj X) (T.mul X h x y) = ∑ i : Fin (k + 1), T.mul X (by have := i.isLt; omega)
      (sq i (rfl : n + (i : ℕ) = _) (incl.obj X) x)
      (sq (k - i) (rfl : m + ((k - i : ℕ) : ℤ) = _) (incl.obj X) y)
  /-- The Cartan formula for the relative cup product, `x ∈ Hⁿ(X)`, `y ∈ Hᵐ(X, Y)`. -/
  sq_relCup (k : ℕ) {n m p q : ℤ} (h : n + m = p) (h' : p + k = q) (Q : TopPair.{0}) (x y) :
    sq k h' Q (T.relCup Q h x y) = ∑ i : Fin (k + 1), T.relCup Q (by have := i.isLt; omega)
      (sq i (rfl : n + (i : ℕ) = _) (incl.obj Q.fst) x)
      (sq (k - i) (rfl : m + ((k - i : ℕ) : ℤ) = _) Q y)

/-- The *total Steenrod square* `Sq = Sq⁰ + Sq¹ + ⋯` on relative classes of a pair `Q = (X, Y)`:
for classes `aⱼ ∈ Hʲ(X, Y; ℤ/2)`, `Sq(a)ₖ = Σ_{j ≤ k} Sq^{k−j}(aⱼ)`. For a single `a ∈ Hⁿ(X, Y)`
(`aₙ = a`, zero elsewhere) it is `Σᵢ Sqⁱ(a)`, an inhomogeneous class, `Sqⁱ(a)` in degree `n + i`.
Original citation: Milnor, Stasheff, Characteristic Classes, §8.
See more: Friedl, Algebraic topology I-VI, Theorem 109.2; Notation on p. 2579 (§109.1); Cohen,
Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 292.
See more: May, A Concise Course in Algebraic Topology; Friedl, Algebraic topology I-VI, Theorem 109.2.
See more: Friedl, Algebraic Topology I–VI, §109.1, Theorem 109.2; total square: Møller, From singular
chains to Alexander duality, Ch. 5 §2, after Lemma 5.15; Cohen, Bundles, Manifolds, and Homotopy;
Cohen, Bundles, Homotopy, and Manifolds, 10.9.2.
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 192).
Catalogue: ht-not-total-steenrod-square. -/
noncomputable def SteenrodSquares.relTotalSq
    {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))} (S : SteenrodSquares T)
    (Q : TopPair.{0}) (a : ∀ j : ℕ, (T.A j).obj (op Q)) : ∀ k : ℕ, (T.A k).obj (op Q) :=
  fun k => ∑ j : Fin (k + 1), S.sq (k - j) (by have := j.isLt; omega) Q (a j)

namespace Manifold

variable {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))} {n : ℕ} (M : Type)
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (P : KroneckerPairing T) (S : SteenrodSquares T)
  (μ : (modTwoSingularHomology n).obj (TopCat.of M))

/-- `v ∈ Hᵏ(M; ℤ/2)` is a *Wu class* of the closed `n`-manifold `M` with fundamental class `μ`:
`⟨Sqᵏ(x), μ⟩ = ⟨v ∪ x, μ⟩` for every `x ∈ Hⁿ⁻ᵏ(M; ℤ/2)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §11.
See more: May, A Concise Course in Algebraic Topology, Chapter 23 §3, Theorem (Wu formula).
Catalogue: ht-def-wu-class. -/
def IsWuClass [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M] (k : ℕ)
    (v : (incl.op ⋙ T.A k).obj (op (TopCat.of M))) : Prop :=
  ∀ (d : ℤ) (hd : d + k = n) (x : (incl.op ⋙ T.A d).obj (op (TopCat.of M))),
    P.kroneckerIndex μ (S.sq k hd (incl.obj (TopCat.of M)) x) =
      P.kroneckerIndex μ (T.mul (TopCat.of M) (by omega) v x)

open Classical in
/-- The *Wu class* `v_k ∈ Hᵏ(M; ℤ/2)`: the class with `⟨Sqᵏ(x), μ⟩ = ⟨v_k ∪ x, μ⟩` for all
`x ∈ Hⁿ⁻ᵏ(M)` (`IsWuClass`), unique by Poincaré duality (11.10); `0` if there is none.
Original citation: Milnor, Stasheff, Characteristic Classes, §11.
See more: May, A Concise Course in Algebraic Topology, Chapter 23 §3, Theorem (Wu formula).
Catalogue: ht-def-wu-class. -/
noncomputable def wuClass [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M]
    [T2Space M] (k : ℕ) : (incl.op ⋙ T.A k).obj (op (TopCat.of M)) :=
  if h : ∃ v, IsWuClass M P S μ k v then h.choose else 0

end Manifold
