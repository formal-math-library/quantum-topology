import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Reedy
/-!
# ∞-categories of fibrant objects

∞-categories of fibrant and of cofibrant objects, path objects with the homotopies that they give,
and cleavages, which choose fibrant replacements of objects and of edges.
-/

universe u

open CategoryTheory Simplicial

namespace SSet.FibrationData

variable {X : SSet.{u}}

/-- An *∞-category of fibrant objects*: an ∞-category with weak equivalences and fibrations in which
every object is fibrant.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.5.7.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.5; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009.
Catalogue: ht-def-category-of-fibrant-objects. -/
structure IsCategoryOfFibrantObjects (S : FibrationData X) : Prop
    extends S.IsFibrationCategory where
  /-- every object is fibrant -/
  isFibrant (x : X _⦋0⦌) : S.IsFibrant x

/-- An *∞-category of cofibrant objects*: weak equivalences and cofibrations on `X`, given as
fibration data `S` on `X.op`, forming an ∞-category of fibrant objects on `X.op` (every object
cofibrant).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.5.7.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.5; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009; Sattler, Constructive homotopy theory of marked semisimplicial sets,
arXiv:1809.11168, 2.2.
Catalogue: ht-def-category-of-fibrant-objects. -/
abbrev IsCategoryOfCofibrantObjects (S : FibrationData X.op) : Prop :=
  S.IsCategoryOfFibrantObjects

/-- A *path object* of `y`: a diagram `y --s--> yᴵ --(d₀, d₁)--> y × y`, where `y × y` (with
projections `fst`, `snd`) is a pull-back of `t : y ⟶ e` along itself, `d_ε` is a composition of
`(d₀, d₁)` and the `ε`-th projection, the diagonal `y ⟶ y × y` (both components `1_y`) is a
composition of `s` and `(d₀, d₁)`, `(d₀, d₁)` is a fibration and `s` a weak equivalence.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.13.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 1.5.1;
Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.4.
Catalogue: ht-def-path-object. -/
structure PathObject (S : FibrationData X) (y : X _⦋0⦌) where
  /-- the product `y × y` -/
  prod : X _⦋0⦌
  /-- the first projection `y × y ⟶ y` -/
  fst : Edge prod y
  /-- the second projection `y × y ⟶ y` -/
  snd : Edge prod y
  /-- the map `t : y ⟶ e` -/
  toFinal : Edge y S.final
  /-- the map `y × y ⟶ e` -/
  prodToFinal : Edge prod S.final
  /-- `t ∘ snd = y × y ⟶ e` -/
  τ₁ : Edge.CompStruct snd toFinal prodToFinal
  /-- `t ∘ fst = y × y ⟶ e` -/
  τ₂ : Edge.CompStruct fst toFinal prodToFinal
  /-- the square is Cartesian -/
  isPullbackSquare : IsPullbackSquare τ₁ τ₂
  /-- the object `yᴵ` -/
  P : X _⦋0⦌
  /-- the weak equivalence `s : y ⟶ yᴵ` -/
  ι : Edge y P
  /-- the fibration `(d₀, d₁) : yᴵ ⟶ y × y` -/
  p : Edge P prod
  /-- `d₀ : yᴵ ⟶ y` -/
  p₀ : Edge P y
  /-- `d₁ : yᴵ ⟶ y` -/
  p₁ : Edge P y
  /-- the diagonal `y ⟶ y × y` -/
  diag : Edge y prod
  p_fst : Nonempty (Edge.CompStruct p fst p₀)
  p_snd : Nonempty (Edge.CompStruct p snd p₁)
  diag_fst : Nonempty (Edge.CompStruct diag fst (.id y))
  diag_snd : Nonempty (Edge.CompStruct diag snd (.id y))
  ι_p : Nonempty (Edge.CompStruct ι p diag)
  ι_mem : ι.edge ∈ S.weakEquivalences
  p_mem : p.edge ∈ S.fibrations

/-- `f₀, f₁ : x ⟶ y` are *path-homotopic* (with respect to a path object `Q` of `y`): there are a
trivial fibration `π : x' ⟶ x` and `h : x' ⟶ yᴵ` with `d_ε h = f_ε π` in `ho(C)` for `ε = 0, 1`,
i.e. some edge is a composition of `h` and `d_ε` and also of `π` and `f_ε`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.5.13.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.6.
Catalogue: ht-def-right-homotopy-homotopy-via-a-path-object. -/
def PathHomotopic {S : FibrationData X} {x y : X _⦋0⦌} (Q : S.PathObject y) (f₀ f₁ : Edge x y) :
    Prop :=
  ∃ (x' : X _⦋0⦌) (π : Edge x' x) (h : Edge x' Q.P), π.edge ∈ S.fibrations ∧
    π.edge ∈ S.weakEquivalences ∧
    (∃ k : Edge x' y, Nonempty (Edge.CompStruct h Q.p₀ k) ∧ Nonempty (Edge.CompStruct π f₀ k)) ∧
    ∃ k : Edge x' y, Nonempty (Edge.CompStruct h Q.p₁ k) ∧ Nonempty (Edge.CompStruct π f₁ k)

/-- A *cleavage*: (a) for each `x` a weak equivalence `j_x : x ⟶ R(x)`, `R(x)` fibrant, with
`j_x = 1_x` when `x` is fibrant; (b) for each `u : x ⟶ y` a diagram `R(x) ⟵q(u)− S(u) −p(u)⟶ R(y)`
of fibrations and a weak equivalence `σ(u) : x ⟶ S(u)` with `q(u) σ(u) = j_x` and
`p(u) σ(u) = j_y u` in `ho(C)`, and `p(1_x) = q(1_x) = 1_{R(x)}`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, p. 376.
See more: Ramero, ∞-Categories and Homotopical Algebra; Lurie, Kerodon.
Catalogue: ht-def-cleavage-of-an-category-with-weak-equivalences-and-fibration. -/
structure Cleavage (S : FibrationData X) where
  /-- the fibrant replacement `R(x)` -/
  rep : X _⦋0⦌ → X _⦋0⦌
  /-- the weak equivalence `j_x : x ⟶ R(x)` -/
  toRep (x : X _⦋0⦌) : Edge x (rep x)
  toRep_mem (x : X _⦋0⦌) : (toRep x).edge ∈ S.weakEquivalences
  isFibrant_rep (x : X _⦋0⦌) : S.IsFibrant (rep x)
  toRep_of_isFibrant (x : X _⦋0⦌) : S.IsFibrant x → (toRep x).edge = (Edge.id x).edge
  /-- the object `S(u)` -/
  spanObj ⦃x y : X _⦋0⦌⦄ (u : Edge x y) : X _⦋0⦌
  /-- the weak equivalence `σ(u) : x ⟶ S(u)` -/
  spanι ⦃x y : X _⦋0⦌⦄ (u : Edge x y) : Edge x (spanObj u)
  /-- the fibration `q(u) : S(u) ⟶ R(x)` -/
  spanFst ⦃x y : X _⦋0⦌⦄ (u : Edge x y) : Edge (spanObj u) (rep x)
  /-- the fibration `p(u) : S(u) ⟶ R(y)` -/
  spanSnd ⦃x y : X _⦋0⦌⦄ (u : Edge x y) : Edge (spanObj u) (rep y)
  spanι_mem ⦃x y : X _⦋0⦌⦄ (u : Edge x y) : (spanι u).edge ∈ S.weakEquivalences
  spanFst_mem ⦃x y : X _⦋0⦌⦄ (u : Edge x y) : (spanFst u).edge ∈ S.fibrations
  spanSnd_mem ⦃x y : X _⦋0⦌⦄ (u : Edge x y) : (spanSnd u).edge ∈ S.fibrations
  spanι_spanFst ⦃x y : X _⦋0⦌⦄ (u : Edge x y) :
    Nonempty (Edge.CompStruct (spanι u) (spanFst u) (toRep x))
  spanι_spanSnd ⦃x y : X _⦋0⦌⦄ (u : Edge x y) : ∃ k : Edge x (rep y),
    Nonempty (Edge.CompStruct (spanι u) (spanSnd u) k) ∧ Nonempty (Edge.CompStruct u (toRep y) k)
  spanFst_id (x : X _⦋0⦌) : (spanFst (Edge.id x)).edge = (Edge.id (rep x)).edge
  spanSnd_id (x : X _⦋0⦌) : (spanSnd (Edge.id x)).edge = (Edge.id (rep x)).edge

end SSet.FibrationData
