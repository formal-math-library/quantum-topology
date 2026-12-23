import Canon.Algebra.Homology.Kunneth
import Canon.AlgebraicTopology.SingularHomology.Basic

open CategoryTheory Limits Simplicial
open scoped MonoidalCategory TensorProduct

universe u

noncomputable section

namespace TopCat

/-- The singular `n`-simplex `(σ, τ) : Δ^n → X × Y`, `t ↦ (σ t, τ t)`, of a product of spaces.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.5.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Theorem 80.1; §80.4, Definition before
Lemma 80.7; Miller, Lectures on Algebraic Topology.
See more: Friedl, Algebraic Topology I–VI, Theorem 80.1; §80.4, first Definition.
Catalogue: ht-def-cross-product-homology. -/
def prodSimplex {X Y : TopCat.{u}} {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) (τ : (toSSet.obj Y) _⦋n⦌) :
    (toSSet.obj (TopCat.of (X × Y))) _⦋n⦌ :=
  (toSSetObjEquiv _ _).symm ((toSSetObjEquiv X _ σ).prodMk (toSSetObjEquiv Y _ τ))

variable (R : Type u) [CommRing R]

/-- The elementary chain `σ ∈ S_n(X; R)` of a singular `n`-simplex `σ`: the basis vector `1` of
the summand of `σ`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.11.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §80.7, Definition before Proposition 80.17;
Sossinsky, Topology-2.
Catalogue: ht-def-diagonal-approximation. -/
abbrev simplexChain {X : TopCat.{u}} {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) :
    ((singularChainComplex R).obj X).X n :=
  ((toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ).hom 1

/-- An Eilenberg–Zilber map `B : S_*X ⊗ S_*Y → S_*(X × Y)`: chain maps natural in `X` and `Y`,
with `B(σ ⊗ τ) = (σ, τ)` on singular `0`-simplices. By acyclic models such a `B` exists and is a
chain homotopy equivalence.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.5.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Theorem 80.1; §80.4, Definition before
Lemma 80.7; Miller, Lectures on Algebraic Topology.
See more: Friedl, Algebraic Topology I–VI, Theorem 80.1; §80.4, first Definition.
Catalogue: ht-def-cross-product-homology. -/
structure TensorToProdChainMap where
  /-- The chain map `B : S_*X ⊗ S_*Y → S_*(X × Y)`. -/
  app (X Y : TopCat.{u}) : HomologicalComplex.tensorObj ((singularChainComplex R).obj X)
    ((singularChainComplex R).obj Y) ⟶ (singularChainComplex R).obj (TopCat.of (X × Y))
  /-- Naturality: `(f × g)_* ∘ B = B ∘ (f_* ⊗ g_*)`. -/
  naturality {X X' Y Y' : TopCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    HomologicalComplex.tensorHom ((singularChainComplex R).map f)
        ((singularChainComplex R).map g) ≫ app X' Y' =
      app X Y ≫ (singularChainComplex R).map (TopCat.ofHom (f.hom.prodMap g.hom))
  /-- In degree `0`, `B(σ ⊗ τ) = (σ, τ)`. -/
  app_zero (X Y : TopCat.{u}) (σ : (toSSet.obj X) _⦋0⦌) (τ : (toSSet.obj Y) _⦋0⦌) :
    ((app X Y).f 0).hom ((HomologicalComplex.ιTensorObj ((singularChainComplex R).obj X)
      ((singularChainComplex R).obj Y) 0 0 0 rfl).hom (simplexChain R σ ⊗ₜ simplexChain R τ)) =
      simplexChain R (prodSimplex σ τ)

/-- The homology cross product `× : H_p(X; R) ⊗ H_q(Y; R) → H_{p+q}(X × Y; R)`,
`α × β = B_*(α ×_alg β)`: the algebraic cross product `[x] ⊗ [y] ↦ [x ⊗ y]` into
`H_{p+q}(S_*X ⊗ S_*Y)` followed by the map induced by the Eilenberg–Zilber map `B`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.5.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Theorem 80.1; §80.4, Definition before
Lemma 80.7; Miller, Lectures on Algebraic Topology.
See more: Friedl, Algebraic Topology I–VI, Theorem 80.1; §80.4, first Definition.
Catalogue: ht-def-cross-product-homology. -/
def homologyCrossProduct (B : TensorToProdChainMap R) (X Y : TopCat.{u}) (p q : ℕ) :
    ((singularChainComplex R).obj X).homology p ⊗ ((singularChainComplex R).obj Y).homology q ⟶
      ((singularChainComplex R).obj (TopCat.of (X × Y))).homology (p + q) :=
  HomologicalComplex.kunnethPair ((singularChainComplex R).obj X)
      ((singularChainComplex R).obj Y) p q (p + q) rfl ≫
    HomologicalComplex.homologyMap (B.app X Y) (p + q)

/-- A diagonal approximation: for every space `X` a chain map `τ : S_*X → S_*X ⊗ S_*X`, natural
with respect to continuous maps, with `τ(σ) = σ ⊗ σ` for every singular `0`-simplex `σ`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.11.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §80.7, Definition before Proposition 80.17;
Sossinsky, Topology-2.
Catalogue: ht-def-diagonal-approximation. -/
structure DiagonalApproximation where
  /-- The chain map `τ : S_*X → S_*X ⊗ S_*X`. -/
  app (X : TopCat.{u}) : (singularChainComplex R).obj X ⟶ HomologicalComplex.tensorObj
    ((singularChainComplex R).obj X) ((singularChainComplex R).obj X)
  /-- Naturality: `(f_* ⊗ f_*) ∘ τ = τ ∘ f_*`. -/
  naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (singularChainComplex R).map f ≫ app Y = app X ≫
      HomologicalComplex.tensorHom ((singularChainComplex R).map f) ((singularChainComplex R).map f)
  /-- In degree `0`, `τ(σ) = σ ⊗ σ`. -/
  app_zero (X : TopCat.{u}) (σ : (toSSet.obj X) _⦋0⦌) :
    ((app X).f 0).hom (simplexChain R σ) = (HomologicalComplex.ιTensorObj
      ((singularChainComplex R).obj X) ((singularChainComplex R).obj X) 0 0 0 rfl).hom
        (simplexChain R σ ⊗ₜ simplexChain R σ)

/-- The partial evaluation `E : S^q Y ⊗ S_p X ⊗ S_q Y → S_p X`, `E(a ⊗ z ⊗ w) = a(w) · z`: the
Kronecker pairing `⟨a, w⟩` of the first factor with the last one, times the middle one (on the
summands with `deg a ≠ deg w` it is zero). Davis–Kirk's `E` on `S^*X ⊗ S_*X ⊗ S_*X` is `X = Y`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 64.
See more: Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-partial-evaluation-map. -/
def partialEvaluation (X Y : TopCat.{u}) (p q : ℕ) :
    ((((singularChainComplex R).obj Y).X q →ₗ[R] R) ⊗[R] ((singularChainComplex R).obj X).X p) ⊗[R]
      ((singularChainComplex R).obj Y).X q →ₗ[R] ((singularChainComplex R).obj X).X p :=
  TensorProduct.lift (TensorProduct.lift LinearMap.smulRightₗ)

/-- An Eilenberg–Zilber map `A : S_*(X × Y) → S_*X ⊗ S_*Y`: chain maps natural in `X` and `Y`,
with `A(σ, τ) = σ ⊗ τ` on singular `0`-simplices. By acyclic models such an `A` exists and is a
chain homotopy equivalence.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.17.
See more: Rognes, Lecture Notes on Algebraic Topology II, Theorem 5.2.4.
Catalogue: ht-def-slant-product. -/
structure ProdToTensorChainMap where
  /-- The chain map `A : S_*(X × Y) → S_*X ⊗ S_*Y`. -/
  app (X Y : TopCat.{u}) : (singularChainComplex R).obj (TopCat.of (X × Y)) ⟶
    HomologicalComplex.tensorObj ((singularChainComplex R).obj X) ((singularChainComplex R).obj Y)
  /-- Naturality: `(f_* ⊗ g_*) ∘ A = A ∘ (f × g)_*`. -/
  naturality {X X' Y Y' : TopCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (singularChainComplex R).map (TopCat.ofHom (f.hom.prodMap g.hom)) ≫ app X' Y' =
      app X Y ≫ HomologicalComplex.tensorHom ((singularChainComplex R).map f)
        ((singularChainComplex R).map g)
  /-- In degree `0`, `A(σ, τ) = σ ⊗ τ`. -/
  app_zero (X Y : TopCat.{u}) (σ : (toSSet.obj X) _⦋0⦌) (τ : (toSSet.obj Y) _⦋0⦌) :
    ((app X Y).f 0).hom (simplexChain R (prodSimplex σ τ)) =
      (HomologicalComplex.ιTensorObj ((singularChainComplex R).obj X)
        ((singularChainComplex R).obj Y) 0 0 0 rfl).hom (simplexChain R σ ⊗ₜ simplexChain R τ)

/-- The slant product `a \ z = E(a ⊗ A(z)) ∈ S_p(X)` of a cochain `a ∈ S^q(Y)` and a chain
`z ∈ S_{p+q}(X × Y)`, for an Eilenberg–Zilber map `A`: on the summand `S_p X ⊗ S_q Y` of `A(z)`,
`x ⊗ y ↦ a(y) · x`; the other summands are killed.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.17.
See more: Boardman, Graded Algebra (course note), Equation (16); Cohen, Bundles, Homotopy, and
Manifolds.
Catalogue: ht-def-slant-product. -/
def slantProduct (A : ProdToTensorChainMap R) {X Y : TopCat.{u}} (p : ℕ) {q : ℕ}
    (a : ((singularChainComplex R).obj Y).X q →ₗ[R] R) :
    ((singularChainComplex R).obj (TopCat.of (X × Y))).X (p + q) →ₗ[R]
      ((singularChainComplex R).obj X).X p :=
  ((HomologicalComplex.mapBifunctorDesc fun i j h => if hj : j = q then
      ((((singularChainComplex R).obj X).XIsoOfEq
          (show i = p by change i + j = p + q at h; omega)).hom ⊗ₘ
        (((singularChainComplex R).obj Y).XIsoOfEq hj).hom) ≫
      ModuleCat.ofHom (partialEvaluation R X Y p q ∘ₗ
        (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ TensorProduct.mk R _ _ a)
    else 0 : (HomologicalComplex.tensorObj ((singularChainComplex R).obj X)
      ((singularChainComplex R).obj Y)).X (p + q) ⟶ ((singularChainComplex R).obj X).X p)).hom ∘ₗ
    ((A.app X Y).f (p + q)).hom

end TopCat
