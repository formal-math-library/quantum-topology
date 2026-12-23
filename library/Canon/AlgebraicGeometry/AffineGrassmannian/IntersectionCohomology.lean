import Canon.AlgebraicGeometry.AffineGrassmannian.Stratification
import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.FiberBundle.Trivialization

noncomputable section

universe w u

open CategoryTheory Limits HopfAlgebra MonoidalCategory

namespace AlgebraicTopology

/-- The Borel–Moore homology `H^BM_m(Y) = H_m(Y⁺, ∞; R)` of a space `Y`, with `Y⁺ = OnePoint Y`
and May's normalized relative singular homology.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered (p. 71, prose).
Catalogue: rt-con-borel-moore-homology-class-infinite-dimensional-iwahori-orbi. -/
abbrev onePointBorelMoore (R : Type u) [CommRing R] (Y : TopCat.{u}) (m : ℕ) : ModuleCat.{u} R :=
  (TopCat.relativeSingularHomologyFunctor R m).obj
    (TopCat.pair (TopCat.of (OnePoint Y)) {OnePoint.infty})

/-- The map of pairs `(Y⁺, ∞) → (X⁺, ∞)` extending the inclusion of a closed subspace `Y ⊆ X`;
it induces the push-forward `H^BM_m(Y) → H^BM_m(X)`.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered (p. 71, prose).
Catalogue: rt-con-borel-moore-homology-class-infinite-dimensional-iwahori-orbi. -/
def onePointPairMap {X : TopCat.{u}} (Y : Set X) (hY : IsClosed Y) :
    TopCat.pair (TopCat.of (OnePoint Y)) {OnePoint.infty} ⟶
      TopCat.pair (TopCat.of (OnePoint X)) {OnePoint.infty} :=
  Arrow.homMk (TopCat.ofHom ⟨fun _ => ⟨OnePoint.infty, rfl⟩, continuous_const⟩)
    (TopCat.ofHom ⟨OnePoint.map Subtype.val, OnePoint.continuous_map continuous_subtype_val
      (Filter.hasBasis_coclosedCompact.tendsto_right_iff.2 fun K hK =>
        Filter.hasBasis_coclosedCompact.mem_iff.2 ⟨Subtype.val ⁻¹' K,
          ⟨hK.1.preimage continuous_subtype_val,
            hY.isClosedEmbedding_subtypeVal.isCompact_preimage hK.2⟩, fun _ hy => hy⟩)⟩)
    (by
      ext ⟨x, hx⟩
      obtain rfl := Set.mem_singleton_iff.1 hx
      rfl)

/-- The map of pairs `(Y, Y - U) → (Y⁺, Y⁺ - U)` induced by `Y ⊆ Y⁺`.
See more: ginzburg-perverse-loop-group, §6.4, equation (6.4.0) and surrounding text (p. 71).
Catalogue: rt-con-cap-product-2. -/
def onePointOpenPairMap (Y : TopCat.{u}) (U : Set Y) :
    TopCat.pair Y Uᶜ ⟶ TopCat.pair (TopCat.of (OnePoint Y)) (((↑) : Y → OnePoint Y) '' U)ᶜ :=
  Arrow.homMk (TopCat.ofHom ⟨fun x => ⟨(x.1 : OnePoint Y), fun ⟨_, hy, hyx⟩ =>
      x.2 (OnePoint.coe_injective hyx ▸ hy)⟩,
      (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _⟩)
    (TopCat.ofHom ⟨(↑), OnePoint.continuous_coe⟩) rfl

/-- A chain `x ∈ C_k` is a cycle whose homology class is `c ∈ H_k(C)`.
See more: ginzburg-perverse-loop-group, §6.4, equation (6.4.0) and surrounding text (p. 71).
Catalogue: rt-con-cap-product-2. -/
def IsCycleOfClass {R : Type u} [CommRing R] {C : ChainComplex (ModuleCat.{u} R) ℤ} {k : ℤ}
    (x : C.X k) (c : C.homology k) : Prop :=
  ∃ y : C.cycles k, (C.iCycles k).hom y = x ∧ (C.homologyπ k).hom y = c

open scoped Manifold ContDiff in
/-- `o ∈ H_m(Y, Y - y; R)` is the complex orientation at `y` of a subset `Y` of a complex manifold
`X`, near `y` a complex submanifold of dimension `d`, `m = 2d`: some homeomorphism `ψ` from an open
neighbourhood of `y` in `Y` onto an open subset of `ℂ^d`, with `ψ y = 0` and `ψ⁻¹` a holomorphic
immersion into `X` at `0`, carries a singular simplex `τ` of class `o` to the affine simplex with
the vertices `-(v₁ + ⋯ + v_m), v₁, …, v_m`, where `v` is the positive real basis
`e₁, i e₁, …, e_d, i e_d` of `ℂ^d`.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered (p. 71, prose). -/
def _root_.ComplementaryLemmas.IsComplexOrientationAt (R : Type u) [CommRing R] (e : ℕ) {X : TopCat.{u}}
    [ChartedSpace (EuclideanSpace ℂ (Fin e)) X] (Y : Set X) (y : Y) (m : ℕ)
    (o : (TopCat.relativeSingularHomologyFunctor R m).obj (TopCat.pair (TopCat.of Y) {y}ᶜ)) :
    Prop :=
  ∃ (d : ℕ) (h : m = 2 * d) (ψ : OpenPartialHomeomorph Y (EuclideanSpace ℂ (Fin d)))
    (τ : C(stdSimplex ℝ (Fin (m + 1)), Y)), y ∈ ψ.source ∧ ψ y = 0 ∧
    Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin e)) ω
      (fun v => (ψ.symm v : X)) 0 ∧
    (∀ t, τ t ∈ ψ.source ∧ ∀ j : Fin d,
      ψ (τ t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩) ∧
    IsCycleOfClass ((cokernel.π ((TopCat.normalizedSingularChainFunctor R).map
      (TopCat.pair (TopCat.of Y) {y}ᶜ).hom)).f _ (TopCat.normalizedSimplexChain R (TopCat.of Y)
        ((TopCat.toSSetObjEquiv (TopCat.of Y) (.op (.mk m))).symm τ))) o

end AlgebraicTopology

namespace CategoryTheory.ShriekSheafFormalism

variable {X : Type u} (F : ShriekSheafFormalism.{w} (Type u))

/-- The intersection cohomology complex of `Z ⊆ X` extending `k_U[d]` from an open `U ⊆ Z`,
in a perverse heart `perv` of `D(X)`: a perverse object restricting to `k_U[d]` on `U`, with
stalks zero off `Z`, and with no nonzero perverse subobject or quotient whose stalks vanish on
`U` (BBD 1.4.25: it is `j_{!*}(k_U[d])` extended by zero).
See more: ginzburg-perverse-loop-group, §2.1, unnumbered (p. 24, prose, preceding Proposition 2.1.1).
Catalogue: rt-con-finite-dimensional-correspondence-variety-o-intersection-coh. -/
structure IntersectionComplex (perv : ObjectProperty (F.D X)) (Z U : Set X) (d : ℤ) where
  /-- The complex. -/
  obj : F.D X
  perv_obj : perv obj
  restrictIso : (F.pull (TypeCat.ofHom (Subtype.val : U → X))).obj obj ≅
    (shiftFunctor (F.D U) d).obj (𝟙_ (F.D U))
  isZero_stalk : ∀ x ∉ Z, IsZero ((F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => x)).obj obj)
  isZero_of_mono (A : perv.FullSubcategory) (f : A ⟶ ⟨obj, perv_obj⟩) [Mono f] :
    (∀ x ∈ U, IsZero ((F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => x)).obj A.obj)) → IsZero A
  isZero_of_epi (A : perv.FullSubcategory) (f : ⟨obj, perv_obj⟩ ⟶ A) [Epi f] :
    (∀ x ∈ U, IsZero ((F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => x)).obj A.obj)) → IsZero A

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.AffineGrassmannian

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

variable (k H) in
/-- The `LG`-saturation `LG · ({e} × Y) = {(g, g y) | g ∈ G(K), y ∈ Y} ⊆ Gr × Gr`; for
`Y = O_µ` it is the `LG`-orbit `O²_µ` matching `O_µ` under `LG \ (Gr × Gr) ≃ L⁺G \ Gr`.
See more: ginzburg-perverse-loop-group, §2.1, unnumbered (p. 24, prose, preceding Proposition 2.1.1).
Catalogue: rt-con-finite-dimensional-correspondence-variety-o-intersection-coh. -/
def pairOrbit (Y : Set (AffineGrassmannian k H k)) :
    Set (AffineGrassmannian k H k × AffineGrassmannian k H k) :=
  Set.range fun q : LoopGroup k H k × Y =>
    ((QuotientGroup.mk q.1 : AffineGrassmannian k H k), q.1 • (q.2 : AffineGrassmannian k H k))

variable (k H) in
/-- `O_{λ,µ} = p₁⁻¹(O_λ) ∩ O²_µ ⊆ Gr × Gr`, fibred by `p₁` over `O_λ` with fibre `O_µ`.
See more: ginzburg-perverse-loop-group, §2.1, unnumbered (p. 24, prose, preceding Proposition 2.1.1).
Catalogue: rt-con-finite-dimensional-correspondence-variety-o-intersection-coh. -/
def convolutionStratum (lam mu : H →ₐc[k] LaurentPolynomial k) :
    Set (AffineGrassmannian k H k × AffineGrassmannian k H k) :=
  Prod.fst ⁻¹' cartanOrbit k H lam ∩ pairOrbit k H (cartanOrbit k H mu)

/-- The closure `p₁⁻¹(Gr_{≤λ}) ∩ LG · ({e} × Gr_{≤µ})` of `O_{λ,µ}`, for dominant `λ, µ`
(`hlam`, `hmu`: for non-dominant `λ`, `Gr_{≤λ}` does not contain `O_λ`).
See more: ginzburg-perverse-loop-group, §2.1, unnumbered (p. 24, prose, preceding Proposition 2.1.1).
Catalogue: rt-con-finite-dimensional-correspondence-variety-o-intersection-coh. -/
def convolutionClosure (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) (lam mu : N)
    (_hlam : lam ∈ b.dominantCoweights) (_hmu : mu ∈ b.dominantCoweights) :
    Set (AffineGrassmannian k H k × AffineGrassmannian k H k) :=
  Prod.fst ⁻¹' orbitClosure G b lam ∩ pairOrbit k H (orbitClosure G b mu)

/-- `IC_{λ,µ}`: the intersection complex on `Gr × Gr`, in the perverse heart `perv`, that extends
`k[⟨2ρ, λ + µ⟩]` from `O_{λ,µ}` to its closure, for dominant `λ, µ` (`hlam`, `hmu`); here
`dim O_{λ,µ} = ⟨2ρ, λ⟩ + ⟨2ρ, µ⟩`.
See more: ginzburg-perverse-loop-group, §2.1, unnumbered (p. 24, prose, preceding Proposition 2.1.1).
Catalogue: rt-con-finite-dimensional-correspondence-variety-o-intersection-coh. -/
abbrev convolutionIC [Fintype ι] (F : ShriekSheafFormalism.{w} (Type u))
    (perv : ObjectProperty (F.D (AffineGrassmannian k H k × AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) (lam mu : N)
    (hlam : lam ∈ b.dominantCoweights) (hmu : mu ∈ b.dominantCoweights) :=
  F.IntersectionComplex perv (convolutionClosure G b lam mu hlam hmu)
    (convolutionStratum k H ((G.cocharacter lam).comp G.torus) ((G.cocharacter mu).comp G.torus))
    (G.rootDatum.toLinearMap b.twoRho (lam + mu))

end AlgebraicGeometry.AffineGrassmannian
