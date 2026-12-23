import Canon.AlgebraicGeometry.Perverse.Semismall.Classical
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Operations

universe w w' v u

open CategoryTheory Limits Set Opposite
noncomputable section

namespace AlgebraicGeometry

/-- The three sheaf-theoretic contexts in which `H*(Σ, −)` is read: singular cohomology in the
Betti context, de Rham cohomology of D-modules, and geometric étale cohomology of `ℓ`-adic
sheaves.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.1.4.
Catalogue: rt-not-convention-h-singular-de-rham-tale-cohomology-according-cont. -/
inductive SheafContext
  /-- Betti: sheaves on `Σ(ℂ)` in the classical topology. -/
  | betti
  /-- de Rham: D-modules. -/
  | deRham
  /-- étale: `ℓ`-adic sheaves, cohomology taken geometrically. -/
  | etale

/-- The scheme on which `H*(Σ, −)` is computed, for `s : Σ → Spec k`: `Σ` itself in the Betti and
de Rham contexts, the geometric base change `Σ ×_{Spec k} Spec k̄` in the étale context (for
`k = F_q`, the base change to `F = F̄_q`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.1.4.
Catalogue: rt-not-convention-h-singular-de-rham-tale-cohomology-according-cont. -/
def SheafContext.cohomologySpace (c : SheafContext) {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) : Scheme.{u} :=
  match c with
  | .etale => pullback s (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  | .betti | .deRham => X

end AlgebraicGeometry

namespace TopCat

/-- An exhaustion `X₀ ⊆ X₁ ⊆ ⋯` of `X` by closed subspaces, `X` carrying the colimit topology:
an ind-variety (`Gr`, `Fℓ`, `F̃ℓ`) with its finite-dimensional pieces.
See more: Bezrukavnikov, Two geometric realizations of the affine Hecke algebra, §1.2.1.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §1.7.
Catalogue: rt-def-constructible-derived-categories-d-d-d. -/
structure Exhaustion (X : TopCat.{u}) where
  /-- The piece `Xᵢ`. -/
  piece : ℕ → Set X
  /-- Each piece is closed. -/
  isClosed_piece : ∀ i, IsClosed (piece i)
  /-- The pieces increase. -/
  monotone_piece : Monotone piece
  /-- The pieces cover `X`. -/
  iUnion_piece : ⋃ i, piece i = univ
  /-- `X` has the colimit topology. -/
  isClosed_of : ∀ s : Set X, (∀ i, IsClosed (s ∩ piece i)) → IsClosed s

end TopCat

namespace ComplementaryLemmas

open AlgebraicGeometry

/-- The pieces of an exhaustion as schemes `Xᵢ` of finite type over `ℂ`, with closed immersions
`Xᵢ ⟶ Xᵢ₊₁` over `ℂ`, and with identifications of the spaces `Xᵢ(ℂ)` with the pieces, for which the
closed immersions become the inclusions. In other words, an ind-variety `colim Xᵢ` over `ℂ` with its
space of complex points. The schemes need not be reduced or irreducible.
See more: Bezrukavnikov, Two geometric realizations of the affine Hecke algebra, §1.2.1. -/
structure AlgebraicPieces {X : TopCat.{0}} (E : X.Exhaustion) where
  /-- The scheme `Xᵢ`. -/
  scheme : ℕ → Scheme.{0}
  /-- The structure map of `Xᵢ`. -/
  structureMap (i : ℕ) : scheme i ⟶ Spec (.of ℂ)
  locallyOfFiniteType (i : ℕ) : LocallyOfFiniteType (structureMap i)
  quasiCompact (i : ℕ) : QuasiCompact (structureMap i)
  /-- The closed immersion `Xᵢ ⟶ Xᵢ₊₁`. -/
  step (i : ℕ) : scheme i ⟶ scheme (i + 1)
  isClosedImmersion_step (i : ℕ) : IsClosedImmersion (step i)
  step_comp_structureMap (i : ℕ) : step i ≫ structureMap (i + 1) = structureMap i
  /-- The complex points of `Xᵢ` form the piece. -/
  homeomorph (i : ℕ) : Scheme.ComplexPoints (scheme i) (structureMap i) ≃ₜ E.piece i
  homeomorph_step (i : ℕ) (p : Scheme.ComplexPoints (scheme i) (structureMap i)) :
    (homeomorph (i + 1) (Scheme.complexPointsMap (step i) (step_comp_structureMap i) p) : X) =
      homeomorph i p

/-- The inclusion of the complex points of `Xᵢ`. -/
def AlgebraicPieces.inclusion {X : TopCat.{0}} {E : X.Exhaustion} (P : AlgebraicPieces E) (i : ℕ) :
    TopCat.of (Scheme.ComplexPoints (P.scheme i) (P.structureMap i)) ⟶ X :=
  TopCat.ofHom ⟨fun p => P.homeomorph i p,
    continuous_subtype_val.comp (P.homeomorph i).continuous⟩

end ComplementaryLemmas

namespace TopCat.Exhaustion

section Constructible

variable {X : TopCat.{0}} (E : X.Exhaustion) (P : ComplementaryLemmas.AlgebraicPieces E) (k : Type)
  [Field k] [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{0} k))]

/-- The complexes of `D(X)`, the union of the categories `D(Xᵢ)`, for an ind-variety `X = colim Xᵢ`
over `ℂ` and sheaves of `k`-vector spaces in the classical topology: bounded complexes whose
cohomology sheaves vanish off some `Xᵢ` and restrict to constructible sheaves on it. Each complex
has its own partition of `Xᵢ` into locally closed subsets; none is fixed on `X`.
See more: Bezrukavnikov, Two geometric realizations of the affine Hecke algebra, §1.2.1, note 3.
Catalogue: rt-def-constructible-derived-categories-d-d-d. -/
def constructibleComplexes : ObjectProperty (DerivedCategory (X.Sheaf (ModuleCat.{0} k))) :=
  fun K => DerivedCategory.TStructure.t.bounded K ∧ ∃ i, ∀ n : ℤ,
    (∀ x ∉ E.piece i, IsZero (((DerivedCategory.homologyFunctor _ n).obj K).presheaf.stalk x)) ∧
      AlgebraicGeometry.Scheme.IsConstructibleSheaf (P.structureMap i)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (P.inclusion i)).obj
          ((DerivedCategory.homologyFunctor _ n).obj K))

/-- The constructible derived category `D(X)` of the ind-variety `X` (`D(Gr)`, `D(Fℓ)`, `D(F̃ℓ)`).
See more: Bezrukavnikov, Two geometric realizations of the affine Hecke algebra, §1.2.1, note 3.
Catalogue: rt-def-constructible-derived-categories-d-d-d. -/
abbrev ConstructibleDerivedCategory :=
  (E.constructibleComplexes P k).FullSubcategory

end Constructible

variable {X : TopCat.{u}} (E : X.Exhaustion)

/-- The pieces as a diagram `ℕ ⥤ TopCat`: `i ↦ Xᵢ`, `i ≤ j ↦ (Xᵢ ↪ Xⱼ)`.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §1.7.
Catalogue: rt-def-cohomology-h-k-grassmannian. -/
def pieces : ℕ ⥤ TopCat.{u} where
  obj i := TopCat.of (E.piece i)
  map h := TopCat.ofHom ⟨inclusion (E.monotone_piece (leOfHom h)), continuous_inclusion _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `H^k(X) := lim←ᵢ H^k(Xᵢ)` along the restrictions, for `H` a cohomology theory in degree `k`.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §1.7.
Catalogue: rt-def-cohomology-h-k-grassmannian. -/
def cohomology {R : Type u} [Ring R] (H : TopCat.{u}ᵒᵖ ⥤ ModuleCat.{u} R) : ModuleCat.{u} R :=
  limit (E.pieces.op ⋙ H)

end TopCat.Exhaustion

namespace CategoryTheory

/-- The monodromy of `I²`-monodromic sheaves: on each `F` a homomorphism from
`π₁(T × T) = Λ × Λ` (`Λ = X_*(T)`) to `Aut F`, natural in `F`.
See more: Bezrukavnikov, Two geometric realizations of the affine Hecke algebra, §11.5.
Catalogue: rt-def-category-d-1-2-i-monodromic-sheaves-fixed-generalized-monodr. -/
structure MonodromicStructure (k : Type w) [Field k] (Λ : Type w') [AddCommGroup Λ] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] where
  /-- The monodromy action on `F`. -/
  monodromy (F : C) : Multiplicative (Λ × Λ) →* (End F)ˣ
  /-- Morphisms commute with monodromy. -/
  comm {F G : C} (f : F ⟶ G) (l : Multiplicative (Λ × Λ)) :
    f ≫ (monodromy G l : End G) = (monodromy F l : End F) ≫ f

namespace MonodromicStructure

variable {k : Type w} [Field k] {Λ : Type w'} [AddCommGroup Λ] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] (M : MonodromicStructure k Λ C)

/-- `F` has generalized monodromy eigenvalues `(θ₁, θ₂) ∈ Ť²` (`θ : Λ → kˣ`): for every `λ`,
`μ(λ, 0) − θ₁(λ)` and `μ(0, λ) − θ₂(λ)` are nilpotent in `End F`.
See more: Bezrukavnikov, Two geometric realizations of the affine Hecke algebra, §11.5.
Catalogue: rt-def-category-d-1-2-i-monodromic-sheaves-fixed-generalized-monodr. -/
def HasGeneralizedEigenvalues (θ₁ θ₂ : Multiplicative Λ →* kˣ) : ObjectProperty C := fun F =>
  ∀ l : Λ, IsNilpotent ((M.monodromy F (Multiplicative.ofAdd (l, 0)) : End F) -
      algebraMap k (End F) (θ₁ (Multiplicative.ofAdd l))) ∧
    IsNilpotent ((M.monodromy F (Multiplicative.ofAdd (0, l)) : End F) -
      algebraMap k (End F) (θ₂ (Multiplicative.ofAdd l)))

/-- `D_{θ₁,θ₂}`: the monodromic sheaves with generalized monodromy eigenvalues `(θ₁, θ₂)`.
See more: Bezrukavnikov, Two geometric realizations of the affine Hecke algebra, §11.5.
Catalogue: rt-def-category-d-1-2-i-monodromic-sheaves-fixed-generalized-monodr. -/
abbrev FixedMonodromy (θ₁ θ₂ : Multiplicative Λ →* kˣ) :=
  (M.HasGeneralizedEigenvalues θ₁ θ₂).FullSubcategory

end MonodromicStructure
end CategoryTheory

namespace EquivariantCohomology

variable {k : Type u} [Field k] {σ : Type u} (t : σ → k) (E : Type u) [AddCommGroup E]
  [Module (MvPolynomial σ k) E] [Module k E] [IsScalarTower k (MvPolynomial σ k) E]

/-- The specialized cohomology `H_t(M) = H_T^*(M) / I_t H_T^*(M)`, `E = H_T^*(M)` a module over
`H_T^*(pt) = k[𝔱]` (coordinates `σ`) and `I_t` the ideal of `t ∈ 𝔱`.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §8.5, (8.5.1).
Catalogue: rt-def-canonical-filtration-specialized-equivariant-cohomology. -/
abbrev specialization : Type u :=
  E ⧸ (RingHom.ker (MvPolynomial.eval t) • (⊤ : Submodule (MvPolynomial σ k) E))

/-- The canonical filtration: `Wᵢ H_t(M)` is the image of `⊕_{j ≤ i} H_T^j(M)`, `H j = H_T^j(M)`.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §8.5, (8.5.1).
Catalogue: rt-def-canonical-filtration-specialized-equivariant-cohomology. -/
def canonicalFiltration (H : ℤ → Submodule k E) (i : ℤ) : Submodule k (specialization t E) :=
  (⨆ j ≤ i, H j).map ((Submodule.mkQ _).restrictScalars k)

end EquivariantCohomology
