import Canon.AlgebraicGeometry.Variety.Smooth
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Kaehler.Basic

noncomputable section

universe u v w

open IsLocalRing CategoryTheory

namespace IsLocalRing

/-- The geometric fibre `T_x(M) = M/𝔪M` of a module `M` over a local ring `R = 𝒪_{X,x}` (the
stalk `F_x` of an `𝒪_X`-module); a vector space over the residue field `R/𝔪`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2, p. 45, prose.
Catalogue: rt-con-fibre-sheaf-point. -/
abbrev GeometricFiber (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v) [AddCommGroup M]
    [Module R M] : Type v :=
  M ⧸ (maximalIdeal R • ⊤ : Submodule R M)

/-- The `κ(x)`-vector space structure on the geometric fibre `GeometricFiber R M = M/𝔪M`,
`r̄ • [m] = [r • m]`, well defined since `𝔪` kills `M/𝔪M`; stated on the carrier `M ⧸ 𝔪 • ⊤`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2, p. 45, prose.
Catalogue: rt-con-fibre-sheaf-point. -/
instance GeometricFiber.instModuleResidueField (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    Module (ResidueField R) (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) :=
  inferInstanceAs (Module (R ⧸ maximalIdeal R) (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)))

/-- The `κ(x)`-structure on the geometric fibre `M/𝔪M` restricts to its `R`-module structure.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2, p. 45, prose.
Catalogue: rt-con-fibre-sheaf-point. -/
instance GeometricFiber.instIsScalarTowerResidueField (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsScalarTower R (ResidueField R) (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) where
  smul_assoc r c m := by
    induction c using Submodule.Quotient.induction_on with | H s => ?_
    induction m using Submodule.Quotient.induction_on with | H m => ?_
    exact congrArg (Submodule.Quotient.mk (p := (maximalIdeal R • ⊤ : Submodule R M)))
      (mul_smul r s m)

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [IsLocalRing R] [Algebra k R]

/-- The value `f(x) ∈ k` of a germ `f ∈ R = 𝒪_{X,x}` at a `k`-rational point (`hR`): its residue
class in `κ(x)`, read in `k` through the isomorphism `k ≅ κ(x)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 69, prose.
Catalogue: rt-con-canonical-map-fiber-tangent-sheaf-zariski-tangent-space. -/
def evalAtClosedPoint (hR : Function.Surjective (algebraMap k (ResidueField R))) : R →ₗ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (ResidueField R))
    ⟨(algebraMap k (ResidueField R)).injective, hR⟩).symm.toLinearMap ∘ₗ
    (IsScalarTower.toAlgHom k R (ResidueField R)).toLinearMap

/-- The tangent vector `T(x) ∈ T_x(X) = (𝔪ₓ/𝔪ₓ²)^*` of a vector field germ `T ∈ Der_k(𝒪_{X,x})`,
determined by `T(x)(df(x)) = T(f)(x)`; `T ↦ T(x)` is `k`-linear.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 69, prose.
Catalogue: rt-con-canonical-map-fiber-tangent-sheaf-zariski-tangent-space. -/
def derivationToTangent (hR : Function.Surjective (algebraMap k (ResidueField R))) :
    Derivation k R R →ₗ[k] ZariskiTangentSpace k R where
  toFun D := Ideal.Cotangent.lift
    (evalAtClosedPoint hR ∘ₗ (D : R →ₗ[k] R) ∘ₗ (maximalIdeal R).subtype.restrictScalars k)
    fun a b ↦ by
      change evalAtClosedPoint hR (D ((a : R) * b)) = 0
      simp [evalAtClosedPoint, Derivation.leibniz, ResidueField.algebraMap_eq,
        (residue_eq_zero_iff _).2 a.2, (residue_eq_zero_iff _).2 b.2]
  map_add' D₁ D₂ := LinearMap.ext fun v ↦ by
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ v
    simp
  map_smul' c D := LinearMap.ext fun v ↦ by
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ v
    simp

/-- The canonical linear map `𝒪ₓ/𝔪ₓ ⊗ T_{X,x} → T_x(X)` from the geometric fibre of the tangent
sheaf at a `k`-rational point to the Zariski tangent space, induced by `T ↦ T(x)`; the domain
is `GeometricFiber R (Derivation k R R)`, written out.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 69, prose.
Catalogue: rt-con-canonical-map-fiber-tangent-sheaf-zariski-tangent-space. -/
def geometricFiberToTangent (hR : Function.Surjective (algebraMap k (ResidueField R))) :
    Derivation k R R ⧸ (maximalIdeal R • ⊤ : Submodule R (Derivation k R R)) →ₗ[k]
      ZariskiTangentSpace k R :=
  ((maximalIdeal R • ⊤ : Submodule R (Derivation k R R)).restrictScalars k).liftQ
      (derivationToTangent hR) (by
        intro D hD
        rw [Submodule.restrictScalars_mem] at hD
        rw [LinearMap.mem_ker]
        refine Submodule.smul_induction_on hD (fun r hr D' _ ↦ ?_)
          fun D₁ D₂ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]
        refine LinearMap.ext fun v ↦ ?_
        obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ v
        simp [derivationToTangent, evalAtClosedPoint, ResidueField.algebraMap_eq,
          (residue_eq_zero_iff _).2 hr]) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k _).symm.toLinearMap

end IsLocalRing

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The geometric fibre `T_x(F) = F_x/𝔪ₓF_x` of an `𝒪_X`-module `F` at a point `x`: the
geometric fibre of the stalk `F_x` over the local ring `𝒪_{X,x}`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2, p. 45, prose.
Catalogue: rt-con-fibre-sheaf-point. -/
abbrev GeometricFiber (F : X.Modules) (x : X) : Type u :=
  IsLocalRing.GeometricFiber (X.presheaf.stalk x)
    ↑(TopCat.Presheaf.stalk (C := Ab.{u}) (show _root_.PresheafOfModules.{u}
      (X.presheaf ⋙ forget₂ CommRingCat RingCat) from F.val).presheaf x)

/-- The action `T_x(φ) : T_x(F) → T_x(G)` of a morphism `φ : F ⟶ G` of `𝒪_X`-modules on
geometric fibres: the stalk map `φ_x : F_x → G_x`, linear over `𝒪_{X,x}`, followed by the
induced map `F_x/𝔪ₓF_x → G_x/𝔪ₓG_x`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2, p. 45, prose.
Catalogue: rt-con-fibre-sheaf-point. -/
def GeometricFiber.map {F G : X.Modules} (φ : F ⟶ G) (x : X) :
    GeometricFiber F x →ₗ[X.presheaf.stalk x] GeometricFiber G x :=
  Submodule.mapQ _ _
    { toFun := ((TopCat.Presheaf.stalkFunctor Ab x).map φ.mapPresheaf).hom
      map_add' := map_add _
      map_smul' := fun r m ↦ by
        obtain ⟨U, hU, r, rfl⟩ := X.presheaf.exists_germ_eq r
        obtain ⟨V, hVU, hV, m, rfl⟩ := F.presheaf.exists_le_germ_eq m hU
        rw [← X.presheaf.germ_res_apply (homOfLE hVU) x hV r]
        erw [← PresheafOfModules.germ_smul, TopCat.Presheaf.stalkFunctor_map_germ_apply,
          TopCat.Presheaf.stalkFunctor_map_germ_apply, Hom.app_smul,
          PresheafOfModules.germ_smul]
        rfl }
    (Submodule.smul_top_le_comap_smul_top _ _)

end AlgebraicGeometry.Scheme.Modules

namespace Algebra

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The cotangent sheaf over an affine open `U` with ring `A = R(U)`: the `A`-dual
`T*_X(U) = Hom_A(T_X(U), A)` of the module of vector fields `T_X(U) = Der_k(A)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 70, prose.
Catalogue: rt-def-cotangent-sheaf. -/
abbrev CotangentModule : Type v := Module.Dual A (Derivation k A A)

/-- A coordinate system `(f₁, …, fₙ; D₁, …, Dₙ)` on an affine open `U` with ring `A = R(U)`:
regular functions `fᵢ` and vector fields `Dᵢ` with `Dᵢ(fⱼ) = δᵢⱼ` which, as Theorem 2.9 provides,
span the vector fields: every `D` is `∑ D(fᵢ) Dᵢ`, so `(Dᵢ)` is a basis of `T_X(U)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 68, prose.
Catalogue: rt-def-local-coordinate-system. -/
structure CoordinateSystem (n : ℕ) where
  /-- The coordinate functions `f₁, …, fₙ`. -/
  coord : Fin n → A
  /-- The coordinate vector fields `D₁, …, Dₙ`. -/
  vectorField : Fin n → Derivation k A A
  vectorField_coord (i j : Fin n) : vectorField i (coord j) = if i = j then 1 else 0
  eq_sum (D : Derivation k A A) : D = ∑ i, D (coord i) • vectorField i

end Algebra

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The tangent bundle `T(U) = Spec Sym_A(Ω_{A/k})` of the affine variety `U = Spec A`; its
points over `x` with values in `κ(x)` are the tangent vectors `ξ ∈ T_x(U)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 69–70, prose.
Catalogue: rt-con-tangent-bundle. -/
def tangentBundle : Scheme.{v} := Spec (.of (SymmetricAlgebra A Ω[A⁄k]))

/-- The bundle projection `p : T(U) → U`, `(x, ξ) ↦ x`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 69–70, prose.
Catalogue: rt-con-tangent-bundle. -/
def tangentBundle.proj : tangentBundle k A ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A _))

/-- The zero section `i : U → T(U)`, `x ↦ (x, 0)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 69–70, prose.
Catalogue: rt-con-tangent-bundle. -/
def tangentBundle.zeroSection : Spec (.of A) ⟶ tangentBundle k A :=
  Spec.map (CommRingCat.ofHom SymmetricAlgebra.algebraMapInv.toRingHom)

/-- The cotangent bundle `T*(U) = Spec Sym_A(Der_k A)` of the affine variety `U = Spec A`; its
points over `x` with values in `κ(x)` are the cotangent vectors `ω ∈ T*_x(U)` when `U` is smooth.
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 70–71, prose.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §F.6.1.
Catalogue: rt-con-cotangent-bundle. -/
def cotangentBundle : Scheme.{v} := Spec (.of (SymmetricAlgebra A (Derivation k A A)))

/-- The bundle projection `π : T*(U) → U`, `(x, ω) ↦ x`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 70–71, prose.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §F.6.1.
Catalogue: rt-con-cotangent-bundle. -/
def cotangentBundle.proj : cotangentBundle k A ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A _))

/-- The zero section `ι : U → T*(U)`, `x ↦ (x, 0)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, pp. 70–71, prose.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §F.6.1.
Catalogue: rt-con-cotangent-bundle. -/
def cotangentBundle.zeroSection : Spec (.of A) ⟶ cotangentBundle k A :=
  Spec.map (CommRingCat.ofHom SymmetricAlgebra.algebraMapInv.toRingHom)

end AlgebraicGeometry

namespace Derivation

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]

/-- The Lie derivative `L_ξ ω` of a top-degree form `ω`, seen as an alternating `A`-multilinear
form on vector fields, along a vector field `ξ`, evaluated on `η₁, …, ηₙ`:
`(L_ξ ω)(η₁ ∧ … ∧ ηₙ) = ξ(ω(η₁ ∧ … ∧ ηₙ)) − ∑ᵢ ω(η₁ ∧ … ∧ [ξ, ηᵢ] ∧ … ∧ ηₙ)`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, pp. 8–9, prose.
Catalogue: rt-con-lie-derivative. -/
def lieDerivative (ξ : Derivation k A A) {n : ℕ} (ω : Derivation k A A [⋀^Fin n]→ₗ[A] A)
    (η : Fin n → Derivation k A A) : A :=
  ξ (ω η) - ∑ i, ω (Function.update η i ⁅ξ, η i⁆)

end Derivation
