import Canon.AlgebraicGeometry.Stack.QuotientStack.Perfect
import Canon.AlgebraicGeometry.Group.Torsor.Galois
import Canon.AlgebraicGeometry.IndCoh.Singularities
import Canon.RingTheory.Coalgebra.Comodule
import Canon.RingTheory.Hochschild.Basic
import Canon.AlgebraicGeometry.Stack.BunG.Higgs
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Regular.RegularSequence

universe u

open CategoryTheory Limits MvPolynomial TensorProduct

noncomputable section

namespace AlgebraicGeometry.QuasiSmooth

variable (A : Type u) [CommRing A] (σ : Type) (m : ℕ)

/-- A syntomic presentation `B = A[x_σ]/(f₁, …, f_m)` of `X = Spec B → S = Spec A`, `σ` finite:
the `fᵢ` form a weakly regular sequence and `B` is flat over `A` (so `A → B` is flat, of finite
presentation and lci).
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, Definition VIII.2.6.
Catalogue: nt-def-derived-singular-locus-arinkin-gaitsgory-singular-support-sc. -/
structure SyntomicPresentation [Finite σ] where
  /-- The relations `f₁, …, f_m`. -/
  f : Fin m → MvPolynomial σ A
  isWeaklyRegular : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ A) (List.ofFn f)
  flat : Module.Flat A (MvPolynomial σ A ⧸ Ideal.span (Set.range f))

variable {A σ m}

/-- The singular scheme `Sing_{X/S} → X`, representing `T/X ↦ H^{-1}(L_{X/S} ⊗^L 𝒪_T)`:
`Spec Sym_B H¹(L^∨_{B/A}) = Spec B[y₁, …, y_m]/(∑ⱼ ∂fⱼ/∂xᵢ · yⱼ)`, over `X` by `xᵢ ↦ xᵢ`.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, Definition VIII.2.6.
Catalogue: nt-def-derived-singular-locus-arinkin-gaitsgory-singular-support-sc. -/
def SyntomicPresentation.singLocus [Finite σ] (P : SyntomicPresentation A σ m) :
    Spec (.of (SingRing P.f)) ⟶ Spec (.of (MvPolynomial σ A ⧸ Ideal.span (Set.range P.f))) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (rename Sum.inl).toRingHom
    (Ideal.span_le.2 fun _ ⟨j, hj⟩ => Ideal.subset_span (Or.inl ⟨j, by
      simp only [← hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]⟩))))

variable {k : Type u} [CommRing k] {τ : Type} [Fintype τ] {f : τ → MvPolynomial σ k}
  {H : Type*} [CommRing H] [HopfAlgebra k H] {𝔤 : Type*} [AddCommGroup 𝔤] [Module k 𝔤]
  (ad : RightComodule k H 𝔤)

variable (f) in
/-- The nilpotent locus of `Sing`: the `ξ` whose image `∑ⱼ yⱼ(ξ) e j ∈ ĝ^*` lies in the nilpotent
cone, where every `Ĝ`-invariant polynomial takes its value at `0`; for reductive `Ĝ` these are the
orbits whose closure contains `0`. Here `Ĝ = Spec H` is a group scheme over `k`, and its adjoint
representation is the comodule `ĝ`. The polynomials on `ĝ^*` are the elements of `Sym ĝ`, and `p` is
invariant if the coaction sends it to `p ⊗ 1`. So it is invariant under the group scheme: over a
finite field invariance under the points of `Ĝ` says less.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §I.10, unnumbered.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, Definition 3.12(1).
Catalogue: nt-def-nilpotent-singular-support. -/
def nilpotentLocus (e : τ → Module.Dual k 𝔤) : Set (PrimeSpectrum (SingRing f)) :=
  {ξ | ∀ p : SymmetricAlgebra k 𝔤,
    SymmetricAlgebra.lift ((SymmetricAlgebra.ι k 𝔤).rTensor H ∘ₗ ad.coact) p = p ⊗ₜ[k] 1 →
      SymmetricAlgebra.lift (∑ j, (e j).smulRight
          (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X (Sum.inr j))))
        (p - algebraMap k _ (SymmetricAlgebra.algebraMapInv p)) ∈ ξ.asIdeal}

variable {E : Type*} [Category E] [Preadditive E] [HasShift E ℤ]

/-- `D^{b,qc}_{coh,Nilp}`: the coherent objects with nilpotent singular support,
`SingSupp(M) ⊆` the nilpotent locus.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §I.10, unnumbered.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, Definition 3.12(1).
Catalogue: nt-def-nilpotent-singular-support. -/
def CohomologicalOperators.nilpotentSingSupp (d : CohomologicalOperators f E)
    (e : τ → Module.Dual k 𝔤) : ObjectProperty d.isCoh.FullSubcategory :=
  fun M => d.singSupp M ⊆ nilpotentLocus f ad e

end AlgebraicGeometry.QuasiSmooth

namespace LieAlgebra

variable {R : Type u} [CommRing R] {L : Type u} [LieRing L] [LieAlgebra R L]
  {D : Type u} [AddCommGroup D] [Module R D]

/-- The differential `x ↦ [x, φ]` of `ad(E, φ)`, `L → L ⊗ D`, for `φ ∈ L ⊗ D`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §4.14, p. 82-83, prose.
Catalogue: nt-con-deformation-complex-of-a-higgs-bundle. -/
def higgsDifferential (φ : L ⊗[R] D) : L →ₗ[R] L ⊗[R] D where
  toFun x := (ad R L x).rTensor D φ
  map_add' x y := by simp only [map_add, LinearMap.rTensor_add, LinearMap.add_apply]
  map_smul' c x := by
    simp only [map_smul, LinearMap.rTensor_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The deformation complex `ad(E, φ) = [ad(E) → ad(E) ⊗ D]`, `x ↦ [x, φ]`, in degrees `-1, 0`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §4.14, p. 82-83, prose.
Catalogue: nt-con-deformation-complex-of-a-higgs-bundle. -/
def deformationComplex (φ : L ⊗[R] D) : CochainComplex (ModuleCat.{u} R) ℤ :=
  HomologicalComplex.double (ModuleCat.ofHom (higgsDifferential φ))
    (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)

/-- The fibre at `(E, φ)` of `L_{[𝔤_D/G]/X}`: `[(ad(E) ⊗ D)^∨ → ad(E)^∨]`, the transpose of
`x ↦ [x, φ]`, in degrees `0, 1` (`RHom` of it is `ad(E, φ)`).
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §4.14, p. 82, prose.
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
def higgsCotangentComplex (φ : L ⊗[R] D) : CochainComplex (ModuleCat.{u} R) ℤ :=
  HomologicalComplex.double (ModuleCat.ofHom (higgsDifferential φ).dualMap)
    (show (ComplexShape.up ℤ).Rel 0 1 from rfl)

end LieAlgebra

namespace AlgebraicGeometry.Scheme

open Opposite

variable {X : Scheme.{u}} (G Gm LD 𝔤 : Over X) [GrpObj G] [GrpObj Gm] [RightActObj Gm LD]
  [ModObj Gm 𝔤] [RightActObj G 𝔤]

/-- The twist `𝔤_D = L_D ×^{𝔾_m} 𝔤` of `𝔤` by the `𝔾_m`-torsor `L_D` of `D` (`𝔾_m` acting on
`𝔤` by homotheties), with the `G`-action `[t, x] γ = [t, x γ]` descended from the adjoint one.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §4.14, p. 82, prose.
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
structure TwistedAdjointQuotient [IsTorsor Gm LD] where
  /-- `𝔤_D = L_D ×^{𝔾_m} 𝔤`. -/
  twist : ContractedProduct Gm LD 𝔤
  /-- The right `G`-action on `𝔤_D`. -/
  [rightActObj : RightActObj G twist.obj]
  mk_act : ∀ {U : Over X} (t : U ⟶ LD) (x : U ⟶ 𝔤) (γ : U ⟶ G),
    CartesianMonoidalCategory.lift
        (show U ⟶ twist.obj from (twist.π.app (op U)).hom (Quot.mk _ (t, x))) γ ≫
        RightActObj.act =
      (twist.π.app (op U)).hom (Quot.mk _ (t, CartesianMonoidalCategory.lift x γ ≫
        RightActObj.act))

attribute [instance] TwistedAdjointQuotient.rightActObj

/-- The stack `[𝔤_D/G]` over `X`: `G`-torsors `P → U` with a `G`-map `P → 𝔤_D`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §4.14, p. 82, prose.
Catalogue: nt-con-twisted-adjoint-quotient-stack-g-d-g-and-its-cotangent-compl. -/
abbrev TwistedAdjointQuotient.Stack {G Gm LD 𝔤 : Over X} [GrpObj G] [GrpObj Gm]
    [RightActObj Gm LD] [ModObj Gm 𝔤] [RightActObj G 𝔤] [IsTorsor Gm LD]
    (T : TwistedAdjointQuotient G Gm LD 𝔤) : Type (u + 1) :=
  HomotopyOrbit G T.twist.obj

end AlgebraicGeometry.Scheme

namespace Nat

/-- `ℓ` is `Ĝ`-banal (for `q` and `n = f_{E''/E}`): `ℓ` is prime, `ℓ ∤ q` (FS's standing
`ℓ ≠ p` of Ch. VIII, `q` a power of `p`; DHKM define banal only for `ℓ ≠ p`) and
`ℓ ∤ q^{dn} - 1` for every degree `d` of `Ĝ`; for `GL_m`, `degrees = {1, …, m}`.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 285, prose.
See more: Dat–Helm–Kurinczuk–Moss, Moduli of Langlands parameters, Definition 5.27, Lemma 5.28.
Catalogue: nt-def-g-banal-prime. -/
def IsBanalPrime (degrees : Multiset ℕ) (q n ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ¬ ℓ ∣ q ∧ ∀ d ∈ degrees, ¬ ℓ ∣ q ^ (d * n) - 1

end Nat
