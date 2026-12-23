import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct


noncomputable section

universe u v w

open TensorProduct

namespace LieAlgebra

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

def IsInvariantPairing (c : L ⊗[R] L) : Prop :=
  TensorProduct.comm R L L c = c ∧ (∀ x : L, ⁅x, c⁆ = 0) ∧
    Function.Bijective fun ξ : Module.Dual R L => TensorProduct.lid R L (ξ.rTensor L c)

def cartanTrivector (c : L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) :=
  ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) (c ⊗ₜ c)

def IsClassicalTwist (c t : L ⊗[R] L) : Prop :=
  IsInvariantPairing R c ∧ t ∈ Submodule.span R {s | ∃ a b : L, s = a ⊗ₜ b - b ⊗ₜ a} ∧
    classicalYangBaxter R t = -cartanTrivector R c

end LieAlgebra

def Module.End.HasFlipSymmetricPart (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V]
    [Module R V] (r : Module.End R V ⊗[R] Module.End R V) : Prop :=
  TensorProduct.lift (TensorProduct.mapBilinear (RingHom.id R) V V V V)
      (r + TensorProduct.comm R _ _ r) =
    (TensorProduct.comm R V V).toLinearMap

namespace HopfAlgebra

section Generic

variable {R : Type u} [CommRing R] {H : Type v} [AddCommGroup H] [Module R H]
  {A : Type w} [AddCommGroup A] [Module R A]

def coactionField (ρ : A →ₗ[R] H ⊗[R] A) : Module.Dual R H →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun D f => TensorProduct.lid R A (D.rTensor A (ρ f)))
    (fun D D' f => by simp only [LinearMap.rTensor_add, LinearMap.add_apply, map_add])
    (fun c D f => by simp only [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul])
    (fun D f f' => by simp only [map_add]) (fun c D f => by simp only [map_smul])

variable {L : Type*} [AddCommGroup L] [Module R L] {B : Type w} [CommRing B] [Algebra R B]

def wedgeBracket (α β : L →ₗ[R] B →ₗ[R] B) : L ⊗[R] L →ₗ[R] B →ₗ[R] B →ₗ[R] B :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y => (LinearMap.mul R B).compl₁₂ (α x) (β y) -
      ((LinearMap.mul R B).compl₁₂ (α x) (β y)).flip)
    (fun _ _ _ => by ext; simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']; ring)
    (fun _ _ _ => by ext; simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', smul_sub])
    (fun _ _ _ => by ext; simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']; ring)
    (fun _ _ _ => by ext; simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', smul_sub])

def trivectorBracket (α : L →ₗ[R] B →ₗ[R] B) (φ : L ⊗[R] (L ⊗[R] L)) (f g h : B) : B :=
  TensorProduct.lift ((LinearMap.mul R B).compl₁₂ (α.flip f)
    (TensorProduct.lift ((LinearMap.mul R B).compl₁₂ (α.flip g) (α.flip h)))) φ

end Generic

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The conjugation action of a group on itself, on functions: the coaction
`f ↦ f₍₁₎ S(f₍₃₎) ⊗ f₍₂₎`, that is the function `(g, h) ↦ f (g h g⁻¹)`.

See more: ganev-jordan-safronov p.11
See more: ganev-jordan-safronov p.10; ganev-jordan-safronov p.11 -/
def conjCoaction : H →ₗ[R] H ⊗[R] H :=
  TensorProduct.map (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) LinearMap.id ∘ₗ
    (TensorProduct.rightComm R H H H).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := H)).rTensor H ∘ₗ Coalgebra.comul

def fusionCoaction (ρ₁ ρ₂ : A →ₐ[R] H ⊗[R] A) : A →ₐ[R] H ⊗[R] A :=
  (Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' R) (AlgHom.id R A)).comp
    ((Algebra.TensorProduct.assoc R R R H H A).symm.toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R H) ρ₂).comp ρ₁))

def hamiltonianReductionRing (ρ : A →ₐ[R] H ⊗[R] A) (μ : H →ₐ[R] A) (ξ : H →ₐ[R] R) :
    Subalgebra R (A ⧸ Ideal.map μ (RingHom.ker ξ)) :=
  (AlgHom.equalizer ((Algebra.TensorProduct.map (AlgHom.id R H)
      (Ideal.Quotient.mkₐ R (Ideal.map μ (RingHom.ker ξ)))).comp ρ)
    (Algebra.TensorProduct.includeRight.comp
      (Ideal.Quotient.mkₐ R (Ideal.map μ (RingHom.ker ξ))))).map
      (Ideal.Quotient.mkₐ R (Ideal.map μ (RingHom.ker ξ)))

def hamiltonianReduction (ρ : A →ₐ[R] H ⊗[R] A) (μ : H →ₐ[R] A) (ξ : H →ₐ[R] R) :
    AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (hamiltonianReductionRing ρ μ ξ))

end Points

variable (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

def rightInvariantField :
    TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G :=
  coactionField Coalgebra.comul ∘ₗ TangentLieAlgebra.toDual R G

def leftInvariantField :
    TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G :=
  coactionField ((TensorProduct.comm R _ _).toLinearMap ∘ₗ Coalgebra.comul) ∘ₗ
    TangentLieAlgebra.toDual R G

def IsAdInvariant (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) : Prop :=
  ∀ f h : FunctionAlgebra R G,
    TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((rightInvariantField G).flip f)
      ((rightInvariantField G).flip h)) c =
    TensorProduct.lift ((LinearMap.mul R _).compl₁₂ ((leftInvariantField G).flip f)
      ((leftInvariantField G).flip h)) c

/-- The bracket of the bivector `π_{STS,φ} = ∑ c^{ab} e_a^R ∧ e_b^L` on the group: the first leg
of `c` acts by right-invariant fields and the second by left-invariant fields. With the group
acting on itself by conjugation (`conjCoaction`) it is the bracket of the quasi-Poisson variety
`G_{STS,φ}`.

See more: ganev-jordan-safronov p.11
See more: ganev-jordan-safronov p.10; ganev-jordan-safronov p.11
Convention: `G` is any affine group scheme over a commutative ring and `c` any element of `𝔤 ⊗ 𝔤`; the source takes a connected reductive group and `c` symmetric, invariant and nondegenerate. -/
def stsBracket (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G :=
  wedgeBracket (rightInvariantField G) (leftInvariantField G) c

variable (A : Type w) [CommRing A] [Algebra R A]

/-- An affine `G`-variety `Spec A`: a left action of the affine group `G`, given on functions by
an algebra map `A → O(G) ⊗ A` that is coassociative and counital.

See more: standard textbooks -/
structure GVariety where
  coaction : A →ₐ[R] FunctionAlgebra R G ⊗[R] A
  coassoc : (Coalgebra.comul (R := R) (A := FunctionAlgebra R G)).rTensor A ∘ₗ
      coaction.toLinearMap =
    (TensorProduct.assoc R _ _ A).symm.toLinearMap ∘ₗ coaction.toLinearMap.lTensor _ ∘ₗ
      coaction.toLinearMap
  counit : (TensorProduct.lid R A).toLinearMap ∘ₗ
    (Coalgebra.counit (R := R) (A := FunctionAlgebra R G)).rTensor A ∘ₗ coaction.toLinearMap =
      LinearMap.id

structure QuasiPoissonGVariety
    (φ : TangentLieAlgebra R G ⊗[R] (TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G))
    extends GVariety G A where
  bracket : A →ₗ[R] A →ₗ[R] A
  bracket_self (f : A) : bracket f f = 0
  leibniz (f g h : A) : bracket f (g * h) = bracket f g * h + g * bracket f h
  invariant (f g : A) : coaction (bracket f g) = TensorProduct.map (LinearMap.mul' R _)
    (TensorProduct.lift bracket) (tensorTensorTensorComm R _ _ _ _ (coaction f ⊗ₜ coaction g))
  jacobi (f g h : A) : bracket f (bracket g h) + bracket g (bracket h f) + bracket h (bracket f g) =
    -trivectorBracket (coactionField coaction.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G) φ f g h

structure PoissonGVariety (P : PoissonGroup R G) extends GVariety G A, PoissonAlgebra R A where
  poissonAction (f g : A) : coaction (bracket f g) =
    (TensorProduct.map (LinearMap.mul' R (FunctionAlgebra R G)) (TensorProduct.lift bracket) +
      TensorProduct.map (TensorProduct.lift P.bracket) (LinearMap.mul' R A) :
        (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) ⊗[R] (A ⊗[R] A) →ₗ[R]
          FunctionAlgebra R G ⊗[R] A) (tensorTensorTensorComm R _ _ _ _ (coaction f ⊗ₜ coaction g))

variable {G A}

def GVariety.action (X : GVariety G A) : TangentLieAlgebra R G →ₗ[R] A →ₗ[R] A :=
  coactionField X.coaction.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G

def GVariety.IsNondegenerate (X : GVariety G A) (π : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ D : Derivation R A A,
    (D : A →ₗ[R] A) ∈ Submodule.span A (Set.range X.action ∪ Set.range π)

/-- An affine quasi-Poisson `G`-variety is nondegenerate when the fields of the infinitesimal
action and the Hamiltonian fields of the bracket generate all vector fields.

Convention: affine algebraic form, `a ⊕ π^#` onto the tangent bundle read on functions, where it says that the `A`-span of the fields `a(x)` and `{f, -}` contains every derivation of `A`.

See more: standard textbooks -/
def QuasiPoissonGVariety.IsNondegenerate {φ} (X : QuasiPoissonGVariety G A φ) : Prop :=
  X.toGVariety.IsNondegenerate X.bracket

def PoissonGVariety.IsNondegenerate {P : PoissonGroup R G} (X : PoissonGVariety G A P) : Prop :=
  X.toGVariety.IsNondegenerate X.bracket

/-- The moment map identity for a tensor `r`: `μ` is equivariant for conjugation, and `{μ h, f}`
is the field of `r = ∑ x ⊗ y` paired with the infinitesimal action on `f`, that is
`∑ (x.f) μ(y^R h) + μ(x^L h) (y.f)` for the right- and left-invariant fields `z^R` and `z^L`.
Neither `ρ`, the bracket nor `r` is required to satisfy any law here.  The multiplicative moment
maps of a Poisson variety over a factorizable Poisson-Lie group are
`PoissonGVariety.IsMomentMap` of `Canon.Algebra.Lie.Bialgebra.MomentMap`, the case `r = t + c` of
this identity. -/
def IsMomentMapOfTensor (ρ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A)
    (bracket : A →ₗ[R] A →ₗ[R] A) (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (μ : FunctionAlgebra R G →ₐ[R] A) : Prop :=
  ρ.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor _ ∘ₗ conjCoaction ∧ ∀ h f,
    bracket (μ h) f = TensorProduct.lift
      ((LinearMap.mul R A).compl₁₂
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
          (μ.toLinearMap ∘ₗ (rightInvariantField G).flip h) +
        (LinearMap.mul R A).compl₁₂ (μ.toLinearMap ∘ₗ (leftInvariantField G).flip h)
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)) r

variable (A) in
/-- A Poisson `G`-variety with a map satisfying `IsMomentMapOfTensor` for the tensor `r`, which
is not tied to the Poisson structure `P` of `G`; the moment maps of a factorizable structure are
`PoissonGVariety.IsMomentMap`. -/
structure HamiltonianGPoissonVariety (P : PoissonGroup R G)
    (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) extends PoissonGVariety G A P where
  moment : FunctionAlgebra R G →ₐ[R] A
  isMomentMap : IsMomentMapOfTensor coaction bracket r moment

def fusionBracket (ρ₁ ρ₂ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A) (π : A →ₗ[R] A →ₗ[R] A)
    (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) : A →ₗ[R] A →ₗ[R] A :=
  π - wedgeBracket (coactionField ρ₁.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G)
    (coactionField ρ₂.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G) r

end HopfAlgebra
