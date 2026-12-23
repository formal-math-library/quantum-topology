import Canon.AlgebraicGeometry.Group.Reductive
import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.RingTheory.PiTensorProduct

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

def IsSingleWeylOrbit (S : Set M) : Prop :=
  ∀ μ ∈ S, ∀ ν ∈ S, ∃ w : P.weylGroup, w • μ = ν

namespace Base

variable {P} (b : P.Base)

def RationalDominanceLE (x y : M) : Prop :=
  (1 : ℚ) ⊗ₜ[ℤ] (y - x) ∈
    PointedCone.hull ℚ ((fun i => (1 : ℚ) ⊗ₜ[ℤ] P.root i) '' (b.support : Set ι))

def IsDominant (x : M) : Prop :=
  ∀ i ∈ b.support, 0 ≤ P.toLinearMap x (P.coroot i)

def rhoCheck : ℚ ⊗[ℤ] N :=
  (2⁻¹ : ℚ) • ∑ᶠ (i) (_ : b.IsPos i), (1 : ℚ) ⊗ₜ[ℤ] P.coroot i

end Base

end RootPairing

namespace HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Dynamic

variable (l : H →ₐc[k] LaurentPolynomial k) (R : Type*) [CommRing R] [Algebra k R]

def conjByCocharacter : Points k H R →* Points k H (LaurentPolynomial R) :=
  (MulAut.conj (pointsMap k H (AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ
    (AddMonoidAlgebra.of R ℤ)) (Points.ofAlgHom k H (l : H →ₐ[k] LaurentPolynomial k)))
  ).toMonoidHom.comp (pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R)))

def dynamicParabolic : Subgroup (Points k H R) :=
  (pointsMap k H ((Polynomial.toLaurentAlg (R := R)).restrictScalars k)).range.comap
    (conjByCocharacter l R)

def dynamicLevi : Subgroup (Points k H R) :=
  (pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R))).range.comap
    (conjByCocharacter l R)

end Dynamic

def tupleEval {R : Type*} [CommRing R] [Algebra k R] {n : ℕ} (g : Fin n → Points k H R) :
    (⨂[k] _ : Fin n, H) →ₐ[k] R :=
  PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra k (Fin n) R).compLinearMap
    fun i => (g i).val.ofConv.toLinearMap)
    (by simp only [MultilinearMap.compLinearMap_apply, Pi.one_apply, AlgHom.toLinearMap_apply,
      map_one, MultilinearMap.mkPiAlgebra_apply, Finset.prod_const_one])
    (fun x y => by simp only [MultilinearMap.compLinearMap_apply, Pi.mul_apply,
      AlgHom.toLinearMap_apply, map_mul, MultilinearMap.mkPiAlgebra_apply, Finset.prod_mul_distrib])

variable (H) in
def simultaneousConjInvariants (n : ℕ) : Subalgebra k (⨂[k] _ : Fin n, H) :=
  ⨅ (R : CommAlgCat.{u} k) (h : Points k H R) (g : Fin n → Points k H R),
    AlgHom.equalizer (tupleEval fun i => h * g i * h⁻¹) (tupleEval g)

variable (H) in
def simultaneousConjQuotient (n : ℕ) : AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Spec (CommRingCat.of (simultaneousConjInvariants (k := k) H n))

variable (H) in
def simultaneousConjQuotientMap (n : ℕ) :
    AlgebraicGeometry.Spec (.of (⨂[k] _ : Fin n, H)) ⟶ simultaneousConjQuotient (k := k) H n :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (simultaneousConjInvariants H n).val.toRingHom)

def IsSemisimpleTuple {n : ℕ} (g : Fin n → Points k H k) : Prop :=
  ∀ l : H →ₐc[k] LaurentPolynomial k, (∀ i, g i ∈ dynamicParabolic l k) →
    ∃ p ∈ dynamicParabolic l k, ∀ i, p⁻¹ * g i * p ∈ dynamicLevi l k

def IsEquivariant {V M : Type u} [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    (ρ : Representation (convPointsFunctor k H) V) (σ : Representation (convPointsFunctor k H) M)
    (f : V →ₗ[k] M) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : Points k H R),
    (Units.val (α := Module.End R (R ⊗[k] M)) ((σ.app R).hom g)) ∘ₗ f.baseChange R =
      f.baseChange R ∘ₗ Units.val (α := Module.End R (R ⊗[k] V)) ((ρ.app R).hom g)

namespace SplitReductiveGroup

variable {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) {V : Type u} [AddCommGroup V]
  [Module k V]

def borelSubgroup (b : G.rootDatum.Base) (R : Type*) [CommRing R] [Algebra k R] :
    Subgroup (Points k H R) :=
  dynamicParabolic ((G.cocharacter (∑ᶠ (i) (_ : b.IsPos i), G.rootDatum.coroot i)).comp G.torus) R

def weightSpace (ρ : Representation (convPointsFunctor k H) V) (μ : X) : Submodule k V :=
  LinearMap.ker ((Units.val (α := Module.End (AddMonoidAlgebra k X) (AddMonoidAlgebra k X ⊗[k] V))
      ((ρ.app (CommAlgCat.of k (AddMonoidAlgebra k X))).hom
        (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) (AddMonoidAlgebra.of k X)))
    ).restrictScalars k ∘ₗ TensorProduct.mk k _ V 1 -
      TensorProduct.mk k _ V (AddMonoidAlgebra.single μ 1))

def IsWeylModule (b : G.rootDatum.Base) (l : X) (ρ : Representation (convPointsFunctor k H) V)
    (v : V) : Prop :=
  b.IsDominant l ∧ v ∈ G.weightSpace ρ l ∧
    (∀ μ, G.weightSpace ρ μ ≠ ⊥ → b.RationalDominanceLE μ l) ∧
    ∀ (M : Type u) [AddCommGroup M] [Module k M] (σ : Representation (convPointsFunctor k H) M),
      (∀ μ, G.weightSpace σ μ ≠ ⊥ → b.RationalDominanceLE μ l) →
        ∀ m ∈ G.weightSpace σ l, ∃! f : V →ₗ[k] M, IsEquivariant ρ σ f ∧ f v = m

end SplitReductiveGroup

end HopfAlgebra
