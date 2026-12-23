import Canon.AlgebraicGeometry.Group.Torus.Induced
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.Topology.Algebra.Group.Basic


universe u

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

open MonObj in
def identityComponent {K : Type u} [Field K] (G : Over (Spec (.of K))) [GrpObj G] :
    Set G.left :=
  connectedComponent (η[G].left (IsLocalRing.closedPoint K))

end AlgebraicGeometry.Scheme

def Subgroup.comapConnectedComponentOfOne {Γ H : Type*} [Group Γ] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (i : Γ →* H) : Subgroup Γ :=
  (Subgroup.connectedComponentOfOne H).comap i

namespace AlgebraicGroup

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

def centerOf (N : ∀ R : CommAlgCat.{u} k, Subgroup (G.obj R)) (R : CommAlgCat.{u} k) :
    Subgroup (G.obj R) where
  carrier := {g | g ∈ N R ∧ ∀ (S : CommAlgCat.{u} k) (f : R ⟶ S), ∀ h ∈ N S,
    Commute ((G.map f).hom g) h}
  one_mem' := ⟨(N R).one_mem, fun S f h _ => by rw [map_one]; exact Commute.one_left h⟩
  mul_mem' ha hb := ⟨(N R).mul_mem ha.1 hb.1, fun S f h hh => by
    rw [map_mul]; exact (ha.2 S f h hh).mul_left (hb.2 S f h hh)⟩
  inv_mem' ha := ⟨(N R).inv_mem ha.1, fun S f h hh => by
    rw [map_inv]; exact (ha.2 S f h hh).inv_left⟩

def center (R : CommAlgCat.{u} k) : Subgroup (G.obj R) :=
  centerOf G (fun _ => ⊤) R

variable {G}

def derivedCenter {D : CommAlgCat.{u} k ⥤ CommGrpCat.{u}} (π : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat)
    (R : CommAlgCat.{u} k) : Subgroup (G.obj R) :=
  centerOf G (fun S => (π.app S).hom.ker) R

structure IsAdjointQuotient {G' : CommAlgCat.{u} k ⥤ GrpCat.{u}} (π : G ⟶ G') : Prop where
  corepresentable : (G' ⋙ forget GrpCat).IsCorepresentable
  ker_eq_center : ∀ R, (π.app R).hom.ker = center G R
  locally_surjective : ∀ (R : CommAlgCat.{u} k) (g' : G'.obj R), ∃ (S : CommAlgCat.{u} k)
    (f : R ⟶ S), f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
      ∃ g : G.obj S, (π.app S).hom g = (G'.map f).hom g'

/-- `π : G → D` is the quotient `G → G/G^der` of a group over a field by its derived group: `D` is
an affine commutative group, and every homomorphism from `G` to an affine commutative group factors
uniquely through `π`. So `ker π` is the smallest of the kernels of such homomorphisms, which is
`G^der` for affine `G`. Nothing asks `D` to be a torus; it is one if `G` is connected reductive. -/
def IsQuotientByDerivedGroup {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    {D : CommAlgCat.{u} F ⥤ CommGrpCat.{u}} (π : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat) : Prop :=
  (D ⋙ forget CommGrpCat).IsCorepresentable ∧ ∀ A : CommAlgCat.{u} F ⥤ CommGrpCat.{u},
    (A ⋙ forget CommGrpCat).IsCorepresentable → ∀ φ : G ⟶ A ⋙ forget₂ CommGrpCat GrpCat,
      ∃! ψ : D ⟶ A, π ≫ Functor.whiskerRight ψ (forget₂ CommGrpCat GrpCat) = φ

end AlgebraicGroup

namespace AlgebraicTorus

structure SplitTorusRep (k X V : Type*) [Field k] [AddCommGroup X] [AddCommGroup V]
    [Module k V] where
  coaction : V →ₗ[k] AddMonoidAlgebra k X ⊗[k] V
  counit_comp : (TensorProduct.lid k V).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := AddMonoidAlgebra k X)).rTensor V ∘ₗ coaction = LinearMap.id
  coassoc : (TensorProduct.assoc k _ _ V).toLinearMap ∘ₗ
    (Coalgebra.comul (R := k) (A := AddMonoidAlgebra k X)).rTensor V ∘ₗ coaction =
      coaction.lTensor _ ∘ₗ coaction

namespace SplitTorusRep

variable {k X V : Type*} [Field k] [AddCommGroup X] [AddCommGroup V] [Module k V]

def weightSpace (ρ : SplitTorusRep k X V) (χ : X) : Submodule k V :=
  LinearMap.ker (ρ.coaction - TensorProduct.mk k _ V (AddMonoidAlgebra.single χ 1))

def Occurs (ρ : SplitTorusRep k X V) (χ : X) : Prop :=
  ρ.weightSpace χ ≠ ⊥

def IsMinuscule (ρ : SplitTorusRep k ℤ V) : Prop :=
  ∀ n : ℤ, ρ.Occurs n → n = -1 ∨ n = 0 ∨ n = 1

end SplitTorusRep

def IsUniversalCocharacter {F K : Type u} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    (μ : ∀ (A : Type u) [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A],
      Aˣ →* (K ⊗[F] A)ˣ) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A] (a : Aˣ),
    Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F K A) (AlgHom.id F A)
      (μ A a : K ⊗[F] A) = a ∧
    ∀ σ : K ≃ₐ[F] K, σ ≠ 1 → Algebra.TensorProduct.productMap
      ((IsScalarTower.toAlgHom F K A).comp σ.toAlgHom) (AlgHom.id F A) (μ A a : K ⊗[F] A) = 1

end AlgebraicTorus

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

def IsSpecialNode (b : P.Base) (j : b.support) : Prop :=
  ∃ h : ι, (∀ (i : ι) (l : b.support), b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) l ≤
      b.toWeightBasisInt.repr (P.rootSpanMem ℤ h) l) ∧
    b.toWeightBasisInt.repr (P.rootSpanMem ℤ h) j = 1

end RootPairing.Base
