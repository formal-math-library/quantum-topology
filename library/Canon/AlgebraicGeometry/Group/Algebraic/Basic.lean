import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.GroupTheory.GroupAction.ConjAct


universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

noncomputable section

def CommAlgCat.restrictScalarsToBase (k : Type u) {K : Type u} [CommRing k] [CommRing K]
    [Algebra k K] : CommAlgCat.{u} K ⥤ CommAlgCat.{u} k where
  obj R :=
    letI : Algebra k R := Algebra.compHom _ (algebraMap k K)
    of k R
  map {R S} φ :=
    letI : Algebra k R := Algebra.compHom _ (algebraMap k K)
    letI : Algebra k S := Algebra.compHom _ (algebraMap k K)
    haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
    haveI : IsScalarTower k K S := .of_algebraMap_eq' rfl
    ofHom (φ.hom.restrictScalars k)

local notation "ι[" k ", " K "]" => CommAlgCat.ofHom (Algebra.ofId k
  (CommAlgCat.carrier
    (Functor.obj (CommAlgCat.restrictScalarsToBase k (K := K)) (CommAlgCat.of K K))))

namespace AlgebraicGeometry.FunctorOfPoints

variable (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K]

structure RationalStructure (X : CommAlgCat.{u} K ⥤ Type u) where
  form : CommAlgCat.{u} k ⥤ Type u
  [isCorepresentable : form.IsCorepresentable]
  hom : CommAlgCat.restrictScalarsToBase k ⋙ form ⟶ X
  [isIso : IsIso hom]

attribute [instance] RationalStructure.isCorepresentable RationalStructure.isIso
variable {k} {X Y : CommAlgCat.{u} K ⥤ Type u}

def RationalStructure.rationalPoints (S : RationalStructure k X) : Set (X.obj (.of K K)) :=
  Set.range fun x => S.hom.app (.of K K) (S.form.map ι[k, K] x)

def RationalStructure.IsDefinedOver (S : RationalStructure k X) (T : RationalStructure k Y)
    (φ : X ⟶ Y) : Prop :=
  ∃ φ₀ : S.form ⟶ T.form,
    Functor.whiskerLeft (CommAlgCat.restrictScalarsToBase k) φ₀ ≫ T.hom = S.hom ≫ φ

end AlgebraicGeometry.FunctorOfPoints

namespace AlgebraicGeometry.AffineGroupScheme

variable (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K]

structure RationalGroupStructure (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) where
  form : CommAlgCat.{u} k ⥤ GrpCat.{u}
  [isCorepresentable : (form ⋙ forget GrpCat).IsCorepresentable]
  hom : CommAlgCat.restrictScalarsToBase k ⋙ form ⟶ G
  [isIso : IsIso hom]

attribute [instance] RationalGroupStructure.isCorepresentable RationalGroupStructure.isIso
variable {k} (G : CommAlgCat.{u} K ⥤ GrpCat.{u})

variable {G} in
def RationalGroupStructure.rationalPoints (S : RationalGroupStructure k G) :
    Subgroup (G.obj (.of K K)) :=
  (S.form.map ι[k, K] ≫ S.hom.app (.of K K)).hom.range

abbrev tangentBundle : GrpCat.{u} := G.obj (.of K (DualNumber K))

def tangentSpaceAt (g : G.obj (.of K K)) : Set (tangentBundle G) :=
  (G.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K))).hom ⁻¹' {g}

variable {G} in
def differential {H : CommAlgCat.{u} K ⥤ GrpCat.{u}} (φ : G ⟶ H) : lieAlgebra G →* lieAlgebra H :=
  ((φ.app (.of K (DualNumber K))).hom.comp (lieAlgebra G).subtype).codRestrict _ fun x => by
    have h := congrArg (·.hom x.1) (φ.naturality (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K)))
    simp only [GrpCat.comp_apply] at h
    exact MonoidHom.mem_ker.mpr (h.symm.trans (by rw [MonoidHom.mem_ker.mp x.2, map_one]))

def innerAut (g : G.obj (.of K K)) : G ⟶ G where
  app R :=
    GrpCat.ofHom (MulAut.conj ((G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom g)).toMonoidHom
  naturality R S f := by
    have h : CommAlgCat.ofHom (Algebra.ofId K R) ≫ f = CommAlgCat.ofHom (Algebra.ofId K S) :=
      CommAlgCat.hom_ext (AlgHom.ext fun r => f.hom.commutes r)
    ext x; rw [← h, Functor.map_comp]
    simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.toMonoidHom_eq_coe, ConcreteCategory.hom_ofHom, MonoidHom.coe_coe,
      MulAut.conj_apply, map_mul, map_inv]

def adjoint : G.obj (.of K K) →* MulAut (lieAlgebra G) :=
  (@MulAut.conjNormal _ _ (lieAlgebra G) (MonoidHom.normal_ker _)).comp
    (G.map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom

def conjugacyClass (L : Type u) [CommRing L] [Algebra K L] (γ : G.obj (.of K K)) :
    Set (G.obj (.of K L)) :=
  conjugatesOf ((G.map (CommAlgCat.ofHom (Algebra.ofId K L))).hom γ)

def geometricOrbit (γ : G.obj (.of K K)) : Set (G.obj (.of K (AlgebraicClosure K))) :=
  conjugacyClass G (AlgebraicClosure K) γ

def orbitRationalPoints (γ : G.obj (.of K K)) : Set (G.obj (.of K K)) :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K)))).hom ⁻¹' geometricOrbit G γ

variable [(G ⋙ forget GrpCat).IsCorepresentable]

variable {G} in
/-- The elements `s` and `n` form the *additive Jordan decomposition* `x = s + n` of the element `x`
of the Lie algebra of `G`, whose sum is written as a product: in some faithful representation of
`G` on a vector space of finite dimension, `s` and `n` act by commuting endomorphisms, that of `s`
is diagonalisable over an algebraic closure of `K`, and that of `n` is nilpotent.

The field `K` need not be algebraically closed.  If it is not perfect, an endomorphism may be
semisimple over `K` without being diagonalisable over an algebraic closure, and decompositions into
a semisimple and a nilpotent part over `K` are not unique. -/
def IsAdditiveJordanDecomposition (x s n : lieAlgebra G) : Prop :=
  x = s * n ∧ ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : Module.Free K V)
    (_ : Module.Finite K V)
    (_ : (Module.generalLinearGroupFunctor K V ⋙ forget GrpCat).IsCorepresentable)
    (ρ : Representation G V), ρ.IsFaithful ∧ ⁅ρ.lieAlgebraToEnd s, ρ.lieAlgebraToEnd n⁆ = 0 ∧
      Module.End.IsSemisimple ((ρ.lieAlgebraToEnd s).baseChange (AlgebraicClosure K)) ∧
      IsNilpotent (ρ.lieAlgebraToEnd n)

def tangentDeriv (x : lieAlgebra G) :
    ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) →ₗ[K] K :=
  TrivSqZeroExt.sndHom K K ∘ₗ
    (((G ⋙ forget GrpCat).corepresentableBy.homEquiv (Y := .of K (DualNumber K))).symm x.1).hom

def conjInvariants : Subalgebra K (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) :=
  ⨅ (R : CommAlgCat.{u} K) (g : G.obj R) (h : G.obj R), AlgHom.equalizer
    (((G ⋙ forget GrpCat).corepresentableBy.homEquiv (Y := R)).symm (h * g * h⁻¹)).hom
    (((G ⋙ forget GrpCat).corepresentableBy.homEquiv (Y := R)).symm g).hom

def conjQuotientMap :
    G ⋙ forget GrpCat ⟶ coyoneda.obj (.op (CommAlgCat.of K (conjInvariants G))) :=
  (G ⋙ forget GrpCat).coreprW.inv ≫ coyoneda.map (CommAlgCat.ofHom (conjInvariants G).val).op

end AlgebraicGeometry.AffineGroupScheme
