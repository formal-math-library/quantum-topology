import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Canon.Algebra.Category.CommAlgCat.RestrictScalars
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Unramified.Basic


universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints TensorProduct

noncomputable section

namespace CommAlgCat

variable (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

def corepresentableByBaseChange {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {A : CommAlgCat.{u} K}
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    ((restrictScalarsAlgebraMap K L ⋙ G) ⋙ forget GrpCat).CorepresentableBy (of L (L ⊗[K] A)) where
  homEquiv {B} :=
    letI : Algebra K B := Algebra.compHom B (algebraMap K L)
    haveI : IsScalarTower K L B := .of_algebraMap_eq' rfl
    (Equiv.mk Hom.hom ofHom (fun _ => rfl) fun _ => rfl).trans <|
      (AlgHom.liftEquiv K L _ B).symm.trans <| (Equiv.mk ofHom Hom.hom (fun _ => rfl)
        fun _ => rfl).trans e.homEquiv
  homEquiv_comp := fun {Y _} g f => by
    let : Algebra K Y := Algebra.compHom Y (algebraMap K L)
    have : IsScalarTower K L Y := .of_algebraMap_eq' rfl
    exact e.homEquiv_comp ((restrictScalarsAlgebraMap K L).map g)
      (ofHom ((AlgHom.liftEquiv K L _ Y).symm f.hom))

instance isCorepresentable_restrictScalars_comp {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] :
    ((restrictScalarsAlgebraMap K L ⋙ G) ⋙ forget GrpCat).IsCorepresentable :=
  (corepresentableByBaseChange K L (G ⋙ forget GrpCat).corepresentableBy).isCorepresentable

end CommAlgCat

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

variable (k) in
def multiplicativeGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map φ := GrpCat.ofHom (Units.map (φ.hom : _ →* _))

variable (k) in
def splitTorus (n : ℕ) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Fin n → Rˣ)
  map φ := GrpCat.ofHom ((Units.map (φ.hom : _ →* _)).compLeft (Fin n))

variable (k) in
def multiplicativeGroupCorepresentableBy : (multiplicativeGroup k ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))) where
  homEquiv {R} :=
    { toFun := fun f => ((MonoidAlgebra.lift _ _ _).symm f.hom).toHomUnits (.ofAdd 1)
      invFun := fun t => CommAlgCat.ofHom
        (MonoidAlgebra.lift _ _ _ ((Units.coeHom R).comp (zpowersHom Rˣ t)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply (MonoidAlgebra.lift _ _ _).symm.injective
        apply MonoidHom.ext_mint
        simp only [ConcreteCategory.hom_ofHom, Equiv.symm_apply_apply, MonoidHom.coe_comp,
          Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one,
          Units.coeHom_apply, MonoidHom.coe_toHomUnits, MonoidAlgebra.lift_symm_apply]
      right_inv := fun (t : Rˣ) => Units.ext (by
        simp only [ConcreteCategory.hom_ofHom, Equiv.symm_apply_apply, MonoidHom.coe_toHomUnits,
          MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat,
          pow_one, Units.coeHom_apply]) }
  homEquiv_comp _ _ := Units.ext rfl

variable (k) in
def splitTorusCorepresentableBy (n : ℕ) : (splitTorus k n ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of k (MonoidAlgebra k (Multiplicative (Fin n → ℤ)))) where
  homEquiv {R} :=
    { toFun := fun f i => ((MonoidAlgebra.lift _ _ _).symm f.hom).toHomUnits
        (.ofAdd (Pi.single i 1))
      invFun := fun t => CommAlgCat.ofHom (MonoidAlgebra.lift _ _ _ ((Units.coeHom R).comp
        { toFun := fun x => ∏ i, t i ^ (x.toAdd i)
          map_one' := by
            simp only [toAdd_one, Pi.zero_apply, zpow_ofNat, pow_zero, Finset.prod_const_one]
          map_mul' := fun x y => by
            simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply (MonoidAlgebra.lift _ _ _).symm.injective
        ext i
        simp only [ConcreteCategory.hom_ofHom, Equiv.symm_apply_apply, AddMonoidHom.coe_comp,
          MonoidHom.coe_toAdditiveRight, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
          AddMonoidHom.coe_single, Function.comp_apply, toAdd_ofAdd, Pi.single_apply, pow_ite,
          zpow_ofNat, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
          Units.coeHom_apply, MonoidHom.coe_toHomUnits, MonoidAlgebra.lift_symm_apply, toMul_ofMul]
      right_inv := fun t => by
        funext i
        apply Units.ext
        simp only [ConcreteCategory.hom_ofHom, Equiv.symm_apply_apply, MonoidHom.coe_toHomUnits,
          MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, toAdd_ofAdd,
          Pi.single_apply, pow_ite, zpow_ofNat, pow_one, pow_zero, map_prod, Units.coeHom_apply,
          apply_ite Units.val, Units.val_one, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] }
  homEquiv_comp _ _ := funext fun _ => Units.ext rfl

instance : (multiplicativeGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (multiplicativeGroupCorepresentableBy k).isCorepresentable

instance (n : ℕ) : (splitTorus k n ⋙ forget GrpCat).IsCorepresentable :=
  (splitTorusCorepresentableBy k n).isCorepresentable

structure ClosedSubgroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] where
  group : CommAlgCat.{u} k ⥤ GrpCat.{u}
  [corep : (group ⋙ forget GrpCat).IsCorepresentable]
  ι : group ⟶ G
  isClosedEmbedding : IsClosedEmbedding ι

attribute [instance] ClosedSubgroup.corep

abbrev Cocharacter (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :=
  multiplicativeGroup k ⟶ G

def IsSplitTorus (T : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Prop :=
  ∃ n, Nonempty (T ≅ splitTorus k n)

def HasOnlyTrivialCharacters (T : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Prop :=
  ∀ (χ : T ⟶ multiplicativeGroup k) (R : CommAlgCat.{u} k) (t : T.obj R), (χ.app R).hom t = 1

variable {K : Type u} [Field K]

local notation "K̄" => AlgebraicClosure K
local notation "res" => CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)

def IsTorusOfRank (T : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(T ⋙ forget GrpCat).IsCorepresentable]
    (n : ℕ) : Prop :=
  Nonempty (CommAlgCat.restrictScalarsAlgebraMap K (SeparableClosure K) ⋙ T ≅
    splitTorus (SeparableClosure K) n)

def IsTorus (T : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(T ⋙ forget GrpCat).IsCorepresentable] :
    Prop :=
  ∃ n, IsTorusOfRank T n

def IsAnisotropic (T : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(T ⋙ forget GrpCat).IsCorepresentable] :
    Prop :=
  IsTorus T ∧ HasOnlyTrivialCharacters T

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]

def ClosedSubgroup.IsMaximalTorus (T : ClosedSubgroup G) : Prop :=
  IsTorus T.group ∧ ∀ T' : ClosedSubgroup (res ⋙ G), IsTorus T'.group →
    (∀ R, (T.ι.app ((res).obj R)).hom.range ≤ (T'.ι.app R).hom.range) →
      ∀ R, (T'.ι.app R).hom.range ≤ (T.ι.app ((res).obj R)).hom.range

variable (G) in
def rank : ℕ :=
  sInf {n | ∃ T : ClosedSubgroup G, T.IsMaximalTorus ∧ IsTorusOfRank T.group n}

def ClosedSubgroup.IsBorel (B : ClosedSubgroup G) : Prop :=
  IsSmooth B.group ∧ IsConnected B.group ∧ Group.IsSolvable (B.group.obj (.of K K̄)) ∧
    ∀ H : ClosedSubgroup (res ⋙ G), IsSmooth H.group → IsConnected H.group →
      Group.IsSolvable (H.group.obj (.of K̄ K̄)) →
      (∀ R, (B.ι.app ((res).obj R)).hom.range ≤ (H.ι.app R).hom.range) →
        ∀ R, (H.ι.app R).hom.range ≤ (B.ι.app ((res).obj R)).hom.range

variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A K]
  [IsFractionRing A K] (G) in
def IsUnramified : Prop :=
  (∃ B : ClosedSubgroup G, B.IsBorel) ∧
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (_ : Algebra A L) (_ : IsScalarTower A K L),
      Algebra.Unramified A (integralClosure A L) ∧ ∃ T : ClosedSubgroup
        (CommAlgCat.restrictScalarsAlgebraMap K L ⋙ G), T.IsMaximalTorus ∧ IsSplitTorus T.group

end AlgebraicGeometry.AffineGroupScheme

namespace Module

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

def IsRootSystem (Φ : Set V) : Prop :=
  Φ.Finite ∧ 0 ∉ Φ ∧ Submodule.span ℝ Φ = ⊤ ∧
    ∀ α ∈ Φ, ∃ (f : Dual ℝ V) (h : f α = 2), reflection h '' Φ = Φ ∧
      ∀ β ∈ Φ, ∃ n : ℤ, reflection h β - β = n • α

def IsReducedRootSystem (Φ : Set V) : Prop :=
  IsRootSystem Φ ∧ ∀ α ∈ Φ, ∀ c : ℝ, c • α ∈ Φ → c = 1 ∨ c = -1

def weylGroupOfRoots (Φ : Set V) : Subgroup (V ≃ₗ[ℝ] V) :=
  Subgroup.closure {s | ∃ α ∈ Φ, ∃ (f : Dual ℝ V) (h : f α = 2),
    reflection h '' Φ = Φ ∧ reflection h = s}

variable {X : Type u} [AddCommGroup X]

abbrev rootVectorSpace (Φ : Set X) : Type u :=
  ℝ ⊗[ℤ] Submodule.span ℤ Φ

def rootsInVectorSpace (Φ : Set X) : Set (rootVectorSpace Φ) :=
  {v | ∃ (α : X) (h : α ∈ Φ), v = (1 : ℝ) ⊗ₜ ⟨α, Submodule.subset_span h⟩}

end Module
