import Canon.GroupTheory.Subgroup.Saturated
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Maps

open TensorProduct

universe u v w

abbrev SplitTorus (R : Type u) [CommRing R] (Λ : Type v) [AddCommGroup Λ] : Type (max u v) :=
  Additive Rˣ ⊗[ℤ] Λ

namespace SplitTorus

variable (R : Type u) [CommRing R] (Λ : Type v) [AddCommGroup Λ]

abbrev weightLattice : Type v := Module.Dual ℤ Λ

abbrev lieAlgebra : Type (max u v) := R ⊗[ℤ] Λ

abbrev dualLieAlgebra : Type (max u v) := R ⊗[ℤ] weightLattice Λ

variable {R Λ}

def cocharacter (l : Λ) : Additive Rˣ →+ SplitTorus R Λ :=
  ((TensorProduct.mk ℤ (Additive Rˣ) Λ).flip l).toAddMonoidHom

def character (χ : weightLattice Λ) : SplitTorus R Λ →+ Additive Rˣ :=
  ((TensorProduct.rid ℤ (Additive Rˣ)).toLinearMap ∘ₗ χ.lTensor (Additive Rˣ)).toAddMonoidHom

def weightEval (t : lieAlgebra R Λ) : weightLattice Λ →ₗ[ℤ] R where
  toFun χ := Module.Dual.baseChange R χ t
  map_add' χ ψ := by simp only [map_add, LinearMap.add_apply]
  map_smul' n χ := by simp only [map_zsmul, LinearMap.smul_apply, eq_intCast, Int.cast_id]

def pairing (t : lieAlgebra R Λ) : dualLieAlgebra R Λ →ₗ[R] R :=
  (weightEval t).liftBaseChange R

section Regular

variable {A : Type w} [CommRing A] [Algebra R A] (𝒜 : weightLattice Λ → Submodule R A)

def vectorFieldZeros (t : lieAlgebra R Λ) : Set (A →ₐ[R] R) :=
  {y | ∀ χ, ∀ a ∈ 𝒜 χ, weightEval t χ * y a = 0}

def fixedPoints : Set (A →ₐ[R] R) :=
  {y | ∀ χ, χ ≠ 0 → ∀ a ∈ 𝒜 χ, y a = 0}

def IsRegularElement [DecidableEq (weightLattice Λ)] [GradedAlgebra 𝒜]
    (t : lieAlgebra R Λ) : Prop :=
  vectorFieldZeros 𝒜 t = fixedPoints 𝒜

end Regular

variable (R Λ)

abbrev polynomialFunctions : Type (max u v) := SymmetricAlgebra R (dualLieAlgebra R Λ)

variable {R Λ}

def evalAt (t : lieAlgebra R Λ) : polynomialFunctions R Λ →ₐ[R] R :=
  SymmetricAlgebra.lift (pairing t)

def pointIdeal (t : lieAlgebra R Λ) : Ideal (polynomialFunctions R Λ) :=
  RingHom.ker (evalAt t)

end SplitTorus

namespace SplitTorus

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DualNumber

section GroupScheme

variable (R : Type u) [CommRing R] (Λ : Type u) [AddCommGroup Λ]

abbrev coordinateRing : Type u := AddMonoidAlgebra R (weightLattice Λ)

noncomputable abbrev groupScheme : Over (Spec (CommRingCat.of R)) :=
  (Spec (CommRingCat.of (coordinateRing R Λ))).asOver (Spec (CommRingCat.of R))

noncomputable abbrev groupObj : Grp (Over (Spec (CommRingCat.of R))) :=
  Grp.mk (groupScheme R Λ)

noncomputable abbrev multiplicativeGroup : Grp (Over (Spec (CommRingCat.of R))) :=
  Grp.mk ((Spec (CommRingCat.of (AddMonoidAlgebra R ℤ))).asOver (Spec (CommRingCat.of R)))

variable {R Λ}

noncomputable def cocharacterBialgHom (l : Λ) : coordinateRing R Λ →ₐc[R] AddMonoidAlgebra R ℤ :=
  AddMonoidAlgebra.mapDomainBialgHom R (Module.Dual.eval ℤ Λ l).toAddMonoidHom

noncomputable def characterBialgHom (χ : weightLattice Λ) :
    AddMonoidAlgebra R ℤ →ₐc[R] coordinateRing R Λ :=
  AddMonoidAlgebra.mapDomainBialgHom R (zmultiplesHom (weightLattice Λ) χ)

noncomputable def cocharacterHom (l : Λ) : multiplicativeGroup R ⟶ groupObj R Λ :=
  (hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom (cocharacterBialgHom l)).op

noncomputable def characterHom (χ : weightLattice Λ) : groupObj R Λ ⟶ multiplicativeGroup R :=
  (hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom (characterBialgHom χ)).op

end GroupScheme

section RegularOn

variable {R : Type u} [CommRing R] {Λ : Type u} [AddCommGroup Λ]

noncomputable def expEpsAlgHom (t : lieAlgebra R Λ) : coordinateRing R Λ →ₐ[R] R[ε] :=
  AddMonoidAlgebra.lift R R[ε] (weightLattice Λ)
    { toFun χ := 1 + weightEval t χ.toAdd • ε
      map_one' := by simp only [toAdd_one, map_zero, zero_smul, add_zero]
      map_mul' χ ψ := by
        simp only [toAdd_mul, map_add, add_smul, add_mul, mul_add, _root_.one_mul, _root_.mul_one,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, eps_mul_eps, smul_zero, add_zero,
          add_assoc] }

variable (R) in
noncomputable abbrev dualNumbers : Over (Spec (CommRingCat.of R)) :=
  (Spec (CommRingCat.of R[ε])).asOver (Spec (CommRingCat.of R))

noncomputable def expEps (t : lieAlgebra R Λ) : dualNumbers R ⟶ groupScheme R Λ :=
  (Spec.map (CommRingCat.ofHom (expEpsAlgHom t).toRingHom)).asOver (Spec (CommRingCat.of R))

variable {Y : Over (Spec (CommRingCat.of R))}

def IsVectorFieldZero [ModObj (groupScheme R Λ) Y] (t : lieAlgebra R Λ)
    (y : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ Y) : Prop :=
  lift (expEps t) (toUnit (dualNumbers R) ≫ y) ≫ ModObj.smul (M := groupScheme R Λ) =
    toUnit (dualNumbers R) ≫ y

variable (Λ) in
def IsFixedPoint [ModObj (groupScheme R Λ) Y] (y : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ Y) :
    Prop :=
  lift (𝟙 (groupScheme R Λ)) (toUnit (groupScheme R Λ) ≫ y) ≫ ModObj.smul (M := groupScheme R Λ) =
    toUnit (groupScheme R Λ) ≫ y

variable (Y) in
def IsRegularElementOn [ModObj (groupScheme R Λ) Y] (t : lieAlgebra R Λ) : Prop :=
  ∀ y : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ Y, IsVectorFieldZero t y ↔ IsFixedPoint Λ y

end RegularOn

end SplitTorus

namespace AlgebraicGeometry

def varietyOfCharacters.weightMonoid {Λ : Type v} [AddCommGroup Λ] {ι : Type*} (α : ι → Λ) :
    AddSubmonoid Λ :=
  (AddSubmonoid.closure (Set.range α)).nsmulSaturation

noncomputable def varietyOfCharacters (k : Type u) [CommRing k] {Λ : Type u} [AddCommGroup Λ]
    {ι : Type*} (α : ι → Λ) : Scheme.{u} :=
  Spec (CommRingCat.of (AddMonoidAlgebra k (varietyOfCharacters.weightMonoid α)))

namespace varietyOfCharacters

variable (k : Type u) [CommRing k] {Λ : Type u} [AddCommGroup Λ]

abbrev weightGroup {ι : Type*} (α : ι → Λ) : AddSubgroup Λ :=
  AddSubgroup.closure (weightMonoid α : Set Λ)

noncomputable def openSubscheme {ι : Type*} (α : ι → Λ) : Scheme.{u} :=
  Spec (CommRingCat.of (AddMonoidAlgebra k (weightGroup α)))

noncomputable def openSubschemeι {ι : Type*} (α : ι → Λ) :
    openSubscheme k α ⟶ varietyOfCharacters k α :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    ((weightMonoid α).subtype.codRestrict (weightGroup α).toAddSubmonoid
      fun x => AddSubgroup.subset_closure x.2)))

noncomputable def toAffineSpace {ι : Type u} (α : ι → Λ) :
    varietyOfCharacters k α ⟶ Spec (CommRingCat.of (MvPolynomial ι k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun i =>
    AddMonoidAlgebra.single (⟨α i, by
      have : α i ∈ AddSubmonoid.closure (Set.range α) := AddSubmonoid.subset_closure ⟨i, rfl⟩
      have : ∃ n : ℕ, 0 < n ∧ n • α i ∈ AddSubmonoid.closure (Set.range α) :=
        ⟨1, one_pos, by rwa [one_smul]⟩
      assumption⟩ : weightMonoid α) (1 : k)).toRingHom)

end varietyOfCharacters

end AlgebraicGeometry
