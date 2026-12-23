import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

universe v u

open CategoryTheory

structure Duplex (R : Type u) [CommRing R] (w : R) where
  X₀ : ModuleCat.{v} R
  X₁ : ModuleCat.{v} R
  d₀ : X₀ →ₗ[R] X₁
  d₁ : X₁ →ₗ[R] X₀
  d₁_comp_d₀ : d₁ ∘ₗ d₀ = w • LinearMap.id
  d₀_comp_d₁ : d₀ ∘ₗ d₁ = w • LinearMap.id

namespace Duplex

variable {R : Type u} [CommRing R] {w : R}

@[ext]
structure Hom (M N : Duplex.{v} R w) where
  f₀ : M.X₀ →ₗ[R] N.X₀
  f₁ : M.X₁ →ₗ[R] N.X₁
  comm₀ : f₁ ∘ₗ M.d₀ = N.d₀ ∘ₗ f₀
  comm₁ : f₀ ∘ₗ M.d₁ = N.d₁ ∘ₗ f₁

instance : Category (Duplex.{v} R w) where
  Hom := Hom
  id M := ⟨LinearMap.id, LinearMap.id, rfl, rfl⟩
  comp f g := ⟨g.f₀ ∘ₗ f.f₀, g.f₁ ∘ₗ f.f₁,
    by rw [LinearMap.comp_assoc, f.comm₀, ← LinearMap.comp_assoc, g.comm₀, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, f.comm₁, ← LinearMap.comp_assoc, g.comm₁, LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

section Linear

variable {M N : Duplex.{v} R w}

instance : Zero (M ⟶ N) :=
  ⟨⟨0, 0, by rw [LinearMap.zero_comp, LinearMap.comp_zero],
    by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩⟩

instance : Add (M ⟶ N) :=
  ⟨fun f g => ⟨f.f₀ + g.f₀, f.f₁ + g.f₁,
    by rw [LinearMap.add_comp, LinearMap.comp_add, f.comm₀, g.comm₀],
    by rw [LinearMap.add_comp, LinearMap.comp_add, f.comm₁, g.comm₁]⟩⟩

instance : Neg (M ⟶ N) :=
  ⟨fun f => ⟨-f.f₀, -f.f₁, by rw [LinearMap.neg_comp, LinearMap.comp_neg, f.comm₀],
    by rw [LinearMap.neg_comp, LinearMap.comp_neg, f.comm₁]⟩⟩

instance : SMul R (M ⟶ N) :=
  ⟨fun r f => ⟨r • f.f₀, r • f.f₁, by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm₀],
    by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm₁]⟩⟩

@[simp] lemma id_f₀ (M : Duplex.{v} R w) : (𝟙 M : M ⟶ M).f₀ = LinearMap.id := rfl

@[simp] lemma id_f₁ (M : Duplex.{v} R w) : (𝟙 M : M ⟶ M).f₁ = LinearMap.id := rfl

@[simp] lemma comp_f₀ {M N P : Duplex.{v} R w} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).f₀ = g.f₀ ∘ₗ f.f₀ := rfl

@[simp] lemma comp_f₁ {M N P : Duplex.{v} R w} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).f₁ = g.f₁ ∘ₗ f.f₁ := rfl

@[simp] lemma zero_f₀ : (0 : M ⟶ N).f₀ = 0 := rfl

@[simp] lemma zero_f₁ : (0 : M ⟶ N).f₁ = 0 := rfl

@[simp] lemma add_f₀ (f g : M ⟶ N) : (f + g).f₀ = f.f₀ + g.f₀ := rfl

@[simp] lemma add_f₁ (f g : M ⟶ N) : (f + g).f₁ = f.f₁ + g.f₁ := rfl

@[simp] lemma neg_f₀ (f : M ⟶ N) : (-f).f₀ = -f.f₀ := rfl

@[simp] lemma neg_f₁ (f : M ⟶ N) : (-f).f₁ = -f.f₁ := rfl

@[simp] lemma smul_f₀ (r : R) (f : M ⟶ N) : (r • f).f₀ = r • f.f₀ := rfl

@[simp] lemma smul_f₁ (r : R) (f : M ⟶ N) : (r • f).f₁ = r • f.f₁ := rfl

instance : AddCommGroup (M ⟶ N) where
  add_assoc _ _ _ := Hom.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Hom.ext (zero_add _) (zero_add _)
  add_zero _ := Hom.ext (add_zero _) (add_zero _)
  nsmul n f := ⟨n • f.f₀, n • f.f₁, by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm₀],
    by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm₁]⟩
  nsmul_zero _ := Hom.ext (AddMonoid.nsmul_zero _) (AddMonoid.nsmul_zero _)
  nsmul_succ _ _ := Hom.ext (AddMonoid.nsmul_succ _ _) (AddMonoid.nsmul_succ _ _)
  zsmul n f := ⟨n • f.f₀, n • f.f₁, by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm₀],
    by rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm₁]⟩
  zsmul_zero' _ := Hom.ext (SubNegMonoid.zsmul_zero' _) (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := Hom.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Hom.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Hom.ext (add_comm _ _) (add_comm _ _)

instance : Module R (M ⟶ N) where
  one_smul _ := Hom.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Hom.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Hom.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Hom.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Hom.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Hom.ext (zero_smul _ _) (zero_smul _ _)

end Linear

instance : Preadditive (Duplex.{v} R w) where
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _) (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _) (LinearMap.add_comp _ _ _)

instance : Linear R (Duplex.{v} R w) where
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _) (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _) (LinearMap.smul_comp _ _ _)

structure Homotopy {M N : Duplex.{v} R w} (f g : M ⟶ N) where
  h₀ : M.X₀ →ₗ[R] N.X₁
  h₁ : M.X₁ →ₗ[R] N.X₀
  eq₀ : f.f₀ - g.f₀ = h₁ ∘ₗ M.d₀ + N.d₁ ∘ₗ h₀
  eq₁ : f.f₁ - g.f₁ = h₀ ∘ₗ M.d₁ + N.d₀ ∘ₗ h₁

def homotopic : HomRel (Duplex.{v} R w) := fun _ _ f g => Nonempty (Homotopy f g)

variable (R w) in
abbrev HomotopyCategory : Type _ := CategoryTheory.Quotient (homotopic.{v} (R := R) (w := w))

instance : Congruence (homotopic.{v} (R := R) (w := w)) where
  equivalence :=
    { refl := fun _ => ⟨⟨0, 0,
        by rw [sub_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero],
        by rw [sub_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero]⟩⟩
      symm := fun ⟨h⟩ => ⟨⟨-h.h₀, -h.h₁,
        by rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← h.eq₀, neg_sub],
        by rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← h.eq₁, neg_sub]⟩⟩
      trans := fun ⟨h⟩ ⟨h'⟩ => ⟨⟨h.h₀ + h'.h₀, h.h₁ + h'.h₁,
        by rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, ← h.eq₀, ← h'.eq₀,
          sub_add_sub_cancel],
        by rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, ← h.eq₁, ← h'.eq₁,
          sub_add_sub_cancel]⟩⟩ }
  comp_left := fun f _ _ ⟨h⟩ => ⟨⟨h.h₀ ∘ₗ f.f₀, h.h₁ ∘ₗ f.f₁,
    LinearMap.ext fun x => by
      have e := LinearMap.congr_fun h.eq₀ (f.f₀ x)
      have c := LinearMap.congr_fun f.comm₀ x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at e c ⊢
      rw [comp_f₀, comp_f₀, LinearMap.comp_apply, LinearMap.comp_apply, e, c],
    LinearMap.ext fun x => by
      have e := LinearMap.congr_fun h.eq₁ (f.f₁ x)
      have c := LinearMap.congr_fun f.comm₁ x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at e c ⊢
      rw [comp_f₁, comp_f₁, LinearMap.comp_apply, LinearMap.comp_apply, e, c]⟩⟩
  comp_right := fun g ⟨h⟩ => ⟨⟨g.f₁ ∘ₗ h.h₀, g.f₀ ∘ₗ h.h₁,
    LinearMap.ext fun x => by
      have e := LinearMap.congr_fun h.eq₀ x
      have c := LinearMap.congr_fun g.comm₁ (h.h₀ x)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at e c ⊢
      rw [comp_f₀, comp_f₀, LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, e, map_add,
        c],
    LinearMap.ext fun x => by
      have e := LinearMap.congr_fun h.eq₁ x
      have c := LinearMap.congr_fun g.comm₀ (h.h₁ x)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at e c ⊢
      rw [comp_f₁, comp_f₁, LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, e, map_add,
        c]⟩⟩

instance : Preadditive (HomotopyCategory.{v} R w) :=
  CategoryTheory.Quotient.preadditive _ fun _ _ f₁ f₂ g₁ g₂ ⟨h⟩ ⟨h'⟩ =>
    ⟨⟨h.h₀ + h'.h₀, h.h₁ + h'.h₁,
      by rw [add_f₀, add_f₀, add_sub_add_comm, h.eq₀, h'.eq₀, LinearMap.add_comp,
        LinearMap.comp_add, add_add_add_comm],
      by rw [add_f₁, add_f₁, add_sub_add_comm, h.eq₁, h'.eq₁, LinearMap.add_comp,
        LinearMap.comp_add, add_add_add_comm]⟩⟩

instance : (CategoryTheory.Quotient.functor (homotopic.{v} (R := R) (w := w))).Additive :=
  { map_add := rfl }

instance : Linear R (HomotopyCategory.{v} R w) :=
  CategoryTheory.Quotient.linear R _ fun r _ _ f₁ f₂ ⟨h⟩ =>
    ⟨⟨r • h.h₀, r • h.h₁,
      by rw [smul_f₀, smul_f₀, ← smul_sub, h.eq₀, smul_add, LinearMap.smul_comp,
        LinearMap.comp_smul],
      by rw [smul_f₁, smul_f₁, ← smul_sub, h.eq₁, smul_add, LinearMap.smul_comp,
        LinearMap.comp_smul]⟩⟩

def shift : Duplex.{v} R w ⥤ Duplex.{v} R w where
  obj M := ⟨M.X₁, M.X₀, M.d₁, M.d₀, M.d₀_comp_d₁, M.d₁_comp_d₀⟩
  map f := ⟨f.f₁, f.f₀, f.comm₁, f.comm₀⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def HomotopyCategory.shift : HomotopyCategory.{v} R w ⥤ HomotopyCategory.{v} R w :=
  CategoryTheory.Quotient.lift _ (Duplex.shift ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ ⟨h⟩ => CategoryTheory.Quotient.sound _ ⟨⟨h.h₁, h.h₀, h.eq₁, h.eq₀⟩⟩

end Duplex

abbrev TwoPeriodicComplex (R : Type u) [CommRing R] : Type _ := Duplex.{v} R 0

namespace TwoPeriodicComplex

variable {R : Type u} [CommRing R] (M : TwoPeriodicComplex.{v} R)

abbrev cohomologyZero : Type v :=
  LinearMap.ker M.d₀ ⧸ (LinearMap.range M.d₁).comap (LinearMap.ker M.d₀).subtype

abbrev cohomologyOne : Type v :=
  LinearMap.ker M.d₁ ⧸ (LinearMap.range M.d₀).comap (LinearMap.ker M.d₁).subtype

abbrev cohomology : Type v := M.cohomologyZero × M.cohomologyOne

variable {M} {N : TwoPeriodicComplex.{v} R}

def cohomologyZeroMap (f : M ⟶ N) : M.cohomologyZero →ₗ[R] N.cohomologyZero :=
  Submodule.mapQ _ _
    (f.f₀.restrict fun x hx => LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, ← f.comm₀, LinearMap.comp_apply, LinearMap.mem_ker.mp hx,
        map_zero])
    fun x hx => by
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hx)
      refine Submodule.mem_comap.mpr (Submodule.mem_comap.mpr (LinearMap.mem_range.mpr
        ⟨f.f₁ y, ?_⟩))
      rw [← LinearMap.comp_apply, ← f.comm₁, LinearMap.comp_apply, hy]
      rfl

def cohomologyOneMap (f : M ⟶ N) : M.cohomologyOne →ₗ[R] N.cohomologyOne :=
  Submodule.mapQ _ _
    (f.f₁.restrict fun x hx => LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, ← f.comm₁, LinearMap.comp_apply, LinearMap.mem_ker.mp hx,
        map_zero])
    fun x hx => by
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hx)
      refine Submodule.mem_comap.mpr (Submodule.mem_comap.mpr (LinearMap.mem_range.mpr
        ⟨f.f₀ y, ?_⟩))
      rw [← LinearMap.comp_apply, ← f.comm₀, LinearMap.comp_apply, hy]
      rfl

def cohomologyMap (f : M ⟶ N) : M.cohomology →ₗ[R] N.cohomology :=
  (cohomologyZeroMap f).prodMap (cohomologyOneMap f)

end TwoPeriodicComplex

abbrev MatrixFactorization (R : Type u) [CommRing R] (w : R) : Type _ :=
  ObjectProperty.FullSubcategory fun M : Duplex.{v} R w => Module.Free R M.X₀ ∧ Module.Free R M.X₁

namespace MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

def shift (M : MatrixFactorization.{v} R w) : MatrixFactorization.{v} R w :=
  ⟨Duplex.shift.obj M.obj, M.property.2, M.property.1⟩

end MatrixFactorization
