import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Abel


universe v u

open CategoryTheory IsLocalRing TensorProduct

namespace Duplex

variable {R : Type u} [CommRing R] {w : R}

def homComplex (M N : Duplex.{v} R w) : TwoPeriodicComplex.{v} R where
  X₀ := ModuleCat.of R ((M.X₀ →ₗ[R] N.X₀) × (M.X₁ →ₗ[R] N.X₁))
  X₁ := ModuleCat.of R ((M.X₀ →ₗ[R] N.X₁) × (M.X₁ →ₗ[R] N.X₀))
  d₀ :=
    { toFun := fun f => (N.d₀ ∘ₗ f.1 + f.2 ∘ₗ M.d₀, N.d₁ ∘ₗ f.2 + f.1 ∘ₗ M.d₁)
      map_add' := fun f g => Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp]; abel)
        (by simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp]; abel)
      map_smul' := fun r f => Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul, LinearMap.smul_comp,
          smul_add, RingHom.id_apply])
        (by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul, LinearMap.smul_comp,
          smul_add, RingHom.id_apply]) }
  d₁ :=
    { toFun := fun f => (N.d₁ ∘ₗ f.1 - f.2 ∘ₗ M.d₀, N.d₀ ∘ₗ f.2 - f.1 ∘ₗ M.d₁)
      map_add' := fun f g => Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp]; abel)
        (by simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp]; abel)
      map_smul' := fun r f => Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul, LinearMap.smul_comp,
          smul_sub, RingHom.id_apply])
        (by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul, LinearMap.smul_comp,
          smul_sub, RingHom.id_apply]) }
  d₁_comp_d₀ := by
    have hM₀ (x : M.X₀) : M.d₁ (M.d₀ x) = w • x := LinearMap.congr_fun M.d₁_comp_d₀ x
    have hM₁ (x : M.X₁) : M.d₀ (M.d₁ x) = w • x := LinearMap.congr_fun M.d₀_comp_d₁ x
    have hN₀ (x : N.X₀) : N.d₁ (N.d₀ x) = w • x := LinearMap.congr_fun N.d₁_comp_d₀ x
    have hN₁ (x : N.X₁) : N.d₀ (N.d₁ x) = w • x := LinearMap.congr_fun N.d₀_comp_d₁ x
    refine LinearMap.ext fun f => Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    all_goals
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.sub_apply, map_add, map_smul, hM₀, hM₁, hN₀, hN₁, zero_smul, Prod.fst_zero,
        Prod.snd_zero, LinearMap.zero_apply]
      abel
  d₀_comp_d₁ := by
    have hM₀ (x : M.X₀) : M.d₁ (M.d₀ x) = w • x := LinearMap.congr_fun M.d₁_comp_d₀ x
    have hM₁ (x : M.X₁) : M.d₀ (M.d₁ x) = w • x := LinearMap.congr_fun M.d₀_comp_d₁ x
    have hN₀ (x : N.X₀) : N.d₁ (N.d₀ x) = w • x := LinearMap.congr_fun N.d₁_comp_d₀ x
    have hN₁ (x : N.X₁) : N.d₀ (N.d₁ x) = w • x := LinearMap.congr_fun N.d₀_comp_d₁ x
    refine LinearMap.ext fun f => Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    all_goals
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.sub_apply, map_sub, map_smul, hM₀, hM₁, hN₀, hN₁, zero_smul, Prod.fst_zero,
        Prod.snd_zero, LinearMap.zero_apply]
      abel

def signFlip : Duplex.{v} R w ⥤ Duplex.{v} R (-w) where
  obj M := ⟨M.X₀, M.X₁, -M.d₀, M.d₁,
    by rw [LinearMap.comp_neg, M.d₁_comp_d₀, neg_smul],
    by rw [LinearMap.neg_comp, M.d₀_comp_d₁, neg_smul]⟩
  map {M N} f := ⟨f.f₀, f.f₁,
    show f.f₁ ∘ₗ (-M.d₀) = (-N.d₀) ∘ₗ f.f₀ by
      rw [LinearMap.comp_neg, LinearMap.neg_comp, f.comm₀],
    f.comm₁⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Duplex

namespace MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

abbrev Ext (M N : MatrixFactorization.{v} R w) : Type v :=
  (Duplex.homComplex M.obj N.obj).cohomology

def signFlip : MatrixFactorization.{v} R w ⥤ MatrixFactorization.{v} R (-w) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Duplex.signFlip) fun M => M.property

variable [IsLocalRing R] (hw : w ∈ maximalIdeal R)

noncomputable def reduction :
    MatrixFactorization.{v} R w ⥤ TwoPeriodicComplex.{max u v} (ResidueField R) :=
  have hk (X : Type v) [AddCommGroup X] [Module R X] (x : ResidueField R ⊗[R] X) : w • x = 0 := by
    rw [← algebraMap_smul (ResidueField R) w x, ResidueField.algebraMap_eq,
      (residue_eq_zero_iff w).mpr hw, zero_smul]
  { obj M :=
      { X₀ := ModuleCat.of _ (ResidueField R ⊗[R] M.obj.X₀)
        X₁ := ModuleCat.of _ (ResidueField R ⊗[R] M.obj.X₁)
        d₀ := M.obj.d₀.baseChange _
        d₁ := M.obj.d₁.baseChange _
        d₁_comp_d₀ := LinearMap.ext fun x => by
          have h := LinearMap.congr_fun (congrArg (LinearMap.baseChange (ResidueField R))
            M.obj.d₁_comp_d₀) x
          rw [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_id] at h
          exact h.trans ((hk _ x).trans (zero_smul (ResidueField R) x).symm)
        d₀_comp_d₁ := LinearMap.ext fun x => by
          have h := LinearMap.congr_fun (congrArg (LinearMap.baseChange (ResidueField R))
            M.obj.d₀_comp_d₁) x
          rw [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_id] at h
          exact h.trans ((hk _ x).trans (zero_smul (ResidueField R) x).symm) }
    map f :=
      { f₀ := f.hom.f₀.baseChange _
        f₁ := f.hom.f₁.baseChange _
        comm₀ := by
          simpa only [LinearMap.baseChange_comp] using
            congrArg (LinearMap.baseChange (ResidueField R)) f.hom.comm₀
        comm₁ := by
          simpa only [LinearMap.baseChange_comp] using
            congrArg (LinearMap.baseChange (ResidueField R)) f.hom.comm₁ }
    map_id _ := Duplex.Hom.ext LinearMap.baseChange_id LinearMap.baseChange_id
    map_comp _ _ := Duplex.Hom.ext (LinearMap.baseChange_comp _ _) (LinearMap.baseChange_comp _ _) }

abbrev cohomology (M : MatrixFactorization.{v} R w) : Type (max u v) :=
  ((reduction hw).obj M).cohomology

noncomputable def dim (M : MatrixFactorization.{v} R w) : Cardinal.{max u v} :=
  Module.rank (ResidueField R) (M.cohomology hw)

def HasFiniteDimensionalCohomology : ObjectProperty (MatrixFactorization.{v} R w) :=
  fun M => Module.Finite (ResidueField R) (M.cohomology hw)

abbrev FiniteCohomologyCategory : Type _ :=
  (HasFiniteDimensionalCohomology.{v} hw).FullSubcategory

abbrev FiniteCohomologyHomotopyCategory : Type _ :=
  ObjectProperty.FullSubcategory fun X : HomotopyCategory.{v} R w =>
    HasFiniteDimensionalCohomology hw X.as

end MatrixFactorization
