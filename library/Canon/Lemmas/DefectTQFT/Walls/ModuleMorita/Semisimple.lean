/-
Semisimple and separable algebras of a multifusion category.
-/
import Canon.Lemmas.Bimod.Biproducts
import Canon.Lemmas.Bimod.Trivial
import Canon.Lemmas.Ostrik.Multifusion
import Canon.Lemmas.Ostrik.RightModule
import Canon.Lemmas.TensorCat.RightModule.Separable
import Canon.Lemmas.TensorCat.SimpleBicone
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Semisimple algebras are the separable ones

* `DefectTQFT.Walls.ModuleMorita.hasKernels_rightMod`: morphisms of right modules have kernels.
* `DefectTQFT.Walls.ModuleMorita.isSeparableAlgebra_of_isSemisimple`: in a multifusion category
  over an algebraically closed field of characteristic zero a semisimple algebra is separable,
  with no finiteness asked of its modules.
* `DefectTQFT.Walls.ModuleMorita.isSemisimple_of_isSeparableAlgebra`: the converse.
-/

universe w v u

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open TensorCat (RightMod IsSeparableAlgebra IsMultifusion IsLocallyFinite IsSemisimple)

namespace DefectTQFT.Walls.ModuleMorita

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Passing to bimodules over the trivial algebra is an equivalence. -/
theorem rightModToBimod_isEquivalence (A : Mon C) :
    (TensorCat.Ostrik.rightModToBimod A).IsEquivalence :=
  have := TensorCat.Ostrik.rightModToBimod_faithful A
  have := TensorCat.Ostrik.rightModToBimod_full A
  have : (TensorCat.Ostrik.rightModToBimod A).EssSurj := ⟨fun M =>
    ⟨{ X := M.X, act := M.actRight, act_one := M.actRight_one, act_mul := M.right_assoc },
      ⟨Bimod.isoOfIso (Iso.refl _)
        (by
          rw [Bimod.Trivial.actLeft_eq M]
          exact ((Category.comp_id _).trans (Category.id_comp _).symm).trans
            (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _).symm))
        (by
          exact ((Category.comp_id _).trans (Category.id_comp _).symm).trans
            (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _).symm))⟩⟩⟩
  { }

/-- Morphisms of right modules have kernels when those of the ambient category do. -/
theorem hasKernels_rightMod [Preadditive C] [MonoidalPreadditive C] [HasKernels C] (A : C)
    [MonObj A] : HasKernels (RightMod A) where
  has_limit {M N} f := by
    have w : (kernel.ι f.1 ▷ A ≫ M.act) ≫ f.1 = 0 := by
      rw [Category.assoc, f.2, ← comp_whiskerRight_assoc, kernel.condition]
      simp
    let r := kernel.lift f.1 (kernel.ι f.1 ▷ A ≫ M.act) w
    have hr : r ≫ kernel.ι f.1 = kernel.ι f.1 ▷ A ≫ M.act := kernel.lift_ι _ _ _
    let K : RightMod A :=
      { X := kernel f.1
        act := r
        act_one := (cancel_mono (kernel.ι f.1)).1 (by
          rw [Category.assoc, hr, whisker_exchange_assoc, M.act_one, rightUnitor_naturality])
        act_mul := (cancel_mono (kernel.ι f.1)).1 (by
          simp only [Category.assoc]
          rw [hr, whisker_exchange_assoc, M.act_mul, ← comp_whiskerRight_assoc, hr,
            comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc]) }
    let ι : K ⟶ M := ⟨kernel.ι f.1, hr⟩
    refine HasLimit.mk ⟨_, KernelFork.IsLimit.ofι ι (RightMod.hom_ext (kernel.condition f.1))
      (fun g hg => ⟨kernel.lift f.1 g.1 (show g.1 ≫ f.1 = 0 from congrArg Subtype.val hg), ?_⟩)
      (fun g hg => RightMod.hom_ext (kernel.lift_ι _ _ _))
      (fun g hg m hm => RightMod.hom_ext ((cancel_mono (kernel.ι f.1)).1
        ((congrArg Subtype.val hm).trans (kernel.lift_ι _ _ _).symm)))⟩
    refine (cancel_mono (kernel.ι f.1)).1 ?_
    change (_ ≫ kernel.lift f.1 g.1 _) ≫ kernel.ι f.1 = (_ ≫ r) ≫ kernel.ι f.1
    rw [Category.assoc, Category.assoc, kernel.lift_ι, hr, ← comp_whiskerRight_assoc,
      kernel.lift_ι]
    exact g.2

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsMultifusion k C]

/-- Semisimple right modules over an algebra of a multifusion category are locally finite. -/
theorem isLocallyFinite_rightMod (A : C) [MonObj A] [IsSemisimple (RightMod A)] :
    IsLocallyFinite k (RightMod A) := by
  let := IsLocallyFinite.toAbelian k C
  have : HasKernels (RightMod A) := hasKernels_rightMod A
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : HasFiniteBiproducts (Bimod (Mon.trivial C) (Mon.mk A)) :=
    TensorCat.Bimod.hasFiniteBiproducts
  have := rightModToBimod_isEquivalence (Mon.mk A)
  have : HasFiniteProducts (RightMod A) := ⟨fun _ =>
    Adjunction.hasLimitsOfShape_of_equivalence (TensorCat.Ostrik.rightModToBimod (Mon.mk A))⟩
  have : HasFiniteBiproducts (RightMod A) := HasFiniteBiproducts.of_hasFiniteProducts
  refine SemisimpleAbelian.isLocallyFinite_of_schur k (fun M : RightMod A => Simple M)
    (fun {S T} hS hT t ht => ?_) (fun M N _ _ => ?_) IsSemisimple.isSemisimpleObject
  · exact isIso_of_hom_simple ht
  · have : Module.Finite k
        ((TensorCat.RightMod.forget A).obj M ⟶ (TensorCat.RightMod.forget A).obj N) :=
      IsLocallyFinite.finite_hom (k := k) M.X N.X
    exact Module.Finite.of_injective
      ((TensorCat.RightMod.forget A).mapLinearMap k (X := M) (Y := N))
      (TensorCat.RightMod.forget A).map_injective

include k in
/-- The right modules over a separable algebra of a multifusion category are semisimple. -/
theorem isSemisimple_of_isSeparableAlgebra {A : C} [MonObj A] (hA : IsSeparableAlgebra A) :
    IsSemisimple (RightMod A) :=
  have := TensorCat.Bimod.isSemisimple_of_isSeparableAlgebra k
    TensorCat.isSeparableAlgebra_trivial (B := Mon.mk A) hA
  have := rightModToBimod_isEquivalence (Mon.mk A)
  IsSemisimple.of_isEquivalence (TensorCat.Ostrik.rightModToBimod (Mon.mk A)).inv

variable [IsAlgClosed k] [CharZero k]

include k in
/-- Over an algebraically closed field of characteristic zero, a semisimple algebra of a
multifusion category is separable. -/
theorem isSeparableAlgebra_of_isSemisimple (A : C) [MonObj A] [IsSemisimple (RightMod A)] :
    IsSeparableAlgebra A := by
  have := isLocallyFinite_rightMod k A
  have := TensorCat.RightMod.actionLinear k A
  refine TensorCat.RightMod.isSeparableAlgebra_endMon_iff.1
    (TensorCat.Ostrik.isSeparableAlgebra_endMon_of_isMultifusion k
      (TensorCat.RightMod.internalHom (A := A)) fun N => ?_)
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k
    (TensorCat.RightMod.internalHom N).ev
  have h : (TensorCat.RightMod.internalHom N).ev.1 ≫ g.1 ≫
      (TensorCat.RightMod.internalHom N).ev.1 = (TensorCat.RightMod.internalHom N).ev.1 :=
    congrArg Subtype.val hg
  refine ⟨N.X, g, (TensorCat.RightMod.internalHom N).ev, TensorCat.RightMod.hom_ext ?_⟩
  change g.1 ≫ (TensorCat.RightMod.internalHom N).ev.1 = 𝟙 N.X
  rw [TensorCat.RightMod.internalHom_ev] at h ⊢
  have hs : ((ρ_ N.X).inv ≫ N.X ◁ η[A]) ≫ N.act = 𝟙 N.X := by
    rw [Category.assoc, N.act_one, Iso.inv_hom_id]
  calc g.1 ≫ N.act = (((ρ_ N.X).inv ≫ N.X ◁ η[A]) ≫ N.act) ≫ g.1 ≫ N.act := by
        rw [hs]; exact (Category.id_comp _).symm
    _ = 𝟙 N.X := by rw [Category.assoc _ N.act]; erw [h]; exact hs

end DefectTQFT.Walls.ModuleMorita
