import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

universe u

namespace CategoryTheory.TensorCategoryOverRat

open MonoidalCategory Limits

section Vec

variable (k : Type u) [Field k]

lemma injective_of_mono {X Y : FGModuleCat.{u} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

lemma isIso_of_bijective {X Y : FGModuleCat.{u} k} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom.hom) : IsIso f := by
  have : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hf
  exact isIso_of_reflects_iso f (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

lemma finrank_strictMono (X : FGModuleCat.{u} k) :
    StrictMono fun S : Subobject X => Module.finrank k (S : FGModuleCat.{u} k).obj := by
  intro S T hST
  have : Module.Finite k (T : FGModuleCat.{u} k).obj := (T : FGModuleCat.{u} k).property
  have : Module.Finite k (S : FGModuleCat.{u} k).obj := (S : FGModuleCat.{u} k).property
  let g := Subobject.ofLE S T hST.le
  have hinj : Function.Injective g.hom.hom := injective_of_mono k g
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
  have : IsIso g := isIso_of_bijective k g
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
  exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)

lemma isFiniteLengthObject_fg (X : FGModuleCat.{u} k) : IsFiniteLengthObject X := by
  have : Module.Finite k X.obj := X.property
  let d : Subobject X → Fin (Module.finrank k X.obj + 1) := fun S =>
    ⟨Module.finrank k (S : FGModuleCat.{u} k).obj, by
      have : Module.Finite k (S : FGModuleCat.{u} k).obj := (S : FGModuleCat.{u} k).property
      exact Nat.lt_succ_of_le
        (LinearMap.finrank_le_finrank_of_injective (injective_of_mono k S.arrow))⟩
  have hd : StrictMono d := fun S T h => by
    change Module.finrank k _ < Module.finrank k _
    exact finrank_strictMono k X h
  exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
      not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
    (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
      not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

lemma isLocallyFiniteAbelian_vec : IsLocallyFiniteAbelian k (FGModuleCat.{u} k) :=
  ⟨fun _ _ => inferInstance, isFiniteLengthObject_fg k⟩

noncomputable def unitEndEquiv :
    (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k] k :=
  InducedCategory.homLinearEquiv.trans
    ((ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k k))

lemma unitEndEquiv_smul_id (c : k) : unitEndEquiv k (c • 𝟙 (𝟙_ (FGModuleCat.{u} k))) = c := by
  rw [map_smul]
  change c • (1 : k) = c
  exact mul_one c

lemma bijective_smul_id_vec :
    Function.Bijective fun c : k => c • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine ⟨fun c d hcd => ?_, fun f => ⟨unitEndEquiv k f, (unitEndEquiv k).injective ?_⟩⟩
  · have h := congrArg (unitEndEquiv k) hcd
    simp only [unitEndEquiv_smul_id] at h
    exact h
  · exact unitEndEquiv_smul_id k _

theorem isTensorCategory_vec : IsTensorCategory k (FGModuleCat.{u} k) where
  toIsLocallyFiniteAbelian := isLocallyFiniteAbelian_vec k
  nonempty_hasLeftDual _ := ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩
  nonempty_hasRightDual _ := ⟨inferInstance⟩
  bijective_smul_id_tensorUnit := bijective_smul_id_vec k

end Vec

theorem not_isAlgClosed_rat : ¬IsAlgClosed ℚ := fun _ => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  have h := mul_self_nonneg z
  rw [← hz] at h
  norm_num at h

theorem isTensorCategory_vecRat_and_not_isAlgClosed :
    IsTensorCategory ℚ (FGModuleCat.{0} ℚ) ∧ ¬IsAlgClosed ℚ :=
  ⟨isTensorCategory_vec ℚ, not_isAlgClosed_rat⟩

theorem isTensorCategory_vec_algebraicClosure_rat :
    IsTensorCategory (AlgebraicClosure ℚ) (FGModuleCat.{0} (AlgebraicClosure ℚ)) ∧
      IsAlgClosed (AlgebraicClosure ℚ) :=
  ⟨isTensorCategory_vec (AlgebraicClosure ℚ), inferInstance⟩

end CategoryTheory.TensorCategoryOverRat
