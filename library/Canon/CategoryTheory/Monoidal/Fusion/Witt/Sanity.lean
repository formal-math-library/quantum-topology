import Canon.CategoryTheory.Monoidal.Fusion.Witt
import Canon.CategoryTheory.Monoidal.Fusion.Braided.Widening.FurtherChecks
import Canon.CategoryTheory.Monoidal.Fusion.SVec
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Models.ToricCodePointed
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

noncomputable section

universe w v u v₂ u₂ u₃

namespace CategoryTheory

open _root_.CategoryTheory.MonObj

open MonoidalCategory
open Limits BraidedCategory

section Etale

variable {C : Type u} [Category.{v} C]
variable [MonoidalCategory C] [BraidedCategory C]

/-- The tensor unit `𝟙`, with its canonical algebra structure, is étale. -/
theorem MonObj.isEtale_tensorUnit :
    IsEtale (𝟙_ C) where
  isCommMonObj := inferInstance
  exists_section := by
    refine ⟨(λ_ (𝟙_ C)).inv, Iso.inv_hom_id _, ?_, ?_⟩
    · change _ ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv ≫ (λ_ (𝟙_ C)).hom ▷ _ =
        (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
      monoidal_coherence
    · change (λ_ (𝟙_ C)).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (λ_ (𝟙_ C)).hom =
        (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
      monoidal_coherence

/-- Étale algebras in `(Type u, ×)` have at most one element. Thus a commutative monoid like
`Bool` with `&&` fails to be separable. -/
theorem MonObj.subsingleton_of_isEtale_types (R : Type u) [MonObj R]
    (hR : IsEtale R) : Subsingleton R := by
  obtain ⟨Δ, hsec, hleft, hright⟩ := hR.exists_section
  let m : R → R → R := fun x y => MonObj.mul (X := R) ((x, y) : R × R)
  let e : R := MonObj.one (X := R) PUnit.unit
  have mul_e : ∀ x, m x e = x := fun x =>
    ConcreteCategory.congr_hom (MonObj.mul_one R) ((x, PUnit.unit) : R × PUnit)
  have e_mul : ∀ x, m e x = x := fun x =>
    ConcreteCategory.congr_hom (MonObj.one_mul R) ((PUnit.unit, x) : PUnit × R)
  have Δ_left : ∀ x y, Δ (m x y) = (m x (Δ y).1, (Δ y).2) := fun x y =>
    ConcreteCategory.congr_hom hleft.symm ((x, y) : R × R)
  have Δ_right : ∀ x y, Δ (m x y) = ((Δ x).1, m (Δ x).2 y) := fun x y =>
    ConcreteCategory.congr_hom hright.symm ((x, y) : R × R)
  have m_Δ : ∀ x, m (Δ x).1 (Δ x).2 = x := fun x => ConcreteCategory.congr_hom hsec x
  -- Both components of `Δ` are constant, so `m ∘ Δ = id` is constant too.
  have fst_const : ∀ x, (Δ x).1 = (Δ e).1 := fun x => by
    have hx := congrArg _root_.Prod.fst (Δ_right e x)
    rw [e_mul] at hx
    exact hx
  have snd_const : ∀ x, (Δ x).2 = (Δ e).2 := fun x => by
    have hx := congrArg _root_.Prod.snd (Δ_left x e)
    rw [mul_e] at hx
    exact hx
  have key : ∀ x, x = m (Δ e).1 (Δ e).2 := fun x =>
    (m_Δ x).symm.trans (congrArg₂ m (fst_const x) (snd_const x))
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- All modules over the unit algebra are local; hence `C⁰_𝟙` is the whole of `Rep 𝟙 ≃ C`. -/
theorem MonObj.localModules_tensorUnit (N : Mod C (𝟙_ C)) :
    Mod.localModules (𝟙_ C) N := by
  unfold Mod.localModules
  simp [braiding_tensorUnit_right, braiding_tensorUnit_left]

variable (k : Type w) [Field k]
variable [Abelian C] [Linear k C]
variable [MonoidalPreadditive C] [MonoidalLinear k C]
variable [RigidCategory C]

/-- If `C` is completely anisotropic and `End(𝟙) = k`, then the unit algebra is a maximal étale
algebra. -/
theorem MonObj.isMaximalEtale_tensorUnit
    (hC : IsCompletelyAnisotropic C k) (hEnd : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) :
    IsMaximalEtale k (𝟙_ C) := by
  refine ⟨isEtale_tensorUnit, hEnd, fun E _ hE hE1 g _ _ => ?_⟩
  have hunit : η[𝟙_ C] ≫ g = η[E] := IsMonHom.one_hom g
  have hg : g = η[E] := (Category.id_comp g).symm.trans hunit
  have := hC.2 E hE hE1
  rw [hg]
  infer_instance

variable {k}

/-- Being fusion, a completely anisotropic category has one-dimensional `End(𝟙)` over `k`. -/
theorem BraidedCategory.IsCompletelyAnisotropic.finrank_end_tensorUnit
    (hC : IsCompletelyAnisotropic C k) :
    Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 :=
  hC.1.finrank_end_tensorUnit

end Etale

section BrauerPicard

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
variable [Preadditive C] [Linear k C] [MonoidalCategory C]
variable [MonoidalPreadditive C] [MonoidalLinear k C]

open MonoidalLeftAction MonoidalRightAction
open BimoduleAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

/-- For a left `C`-module category, the left `C`-linear structure on the identity functor whose
lineators are identities. -/
abbrev PicardObj.idLeftLinear (E : Type u₂) [Category.{v₂} E]
    [MonoidalLeftAction C E] : (𝟭 E).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_naturality_left := by
    intros
    simp
  μₗ_naturality_right := by
    intros
    simp
  μₗ_associativity := by
    intros
    simp
  μₗ_unitality := by
    intros
    simp
  δₗ_naturality_left := by
    intros
    simp
  δₗ_naturality_right := by
    intros
    simp
  δₗ_associativity := by
    intros
    simp
  δₗ_unitality_inv := by
    intros
    simp
  μₗ_comp_δₗ := by
    intros
    simp
  δₗ_comp_μₗ := by
    intros
    simp

/-- For a right `C`-module category, the right `C`-linear structure on the identity functor whose
lineators are identities. -/
abbrev PicardObj.idRightLinear (E : Type u₂) [Category.{v₂} E]
    [MonoidalRightAction C E] : (𝟭 E).RightLinear C where
  μᵣ _ _ := 𝟙 _
  δᵣ _ _ := 𝟙 _
  μᵣ_naturality_left := by
    intros
    simp
  μᵣ_naturality_right := by
    intros
    simp
  μᵣ_associativity := by
    intros
    simp
  μᵣ_unitality := by
    intros
    simp
  δᵣ_naturality_left := by
    intros
    simp
  δᵣ_naturality_right := by
    intros
    simp
  δᵣ_associativity := by
    intros
    simp
  δᵣ_unitality_inv := by
    intros
    simp
  μᵣ_comp_δᵣ := by
    intros
    simp
  δᵣ_comp_μᵣ := by
    intros
    simp

/-- Every object is bimodule equivalent to itself, through the identity functor: with identity
lineators the middle compatibility holds. -/
theorem PicardObj.bimoduleEquivalent_refl
    (P : PicardObj.{w, v, u, v₂, u₂} k C) : P.BimoduleEquivalent P := by
  refine ⟨𝟭 _, inferInstance, idLeftLinear P.carrier, idRightLinear P.carrier, inferInstance,
    fun x m y => ?_⟩
  change (𝟙 _) ⊵ᵣ y ≫ 𝟙 _ ≫ (middleAssoc x m y).hom =
    (middleAssoc x m y).hom ≫ x ⊴ₗ 𝟙 _ ≫ 𝟙 _
  simp

end BrauerPicard

/-- The `S`-matrix `s` of the semion category, without normalisation. -/
def semionS : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; 1, -1]

/-- The `T`-matrix of the semion category, `T = diag(θ⁻¹) = diag(1, -i)`. -/
def semionT : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -Complex.I]

/-- The matrix `!![1, 1; 1, -1]` is no modular invariant of the semion: it commutes with `S`, but
it does not commute with `T`. -/
theorem semion_not_isModularInvariant_s : ¬ Matrix.IsModularInvariant semionS semionT
    !![1, 1; 1, -1] := by
  rintro ⟨-, hT⟩
  have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hT.eq
  simp [semionT, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at h01

/-- The matrix `diag(1, 0)` is no modular invariant of the semion: it commutes with `T`, but it
does not commute with `S`. -/
theorem semion_not_isModularInvariant_diag : ¬ Matrix.IsModularInvariant semionS semionT
    !![1, 0; 0, 0] := by
  rintro ⟨hS, -⟩
  have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hS.eq
  simp [semionS, Matrix.mul_apply, Fin.sum_univ_two] at h01

namespace RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
variable [Preadditive C] [Linear ℂ C] [IsAbsolutelySimple ℂ (𝟙_ C)]
variable [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- For every modular category the identity matrix is a modular invariant, called the diagonal
invariant. -/
theorem isModularInvariant_one :
    IsModularInvariant (C := C) 1 := by
  unfold IsModularInvariant
  unfold Matrix.IsModularInvariant
  rewrite [Matrix.map_one _ Int.cast_zero Int.cast_one]
  exact ⟨Commute.one_left _, Commute.one_left _⟩

end RibbonCategory

namespace WittSanity

open TensorProduct

section Vec

variable {k : Type u} [Field k]

/-- Monomorphisms in `Vec` are injective maps. -/
theorem vec_injective_of_mono {V W : FGModuleCat.{u} k}
    (g : W ⟶ V) [Mono g] : Function.Injective g.hom.hom := by
  have hker : LinearMap.ker g.hom.hom = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    let incl : FGModuleCat.of k (LinearMap.ker g.hom.hom) ⟶ W :=
      FGModuleCat.ofHom (LinearMap.ker g.hom.hom).subtype
    have hcomp : incl ≫ g = 0 ≫ g := by
      ext z
      simp only [incl, Limits.zero_comp]
      exact z.2
    have hincl : incl = 0 := (cancel_mono g).1 hcomp
    exact congrArg (fun j => j.hom.hom ⟨a, ha⟩) hincl
  exact LinearMap.ker_eq_bot.mp hker

/-- A simple object of `Vec` is isomorphic to the tensor unit `k`. -/
theorem vec_nonempty_iso_unit_of_simple (L : FGModuleCat.{u} k)
    [Simple L] : Nonempty (L ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  obtain ⟨v, hv⟩ : ∃ v : L, v ≠ 0 := by
    by_contra! hall
    exact id_nonzero L (by ext v; exact hall v)
  -- The line through `v` is a nonzero subobject of `L`, hence everything.
  let f : 𝟙_ (FGModuleCat.{u} k) ⟶ L := FGModuleCat.ofHom (LinearMap.toSpanSingleton k L v)
  have hmono : Mono f := by
    refine ⟨fun g₁ g₂ hg => ?_⟩
    ext y
    exact smul_left_injective k hv (congrArg (fun u => u.hom.hom y) hg)
  have hne : f ≠ 0 := by
    intro h0
    exact hv ((one_smul k v).symm.trans (congrArg (fun u => u.hom.hom (1 : k)) h0))
  have hiso : IsIso f := (Simple.mono_isIso_iff_nonzero f).2 hne
  exact ⟨(asIso f).symm⟩

/-- Rigidity of `Vec_k`: the right duals are linear duals, and the symmetry turns them into left
duals. -/
@[instance_reducible]
def vecRigid :
    RigidCategory (FGModuleCat.{u} k) := BraidedCategory.rigidCategoryOfRightRigidCategory

end Vec

section VecFusion

variable (k : Type u) [Field k]

attribute [local instance] vecRigid
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The tensor unit of `Vec_k`, that is the line `k`, is simple. -/
theorem vec_simple_tensorUnit :
    Simple (𝟙_ (FGModuleCat.{u} k)) where
  mono_isIso_iff_nonzero {V} g _ := by
    constructor
    · intro _ hzero
      subst hzero
      have hid : 𝟙 (𝟙_ (FGModuleCat.{u} k)) = 0 := by
        rw [← IsIso.inv_hom_id (0 : V ⟶ 𝟙_ (FGModuleCat.{u} k)), comp_zero]
      exact one_ne_zero (α := k) (congrArg (fun j => j.hom.hom (1 : k)) hid)
    · intro hne
      obtain ⟨a, ha⟩ : ∃ a, (g.hom.hom a : k) ≠ 0 := by
        by_contra! hall
        exact hne (by
          ext b
          simpa only [FGModuleCat.obj_carrier, ObjectProperty.tensorUnit_obj,
            LinearMap.zero_apply, ModuleCat.hom_zero, ObjectProperty.zero_hom] using hall b)
      -- Rescaling `a` reaches every scalar.
      have hsurj : Function.Surjective g.hom.hom := by
        intro c
        refine ⟨((c : k) / (g.hom.hom a : k)) • a, ?_⟩
        rw [map_smul]
        exact div_mul_cancel₀ (c : k) ha
      have hiso :
          IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map g) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr ⟨vec_injective_of_mono g, hsurj⟩
      exact isIso_of_reflects_iso g
        (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

/-- The morphism of `Vec_k` given by a linear map of finite-dimensional spaces. -/
abbrev vecLinHom {X Y : FGModuleCat.{u} k}
    (φ : X →ₗ[k] Y) : X ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom φ)

theorem vecLinHom_apply {X Y : FGModuleCat.{u} k}
    (φ : X →ₗ[k] Y) (a : X) : (vecLinHom k φ).hom.hom a = φ a :=
  rfl

/-- A choice of basis presents `V` as `k ^ dim V`; this is the corresponding bicone. -/
def vecBasisBicone (V : FGModuleCat.{u} k) :
    Bicone (fun _ : Fin (Module.finrank k V) => 𝟙_ (FGModuleCat.{u} k)) where
  pt := V
  π a := vecLinHom k ((Module.finBasis k V).coord a)
  ι a := vecLinHom k (LinearMap.toSpanSingleton k V (Module.finBasis k V a))
  ι_π a b := by
    split_ifs with hab
    · subst hab
      ext
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
        ObjectProperty.homMk_hom, ObjectProperty.tensorUnit_obj, ModuleCat.hom_comp,
        ModuleCat.hom_id, ConcreteCategory.hom_ofHom, FGModuleCat.obj_carrier, eqToHom_refl,
        LinearMap.coe_comp, LinearMap.id_coe, LinearMap.toSpanSingleton_apply,
        Function.comp_apply, id_eq, one_smul, Module.Basis.repr_self, Module.Basis.coord_apply,
        Finsupp.single_eq_same]
    · ext
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.zero_hom,
        ObjectProperty.homMk_hom, ObjectProperty.tensorUnit_obj, ModuleCat.hom_comp,
        ModuleCat.hom_zero, ConcreteCategory.hom_ofHom, FGModuleCat.obj_carrier,
        LinearMap.coe_comp, LinearMap.zero_apply, LinearMap.toSpanSingleton_apply,
        Function.comp_apply, one_smul, Module.Basis.repr_self, Module.Basis.coord_apply,
        hab, ne_eq, not_false_eq_true, Finsupp.single_eq_of_ne']

/-- The basis bicone is a bilimit, so each object of `Vec_k` is a finite biproduct of copies of
the line `k`. -/
def vecBasisBiconeIsBilimit (V : FGModuleCat.{u} k) :
    (vecBasisBicone k V).IsBilimit :=
  isBilimitOfTotal _ (by
    refine (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_injective ?_
    rw [CategoryTheory.Functor.map_id, Functor.map_sum]
    ext a
    rewrite [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact (Module.finBasis k V).sum_repr a)

/-- `Vec_k` is fusion: `k` is its only simple object, all objects are biproducts of copies of
`k`, and `End(k) = k`. -/
theorem vec_isFusionCategory :
    IsFusionCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom := fun _ _ => inferInstance
  exists_iso_biproduct_simple V :=
    ⟨Module.finrank k V, fun _ => 𝟙_ _, fun _ => vec_simple_tensorUnit k,
      ⟨biproduct.uniqueUpToIso _ (vecBasisBiconeIsBilimit k V)⟩⟩
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun V hV => ⟨0, @vec_nonempty_iso_unit_of_simple k _ V hV⟩⟩
  finrank_end_tensorUnit := by
    have hk : Module.finrank k (k →ₗ[k] k) = 1 := by
      rw [Module.finrank_linearMap_self]
      exact Module.finrank_self k
    let unitEnd : (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k]
        (k →ₗ[k] k) := InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
    exact unitEnd.finrank_eq.trans hk

/-- The category `Vec_k` is completely anisotropic. Indeed it is fusion, and its only connected
étale algebra is `k`. -/
theorem isCompletelyAnisotropic_fgModuleCat : BraidedCategory.IsCompletelyAnisotropic
    (FGModuleCat.{u} k) k := by
  refine ⟨vec_isFusionCategory k, fun E _ _ hE => ?_⟩
  -- points of `E` are the same as vectors of `E`
  let points : (𝟙_ (FGModuleCat.{u} k) ⟶ E) ≃ₗ[k] E :=
    InducedCategory.homLinearEquiv.trans (ModuleCat.homLinearEquiv.trans
      (LinearMap.ringLmapEquivSelf k k E))
  have hrank : Module.finrank k E = 1 := by
    rw [← points.finrank_eq]
    exact hE
  -- the unit vector is nonzero, since otherwise `E` would vanish
  have hone : (MonObj.one (X := E)).hom.hom (1 : k) ≠ 0 := by
    intro h0
    have hη : MonObj.one (X := E) = 0 := points.injective (by
      rw [map_zero]
      exact h0)
    have hid : 𝟙 E = 0 := by
      calc
        𝟙 E = (λ_ E).inv ≫ (λ_ E).hom := (λ_ E).inv_hom_id.symm
        _ = (λ_ E).inv ≫ MonObj.one (X := E) ▷ E ≫ MonObj.mul (X := E) := by
          rw [MonObj.one_mul]
        _ = 0 := by
          rw [hη, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
    have hvanish : ∀ x : E, x = 0 := fun x => by
      have hx := congrArg (fun j : E ⟶ E => j.hom.hom x) hid
      exact hx
    have : Subsingleton E := ⟨fun x y => (hvanish x).trans (hvanish y).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hrank
    exact zero_ne_one hrank
  have hscal : ∀ r : k,
      (MonObj.one (X := E)).hom.hom r = r • (MonObj.one (X := E)).hom.hom 1 := by
    intro r
    rw [← map_smul, smul_eq_mul, _root_.mul_one]
  have hinj : Function.Injective (MonObj.one (X := E)).hom.hom := by
    intro r t hrt
    rw [hscal r, hscal t] at hrt
    exact smul_left_injective k hone hrt
  have hsurj : Function.Surjective (MonObj.one (X := E)).hom.hom := by
    intro x
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ hone).mp hrank x
    exact ⟨r, by rw [hscal r, hr]⟩
  have hiso : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map η[E]) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    exact ⟨hinj, hsurj⟩
  exact isIso_of_reflects_iso η[E]
    (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

end VecFusion

section Z2

variable {𝕜 : Type w} [Field 𝕜]
variable {H : Type w} [Group H]
variable {M N P Q : FDRep 𝕜 H}

/-- Scalars multiply morphisms of `FDRep 𝕜 H` pointwise. -/
private theorem hom_smul_apply (a : 𝕜) (φ : M ⟶ N) (m : M) :
    (a • φ).hom.hom.hom m = a • φ.hom.hom.hom m :=
  rfl

/-- Morphisms of `FDRep 𝕜 H` add pointwise. -/
private theorem hom_add_apply (φ ψ : M ⟶ N) (m : M) :
    (φ + ψ).hom.hom.hom m = φ.hom.hom.hom m + ψ.hom.hom.hom m :=
  rfl

/-- Morphisms of `FDRep 𝕜 H` subtract pointwise. -/
private theorem hom_sub_apply (φ ψ : M ⟶ N) (m : M) :
    (φ - ψ).hom.hom.hom m = φ.hom.hom.hom m - ψ.hom.hom.hom m :=
  rfl

/-- Negation of morphisms of `FDRep 𝕜 H` is pointwise. -/
private theorem hom_neg_apply (φ : M ⟶ N) (m : M) :
    (-φ).hom.hom.hom m = -φ.hom.hom.hom m :=
  rfl

/-- A group element acts diagonally on the pure tensors of a product in `FDRep 𝕜 H`. -/
private theorem tensor_ρ_tmul (h : H) (m : M) (n : N) :
    (M ⊗ N).ρ h (m ⊗ₜ n) = M.ρ h m ⊗ₜ N.ρ h n :=
  rfl

/-- Composition in `FDRep 𝕜 H` is composition of the underlying maps. -/
private theorem hom_comp_apply (φ : M ⟶ N) (ψ : N ⟶ P) (m : M) :
    (φ ≫ ψ).hom.hom.hom m = ψ.hom.hom.hom (φ.hom.hom.hom m) :=
  rfl

/-- Identities in `FDRep 𝕜 H` fix every vector. -/
private theorem hom_id_apply (m : M) :
    (Action.Hom.hom (𝟙 M)).hom.hom m = m :=
  rfl

/-- Whiskering on the right in `FDRep 𝕜 H` applies the morphism to the first tensor factor. -/
private theorem whiskerRight_tmul (φ : M ⟶ N) (m : M) (p : P) :
    (φ ▷ P).hom.hom.hom (m ⊗ₜ p) = φ.hom.hom.hom m ⊗ₜ p :=
  rfl

/-- Whiskering on the left in `FDRep 𝕜 H` applies the morphism to the second tensor factor. -/
private theorem whiskerLeft_tmul (φ : M ⟶ N) (m : M) (p : P) :
    (P ◁ φ).hom.hom.hom (p ⊗ₜ m) = p ⊗ₜ φ.hom.hom.hom m :=
  rfl

/-- The symmetry of `FDRep 𝕜 H` swaps the factors of a pure tensor. -/
private theorem braiding_tmul (m : M) (n : N) :
    (β_ M N).hom.hom.hom (m ⊗ₜ n) = n ⊗ₜ m :=
  rfl

/-- The associator of `FDRep 𝕜 H` moves the brackets of a pure tensor to the right. -/
private theorem associator_hom_tmul (m : M) (n : N) (p : P) :
    (α_ M N P).hom.hom.hom ((m ⊗ₜ n) ⊗ₜ p) = m ⊗ₜ (n ⊗ₜ p) :=
  rfl

/-- The inverse associator of `FDRep 𝕜 H` moves the brackets of a pure tensor to the left. -/
private theorem associator_inv_tmul (m : M) (n : N) (p : P) :
    (α_ M N P).inv.hom.hom.hom (m ⊗ₜ (n ⊗ₜ p)) = (m ⊗ₜ n) ⊗ₜ p :=
  rfl

/-- Equivariance of a morphism of `FDRep 𝕜 H`, stated for vectors. -/
private theorem hom_ρ_apply (φ : M ⟶ N) (h : H) (m : M) :
    φ.hom.hom.hom (M.ρ h m) = N.ρ h (φ.hom.hom.hom m) :=
  congr($(φ.comm h).hom.hom m)

/-- A morphism of `FDRep 𝕜 H` with source `M ⊗ N` is determined by its values on pure tensors. -/
private theorem tensor_ext {φ ψ : M ⊗ N ⟶ Q}
    (hpure : ∀ (m : M) (n : N), φ.hom.hom.hom (m ⊗ₜ n) = ψ.hom.hom.hom (m ⊗ₜ n)) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext' hpure

/-- A morphism of `FDRep 𝕜 H` with source `(M ⊗ N) ⊗ P` is determined by its values on pure
tensors. -/
private theorem tensor_ext₃ {φ ψ : (M ⊗ N) ⊗ P ⟶ Q}
    (hpure : ∀ (m : M) (n : N) (p : P),
      φ.hom.hom.hom ((m ⊗ₜ n) ⊗ₜ p) = ψ.hom.hom.hom ((m ⊗ₜ n) ⊗ₜ p)) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext_threefold hpure

/-- A morphism of `FDRep 𝕜 H` with source `M ⊗ (N ⊗ P)` is determined by its values on pure
tensors. -/
private theorem tensor_ext₃' {φ ψ : M ⊗ (N ⊗ P) ⟶ Q}
    (hpure : ∀ (m : M) (n : N) (p : P),
      φ.hom.hom.hom (m ⊗ₜ (n ⊗ₜ p)) = ψ.hom.hom.hom (m ⊗ₜ (n ⊗ₜ p))) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext_threefold' hpure

end Z2

/-- The group with two elements, in multiplicative notation. -/
abbrev Z2 : Type :=
  Multiplicative (ZMod 2)

/-- The nontrivial element `u` of `ℤ/2`. -/
def gen : Z2 :=
  Multiplicative.ofAdd 1

theorem gen_mul_gen :
    gen * gen = 1 :=
  rfl

theorem gen_ne_one :
    gen ≠ 1 := by
  decide

theorem z2_cases (a : Z2) : a = 1 ∨ a = gen := by
  have hadd : ∀ n : ZMod 2, Multiplicative.ofAdd n = 1 ∨ Multiplicative.ofAdd n = gen := by
    intro n
    fin_cases n
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact hadd (Multiplicative.toAdd a)

instance :
    Fact (gen ∈ Subgroup.center Z2) where
  out := Subgroup.mem_center_iff.mpr fun a => _root_.mul_comm a gen

instance :
    Fact (gen ^ 2 = 1) where
  out := rfl

/-- The action of `ℤ/2` on `ℂ` in which the generator is multiplication by a sign `s = ±1`. -/
def lineRep (s : ℂ) (hs : s * s = 1) :
    Representation ℂ Z2 ℂ where
  toFun a := if a = 1 then LinearMap.id else s • LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    obtain rfl | rfl := z2_cases a
    · obtain rfl | rfl := z2_cases b
      · simp [Module.End.mul_eq_comp]
      · simp [Module.End.mul_eq_comp, gen_ne_one]
    · obtain rfl | rfl := z2_cases b
      · simp [Module.End.mul_eq_comp, gen_ne_one]
      · rw [gen_mul_gen, if_pos rfl, if_neg gen_ne_one]
        rw [smul_mul_smul_comm, hs, one_smul]
        rfl

/-- The line on which `u` acts as the scalar `s`, as an object of `FDRep`. -/
def line (s : ℂ) (hs : s * s = 1) : FDRep ℂ Z2 :=
  FDRep.of (lineRep s hs)

/-- The sign representation, that is, the fermion `f`. -/
abbrev fermion : FDRep ℂ Z2 :=
  line (-1) (by norm_num)

/-- The line with trivial action. -/
abbrev lineOne : FDRep ℂ Z2 :=
  line 1 (by norm_num)

/-- Read a vector of a line as a complex number. -/
def toC (s : ℂ) (hs : s * s = 1) : line s hs →ₗ[ℂ] ℂ :=
  LinearMap.id

/-- Read a complex number as a vector of a line. -/
def ofC (s : ℂ) (hs : s * s = 1) : ℂ →ₗ[ℂ] line s hs :=
  LinearMap.id

@[simp]
theorem toC_ofC (s : ℂ) (hs : s * s = 1) (c : ℂ) :
    toC s hs (ofC s hs c) = c :=
  rfl

@[simp]
theorem ofC_toC (s : ℂ) (hs : s * s = 1) (z : line s hs) :
    ofC s hs (toC s hs z) = z :=
  rfl

theorem line_ρ_gen (s : ℂ) (hs : s * s = 1) (z : line s hs) :
    toC s hs ((line s hs).ρ gen z) = s * toC s hs z := by
  change toC s hs (lineRep s hs gen z) = _
  rw [lineRep]
  dsimp only [OneHom.coe_mk, MonoidHom.coe_mk]
  rw [if_neg gen_ne_one]
  rfl

theorem eq_smul_ofC_one (s : ℂ) (hs : s * s = 1) (z : line s hs) :
    z = toC s hs z • ofC s hs 1 := by
  calc
    z = ofC s hs (toC s hs z) := (ofC_toC s hs z).symm
    _ = ofC s hs (toC s hs z • (1 : ℂ)) := by rw [smul_eq_mul, _root_.mul_one]
    _ = toC s hs z • ofC s hs 1 := map_smul _ _ _

/-- To give a morphism of `ℤ/2`-representations it is enough to give a linear map that
intertwines the two actions of `u`. -/
def mkHom {V W : FDRep ℂ Z2} (T : V →ₗ[ℂ] W)
    (hT : ∀ v, T (V.ρ gen v) = W.ρ gen (T v)) :
    V ⟶ W where
  hom := FGModuleCat.ofHom T
  comm a := by
    obtain rfl | rfl := z2_cases a
    · simp
    · ext v
      exact hT v

theorem mkHom_apply {V W : FDRep ℂ Z2} (T : V →ₗ[ℂ] W) (hT) (v : V) :
    (mkHom T hT).hom.hom.hom v = T v :=
  rfl

theorem hom_ext' {V W : FDRep ℂ Z2} {p q : V ⟶ W}
    (hpq : ∀ v, p.hom.hom.hom v = q.hom.hom.hom v) : p = q := by
  ext : 2
  exact LinearMap.ext hpq

instance : NeZero (Nat.card Z2 : ℂ) where
  out := by
    have htwo : Nat.card Z2 = 2 := by
      rw [Nat.card_eq_fintype_card]
      exact ZMod.card 2
    rw [htwo]
    norm_num

/-- An endomorphism of a line is a scalar. -/
def lineEndEquiv (s : ℂ) (hs : s * s = 1) :
    (line s hs ⟶ line s hs) ≃ₗ[ℂ] ℂ where
  toFun p := toC s hs (p.hom.hom.hom (ofC s hs 1))
  map_add' p q := by
    change toC s hs (p.hom.hom.hom _ + q.hom.hom.hom _) = _
    rw [map_add]
  map_smul' c p := by
    change toC s hs (c • p.hom.hom.hom _) = _
    rw [map_smul]
    rfl
  invFun c := mkHom (c • LinearMap.id) (fun z => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul])
  left_inv p := hom_ext' fun z => by
    change toC s hs (p.hom.hom.hom (ofC s hs 1)) • z = p.hom.hom.hom z
    conv_rhs =>
      rw [eq_smul_ofC_one s hs z, map_smul,
        eq_smul_ofC_one s hs (p.hom.hom.hom (ofC s hs 1)), smul_smul]
    conv_lhs => rw [eq_smul_ofC_one s hs z, smul_smul]
    rw [_root_.mul_comm]
  right_inv c := by
    change toC s hs (c • ofC s hs 1) = c
    rw [map_smul, smul_eq_mul, toC_ofC, _root_.mul_one]

/-- Lines are simple objects, having a one-dimensional endomorphism algebra. -/
instance line_simple (s : ℂ) (hs : s * s = 1) : Simple (line s hs) :=
  (FDRep.simple_iff_end_is_rank_one (line s hs)).mpr <|
    (lineEndEquiv s hs).finrank_eq.trans <| Module.finrank_self ℂ

/-- The line with trivial action is isomorphic to the tensor unit. -/
def lineOneIso :
    lineOne ≅ 𝟙_ (FDRep ℂ Z2) where
  hom := mkHom (toC 1 (by norm_num)) (fun z => by
    change toC 1 _ ((line 1 _).ρ gen z) = toC 1 _ z
    rw [line_ρ_gen, _root_.one_mul])
  inv := mkHom (ofC 1 (by norm_num)) (fun c => by
    change ofC 1 _ c = (line 1 _).ρ gen (ofC 1 _ c)
    rw [← ofC_toC 1 (by norm_num) ((line 1 _).ρ gen (ofC 1 _ c)), line_ρ_gen]
    simp only [toC_ofC, _root_.one_mul])
  hom_inv_id := by
    exact hom_ext' fun _ => rfl
  inv_hom_id := by
    exact hom_ext' fun _ => rfl

section Decomp

variable (V : FDRep ℂ Z2)

theorem ρ_gen_gen (v : V) : V.ρ gen (V.ρ gen v) = v := by
  rw [← Module.End.mul_apply, ← map_mul]
  rw [gen_mul_gen, map_one, Module.End.one_apply]

/-- The idempotent `½ (1 + u)`, with image the even part. -/
def projP : V →ₗ[ℂ] V :=
  (2⁻¹ : ℂ) • (LinearMap.id + V.ρ gen)

/-- The idempotent `½ (1 - u)`, with image the odd part. -/
def projQ : V →ₗ[ℂ] V :=
  (2⁻¹ : ℂ) • (LinearMap.id - V.ρ gen)

theorem projP_apply (v : V) :
    projP V v = (2⁻¹ : ℂ) • (v + V.ρ gen v) :=
  rfl

theorem projQ_apply (v : V) :
    projQ V v = (2⁻¹ : ℂ) • (v - V.ρ gen v) :=
  rfl

theorem ρ_projP (v : V) : V.ρ gen (projP V v) = projP V v := by
  rw [projP_apply, map_smul, map_add, ρ_gen_gen]
  module

theorem ρ_projQ (v : V) : V.ρ gen (projQ V v) = -projQ V v := by
  rw [projQ_apply, map_smul, map_sub, ρ_gen_gen]
  module

theorem projP_ρ (v : V) : projP V (V.ρ gen v) = projP V v := by
  rw [projP_apply, projP_apply, ρ_gen_gen]
  module

theorem projQ_ρ (v : V) : projQ V (V.ρ gen v) = -projQ V v := by
  rw [projQ_apply, projQ_apply, ρ_gen_gen]
  module

theorem projP_add_projQ (v : V) : projP V v + projQ V v = v := by
  rw [projP_apply, projQ_apply]
  module

theorem projP_of_even {v : V} (hv : V.ρ gen v = v) : projP V v = v := by
  rw [projP_apply, hv]
  module

theorem projQ_of_even {v : V} (hv : V.ρ gen v = v) : projQ V v = 0 := by
  rw [projQ_apply, hv]
  module

theorem projP_of_odd {v : V} (hv : V.ρ gen v = -v) : projP V v = 0 := by
  rw [projP_apply, hv]
  module

theorem projQ_of_odd {v : V} (hv : V.ρ gen v = -v) : projQ V v = v := by
  rw [projQ_apply, hv]
  module

/-- An eigenvector `v` of `u` with eigenvalue `s` gives a morphism from the line of `s`, sending
`1` to `v`. -/
def eigIncl (s : ℂ) (hs : s * s = 1) (v : V) (hv : V.ρ gen v = s • v) :
    line s hs ⟶ V :=
  mkHom (LinearMap.toSpanSingleton ℂ V v ∘ₗ toC s hs) (fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, line_ρ_gen]
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply]
    rw [map_smul, hv, smul_smul, _root_.mul_comm])

theorem eigIncl_apply (s : ℂ) (hs : s * s = 1) (v : V) (hv) (c : ℂ) :
    (eigIncl V s hs v hv).hom.hom.hom c = toC s hs c • v :=
  rfl

/-- A linear functional on which `u` acts by `s` gives a morphism to the line of `s`. -/
def eigProj (s : ℂ) (hs : s * s = 1) (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ v, f (V.ρ gen v) = s * f v) : V ⟶ line s hs :=
  mkHom (ofC s hs ∘ₗ f) (fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf]
    rw [← ofC_toC s hs ((line s hs).ρ gen _), line_ρ_gen, toC_ofC])

theorem eigProj_apply (s : ℂ) (hs : s * s = 1) (f : V →ₗ[ℂ] ℂ) (hf) (v : V) :
    (eigProj V s hs f hf).hom.hom.hom v = ofC s hs (f v) :=
  rfl

end Decomp

theorem fermion_ρ (z : fermion) : fermion.ρ gen z = -z := by
  rw [← ofC_toC (-1) _ (fermion.ρ gen z), line_ρ_gen]
  rw [neg_one_mul, map_neg, ofC_toC]

/-- Up to isomorphism, the simple representations of `ℤ/2` are the trivial line and the
fermion. -/
theorem simple_iso (V : FDRep ℂ Z2) [Simple V] : Nonempty (V ≅ lineOne) ∨
    Nonempty (V ≅ fermion) := by
  -- a nonzero eigenvector of `u` identifies `V` with the corresponding line
  have hline : ∀ (s : ℂ) (hs : s * s = 1) (v : V), V.ρ gen v = s • v → v ≠ 0 →
      Nonempty (V ≅ line s hs) := by
    intro s hs v hv hv0
    have hne : eigIncl V s hs v hv ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : line s hs ⟶ V => p.hom.hom.hom (ofC s hs 1)) h0
      change toC s hs (ofC s hs 1) • v = 0 at h1
      rw [toC_ofC, one_smul] at h1
      exact hv0 h1
    haveI := isIso_of_hom_simple hne
    exact ⟨(asIso (eigIncl V s hs v hv)).symm⟩
  obtain ⟨a, ha⟩ : ∃ a : V, a ≠ 0 := by
    by_contra! hzero
    exact id_nonzero V (hom_ext' fun b => hzero b)
  by_cases heven : projP V a = 0
  · have hodd : projQ V a ≠ 0 := by
      intro h0
      apply ha
      rw [← projP_add_projQ V a, heven, h0, add_zero]
    exact Or.inr (hline (-1) (by norm_num) (projQ V a)
      (by rw [neg_one_smul]; exact ρ_projQ V a) hodd)
  · exact Or.inl (hline 1 (by norm_num) (projP V a)
      (by rw [one_smul]; exact ρ_projP V a) heven)

/-- The fermion squares to the unit: `f ⊗ f ≅ 𝟙`. -/
def fermionSqIso :
    fermion ⊗ fermion ≅ 𝟙_ (FDRep ℂ Z2) where
  hom := mkHom
    (TensorProduct.lift
      ((LinearMap.mul ℂ ℂ).compl₁₂ (toC (-1) (by norm_num)) (toC (-1) (by norm_num))))
    (fun w => by
      refine LinearMap.congr_fun
        (f := (TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂ (toC (-1) (by norm_num)) (toC (-1) (by norm_num)))) ∘ₗ
            (fermion ⊗ fermion).ρ gen)
        (g := TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂ (toC (-1) (by norm_num)) (toC (-1) (by norm_num))))
        (TensorProduct.ext' fun a b => ?_) w
      change toC _ _ (fermion.ρ gen a) * toC _ _ (fermion.ρ gen b) = toC _ _ a * toC _ _ b
      rw [line_ρ_gen, line_ρ_gen, neg_one_mul, neg_one_mul, neg_mul_neg])
  inv := mkHom
    (LinearMap.toSpanSingleton ℂ _
      (ofC (-1) (by norm_num) 1 ⊗ₜ ofC (-1) (by norm_num) 1))
    (fun r => by
      change r • (ofC (-1) _ 1 ⊗ₜ ofC (-1) _ 1) =
        (fermion ⊗ fermion).ρ gen (r • (ofC (-1) _ 1 ⊗ₜ ofC (-1) _ 1))
      rw [map_smul]
      change _ = r • (fermion.ρ gen _ ⊗ₜ fermion.ρ gen _)
      rw [fermion_ρ, tmul_neg, neg_tmul, neg_neg])
  hom_inv_id := by
    refine tensor_ext fun a b => ?_
    change (toC (-1) _ a * toC (-1) _ b) • (ofC (-1) _ 1 ⊗ₜ[ℂ] ofC (-1) _ 1) = a ⊗ₜ[ℂ] b
    conv_rhs => rw [eq_smul_ofC_one (-1) _ a, eq_smul_ofC_one (-1) _ b, smul_tmul_smul]
  inv_hom_id := hom_ext' fun (r : ℂ) => by
    change toC (-1) _ (r • ofC (-1) _ 1) * toC (-1) _ (ofC (-1) _ 1) = r
    simp only [map_smul, toC_ofC, smul_eq_mul, _root_.mul_one]

/-- The category `sVec = Rep(ℤ/2, u)`, that is, `FDRep ℂ (ℤ/2)` braided with the Koszul sign. -/
abbrev SV : Type 1 :=
  FDRep.Super ℂ Z2 gen

instance : RightRigidCategory SV :=
  inferInstanceAs (RightRigidCategory (FDRep ℂ Z2))

/-- Rigidity of `Rep(ℤ/2)` over `ℂ`: the symmetric braiding turns right duals into left duals. -/
@[instance_reducible]
def fdrepZ2Rigid :
    RigidCategory (FDRep ℂ Z2) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- `ℤ/2` acting by translation on `Fun(ℤ/2) = ℂ × ℂ`; the generator exchanges the two
coordinates. -/
def funRep :
    Representation ℂ Z2 (ℂ × ℂ) where
  toFun a := if a = 1 then LinearMap.id else (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap
  map_one' := if_pos rfl
  map_mul' a b := by
    obtain rfl | rfl := z2_cases a
    · obtain rfl | rfl := z2_cases b
      · simp [Module.End.mul_eq_comp]
      · simp [Module.End.mul_eq_comp, gen_ne_one]
    · obtain rfl | rfl := z2_cases b
      · simp [Module.End.mul_eq_comp, gen_ne_one]
      · rw [gen_mul_gen, if_pos rfl]
        rw [if_neg gen_ne_one]
        exact LinearMap.ext fun p => by simp [Module.End.mul_apply]

theorem funRep_gen (p : ℂ × ℂ) : funRep gen p = (p.2, p.1) := by
  rw [funRep]
  dsimp only [OneHom.coe_mk, MonoidHom.coe_mk]
  rw [if_neg gen_ne_one]
  rfl

/-- The function algebra `Fun(ℤ/2)`, viewed in `Rep(ℤ/2)`. -/
abbrev funA : FDRep ℂ Z2 :=
  FDRep.of funRep

/-- The group acts trivially on the unit object. -/
theorem unit_ρ (a : Z2) (c : (𝟙_ (FDRep ℂ Z2) : FDRep ℂ Z2)) :
    (𝟙_ (FDRep ℂ Z2)).ρ a c = c :=
  rfl

/-- Pointwise multiplication on `Fun(ℤ/2)` as an equivariant map. -/
def funMul : funA ⊗ funA ⟶ funA :=
  mkHom (LinearMap.mul' ℂ (ℂ × ℂ)) (fun w => by
    refine LinearMap.congr_fun
      (f := LinearMap.mul' ℂ (ℂ × ℂ) ∘ₗ (funA ⊗ funA).ρ gen)
      (g := funRep gen ∘ₗ LinearMap.mul' ℂ (ℂ × ℂ))
      (TensorProduct.ext' fun p q => ?_) w
    change funRep gen p * funRep gen q = funRep gen (p * q)
    iterate 3 rw [funRep_gen]
    rfl)

/-- The constant function `1 = (1, 1)` as an equivariant map `𝟙 ⟶ Fun(ℤ/2)`. -/
def funOne :
    𝟙_ (FDRep ℂ Z2) ⟶ funA :=
  mkHom (LinearMap.toSpanSingleton ℂ (ℂ × ℂ) 1) (fun r => by
    change r • (1 : ℂ × ℂ) = funRep gen (r • 1)
    rw [funRep_gen]
    rfl)

instance funMonObj :
    MonObj funA where
  one := funOne
  mul := funMul
  one_mul := tensor_ext fun (r : ℂ) (p : ℂ × ℂ) => by
    change (r • (1 : ℂ × ℂ)) * p = r • p
    simp only [smul_mul_assoc, _root_.one_mul]
  mul_one := tensor_ext fun (p : ℂ × ℂ) (r : ℂ) => by
    change p * (r • (1 : ℂ × ℂ)) = r • p
    simp only [mul_smul_comm, _root_.mul_one]
  mul_assoc := tensor_ext₃ fun (p q r : ℂ × ℂ) => by
    change p * q * r = p * (q * r)
    exact _root_.mul_assoc p q r

/-- The linear map `x ↦ x₁ (e₁ ⊗ e₁) + x₂ (e₂ ⊗ e₂)`, which sends `1` to the separability
idempotent of `Fun(ℤ/2)`. -/
def funDeltaLin :
    (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight
      (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ)) +
    (LinearMap.snd ℂ ℂ ℂ).smulRight
      (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] ((0, 1) : ℂ × ℂ))

theorem funDelta_apply (p : ℂ × ℂ) :
    funDeltaLin p =
      p.1 • (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ)) +
        p.2 • (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] ((0, 1) : ℂ × ℂ)) :=
  rfl

/-- The section `Δ` of the multiplication, as an equivariant map. -/
def funDelta :
    funA ⟶ funA ⊗ funA :=
  mkHom funDeltaLin (fun p => by
    change funDeltaLin (funRep gen p) =
      TensorProduct.map (funRep gen) (funRep gen) (funDeltaLin p)
    simp only [funRep_gen, funDelta_apply, map_add, map_smul, TensorProduct.map_tmul]
    exact add_comm _ _)

theorem mul_e₁ (p : ℂ × ℂ) :
    p * ((1, 0) : ℂ × ℂ) = p.1 • ((1, 0) : ℂ × ℂ) := by
  ext <;> simp

theorem mul_e₂ (p : ℂ × ℂ) :
    p * ((0, 1) : ℂ × ℂ) = p.2 • ((0, 1) : ℂ × ℂ) := by
  ext <;> simp

/-- The algebra `Fun(ℤ/2) = ℂ × ℂ` of functions on the group is étale in `Rep(ℤ/2)`, being
commutative and separable. It is moreover connected (`funInvEquiv`) and differs from the unit
(`not_isIso_funOne`). -/
theorem funA_isEtale :
    MonObj.IsEtale funA where
  isCommMonObj := ⟨tensor_ext fun (p q : ℂ × ℂ) => by
    change q * p = p * q
    exact _root_.mul_comm q p⟩
  exists_section := by
    refine ⟨funDelta, hom_ext' fun (p : ℂ × ℂ) => ?_, tensor_ext fun (p q : ℂ × ℂ) => ?_,
      tensor_ext fun (p q : ℂ × ℂ) => ?_⟩
    · change LinearMap.mul' ℂ (ℂ × ℂ) (funDeltaLin p) = p
      rw [funDelta_apply, map_add, map_smul, map_smul]
      rw [LinearMap.mul'_apply, LinearMap.mul'_apply]
      ext <;> simp
    · change (LinearMap.mul' ℂ (ℂ × ℂ)).rTensor (ℂ × ℂ)
        ((TensorProduct.assoc ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).symm (p ⊗ₜ funDeltaLin q)) =
          funDeltaLin (p * q)
      simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, funDelta_apply,
        LinearMap.mul'_apply, tmul_add, tmul_smul, map_add, map_smul, mul_e₁, mul_e₂,
        ← smul_tmul', smul_smul, Prod.fst_mul, Prod.snd_mul, _root_.mul_comm]
    · change (LinearMap.mul' ℂ (ℂ × ℂ)).lTensor (ℂ × ℂ)
        ((TensorProduct.assoc ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)) (funDeltaLin p ⊗ₜ q)) =
          funDeltaLin (p * q)
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, funDelta_apply,
        LinearMap.mul'_apply, add_tmul, ← smul_tmul', map_add, map_smul, mul_e₁, mul_e₂,
        tmul_smul, ← smul_tmul', smul_smul, Prod.fst_mul, Prod.snd_mul, _root_.mul_comm]

/-- Only the constant functions are invariant, so `Hom(𝟙, Fun(ℤ/2)) ≃ ℂ`. -/
def funInvEquiv :
    (𝟙_ (FDRep ℂ Z2) ⟶ funA) ≃ₗ[ℂ] ℂ where
  toFun φ := (φ.hom.hom.hom (1 : ℂ) : ℂ × ℂ).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := mkHom (LinearMap.toSpanSingleton ℂ (ℂ × ℂ) (r • 1)) (fun t => by
    change t • (r • (1 : ℂ × ℂ)) = funRep gen (t • r • 1)
    rw [funRep_gen]
    rfl)
  left_inv φ := by
    -- the value at `1` is fixed by the swap, so its coordinates agree
    have hswap : (φ.hom.hom.hom (1 : ℂ) : ℂ × ℂ).2 = (φ.hom.hom.hom (1 : ℂ) : ℂ × ℂ).1 := by
      have h := congrArg _root_.Prod.fst (hom_ρ_apply φ gen (1 : ℂ))
      change (φ.hom.hom.hom (1 : ℂ) : ℂ × ℂ).1 = (funRep gen (φ.hom.hom.hom (1 : ℂ))).1 at h
      rw [funRep_gen] at h
      exact h.symm
    have hlin : ∀ t : ℂ, (φ.hom.hom.hom t : ℂ × ℂ) = t • (φ.hom.hom.hom (1 : ℂ) : ℂ × ℂ) :=
      fun t => by
        conv_lhs => rw [← _root_.mul_one t, ← smul_eq_mul]
        exact map_smul φ.hom.hom.hom t (1 : ℂ)
    refine hom_ext' fun (t : ℂ) => ?_
    change t • ((φ.hom.hom.hom (1 : ℂ) : ℂ × ℂ).1 • (1 : ℂ × ℂ)) = φ.hom.hom.hom t
    rw [hlin t]
    ext <;> simp [hswap]
  right_inv r := by
    change ((1 : ℂ) • r • (1 : ℂ × ℂ)).1 = r
    simp

/-- Since `ℂ → ℂ × ℂ` misses `(1, 0)`, the unit map of `Fun(ℤ/2)` is not invertible. -/
theorem not_isIso_funOne :
    ¬ IsIso η[funA] := by
  intro _
  have key := congrArg (fun φ => (φ.hom.hom.hom ((1, 0) : ℂ × ℂ) : ℂ × ℂ))
    (IsIso.inv_hom_id η[funA])
  change ((inv η[funA]).hom.hom.hom ((1, 0) : ℂ × ℂ) : ℂ) • (1 : ℂ × ℂ) = (1, 0) at key
  have hfst := congrArg _root_.Prod.fst key
  have hsnd := congrArg _root_.Prod.snd key
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one, smul_eq_mul] at hfst hsnd
  exact absurd (hfst.symm.trans hsnd) one_ne_zero

attribute [local instance]
  fdrepZ2Rigid in
/-- Complete anisotropy fails for `Rep(ℤ/2)` over `ℂ` with the symmetric braiding: the connected
étale algebra `Fun(ℤ/2)` has a unit `𝟙 → Fun(ℤ/2)` that is no isomorphism. -/
theorem not_isCompletelyAnisotropic_fdrep : ¬ BraidedCategory.IsCompletelyAnisotropic
    (FDRep ℂ Z2) ℂ := by
  intro hA
  exact not_isIso_funOne
    (hA.2 funA funA_isEtale (funInvEquiv.finrank_eq.trans (Module.finrank_self ℂ)))

/-- The trivial twist balances `Rep(1)` over `ℂ`, as the braiding there is symmetric. -/
instance balancedRepOne :
    BalancedCategory (FDRep ℂ PUnit.{1}) where
  twist V := Iso.refl V
  twist_naturality φ := by simp
  twist_tensor V W := by simp

theorem repOne_hom_ext {V W : FDRep ℂ PUnit.{1}} {p q : V ⟶ W}
    (hpq : ∀ v, p.hom.hom.hom v = q.hom.hom.hom v) : p = q := by
  ext : 2
  exact LinearMap.ext hpq

/-- Equivariance is automatic in `Rep(1)`: each linear map is a morphism. -/
def repOneHom {V W : FDRep ℂ PUnit.{1}} (T : V →ₗ[ℂ] W) :
    V ⟶ W where
  hom := FGModuleCat.ofHom T
  comm a := by
    obtain rfl : a = 1 := Subsingleton.elim _ _
    ext v
    change T (V.ρ 1 v) = W.ρ 1 (T v)
    rw [map_one, map_one]
    rfl

/-- The endomorphisms of the unit of `Rep(1)` are the scalars `ℂ`. -/
def repOneEndEquiv :
    (𝟙_ (FDRep ℂ PUnit.{1}) ⟶ 𝟙_ (FDRep ℂ PUnit.{1})) ≃ₗ[ℂ] ℂ where
  toFun φ := (φ.hom.hom.hom (1 : ℂ) : ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := repOneHom (r • LinearMap.id)
  left_inv φ := repOne_hom_ext fun (t : ℂ) => by
    change (φ.hom.hom.hom (1 : ℂ) : ℂ) • t = φ.hom.hom.hom t
    conv_rhs => rw [← _root_.mul_one t, ← smul_eq_mul, map_smul]
    change _ = t * _
    exact _root_.mul_comm _ _
  right_inv r := by
    change r • (1 : ℂ) = r
    exact _root_.mul_one r

/-- Up to isomorphism, `𝟙` is the only simple object of `Rep(1)`. -/
theorem repOne_nonempty_iso_unit
    (S : FDRep ℂ PUnit.{1}) [Simple S] : Nonempty (𝟙_ (FDRep ℂ PUnit.{1}) ≅ S) := by
  obtain ⟨v, hv⟩ : ∃ v : S, v ≠ 0 := by
    by_contra! hzero
    exact id_nonzero S (repOne_hom_ext fun y => hzero y)
  -- the line through `v` gives a nonzero monomorphism into the simple object `S`
  let i : 𝟙_ (FDRep ℂ PUnit.{1}) ⟶ S := repOneHom (LinearMap.toSpanSingleton ℂ S v)
  have hi : i ≠ 0 := fun h0 =>
    hv ((one_smul ℂ v).symm.trans (congrArg (fun u => u.hom.hom.hom (1 : ℂ)) h0))
  have : Mono i := ⟨fun a b hab => repOne_hom_ext fun y =>
    smul_left_injective ℂ hv (congrArg (fun u => u.hom.hom.hom y) hab)⟩
  have := (Simple.mono_isIso_iff_nonzero i).2 hi
  exact ⟨asIso i⟩

/-- For the identity functor `ι = 𝟭` of `Rep(1)`, the unit algebra `𝟙 = Fun(1)` is a function
algebra. -/
theorem isFunctionAlgebra_id : IsFunctionAlgebra
    (𝟭 (FDRep ℂ PUnit.{1})) (𝟙_ (FDRep ℂ PUnit.{1})) where
  full := inferInstance
  faithful := inferInstance
  linear := ⟨inferInstance, by infer_instance⟩
  twist_eq _ := rfl
  mem := (𝟭 _).obj_mem_essImage _
  mul_comm := by
    change (β_ _ _).hom ≫ (λ_ (𝟙_ (FDRep ℂ PUnit.{1}))).hom = (λ_ _).hom
    rw [braiding_tensorUnit_left]
    monoidal_coherence
  finrank_simple S _ := by
    obtain ⟨i⟩ := repOne_nonempty_iso_unit S
    change Module.finrank ℂ (S ⟶ 𝟙_ (FDRep ℂ PUnit.{1})) = _
    rw [← (Linear.homCongr ℂ i (Iso.refl _)).finrank_eq, repOneEndEquiv.finrank_eq,
      Module.finrank_self, ← (FDRep.isoToLinearEquiv i).finrank_eq]
    exact (Module.finrank_self ℂ).symm
  separable := by
    obtain ⟨δ, hsec, hleft, hright⟩ :=
      (MonObj.isEtale_tensorUnit (C := FDRep ℂ PUnit.{1})).exists_section
    exact ⟨δ, hsec, hleft.symm, hright.symm⟩

/-- Inside itself, `Rep(1)` is a maximal Tannakian subcategory, because `ι = 𝟭` is essentially
surjective. -/
theorem isMaximalTannakian_id : BraidedCategory.IsMaximalTannakian
    (𝟭 (FDRep ℂ PUnit.{1})) (𝟙_ (FDRep ℂ PUnit.{1})) :=
  ⟨isFunctionAlgebra_id, fun _ _ _ κ _ _ _ _ _ W => (𝟭 _).obj_mem_essImage (κ.obj W)⟩

/-- The trivial twist balances `Rep(ℤ/2)` over `ℂ`, as the braiding there is symmetric. -/
instance balancedFDRepZ2 :
    BalancedCategory (FDRep ℂ Z2) where
  twist V := Iso.refl V
  twist_naturality φ := by simp
  twist_tensor V W := by simp

/-- `Hom(f, Fun(ℤ/2)) ≃ ℂ`: a map out of the fermion picks an odd function `(c, -c)`. -/
def funFermionEquiv :
    (fermion ⟶ funA) ≃ₗ[ℂ] ℂ where
  toFun φ := (φ.hom.hom.hom (ofC (-1) (by norm_num) 1) : ℂ × ℂ).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := mkHom (LinearMap.toSpanSingleton ℂ (ℂ × ℂ) (r, -r) ∘ₗ toC (-1) (by norm_num))
    (fun t => by
      change toC (-1) _ (fermion.ρ gen t) • ((r, -r) : ℂ × ℂ) =
        funRep gen (toC (-1) _ t • ((r, -r) : ℂ × ℂ))
      rw [line_ρ_gen]
      rw [map_smul, funRep_gen]
      ext <;> simp)
  left_inv φ := by
    -- the generator negates the fermion and swaps coordinates, so the value at `1` is odd
    have hodd : (φ.hom.hom.hom (ofC (-1) (by norm_num) 1) : ℂ × ℂ).2 =
        -(φ.hom.hom.hom (ofC (-1) (by norm_num) 1) : ℂ × ℂ).1 := by
      have h := hom_ρ_apply φ gen (ofC (-1) (by norm_num) 1)
      rw [fermion_ρ, map_neg] at h
      change -(φ.hom.hom.hom (ofC (-1) _ 1) : ℂ × ℂ) = funRep gen (φ.hom.hom.hom (ofC (-1) _ 1))
        at h
      rw [funRep_gen] at h
      exact (congrArg _root_.Prod.fst h).symm
    refine hom_ext' fun t => ?_
    have hlin : (φ.hom.hom.hom t : ℂ × ℂ) =
        toC (-1) (by norm_num) t • (φ.hom.hom.hom (ofC (-1) (by norm_num) 1) : ℂ × ℂ) := by
      conv_lhs => rw [eq_smul_ofC_one (-1) _ t]
      exact map_smul φ.hom.hom.hom _ _
    change toC (-1) _ t • (((φ.hom.hom.hom (ofC (-1) _ 1) : ℂ × ℂ).1,
      -(φ.hom.hom.hom (ofC (-1) _ 1) : ℂ × ℂ).1) : ℂ × ℂ) = φ.hom.hom.hom t
    rw [hlin, ← hodd]
  right_inv r := by
    change (toC (-1) _ (ofC (-1) (by norm_num) 1) • ((r, -r) : ℂ × ℂ)).1 = r
    simp

/-- `Rep(ℤ/2)` is Tannakian inside itself: the identity functor of `Rep(ℤ/2)`, taken together with
the algebra `Fun(ℤ/2)`, is a function algebra. -/
theorem isFunctionAlgebra_funA :
    IsFunctionAlgebra (𝟭 (FDRep ℂ Z2)) funA where
  full := inferInstance
  faithful := inferInstance
  linear := ⟨inferInstance, by infer_instance⟩
  twist_eq _ := rfl
  mem := (𝟭 _).obj_mem_essImage _
  mul_comm := by
    have hcomm := funA_isEtale.isCommMonObj
    exact hcomm.mul_comm
  finrank_simple S hS := by
    change Module.finrank ℂ (S ⟶ funA) = _
    rcases @simple_iso S hS with hS' | hS'
    · obtain ⟨i⟩ := hS'
      rw [(Linear.homCongr ℂ (i ≪≫ lineOneIso) (Iso.refl _)).finrank_eq, funInvEquiv.finrank_eq,
        Module.finrank_self, (FDRep.isoToLinearEquiv i).finrank_eq]
      exact (Module.finrank_self ℂ).symm
    · obtain ⟨i⟩ := hS'
      rw [(Linear.homCongr ℂ i (Iso.refl _)).finrank_eq, funFermionEquiv.finrank_eq,
        Module.finrank_self, (FDRep.isoToLinearEquiv i).finrank_eq]
      exact (Module.finrank_self ℂ).symm
  separable :=
    let ⟨δ, hsec, hleft, hright⟩ := funA_isEtale.exists_section
    ⟨δ, hsec, hleft.symm, hright.symm⟩

/-- Restriction along `ℤ/2 → 1`, which embeds `Rep(1)` in `Rep(ℤ/2)` as the trivial
representations. -/
def trivIncl :
    FDRep ℂ PUnit.{1} ⥤ FDRep ℂ Z2 :=
  Action.res (FGModuleCat ℂ) (1 : Z2 →* PUnit.{1})

instance trivInclMonoidal :
    trivIncl.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) fun _ => rfl
      μIso _ _ := Action.mkIso (Iso.refl _) fun _ => rfl
      associativity _ _ _ := tensor_ext₃ fun _ _ _ => rfl
      left_unitality _ := tensor_ext fun _ _ => rfl
      right_unitality _ := tensor_ext fun _ _ => rfl }

instance trivInclBraided :
    trivIncl.Braided :=
  { trivInclMonoidal with
    braided := fun V W => tensor_ext (M := trivIncl.obj V) (N := trivIncl.obj W)
      (Q := trivIncl.obj (W ⊗ V))
      (φ := Functor.LaxMonoidal.μ trivIncl V W ≫ trivIncl.map (β_ V W).hom)
      (ψ := (β_ (trivIncl.obj V) (trivIncl.obj W)).hom ≫ Functor.LaxMonoidal.μ trivIncl W V)
      fun _ _ => rfl }

/-- Including `Rep(1)` in `Rep(ℤ/2)` as the trivial representations, with `A = 𝟙`, does not give a
maximal Tannakian subcategory: `𝟭` with `A = Fun(ℤ/2)` has a larger image, since the fermion lies
in it. -/
theorem not_isMaximalTannakian_trivIncl : ¬ BraidedCategory.IsMaximalTannakian
    trivIncl (𝟙_ (FDRep ℂ Z2)) := by
  rintro ⟨-, hmax⟩
  obtain ⟨T, ⟨i⟩⟩ := hmax Z2 (𝟭 _) funA isFunctionAlgebra_funA
    (fun U => (𝟭 _).obj_mem_essImage _) fermion
  -- the generator fixes every vector in the image of `trivIncl`
  have hfix : ∀ t, (trivIncl.obj T).ρ gen t = t := fun t => by
    change T.ρ 1 t = t
    exact LinearMap.congr_fun (map_one T.ρ) t
  -- on the fermion it is `-1`, so the image of the basis vector equals its own negative
  have hneg := hom_ρ_apply i.inv gen (ofC (-1) (by norm_num) 1)
  rw [hfix] at hneg
  change i.inv.hom.hom.hom (fermion.ρ gen (ofC (-1) (by norm_num) 1)) = _ at hneg
  rw [fermion_ρ, map_neg] at hneg
  have hzero : i.inv.hom.hom.hom (ofC (-1) (by norm_num) 1) = 0 := by
    have hdouble : (2 : ℂ) • i.inv.hom.hom.hom (ofC (-1) (by norm_num) 1) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg.symm
    exact (smul_eq_zero.mp hdouble).resolve_left two_ne_zero
  -- but `i.inv` is injective
  have hback := congrArg (fun u => u.hom.hom.hom (ofC (-1) (by norm_num) 1)) i.inv_hom_id
  change i.hom.hom.hom (i.inv.hom.hom.hom (ofC (-1) _ 1)) = ofC (-1) _ 1 at hback
  rw [hzero, map_zero] at hback
  have hcoord := congrArg (toC (-1) (by norm_num)) hback
  rw [map_zero, toC_ofC] at hcoord
  exact absurd hcoord zero_ne_one

section OneSided

open MonoidalLeftAction
open MonoidalRightAction

/-- `C` as a bimodule over itself on both sides; the associator of `C` serves as the middle
associator. -/
@[instance_reducible]
def regularBimodule (D : Type*) [Category D] [MonoidalCategory D] :
    BimoduleAction D D D where
  middleAssoc x y z := α_ x y z
  middleAssoc_naturality_left f y z := by simp
  middleAssoc_naturality_mid x y y' g := by simp
  middleAssoc_naturality_right x y z z' h := by simp
  pentagon_left x x' y z := by simp
  pentagon_right x y z z' := by simp
  triangle_left y z := by simp
  triangle_right x y := by simp

attribute [local instance]
  regularBimodule

/-- The isomorphisms `c_{m,c} : m ⊗ c ≅ c ⊗ m` given by the braiding of `Rep(ℤ/2)`, assembled into
a natural isomorphism in both variables. -/
def braidingCurried : MonoidalRightAction.curriedAction (FDRep ℂ Z2)
    (FDRep ℂ Z2) ≅ MonoidalLeftAction.curriedAction (FDRep ℂ Z2)
      (FDRep ℂ Z2) :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => β_ y x)
      (fun u => BraidedCategory.braiding_naturality_left u x))
    (fun v => NatTrans.ext (funext fun y => BraidedCategory.braiding_naturality_right y v))

/-- The braiding makes the regular bimodule of `Rep(ℤ/2)` one-sided. -/
theorem isBraidedOneSided_regular : BimoduleAction.IsBraidedOneSided
    (FDRep ℂ Z2) (FDRep ℂ Z2) := by
  refine ⟨braidingCurried, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  · refine tensor_ext₃' fun _ _ _ => ?_
    exact rfl
  · refine tensor_ext₃ fun _ _ _ => ?_
    exact rfl

/-- The basis vector of the fermion line, with coordinate `1`. -/
abbrev fermionOne :
    fermion :=
  ofC (-1) (by norm_num) 1

/-- The map `f ⊗ (f ⊗ f) ⟶ f` contracting the last two factors; it gives a coordinate on
`f ⊗ (f ⊗ f)`. -/
def cubeEval : fermion ⊗ (fermion ⊗ fermion) ⟶
    fermion :=
  fermion ◁ fermionSqIso.hom ≫
    (ρ_ fermion).hom

theorem toC_cubeEval (a b c : fermion) :
    toC (-1) (by norm_num)
        (cubeEval.hom.hom.hom (a ⊗ₜ (b ⊗ₜ c))) =
      toC (-1) (by norm_num) b * toC (-1) (by norm_num) c *
        toC (-1) (by norm_num) a :=
  rfl

/-- Left whiskering takes the negative of a morphism to the negative of its whiskering. -/
theorem whiskerLeft_neg' {D : Type*} [Category D] [Preadditive D]
    [MonoidalCategory D] [MonoidalPreadditive D] (S : D) {T U : D} (t : T ⟶ U) :
    S ◁ (-t) = -(S ◁ t) :=
  eq_neg_of_add_eq_zero_left (by
    rw [← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel,
      MonoidalPreadditive.whiskerLeft_zero])

/-- The natural isomorphism with components `-c_{m,c}`, the negatives of the braidings of
`Rep(ℤ/2)`. -/
def negBraidingCurried : MonoidalRightAction.curriedAction (FDRep ℂ Z2)
    (FDRep ℂ Z2) ≅ MonoidalLeftAction.curriedAction (FDRep ℂ Z2)
      (FDRep ℂ Z2) :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents
      (fun y =>
        { hom := -(β_ y x).hom
          inv := -(β_ y x).inv
          hom_inv_id := (Preadditive.neg_comp_neg _ _).trans (β_ y x).hom_inv_id
          inv_hom_id := (Preadditive.neg_comp_neg _ _).trans (β_ y x).inv_hom_id })
      (fun u => by
        change u ▷ x ≫ (-(β_ _ x).hom) = (-(β_ _ x).hom) ≫ x ◁ u
        rw [Preadditive.neg_comp, Preadditive.comp_neg,
          BraidedCategory.braiding_naturality_left]))
    (fun v => NatTrans.ext (funext fun y => by
      change y ◁ v ≫ (-(β_ y _).hom) = (-(β_ y _).hom) ≫ v ▷ y
      rw [Preadditive.neg_comp, Preadditive.comp_neg,
        BraidedCategory.braiding_naturality_right]))

/-- The middle-associator equation of `IsBraidedOneSidedBy` holds for `φ = -c` on the regular
bimodule of `Rep(ℤ/2)`, as each side carries exactly one factor `-1`. -/
theorem negBraiding_middle (a n b : FDRep ℂ Z2) :
    (BimoduleAction.middleAssoc a n b).hom ≫
      a ⊴ₗ ((negBraidingCurried.app b).app n).hom ≫ (αₗ a b n).inv ≫
        (β_ a b).hom ⊵ₗ n ≫ (αₗ b a n).hom =
      ((negBraidingCurried.app b).app (a ⊙ₗ n)).hom := by
  change (α_ a n b).hom ≫ a ◁ (-(β_ n b).hom) ≫ (α_ a b n).inv ≫
    (β_ a b).hom ▷ n ≫ (α_ b a n).hom = -(β_ (a ⊗ n) b).hom
  -- pull the sign out on the left, then compare the braidings on pure tensors
  rw [whiskerLeft_neg', Preadditive.neg_comp]
  rw [Preadditive.comp_neg, neg_inj]
  exact tensor_ext₃ fun _ _ _ => rfl

/-- The negated braiding `φ = -c_{m,c}` is not a one-sided structure on the regular bimodule of
`Rep(ℤ/2)`. It does satisfy the middle-associator equation (`negBraiding_middle`), but in the first
equation of `IsBraidedOneSidedBy` the sign `-1` enters twice on the left and once on the right. -/
theorem not_isBraidedOneSidedBy_negBraiding : ¬ BimoduleAction.IsBraidedOneSidedBy
    (FDRep ℂ Z2) (FDRep ℂ Z2) negBraidingCurried := by
  rintro ⟨hfirst, -⟩
  -- the first equation, with all three objects the fermion
  have hfff : (α_ fermion fermion fermion).inv ≫
      (-(β_ (fermion ⊗ fermion) fermion).hom) ≫ fermion ◁ (-(β_ fermion fermion).hom) =
        (-(β_ fermion (fermion ⊗ fermion)).hom) ≫ (β_ fermion fermion).hom ▷ fermion ≫
          (α_ fermion fermion fermion).hom :=
    hfirst fermion fermion fermion
  rw [whiskerLeft_neg', Preadditive.neg_comp_neg, Preadditive.neg_comp] at hfff
  -- its coordinate at the basis vector reads `1 = -1`
  have hval := congrArg (fun u => toC (-1) (by norm_num)
    ((u ≫ cubeEval).hom.hom.hom (fermionOne ⊗ₜ (fermionOne ⊗ₜ fermionOne)))) hfff
  change toC (-1) (by norm_num)
      (cubeEval.hom.hom.hom (fermionOne ⊗ₜ (fermionOne ⊗ₜ fermionOne))) =
    toC (-1) (by norm_num)
      (cubeEval.hom.hom.hom (-(fermionOne ⊗ₜ (fermionOne ⊗ₜ fermionOne)))) at hval
  rw [map_neg, map_neg, toC_cubeEval, toC_ofC] at hval
  norm_num at hval

/-- `G = 2 + ρ(u)`, a natural automorphism of the identity functor of `Rep(ℤ/2)` acting by `3` on
even vectors and by `1` on odd ones. It fails to be monoidal, because `G_{f ⊗ f} = 3` whereas
`G_f ⊗ G_f = 1`. -/
def gauge (V : FDRep ℂ Z2) :
    V ≅ V where
  hom := (2 : ℂ) • 𝟙 V + FDRep.parity gen Fact.out V
  inv := (3⁻¹ : ℂ) • ((2 : ℂ) • 𝟙 V - FDRep.parity gen Fact.out V)
  hom_inv_id := hom_ext' fun w => by
    change (3⁻¹ : ℂ) • ((2 : ℂ) • ((2 : ℂ) • w + V.ρ gen w) -
      V.ρ gen ((2 : ℂ) • w + V.ρ gen w)) = w
    rw [map_add, map_smul, ρ_gen_gen]
    module
  inv_hom_id := hom_ext' fun w => by
    change (2 : ℂ) • ((3⁻¹ : ℂ) • ((2 : ℂ) • w - V.ρ gen w)) +
      V.ρ gen ((3⁻¹ : ℂ) • ((2 : ℂ) • w - V.ρ gen w)) = w
    rw [map_smul, map_sub]
    rw [map_smul, ρ_gen_gen]
    module

theorem gauge_hom_apply (V : FDRep ℂ Z2) (w : V) :
    (gauge V).hom.hom.hom w = (2 : ℂ) • w + V.ρ gen w :=
  rfl

theorem gauge_inv_apply (V : FDRep ℂ Z2) (w : V) :
    (gauge V).inv.hom.hom.hom w = (3⁻¹ : ℂ) • ((2 : ℂ) • w - V.ρ gen w) :=
  rfl

@[reassoc]
theorem gauge_hom_naturality {V W : FDRep ℂ Z2} (φ : V ⟶ W) :
    φ ≫ (gauge W).hom = (gauge V).hom ≫ φ := by
  refine hom_ext' fun v => ?_
  simp only [hom_comp_apply, gauge_hom_apply, hom_ρ_apply, map_add, map_smul]

@[reassoc]
theorem gauge_inv_naturality {V W : FDRep ℂ Z2} (φ : V ⟶ W) :
    φ ≫ (gauge W).inv = (gauge V).inv ≫ φ := by
  refine hom_ext' fun v => ?_
  simp only [hom_comp_apply, gauge_inv_apply, hom_ρ_apply, map_sub, map_smul]

/-- The braiding of `Rep(ℤ/2)` twisted by the gauge `G`, that is
`φ_c(m) = (G_m⁻¹ ▷ c) ≫ c_{m,c} ≫ G_{c ⊗ m}`. For homogeneous `m` and `c` this is `c_{m,c}` scaled
by `g(|m| + |c|) / g(|m|)`, where `g(0) = 3` and `g(1) = 1`. -/
def gaugedBraidingCurried : MonoidalRightAction.curriedAction (FDRep ℂ Z2)
    (FDRep ℂ Z2) ≅ MonoidalLeftAction.curriedAction (FDRep ℂ Z2)
      (FDRep ℂ Z2) :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents
      (fun y => whiskerRightIso (gauge y).symm x ≪≫ β_ y x ≪≫ gauge (x ⊗ y))
      (fun u => by
        change u ▷ x ≫ (gauge _).inv ▷ x ≫ (β_ _ x).hom ≫ (gauge _).hom =
          ((gauge _).inv ▷ x ≫ (β_ _ x).hom ≫ (gauge _).hom) ≫ x ◁ u
        rw [← comp_whiskerRight_assoc, gauge_inv_naturality]
        rw [comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left_assoc]
        rw [gauge_hom_naturality]
        simp only [Category.assoc]))
    (fun v => NatTrans.ext (funext fun y => by
      change y ◁ v ≫ (gauge y).inv ▷ _ ≫ (β_ y _).hom ≫ (gauge _).hom =
        ((gauge y).inv ▷ _ ≫ (β_ y _).hom ≫ (gauge _).hom) ≫ v ▷ y
      rw [whisker_exchange_assoc]
      rw [BraidedCategory.braiding_naturality_right_assoc, gauge_hom_naturality]
      simp only [Category.assoc]))

/-- The first equation of `IsBraidedOneSidedBy` holds for the gauged braiding on the regular
bimodule of `Rep(ℤ/2)`: the scalar `g(a + b) / g(a)` is a coboundary, and the gauge factors
cancel. -/
theorem gaugedBraiding_first (n a b : FDRep ℂ Z2) :
    (αᵣ n a b).hom ≫
      ((gaugedBraidingCurried.app b).app (n ⊙ᵣ a)).hom ≫
        b ⊴ₗ ((gaugedBraidingCurried.app a).app n).hom =
      ((gaugedBraidingCurried.app (a ⊗ b)).app n).hom ≫
        (β_ a b).hom ⊵ₗ n ≫ (αₗ b a n).hom := by
  change (α_ n a b).inv ≫
      ((gauge (n ⊗ a)).inv ▷ b ≫ (β_ (n ⊗ a) b).hom ≫ (gauge (b ⊗ (n ⊗ a))).hom) ≫
        b ◁ ((gauge n).inv ▷ a ≫ (β_ n a).hom ≫ (gauge (a ⊗ n)).hom) =
    ((gauge n).inv ▷ (a ⊗ b) ≫ (β_ n (a ⊗ b)).hom ≫ (gauge ((a ⊗ b) ⊗ n)).hom) ≫
      (β_ a b).hom ▷ n ≫ (α_ b a n).hom
  -- move the outer gauge to the far right of both sides and strip it off
  simp only [← gauge_hom_naturality, Category.assoc]
  simp only [← Category.assoc]
  congr 1
  -- the two inner gauges on the left are mutually inverse
  simp only [Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
    ← whiskerLeft_comp, ← gauge_inv_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]
  refine tensor_ext₃' fun _ _ _ => ?_
  exact rfl

theorem gauge_inv_fermion : (gauge fermion).inv = 𝟙 _ := by
  refine hom_ext' fun v => ?_
  rw [gauge_inv_apply, fermion_ρ]
  change _ = v
  module

theorem gauge_hom_fermion_sq : (gauge (fermion ⊗ fermion)).hom = (3 : ℂ) • 𝟙 _ := by
  refine tensor_ext fun v w => ?_
  rw [gauge_hom_apply, tensor_ρ_tmul]
  rw [fermion_ρ, fermion_ρ]
  rw [neg_tmul, tmul_neg, neg_neg]
  change _ = (3 : ℂ) • (v ⊗ₜ w)
  module

theorem gauge_inv_fermion_sq : (gauge (fermion ⊗ fermion)).inv = (3⁻¹ : ℂ) • 𝟙 _ := by
  refine tensor_ext fun v w => ?_
  rw [gauge_inv_apply, tensor_ρ_tmul]
  rw [fermion_ρ, fermion_ρ]
  rw [neg_tmul, tmul_neg, neg_neg]
  change _ = (3⁻¹ : ℂ) • (v ⊗ₜ w)
  module

theorem gauge_hom_fermion_cube : (gauge (fermion ⊗ (fermion ⊗ fermion))).hom = 𝟙 _ := by
  refine tensor_ext₃' fun u v w => ?_
  rw [gauge_hom_apply, tensor_ρ_tmul, tensor_ρ_tmul]
  rw [fermion_ρ, fermion_ρ, fermion_ρ]
  simp only [tmul_neg, neg_tmul, neg_neg]
  change _ = u ⊗ₜ (v ⊗ₜ w)
  module

/-- The gauged braiding on the regular bimodule of `Rep(ℤ/2)` is not a one-sided structure. The
first equation does hold (`gaugedBraiding_first`), but the middle-associator equation breaks down
at `c = m = d = f`: there its left side equals `3 c` and its right side `3⁻¹ c`. -/
theorem not_isBraidedOneSidedBy_gaugedBraiding : ¬ BimoduleAction.IsBraidedOneSidedBy
    (FDRep ℂ Z2) (FDRep ℂ Z2) gaugedBraidingCurried := by
  rintro ⟨-, hmiddle⟩
  -- the middle equation, with all three objects the fermion
  have hfff : (α_ fermion fermion fermion).hom ≫
      fermion ◁ ((gauge fermion).inv ▷ fermion ≫ (β_ fermion fermion).hom ≫
        (gauge (fermion ⊗ fermion)).hom) ≫ (α_ fermion fermion fermion).inv ≫
          (β_ fermion fermion).hom ▷ fermion ≫ (α_ fermion fermion fermion).hom =
      (gauge (fermion ⊗ fermion)).inv ▷ fermion ≫ (β_ (fermion ⊗ fermion) fermion).hom ≫
        (gauge (fermion ⊗ (fermion ⊗ fermion))).hom :=
    hmiddle fermion fermion fermion
  -- insert the known values of the gauge and collect the scalars
  rw [gauge_inv_fermion, gauge_hom_fermion_sq] at hfff
  rw [gauge_inv_fermion_sq, gauge_hom_fermion_cube] at hfff
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul, Linear.smul_comp, id_whiskerRight, Category.id_comp,
    Category.comp_id] at hfff
  -- compare the coordinates of the images of `1 ⊗ 1 ⊗ 1`
  have hval := congrArg (fun u => toC (-1) (by norm_num)
    ((u ≫ cubeEval).hom.hom.hom ((fermionOne ⊗ₜ fermionOne) ⊗ₜ fermionOne))) hfff
  change toC (-1) (by norm_num)
      (cubeEval.hom.hom.hom ((3 : ℂ) • (fermionOne ⊗ₜ (fermionOne ⊗ₜ fermionOne)))) =
    toC (-1) (by norm_num)
      (cubeEval.hom.hom.hom ((3⁻¹ : ℂ) • (fermionOne ⊗ₜ (fermionOne ⊗ₜ fermionOne)))) at hval
  rw [map_smul, map_smul, map_smul, map_smul, toC_cubeEval, toC_ofC] at hval
  norm_num at hval

end OneSided

open MonoidalLeftAction MonoidalRightAction
open BimoduleAction ZeroObject

/-- The category with a single object and a single morphism, i.e. the zero category. -/
def Pt : Type := PUnit

/-- The only object of the zero category `Pt`. -/
def pt : Pt := PUnit.unit

instance : Category.{0} Pt where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance : Preadditive Pt where
  homGroup := fun _ _ => inferInstanceAs (AddCommGroup PUnit)
  add_comp := by intros; rfl
  comp_add := by intros; rfl

instance : Linear ℚ Pt where
  homModule := fun _ _ => inferInstanceAs (Module ℚ PUnit)
  smul_comp := by intros; rfl
  comp_smul := by intros; rfl

instance :
    MonoidalCategory Pt where
  tensorObj _ _ := PUnit.unit
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorUnit := PUnit.unit
  associator _ _ _ := Iso.mk PUnit.unit PUnit.unit rfl rfl
  leftUnitor _ := Iso.mk PUnit.unit PUnit.unit rfl rfl
  rightUnitor _ := Iso.mk PUnit.unit PUnit.unit rfl rfl

instance :
    MonoidalPreadditive Pt where

instance :
    MonoidalLinear ℚ Pt where

/-- All objects of `Pt` are zero objects. -/
theorem isZero_pt (X : Pt) : IsZero X where
  unique_to _ := ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩
  unique_from _ := ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩

instance :
    BimoduleAction Pt Pt Pt where
  middleAssoc _ _ _ := Iso.mk PUnit.unit PUnit.unit rfl rfl
  middleAssoc_naturality_left := by
    intros; rfl
  middleAssoc_naturality_mid := by
    intros; rfl
  middleAssoc_naturality_right := by
    intros; rfl
  pentagon_left := by intros; rfl
  pentagon_right := by intros; rfl
  triangle_left := by intros; rfl
  triangle_right := by intros; rfl

instance :
    HasFiniteBiproducts Pt where
  out _ := ⟨fun _ => HasBiproduct.mk
    { bicone :=
        { pt := pt
          π := fun _ => PUnit.unit
          ι := fun _ => PUnit.unit
          ι_π := by intros; rfl }
      isBilimit :=
        { isLimit := { lift := fun _ => PUnit.unit }
          isColimit :=
            { desc := fun _ => PUnit.unit } } }⟩

instance : IsIdempotentComplete Pt where
  idempotents_split Y _ _ := ⟨Y, PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The bicone over the empty family in `Pt` whose cone point is the given object. -/
def emptyBicone (T : Pt) :
    Bicone (Fin.elim0 : Fin 0 → Pt) where
  pt := T
  π j := j.elim0
  ι j := j.elim0
  ι_π j := j.elim0

/-- Each object of `Pt` is a direct sum of no simple objects, hence semisimple. -/
theorem isSemisimpleObject_pt (X : Pt) : IsSemisimpleObject X := by
  refine ⟨0, Fin.elim0, emptyBicone X, fun j => j.elim0, ⟨?_⟩, ⟨Iso.refl _⟩⟩
  exact
    { isLimit := { lift := fun _ => PUnit.unit }
      isColimit := { desc := fun _ => PUnit.unit } }

instance :
    IsSemisimpleBimoduleCategory ℚ Pt Pt Pt where
  isSemisimpleLeftModuleCategory :=
    { comp_ne_zero := fun hne _ => absurd rfl hne
      isSemisimpleObject := isSemisimpleObject_pt
      add_actionHomLeft := by
        intros; rfl
      smul_actionHomLeft := by
        intros; rfl
      actionHomRight_add := by
        intros; rfl
      actionHomRight_smul := by
        intros; rfl }
  isSemisimpleRightModuleCategory :=
    { comp_ne_zero := fun hne _ => absurd rfl hne
      isSemisimpleObject := isSemisimpleObject_pt
      add_actionHomLeft := by
        intros; rfl
      smul_actionHomLeft := by
        intros; rfl
      actionHomRight_add := by
        intros; rfl
      actionHomRight_smul := by
        intros; rfl }

/-- The constant functor `Pt × Pt → Pt`, with its `Pt`-balancing. -/
def ptBalanced :
    BalancedFunctor ℚ Pt Pt Pt Pt where
  functor := (Functor.const Pt).obj <| (Functor.const Pt).obj pt
  additive := ⟨by intros; rfl⟩
  linear := ⟨by intros; rfl⟩
  additive_obj _ := ⟨by intros; rfl⟩
  linear_obj _ := ⟨by intros; rfl⟩
  balancing _ _ _ := Iso.mk PUnit.unit PUnit.unit rfl rfl
  naturality_left := by intros; rfl
  naturality_mid := by intros; rfl
  naturality_right := by intros; rfl
  balancing_assoc := by intros; rfl
  balancing_unit := by intros; rfl

/-- The left `Pt`-linear structure carried by any endofunctor of `Pt`. -/
abbrev ptLeftLinear (H : Pt ⥤ Pt) :
    H.LeftLinear Pt where
  μₗ _ _ := PUnit.unit
  δₗ _ _ := PUnit.unit
  μₗ_naturality_left := by
    intros; rfl
  μₗ_naturality_right := by
    intros; rfl
  μₗ_associativity := by intros; rfl
  μₗ_unitality := by intros; rfl
  δₗ_naturality_left := by
    intros; rfl
  δₗ_naturality_right := by
    intros; rfl
  δₗ_associativity := by intros; rfl
  δₗ_unitality_inv := by intros; rfl
  μₗ_comp_δₗ := by intros; rfl
  δₗ_comp_μₗ := by intros; rfl

/-- The right `Pt`-linear structure carried by any endofunctor of `Pt`. -/
abbrev ptRightLinear (H : Pt ⥤ Pt) :
    H.RightLinear Pt where
  μᵣ _ _ := PUnit.unit
  δᵣ _ _ := PUnit.unit
  μᵣ_naturality_left := by
    intros; rfl
  μᵣ_naturality_right := by
    intros; rfl
  μᵣ_associativity := by intros; rfl
  μᵣ_unitality := by intros; rfl
  δᵣ_naturality_left := by
    intros; rfl
  δᵣ_naturality_right := by
    intros; rfl
  δᵣ_associativity := by intros; rfl
  δᵣ_unitality_inv := by intros; rfl
  μᵣ_comp_δᵣ := by intros; rfl
  δᵣ_comp_μᵣ := by intros; rfl

/-- Via `ptBalanced`, the relative tensor product `Pt ⊠_Pt Pt` is `Pt` itself. -/
def ptRelativeTensor :
    ptBalanced.BimoduleRelativeTensor Pt Pt Pt where
  leftLinear _ := ptLeftLinear _
  rightLinear _ := ptRightLinear _
  leftLinear_naturality := by
    intros; rfl
  rightLinear_naturality := by
    intros; rfl
  leftLinear_balancing := by
    intros; rfl
  rightLinear_balancing := by
    intros; rfl
  middle := by intros; rfl
  exists_factor _ _ _ _ _ _ B := by
    have := B.additive_obj pt
    have hz : IsZero ((B.functor.obj pt).obj pt) :=
      (B.functor.obj pt).map_isZero (isZero_pt pt)
    refine ⟨(Functor.const Pt).obj ((B.functor.obj pt).obj pt),
      ⟨fun {_ _ _ _} => hz.eq_of_src _ _⟩, ⟨fun {_ _} _ _ => hz.eq_of_src _ _⟩,
      NatIso.ofComponents
        (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => hz.eq_of_src _ _))
        (fun _ => NatTrans.ext (funext fun _ => hz.eq_of_src _ _)),
      fun _ _ _ => hz.eq_of_src _ _⟩
  existsUnique_hom _ _ _ _ _ _ S _ _ _ _ _ _ _ := by
    have hz : ∀ T : Pt, IsZero (S.obj T) := fun T => S.map_isZero (isZero_pt T)
    exact ⟨{ app := fun _ => 0, naturality := fun T _ _ => (hz T).eq_of_src _ _ },
      fun _ _ => (hz _).eq_of_src _ _,
      fun _ _ => NatTrans.ext (funext fun T => (hz T).eq_of_src _ _)⟩

/-- The invertible bimodule category given by the regular bimodule `Pt` over the zero category. -/
def ptPicard :
    PicardObj.{0, 0, 0, 0, 0} ℚ Pt where
  carrier := Pt
  isInvertibleBimodule :=
    ⟨Pt, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      ptBalanced, ptBalanced, inferInstance, ⟨ptRelativeTensor⟩, ⟨ptRelativeTensor⟩⟩

/-- The zero category is braided, in the only possible way. -/
instance :
    BraidedCategory Pt where
  braiding _ _ := Iso.mk PUnit.unit PUnit.unit rfl rfl
  braiding_naturality_right := by
    intros; rfl
  braiding_naturality_left := by
    intros; rfl
  hexagon_forward := by intros; rfl
  hexagon_reverse := by intros; rfl

/-- Over the braided zero category, the regular bimodule `Pt` is one-sided. -/
theorem ptPicard_isBraidedOneSided :
    BimoduleAction.IsBraidedOneSided Pt ptPicard.carrier :=
  ⟨NatIso.ofComponents
      (fun _ => NatIso.ofComponents
        (fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) (by intros; rfl))
      (by intros; rfl),
    fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩

/-- All morphisms of `Pt` are invertible. -/
theorem pt_isIso {X Y : Pt} (f : X ⟶ Y) : IsIso f where
  out := ⟨PUnit.unit, rfl, rfl⟩

/-- The object `pt` is a limit of any diagram in `Pt`. -/
theorem pt_hasLimit {S : Type*} [Category S] (H : S ⥤ Pt) : HasLimit H :=
  HasLimit.mk
    { cone :=
        { pt := pt
          π := { app := fun _ => PUnit.unit, naturality := fun _ _ _ => rfl } }
      isLimit :=
        { lift := fun _ => PUnit.unit
          fac := fun _ _ => rfl
          uniq := fun _ _ _ => rfl } }

/-- The object `pt` is a colimit of any diagram in `Pt`. -/
theorem pt_hasColimit {S : Type*} [Category S] (H : S ⥤ Pt) : HasColimit H :=
  HasColimit.mk
    { cocone :=
        { pt := pt
          ι := { app := fun _ => PUnit.unit, naturality := fun _ _ _ => rfl } }
      isColimit :=
        { desc := fun _ => PUnit.unit
          fac := fun _ _ => rfl
          uniq := fun _ _ _ => rfl } }

/-- The abelian structure of `Pt`: it has kernels and cokernels, and the comparison from coimage
to image is invertible because all morphisms are. -/
@[instance_reducible]
def ptAbelian : Abelian Pt :=
  letI : HasKernels Pt :=
    ⟨fun _ => pt_hasLimit _⟩
  letI : HasCokernels Pt :=
    ⟨fun _ => pt_hasColimit _⟩
  letI : ∀ {S T : Pt} (q : S ⟶ T),
      IsIso (Abelian.coimageImageComparison q) :=
    fun _ => pt_isIso _
  (Abelian.ofCoimageImageComparisonIsIso : Abelian Pt)

/-- The exact pairing between two arbitrary objects of `Pt`. -/
@[instance_reducible]
def ptExactPairing (S T : Pt) :
    ExactPairing S T where
  coevaluation' := PUnit.unit
  evaluation' := PUnit.unit
  coevaluation_evaluation' := rfl
  evaluation_coevaluation' := rfl

/-- The rigid structure of `Pt`, in which each object is both its left and its right dual. -/
@[instance_reducible]
def ptRigid :
    RigidCategory Pt where
  rightDual Y := { rightDual := Y, exact := ptExactPairing Y Y }
  leftDual Y := { leftDual := Y, exact := ptExactPairing Y Y }

/-- The hom-spaces of `Pt` are zero-dimensional over `ℚ`. -/
theorem pt_finrank_hom (S T : Pt) : Module.finrank ℚ (S ⟶ T) = 0 := by
  haveI : Subsingleton (S ⟶ T) := inferInstanceAs (Subsingleton PUnit)
  exact Module.finrank_zero_of_subsingleton

/-- The fusion hypothesis in complete anisotropy does not follow from the other conditions. The
zero category over `ℚ` is braided, abelian, rigid and monoidal `ℚ`-linear, and the unit of every
connected étale algebra in it is invertible, vacuously, as `dim Hom(𝟙, A) = 0` rules such algebras
out. Since `dim End(𝟙) = 0`, it is nevertheless not completely anisotropic. -/
theorem exists_not_isCompletelyAnisotropic_of_etale_trivial : ∃ (D : Type)
    (_ : Category.{0} D) (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : Abelian D)
    (_ : Linear ℚ D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℚ D) (_ : RigidCategory D),
    (∀ (E : D) [MonObj E], MonObj.IsEtale E → Module.finrank ℚ (𝟙_ D ⟶ E) = 1 → IsIso η[E]) ∧
      ¬ BraidedCategory.IsCompletelyAnisotropic D ℚ := by
  refine ⟨Pt, inferInstance, inferInstance, inferInstance, ptAbelian,
    inferInstance, inferInstance, inferInstance, ptRigid, ?_, ?_⟩
  · intro E _ _ hdim
    rw [pt_finrank_hom] at hdim
    exact absurd hdim zero_ne_one
  · intro hD
    have hdim := hD.1.finrank_end_tensorUnit
    rw [pt_finrank_hom] at hdim
    exact absurd hdim zero_ne_one

end WittSanity

end CategoryTheory

namespace CategoryTheory

namespace WittSanityPrep

open _root_.CategoryTheory MonoidalCategory
open Limits TensorProduct

namespace Tw

variable {G : Type} [CommGroup G]
variable {X Y Z W : FDRep ℂ G}

theorem hom_smul_apply (a : ℂ) (p : X ⟶ Y) (v : X) :
    (a • p).hom.hom.hom v = a • p.hom.hom.hom v :=
  rfl

theorem hom_add_apply (p q : X ⟶ Y) (v : X) :
    (p + q).hom.hom.hom v = p.hom.hom.hom v + q.hom.hom.hom v :=
  rfl

theorem hom_sub_apply (p q : X ⟶ Y) (v : X) :
    (p - q).hom.hom.hom v = p.hom.hom.hom v - q.hom.hom.hom v :=
  rfl

theorem hom_comp_apply (p : X ⟶ Y) (q : Y ⟶ Z) (v : X) :
    (p ≫ q).hom.hom.hom v = q.hom.hom.hom (p.hom.hom.hom v) :=
  rfl

theorem hom_id_apply (v : X) :
    (Action.Hom.hom (𝟙 X)).hom.hom v = v :=
  rfl

theorem whiskerRight_tmul (p : X ⟶ Y) (v : X) (w : Z) :
    (p ▷ Z).hom.hom.hom (v ⊗ₜ w) = p.hom.hom.hom v ⊗ₜ w :=
  rfl

theorem whiskerLeft_tmul (p : X ⟶ Y) (v : X) (w : Z) :
    (Z ◁ p).hom.hom.hom (w ⊗ₜ v) = w ⊗ₜ p.hom.hom.hom v :=
  rfl

theorem braiding_tmul (v : X) (w : Y) :
    (β_ X Y).hom.hom.hom (v ⊗ₜ w) = w ⊗ₜ v :=
  rfl

theorem associator_hom_tmul (u : X) (v : Y) (w : Z) :
    (α_ X Y Z).hom.hom.hom ((u ⊗ₜ v) ⊗ₜ w) = u ⊗ₜ (v ⊗ₜ w) :=
  rfl

theorem associator_inv_tmul (u : X) (v : Y) (w : Z) :
    (α_ X Y Z).inv.hom.hom.hom (u ⊗ₜ (v ⊗ₜ w)) = (u ⊗ₜ v) ⊗ₜ w :=
  rfl

theorem hom_ρ_apply (p : X ⟶ Y) (s : G) (v : X) :
    p.hom.hom.hom (X.ρ s v) = Y.ρ s (p.hom.hom.hom v) :=
  congr($(p.comm s).hom.hom v)

theorem hom_ext' {p q : X ⟶ Y}
    (hpq : ∀ v, p.hom.hom.hom v = q.hom.hom.hom v) : p = q := by
  ext : 2
  exact LinearMap.ext hpq

theorem tensor_ext {p q : X ⊗ Y ⟶ W}
    (hpq : ∀ (v : X) (w : Y), p.hom.hom.hom (v ⊗ₜ w) = q.hom.hom.hom (v ⊗ₜ w)) :
    p = q := by
  ext : 2
  exact TensorProduct.ext' hpq

theorem tensor_ext₃ {p q : (X ⊗ Y) ⊗ Z ⟶ W}
    (hpq : ∀ (u : X) (v : Y) (w : Z),
      p.hom.hom.hom ((u ⊗ₜ v) ⊗ₜ w) = q.hom.hom.hom ((u ⊗ₜ v) ⊗ₜ w)) :
    p = q := by
  ext : 2
  exact TensorProduct.ext_threefold hpq

theorem tensor_ext₃' {p q : X ⊗ (Y ⊗ Z) ⟶ W}
    (hpq : ∀ (u : X) (v : Y) (w : Z),
      p.hom.hom.hom (u ⊗ₜ (v ⊗ₜ w)) = q.hom.hom.hom (u ⊗ₜ (v ⊗ₜ w))) :
    p = q := by
  ext : 2
  exact TensorProduct.ext_threefold' hpq

/-- Acting by a fixed group element on a representation. As `G` is commutative, this is a morphism
of representations. -/
def act (s : G) (V : FDRep ℂ G) : V ⟶ V where
  hom := Action.ρ V s
  comm t := by
    change Action.ρ V s * Action.ρ V t = Action.ρ V t * Action.ρ V s
    exact ((Commute.all s t).map (Action.ρ V)).eq

/-- The endomorphism `½ (1 + ρ(s) ⊗ 1 + 1 ⊗ ρ(t) - ρ(s) ⊗ ρ(t))` of `A ⊗ B`. On a tensor `a ⊗ b`
of vectors homogeneous for the parities of `s` and `t` it is the sign `(-1)^{|a|_s |b|_t}`. -/
def twist (s t : G) (A B : FDRep ℂ G) :
    A ⊗ B ⟶ A ⊗ B :=
  (2 : ℂ)⁻¹ •
    (𝟙 (A ⊗ B) + act s A ▷ B + A ◁ act t B - act s A ▷ B ≫ A ◁ act t B)

theorem twist_tmul (s t : G) (a : X) (b : Y) :
    (twist s t X Y).hom.hom.hom (a ⊗ₜ b) =
      (2 : ℂ)⁻¹ • (a ⊗ₜ b + X.ρ s a ⊗ₜ b + a ⊗ₜ Y.ρ t b - X.ρ s a ⊗ₜ Y.ρ t b) :=
  rfl

/-- The twisted braiding: apply `twist`, then exchange the factors. -/
def braid (s t : G) (A B : FDRep ℂ G) :
    A ⊗ B ⟶ B ⊗ A :=
  twist s t A B ≫ (β_ A B).hom

/-- The inverse of the twisted braiding: exchange the factors, then apply `twist`. -/
def braidInv (s t : G) (A B : FDRep ℂ G) :
    B ⊗ A ⟶ A ⊗ B :=
  (β_ B A).hom ≫ twist s t A B

theorem braid_tmul (s t : G) (a : X) (b : Y) :
    (braid s t X Y).hom.hom.hom (a ⊗ₜ b) =
      (2 : ℂ)⁻¹ • (b ⊗ₜ a + b ⊗ₜ X.ρ s a + Y.ρ t b ⊗ₜ a - Y.ρ t b ⊗ₜ X.ρ s a) := by
  change (β_ X Y).hom.hom.hom
    ((twist s t X Y).hom.hom.hom (a ⊗ₜ b)) = _
  rw [twist_tmul]
  simp only [braiding_tmul, map_sub, map_add, map_smul]

theorem braidInv_tmul (s t : G) (a : X) (b : Y) :
    (braidInv s t X Y).hom.hom.hom (b ⊗ₜ a) =
      (2 : ℂ)⁻¹ • (a ⊗ₜ b + X.ρ s a ⊗ₜ b + a ⊗ₜ Y.ρ t b - X.ρ s a ⊗ₜ Y.ρ t b) :=
  rfl

end Tw

/-- A copy of `FDRep ℂ G` that will carry the braiding `c(x ⊗ y) = (-1)^{|x|_s |y|_t} y ⊗ x`
attached to two central involutions `s` and `t`. -/
@[nolint unusedArguments]
def Tw (G : Type) [CommGroup G] (_s _t : G) :
    Type 1 :=
  FDRep ℂ G

namespace Tw

variable {G : Type} [CommGroup G]
variable {u v : G}

instance : LargeCategory (Tw G u v) :=
  inferInstanceAs (LargeCategory (FDRep ℂ G))

instance : Preadditive (Tw G u v) :=
  inferInstanceAs (Preadditive (FDRep ℂ G))

instance : Linear ℂ (Tw G u v) :=
  inferInstanceAs (Linear ℂ (FDRep ℂ G))

instance : MonoidalCategory (Tw G u v) :=
  inferInstanceAs (MonoidalCategory (FDRep ℂ G))

instance : Abelian (Tw G u v) :=
  inferInstanceAs (Abelian (FDRep ℂ G))

instance : MonoidalPreadditive (Tw G u v) :=
  inferInstanceAs (MonoidalPreadditive (FDRep ℂ G))

instance : MonoidalLinear ℂ (Tw G u v) :=
  inferInstanceAs (MonoidalLinear ℂ (FDRep ℂ G))

/-- Rigidity of `FDRep ℂ G`: the symmetric braiding turns right duals into left duals. -/
@[instance_reducible]
def fdrepRigid :
    RigidCategory (FDRep ℂ G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

instance : RigidCategory (Tw G u v) :=
  fdrepRigid

variable [husq : Fact (u ^ 2 = 1)]
variable [hvsq : Fact (v ^ 2 = 1)]

theorem ρ_ρ {g : G} (hsq : g ^ 2 = 1) (V : FDRep ℂ G) (w : V) :
    V.ρ g (V.ρ g w) = w :=
  calc V.ρ g (V.ρ g w) = V.ρ (g ^ 2) w := by rw [pow_two, map_mul, Module.End.mul_apply]
    _ = w := by rw [hsq, map_one, Module.End.one_apply]

theorem tensor_ρ_tmul {X Y : FDRep ℂ G} (s : G) (a : X) (b : Y) :
    (X ⊗ Y).ρ s (a ⊗ₜ b) = X.ρ s a ⊗ₜ Y.ρ s b :=
  rfl

variable (u v) in
theorem braid_braidInv (A B : FDRep ℂ G) :
    braid u v A B ≫ braidInv u v A B = 𝟙 (A ⊗ B) := by
  apply tensor_ext
  intro a b
  rw [hom_comp_apply, braid_tmul]
  simp only [map_smul, map_sub, map_add, braidInv_tmul, hom_id_apply, ρ_ρ husq.out, ρ_ρ hvsq.out]
  match_scalars <;> ring

variable (u v) in
theorem braidInv_braid (A B : FDRep ℂ G) :
    braidInv u v A B ≫ braid u v A B = 𝟙 (B ⊗ A) := by
  apply tensor_ext
  intro b a
  rw [hom_comp_apply, braidInv_tmul]
  simp only [map_smul, map_sub, map_add, braid_tmul, hom_id_apply, ρ_ρ husq.out, ρ_ρ hvsq.out]
  match_scalars <;> ring

omit husq hvsq in
variable (u v) in
theorem braid_nat_right (A : FDRep ℂ G) {Y Z : FDRep ℂ G} (p : Y ⟶ Z) :
    A ◁ p ≫ braid u v A Z = braid u v A Y ≫ p ▷ A := by
  apply tensor_ext
  intro a b
  simp only [hom_comp_apply, whiskerLeft_tmul, whiskerRight_tmul, braid_tmul, hom_ρ_apply,
    map_smul, map_sub, map_add]

omit husq hvsq in
variable (u v) in
theorem braid_nat_left {X Y : FDRep ℂ G} (p : X ⟶ Y) (A : FDRep ℂ G) :
    p ▷ A ≫ braid u v Y A = braid u v X A ≫ A ◁ p := by
  apply tensor_ext
  intro a b
  simp only [hom_comp_apply, whiskerLeft_tmul, whiskerRight_tmul, braid_tmul, hom_ρ_apply,
    map_smul, map_sub, map_add]

omit hvsq in
variable (u v) in
theorem braid_hex_fwd (A B D : FDRep ℂ G) :
    (α_ A B D).hom ≫ braid u v A (B ⊗ D) ≫ (α_ B D A).hom =
      braid u v A B ▷ D ≫ (α_ B A D).hom ≫ B ◁ braid u v A D := by
  have hleft : ∀ (b : B) (a : A) (d : D), (B ◁ braid u v A D).hom.hom.hom
      (b ⊗ₜ (a ⊗ₜ d)) = b ⊗ₜ (braid u v A D).hom.hom.hom (a ⊗ₜ d) := fun _ _ _ => rfl
  apply tensor_ext₃
  intro a b d
  rw [hom_comp_apply, hom_comp_apply, associator_hom_tmul, braid_tmul]
  rw [hom_comp_apply, hom_comp_apply, whiskerRight_tmul, braid_tmul]
  simp only [tensor_ρ_tmul, map_add, map_sub, map_smul, associator_hom_tmul, hleft, add_tmul,
    sub_tmul, ← smul_tmul', braid_tmul, tmul_add, tmul_sub, tmul_smul, ρ_ρ husq.out]
  match_scalars <;> ring

omit husq in
variable (u v) in
theorem braid_hex_rev (A B D : FDRep ℂ G) :
    (α_ A B D).inv ≫ braid u v (A ⊗ B) D ≫ (α_ D A B).inv =
      A ◁ braid u v B D ≫ (α_ A D B).inv ≫ braid u v A D ▷ B := by
  have hleft : ∀ (a : A) (b : B) (d : D), (A ◁ braid u v B D).hom.hom.hom
      (a ⊗ₜ (b ⊗ₜ d)) = a ⊗ₜ (braid u v B D).hom.hom.hom (b ⊗ₜ d) := fun _ _ _ => rfl
  have hright : ∀ (a : A) (d : D) (b : B), (braid u v A D ▷ B).hom.hom.hom
      ((a ⊗ₜ d) ⊗ₜ b) = (braid u v A D).hom.hom.hom (a ⊗ₜ d) ⊗ₜ b := fun _ _ _ => rfl
  apply tensor_ext₃'
  intro a b d
  rw [hom_comp_apply, hom_comp_apply, associator_inv_tmul, braid_tmul]
  rw [hom_comp_apply, hom_comp_apply, hleft, braid_tmul]
  simp only [tensor_ρ_tmul, map_add, map_sub, map_smul, associator_inv_tmul, hright, add_tmul,
    sub_tmul, ← smul_tmul', braid_tmul, tmul_add, tmul_sub, tmul_smul, ρ_ρ hvsq.out]
  match_scalars <;> ring

instance :
    BraidedCategory (Tw G u v) where
  braiding A B :=
    { hom := braid u v A B
      inv := braidInv u v A B
      hom_inv_id := braid_braidInv u v A B
      inv_hom_id := braidInv_braid u v A B }
  braiding_naturality_right A _ _ φ := braid_nat_right u v A φ
  braiding_naturality_left φ A := braid_nat_left u v φ A
  hexagon_forward A B D := braid_hex_fwd u v A B D
  hexagon_reverse A B D := braid_hex_rev u v A B D

theorem braiding_hom_tmul {X Y : FDRep ℂ G} (a : X) (b : Y) :
    (β_ (show Tw G u v from X)
        (show Tw G u v from Y)).hom.hom.hom.hom (a ⊗ₜ b) =
      (2 : ℂ)⁻¹ • (b ⊗ₜ a + b ⊗ₜ X.ρ u a + Y.ρ v b ⊗ₜ a - Y.ρ v b ⊗ₜ X.ρ u a) :=
  braid_tmul u v a b

end Tw

namespace Rep

attribute [local instance]
  Abelian.hasFiniteBiproducts

variable {G : Type} [CommGroup G]

open Tw

/-- The representation of `G` on `ℂ` in which `a` is multiplication by `ξ a`. -/
def lineRep (ξ : G →* ℂ) :
    Representation ℂ G ℂ where
  toFun a := ξ a • LinearMap.id
  map_one' := by
    rw [map_one, one_smul]
    rfl
  map_mul' a b := by
    ext
    simp [mul_comm, Module.End.mul_apply]

/-- The character `ξ` as a one-dimensional object of `FDRep ℂ G`. -/
def line (ξ : G →* ℂ) :
    FDRep ℂ G :=
  FDRep.of (lineRep ξ)

/-- Read a vector of a line as a complex number. -/
def toC (ξ : G →* ℂ) :
    line ξ →ₗ[ℂ] ℂ :=
  LinearMap.id

/-- Read a complex number as a vector of a line. -/
def ofC (ξ : G →* ℂ) :
    ℂ →ₗ[ℂ] line ξ :=
  LinearMap.id

@[simp]
theorem toC_ofC (ξ : G →* ℂ) (a : ℂ) :
    toC ξ (ofC ξ a) = a :=
  rfl

@[simp]
theorem ofC_toC (ξ : G →* ℂ) (w : line ξ) :
    ofC ξ (toC ξ w) = w :=
  rfl

theorem line_ρ (ξ : G →* ℂ) (a : G) (w : line ξ) :
    toC ξ ((line ξ).ρ a w) = ξ a * toC ξ w :=
  rfl

theorem line_ρ' (ξ : G →* ℂ) (a : G) (w : line ξ) :
    (line ξ).ρ a w = ξ a • w :=
  rfl

theorem eq_smul_ofC_one (ξ : G →* ℂ) (w : line ξ) :
    w = toC ξ w • ofC ξ 1 := by
  have hw : ofC ξ (toC ξ w • (1 : ℂ)) = toC ξ w • ofC ξ 1 := map_smul _ _ _
  rw [← hw, smul_eq_mul, mul_one, ofC_toC]

/-- The morphism of representations given by an equivariant linear map. -/
def mkHom {S X : FDRep ℂ G} (f : S →ₗ[ℂ] X)
    (hf : ∀ a w, f (S.ρ a w) = X.ρ a (f w)) :
    S ⟶ X where
  hom := FGModuleCat.ofHom f
  comm a := by
    ext t
    exact hf a t

theorem mkHom_apply {S X : FDRep ℂ G} (f : S →ₗ[ℂ] X) (hf) (w : S) :
    (mkHom f hf).hom.hom.hom w = f w :=
  rfl

/-- Endomorphisms of a line are scalars. -/
def lineEndEquiv (ξ : G →* ℂ) :
    (line ξ ⟶ line ξ) ≃ₗ[ℂ] ℂ where
  toFun φ := toC ξ (φ.hom.hom.hom (ofC ξ 1))
  map_add' φ ψ := by
    change toC ξ (φ.hom.hom.hom _ + ψ.hom.hom.hom _) = _
    exact map_add (toC ξ) _ _
  map_smul' z φ := by
    change toC ξ (z • φ.hom.hom.hom _) = _
    rw [map_smul]
    rfl
  invFun z := mkHom (z • LinearMap.id) (fun a w => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    rw [LinearMap.id_apply, LinearMap.id_apply, map_smul])
  left_inv φ := hom_ext' fun w => by
    change toC ξ (φ.hom.hom.hom (ofC ξ 1)) • w = φ.hom.hom.hom w
    conv_rhs => rw [eq_smul_ofC_one ξ w, map_smul]
    conv_lhs => rw [eq_smul_ofC_one ξ w, smul_smul]
    conv_rhs => rw [eq_smul_ofC_one ξ (φ.hom.hom.hom (ofC ξ 1)), smul_smul]
    rw [mul_comm]
  right_inv z := by
    change toC ξ (z • ofC ξ 1) = z
    rw [map_smul, toC_ofC, smul_eq_mul]
    exact mul_one z

theorem ρ_mul_apply (V : FDRep ℂ G) (a b : G) (w : V) :
    V.ρ a (V.ρ b w) = V.ρ (a * b) w := by
  rw [← Module.End.mul_apply, ← map_mul]

variable [Fintype G]
variable [DecidableEq G]

instance : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩

/-- Lines are simple objects, their endomorphism spaces being one-dimensional. -/
instance line_simple (ξ : G →* ℂ) :
    Simple (line ξ) :=
  (FDRep.simple_iff_end_is_rank_one _).mpr <|
    (lineEndEquiv ξ).finrank_eq.trans (Module.finrank_self ℂ)

/-- If the character `ξ` is trivial, then its line is isomorphic to the tensor unit. -/
def lineTrivIso (ξ : G →* ℂ) (hξ : ∀ a, ξ a = 1) :
    line ξ ≅ 𝟙_ (FDRep ℂ G) where
  hom := mkHom (toC ξ) (fun a w => by
    change toC ξ ((line ξ).ρ a w) = toC ξ w
    rw [line_ρ, hξ a, one_mul])
  inv := mkHom (ofC ξ) (fun a w => by
    change ofC ξ w = (line ξ).ρ a (ofC ξ w)
    rw [line_ρ', hξ a, one_smul])
  hom_inv_id := by
    exact hom_ext' fun _ => rfl
  inv_hom_id := by
    exact hom_ext' fun _ => rfl

/-- An eigenvector `w` of character `ξ` gives a morphism from the line of `ξ`, onto the span
of `w`. -/
def eigIncl {X : FDRep ℂ G} (ξ : G →* ℂ) (w : X)
    (hw : ∀ a, X.ρ a w = ξ a • w) :
    line ξ ⟶ X :=
  mkHom (LinearMap.toSpanSingleton ℂ X w ∘ₗ toC ξ) (fun a s => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, line_ρ]
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply]
    rw [map_smul, hw, smul_smul, mul_comm])

/-- A functional `f` that transforms by the character `ξ` gives a morphism to the line of `ξ`. -/
def eigProj {X : FDRep ℂ G} (ξ : G →* ℂ) (f : X →ₗ[ℂ] ℂ)
    (hf : ∀ a w, f (X.ρ a w) = ξ a * f w) :
    X ⟶ line ξ :=
  mkHom (ofC ξ ∘ₗ f) (fun a s => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rw [hf, line_ρ', ← smul_eq_mul, map_smul])

/-- The averaging operator `|G|⁻¹ ∑ ξ(a⁻¹) ρ(a)`, which projects `V` to its `ξ`-isotypic part. -/
def proj (ξ : G →* ℂ) (V : FDRep ℂ G) :
    V →ₗ[ℂ] V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ a, ξ a⁻¹ • V.ρ a

theorem proj_apply (ξ : G →* ℂ) (V : FDRep ℂ G) (w : V) :
    proj ξ V w = (Fintype.card G : ℂ)⁻¹ • ∑ a, ξ a⁻¹ • V.ρ a w := by
  simp [LinearMap.sum_apply, proj]

theorem ρ_proj (ξ : G →* ℂ) (V : FDRep ℂ G) (b : G) (w : V) :
    V.ρ b (proj ξ V w) = ξ b • proj ξ V w := by
  -- Reindex the average by left translation by `b`.
  have shift : ∑ a, ξ a⁻¹ • V.ρ (b * a) w = ξ b • ∑ a, ξ a⁻¹ • V.ρ a w := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft b) (fun a => ξ a⁻¹ • V.ρ (b * a) w)
      (fun a => ξ b • ξ a⁻¹ • V.ρ a w) (fun a => ?_)
    simp only [smul_smul, mul_inv_rev, map_mul, Equiv.coe_mulLeft]
    congr 1
    rw [mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [proj_apply, map_smul, map_sum]
  simp only [map_smul, ρ_mul_apply]
  rw [shift, smul_comm]

theorem proj_ρ (ξ : G →* ℂ) (V : FDRep ℂ G) (b : G) (w : V) :
    proj ξ V (V.ρ b w) = ξ b • proj ξ V w := by
  rw [← ρ_proj]
  rw [proj_apply, proj_apply, map_smul, map_sum]
  simp only [ρ_mul_apply, map_smul, mul_comm]

theorem eig_of_mem (ξ : G →* ℂ) {X : FDRep ℂ G} {x : X}
    (hmem : x ∈ LinearMap.range (proj ξ X)) (a : G) :
    X.ρ a x = ξ a • x := by
  rcases LinearMap.mem_range.1 hmem with ⟨w, rfl⟩
  exact ρ_proj ξ X a w

variable {J : Type} [Fintype J] [DecidableEq J]
variable (χ : J → G →* ℂ)
variable (h1 : ∀ a : G,
  ∑ i, χ i a⁻¹ = if a = 1 then (Fintype.card G : ℂ) else 0)
variable (h2 : ∀ i i',
  ∑ a, χ i a⁻¹ * χ i' a = if i = i' then (Fintype.card G : ℂ) else 0)

include h2 in
theorem proj_eig (i i' : J) {X : FDRep ℂ G} (w : X)
    (hw : ∀ a, X.ρ a w = χ i' a • w) :
    proj (χ i) X w = if i = i' then w else 0 := by
  have card_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [proj_apply]
  simp only [hw, smul_smul, ← Finset.sum_smul, h2]
  split_ifs <;> simp [card_ne]

include h1 in
theorem sum_proj (V : FDRep ℂ G) (w : V) :
    ∑ i, proj (χ i) V w = w := by
  have card_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [← Finset.smul_sum, proj_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  simp only [h1, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, map_one, Module.End.one_apply, smul_smul]
  rw [inv_mul_cancel₀ card_ne, one_smul]

section Decomp

variable (X : FDRep ℂ G)

/-- Labels for the lines in `X`: a character together with the number of a basis vector of its
isotypic part. -/
abbrev Idx :=
  Σ i : J, Fin (Module.finrank ℂ (LinearMap.range (proj (χ i) X)))

/-- A basis of the `χ i`-isotypic part of `X`; it consists of eigenvectors. -/
def bas (i : J) :=
  Module.finBasis ℂ (LinearMap.range (proj (χ i) X))

/-- The line that the label `q` contributes to `X`. -/
def summand (q : Idx χ X) :
    FDRep ℂ G :=
  line (χ q.1)

/-- The morphism embedding the summand labelled `q` in `X`. -/
def ιS (q : Idx χ X) :
    summand χ X q ⟶ X :=
  eigIncl (χ q.1) (bas χ X q.1 q.2)
    (eig_of_mem _ (bas χ X q.1 q.2).2)

/-- The morphism projecting `X` to the summand labelled `q`. -/
def πS (q : Idx χ X) :
    X ⟶ summand χ X q :=
  eigProj (χ q.1) ((bas χ X q.1).coord q.2 ∘ₗ (proj (χ q.1) X).rangeRestrict) (fun a s => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    exact Subtype.ext (proj_ρ _ X a s))

include h2 in
theorem rr_bas (i i' : J) (n) (z : ℂ) :
    (proj (χ i') X).rangeRestrict (z • (bas χ X i n : X)) =
      if e : i = i' then e ▸ (z • bas χ X i n) else 0 := by
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, map_smul]
  rw [proj_eig χ h2 i' i _ (eig_of_mem _ (bas χ X i n).2)]
  by_cases hi : i = i'
  · subst hi
    simp
  · simp [hi, Ne.symm hi]

include h2 in
theorem ιS_πS [DecidableEq (Idx χ X)] (q q' : Idx χ X) :
    ιS χ X q ≫ πS χ X q' =
      if e : q = q' then eqToHom (congrArg (summand χ X) e) else 0 := by
  rcases q with ⟨i, n⟩
  rcases q' with ⟨i', n'⟩
  by_cases hi : i = i'
  · subst hi
    by_cases hn : n = n'
    · subst hn
      rw [dif_pos rfl, eqToHom_refl]
      refine hom_ext' fun w => ?_
      change ofC _ ((bas χ X i).coord n
        ((proj (χ i) X).rangeRestrict (toC _ w • (bas χ X i n : X)))) = w
      rw [rr_bas χ h2, dif_pos rfl, map_smul]
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]
      rw [Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rfl
    · -- two distinct basis vectors of one isotypic part
      have hne : (⟨i, n⟩ : Idx χ X) ≠ ⟨i, n'⟩ :=
        fun e => hn (eq_of_heq (Sigma.mk.inj e).2)
      rw [dif_neg hne]
      refine hom_ext' fun w => ?_
      change ofC _ ((bas χ X i).coord n'
        ((proj (χ i) X).rangeRestrict (toC _ w • (bas χ X i n : X)))) = 0
      rw [rr_bas χ h2, dif_pos rfl, map_smul]
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]
      rw [Finsupp.single_eq_of_ne (Ne.symm hn), smul_zero, map_zero]
  · -- the projection to another isotypic part vanishes on the eigenvector
    have hne : (⟨i, n⟩ : Idx χ X) ≠ ⟨i', n'⟩ := fun e => hi (congrArg Sigma.fst e)
    rw [dif_neg hne]
    refine hom_ext' fun w => ?_
    change ofC _ ((bas χ X i').coord n'
      ((proj (χ i') X).rangeRestrict (toC _ w • (bas χ X i n : X)))) = 0
    rw [rr_bas χ h2, dif_neg hi]
    rw [map_zero, map_zero]

include h1 in
theorem total :
    ∑ q, πS χ X q ≫ ιS χ X q = 𝟙 X := by
  refine hom_ext' fun w => ?_
  have eval : ∀ (s : Finset (Idx χ X)) (φ : Idx χ X → (X ⟶ X)),
      (∑ q ∈ s, φ q).hom.hom.hom w = ∑ q ∈ s, (φ q).hom.hom.hom w := by
    classical
    intro s φ
    induction s using Finset.induction_on with
    | empty => rfl
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, hom_add_apply, ih]
  rw [eval, Fintype.sum_sigma]
  change ∑ i, ∑ n, (bas χ X i).coord n ((proj (χ i) X).rangeRestrict w) •
    (bas χ X i n : X) = w
  refine Eq.trans ?_ (sum_proj χ h1 X w)
  apply Finset.sum_congr rfl
  intro i _
  have recon := congrArg Subtype.val
    ((bas χ X i).sum_repr ((proj (χ i) X).rangeRestrict w))
  simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.codRestrict_apply] at recon
  simp_rw [Module.Basis.coord_apply]
  exact recon

include h2 in
/-- `X` together with the inclusions and projections of its lines, as a bicone. -/
def bicone :
    Bicone (summand χ X) where
  pt := X
  π := πS χ X
  ι := ιS χ X
  ι_π q q' := by convert ιS_πS χ h2 X q q'

include h1 h2 in
/-- The decomposition of a representation as a biproduct of lines. -/
def decompIso :
    X ≅ ⨁ summand χ X :=
  biproduct.uniqueUpToIso _
    (isBilimitOfTotal (bicone χ h2 X) (total χ h1 X))

end Decomp

include h1 in
/-- A simple representation is isomorphic to the line of one of the characters. -/
theorem simple_iso (V : FDRep ℂ G) [Simple V] :
    ∃ i, Nonempty (V ≅ line (χ i)) := by
  have exists_ne : ∃ w : V, w ≠ 0 := by
    by_contra! hV
    exact id_nonzero V (hom_ext' fun w => hV w)
  obtain ⟨w, hw⟩ := exists_ne
  obtain ⟨i, hi⟩ : ∃ i, proj (χ i) V w ≠ 0 := by
    by_contra! hall
    exact hw ((sum_proj χ h1 V w).symm.trans (Finset.sum_eq_zero fun i _ => hall i))
  let φ : line (χ i) ⟶ V :=
    eigIncl (χ i) (proj (χ i) V w) (fun a => ρ_proj (χ i) V a w)
  have hφ : φ ≠ 0 := by
    intro h0
    have hval := congrArg (fun ψ => ψ.hom.hom.hom (ofC (χ i) 1)) h0
    change toC (χ i) (ofC (χ i) 1) • proj (χ i) V w = 0 at hval
    rw [toC_ofC, one_smul] at hval
    exact hi hval
  have := isIso_of_hom_simple hφ
  exact ⟨i, ⟨(asIso φ).symm⟩⟩

attribute [local instance]
  fdrepRigid in
include h1 h2 in
/-- A complete orthogonal family of characters of `G` makes `FDRep ℂ G` a fusion category. -/
theorem isFusion (i₀ : J) (hi₀ : ∀ a, χ i₀ a = 1) :
    IsFusionCategory ℂ (FDRep ℂ G) where
  finiteDimensional_hom := fun _ _ => inferInstance
  exists_iso_biproduct_simple V :=
    ⟨_, summand χ V ∘ (Fintype.equivFin (Idx χ V)).symm,
      fun _ => line_simple _,
      ⟨decompIso χ h1 h2 V ≪≫
        biproduct.whiskerEquiv
          (g := summand χ V ∘ (Fintype.equivFin (Idx χ V)).symm)
          (Fintype.equivFin (Idx χ V)) (fun q => eqToIso (by simp))⟩⟩
  exists_simple_representatives :=
    ⟨_, fun m => line (χ ((Fintype.equivFin J).symm m)), fun V _ => by
      obtain ⟨i, hV⟩ := simple_iso χ h1 V
      exact ⟨Fintype.equivFin J i, by simpa using hV⟩⟩
  finrank_end_tensorUnit := by
    have hend := (lineEndEquiv (χ i₀)).finrank_eq.trans (Module.finrank_self ℂ)
    exact (Linear.homCongr ℂ (lineTrivIso _ hi₀) (lineTrivIso _ hi₀)).symm.finrank_eq.trans hend

end Rep

namespace MME

open Tw WittSanityPrep.Rep

attribute [local instance]
  Abelian.hasFiniteBiproducts

/-- The group of order two, in multiplicative notation. -/
abbrev Z2 :
    Type :=
  Multiplicative (ZMod 2)

/-- The non-trivial element of `Z2`. -/
def gen :
    Z2 :=
  Multiplicative.ofAdd 1

theorem gen_mul_gen :
    gen * gen = 1 :=
  rfl

theorem one_ne_gen :
    (1 : Z2) ≠ gen := by
  decide

theorem gen_inv :
    gen⁻¹ = gen :=
  rfl

theorem z2_cases (a : Z2) :
    a = 1 ∨ a = gen := by
  revert a
  decide

theorem sum_z2 {A : Type} [AddCommMonoid A] (f : Z2 → A) :
    ∑ a, f a = f 1 + f gen := by
  have elems : (Finset.univ : Finset Z2) = {1, gen} := by decide
  rw [elems, Finset.sum_pair one_ne_gen]

theorem card_z2 :
    Fintype.card Z2 = 2 :=
  rfl

/-- The two characters of `Z2`, indexed by `Z2`: the value `sg c a` is `-1` when both `c` and `a`
are the generator, and `1` otherwise. -/
def sg (c : Z2) :
    Z2 →* ℂ where
  toFun a := if c = gen ∧ a = gen then -1 else 1
  map_one' := by simp [one_ne_gen]
  map_mul' a b := by
    rcases z2_cases c with rfl | rfl <;> rcases z2_cases a with rfl | rfl <;>
      rcases z2_cases b with rfl | rfl <;>
      simp [one_ne_gen, one_ne_gen.symm, gen_mul_gen]

theorem sg_apply (c a : Z2) :
    sg c a = if c = gen ∧ a = gen then -1 else 1 :=
  rfl

theorem sg_h1 (a : Z2) :
    ∑ c, sg c a⁻¹ = if a = 1 then (Fintype.card Z2 : ℂ) else 0 := by
  rcases z2_cases a with rfl | rfl <;>
    simp [sum_z2, sg_apply, card_z2,
      gen_inv, one_ne_gen, one_ne_gen.symm] <;>
    norm_num

theorem sg_h2 (c d : Z2) :
    ∑ a, sg c a⁻¹ * sg d a =
      if c = d then (Fintype.card Z2 : ℂ) else 0 := by
  rcases z2_cases c with rfl | rfl <;> rcases z2_cases d with rfl | rfl <;>
    simp [sum_z2, sg_apply, card_z2,
      gen_inv, one_ne_gen, one_ne_gen.symm] <;>
    norm_num

/-- The four characters of `Z2 × Z2`, products of characters of the factors. -/
def chi (c : Z2 × Z2) :
    Z2 × Z2 →* ℂ :=
  (sg c.1).comp (MonoidHom.fst Z2 Z2) *
    (sg c.2).comp (MonoidHom.snd Z2 Z2)

theorem chi_apply (c a : Z2 × Z2) :
    chi c a = sg c.1 a.1 * sg c.2 a.2 :=
  rfl

theorem chi_h1 (a : Z2 × Z2) :
    ∑ c, chi c a⁻¹ =
      if a = 1 then (Fintype.card (Z2 × Z2) : ℂ) else 0 := by
  rcases a with ⟨a₁, a₂⟩
  rcases z2_cases a₁ with rfl | rfl <;> rcases z2_cases a₂ with rfl | rfl <;>
    simp [Fintype.sum_prod_type, sum_z2, chi_apply, sg_apply,
      card_z2, gen_inv, one_ne_gen, one_ne_gen.symm, Prod.mk_eq_one] <;>
    norm_num

theorem chi_h2 (c d : Z2 × Z2) :
    ∑ a, chi c a⁻¹ * chi d a =
      if c = d then (Fintype.card (Z2 × Z2) : ℂ) else 0 := by
  rcases c with ⟨c₁, c₂⟩
  rcases d with ⟨d₁, d₂⟩
  rcases z2_cases c₁ with rfl | rfl <;> rcases z2_cases c₂ with rfl | rfl <;>
    rcases z2_cases d₁ with rfl | rfl <;> rcases z2_cases d₂ with rfl | rfl <;>
    simp [Fintype.sum_prod_type, sum_z2, chi_apply, sg_apply,
      card_z2, gen_inv, one_ne_gen, one_ne_gen.symm] <;>
    norm_num

instance :
    Fact (gen ^ 2 = 1) :=
  ⟨rfl⟩

/-- The first involution twisting the braiding of the toric code; the second is `vT`. -/
abbrev uT :
    Z2 × Z2 :=
  (gen, 1)

/-- The second involution twisting the braiding of the toric code; the first is `uT`. -/
abbrev vT :
    Z2 × Z2 :=
  (gen, gen)

instance :
    Fact (uT ^ 2 = 1) :=
  ⟨rfl⟩

instance :
    Fact (vT ^ 2 = 1) :=
  ⟨rfl⟩

/-- Super vector spaces: representations of `ℤ/2`, braided with the Koszul sign. -/
abbrev SV :
    Type 1 :=
  Tw Z2 gen gen

/-- The category of the toric code: representations of `ℤ/2 × ℤ/2`, where degrees `a` and `c`
braid with the sign `(-1)^{a₁ (c₁ + c₂)}`. -/
abbrev TCat :
    Type 1 :=
  Tw (Z2 × Z2) uT vT

attribute [local instance]
  fdrepRigid in
instance :
    IsFusionCategory ℂ SV :=
  isFusion sg sg_h1 sg_h2 1 fun a => by
    simp [sg_apply, one_ne_gen]

attribute [local instance]
  fdrepRigid in
instance :
    IsFusionCategory ℂ TCat :=
  isFusion chi chi_h1 chi_h2 1 fun a => by
    simp [chi_apply, sg_apply, one_ne_gen]

theorem braid_symm (V W : FDRep ℂ Z2) :
    braid gen gen V W ≫ braid gen gen W V = 𝟙 (V ⊗ W) := by
  refine tensor_ext fun x y => ?_
  rw [hom_comp_apply, braid_tmul]
  simp only [map_add, map_sub, map_smul, braid_tmul,
    ρ_ρ (rfl : gen ^ 2 = 1), hom_id_apply]
  match_scalars <;> ring

/-- The product of coordinates, as a linear map `line ξ ⊗ line ξ' → ℂ`. -/
def mulC (ξ ξ' : Z2 × Z2 →* ℂ) :
    (line ξ ⊗ line ξ' : FDRep ℂ (Z2 × Z2)) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    ((LinearMap.mul ℂ ℂ).compl₁₂ (toC ξ) (toC ξ'))

theorem mulC_tmul (ξ ξ' : Z2 × Z2 →* ℂ) (x : line ξ) (y : line ξ') :
    mulC ξ ξ' (x ⊗ₜ y) = toC ξ x * toC ξ' y :=
  rfl

theorem monodromy_line (ξ ξ' : Z2 × Z2 →* ℂ) :
    mulC ξ ξ'
        ((braid uT vT (line ξ) (line ξ') ≫ braid uT vT (line ξ') (line ξ)).hom.hom.hom
          (ofC ξ 1 ⊗ₜ[ℂ] ofC ξ' 1)) =
      (2 : ℂ)⁻¹ * (1 + ξ uT + ξ' vT - ξ uT * ξ' vT) *
        ((2 : ℂ)⁻¹ * (1 + ξ' uT + ξ vT - ξ' uT * ξ vT)) := by
  rw [hom_comp_apply, braid_tmul]
  simp only [map_add, map_sub, map_smul, braid_tmul,
    mulC_tmul, line_ρ, toC_ofC, smul_eq_mul]
  ring

/-- If `A` has trivial double braiding with `B` in the toric code, so does any object isomorphic
to `A`. -/
theorem monodromy_iso_tc {A A' : TCat} (φ : A ≅ A') (B : TCat)
    (hAB : (β_ A B).hom ≫ (β_ B A).hom = 𝟙 _) :
    (β_ A' B).hom ≫ (β_ B A').hom = 𝟙 _ := by
  have past : φ.hom ▷ B ≫ (β_ A' B).hom = (β_ A B).hom ≫ B ◁ φ.hom :=
    BraidedCategory.braiding_naturality_left φ.hom B
  have back : B ◁ φ.hom ≫ (β_ B A').hom = (β_ B A).hom ≫ φ.hom ▷ B :=
    BraidedCategory.braiding_naturality_right B φ.hom
  refine (cancel_epi (φ.hom ▷ B)).1 ?_
  rw [← Category.assoc, past, Category.assoc, back]
  rw [← Category.assoc, hAB, Category.id_comp, Category.comp_id]

end MME

namespace MME

open Tw WittSanityPrep.Rep

attribute [local instance]
  Abelian.hasFiniteBiproducts

/-- Non-degeneracy of the toric code: its only transparent simple object is the unit, up to
isomorphism. -/
theorem tc_nondegenerate (V : TCat) (hV : Simple V)
    (hT : BraidedCategory.IsTransparent V) :
    Nonempty (V ≅ 𝟙_ TCat) := by
  obtain ⟨c, ⟨e⟩⟩ :=
    @simple_iso _ _ _ _ _ _ _ chi chi_h1 V hV
  have scalar : ∀ d,
      (2 : ℂ)⁻¹ * (1 + chi c uT + chi d vT - chi c uT * chi d vT) *
        ((2 : ℂ)⁻¹ * (1 + chi d uT + chi c vT - chi d uT * chi c vT)) = 1 := by
    intro d
    have hmono := monodromy_iso_tc e (show TCat from line (chi d)) (hT _)
    have hvec : (braid uT vT (line (chi c)) (line (chi d)) ≫
          braid uT vT (line (chi d)) (line (chi c))).hom.hom.hom
        (ofC (chi c) 1 ⊗ₜ[ℂ] ofC (chi d) 1) =
          ofC (chi c) 1 ⊗ₜ[ℂ] ofC (chi d) 1 :=
      congrArg (fun φ => φ.hom.hom.hom (ofC (chi c) 1 ⊗ₜ[ℂ] ofC (chi d) 1)) hmono
    have hval := congrArg (mulC (chi c) (chi d)) hvec
    rw [monodromy_line, mulC_tmul, toC_ofC, toC_ofC, mul_one] at hval
    exact hval
  -- two lines whose characters generate the dual group suffice as tests
  have s₁ := scalar (gen, 1)
  have s₂ := scalar (1, gen)
  obtain ⟨c₁, c₂⟩ := c
  obtain rfl | rfl := z2_cases c₁ <;> obtain rfl | rfl := z2_cases c₂
  · exact ⟨e ≪≫ lineTrivIso _ fun a => by simp [chi_apply, sg_apply, one_ne_gen]⟩
  all_goals
    simp [chi_apply, sg_apply, one_ne_gen, one_ne_gen.symm] at s₁ s₂
  all_goals
    revert s₁ s₂
    norm_num

/-- The fusion category underlying the toric code, bundled. -/
def toricCodeFus :
    FusionCat.{0, 0, 1} ℂ where
  carrier := TCat

/-- The toric code `Z(Vec_{ℤ/2})` as a nondegenerate braided fusion category: the representations
of `ℤ/2 × ℤ/2`, braided by the bicharacter `(-1)^{a₁ (c₁ + c₂)}`. -/
def toricCode :
    NondegenerateBraidedFusionCat.{0, 0, 1} ℂ where
  toFusionCat := toricCodeFus
  braided :=
    inferInstanceAs (BraidedCategory TCat)
  nondegenerate := tc_nondegenerate

end MME

end CategoryTheory.WittSanityPrep

namespace CategoryTheory

namespace WittSanity

/-- Instance: the toric code `Z(Vec_{ℤ/2})`, realised over `ℂ` as `Rep(ℤ/2 × ℤ/2)` braided by the
bicharacter `(-1)^{a₁ (c₁ + c₂)}`. This braided fusion category has rank four and is
non-degenerate, since each of the non-trivial simples `e`, `m`, `f` has a non-trivial double
braiding with some simple (EGNO §8.27.1, RW Def 6.3).
Catalogue: qt-def-witt-equivalence-2. -/
def toricCode_prepWitness :
    NondegenerateBraidedFusionCat.{0, 0, 1} ℂ :=
  WittSanityPrep.MME.toricCode

end WittSanity

namespace WittSanity

open TensorCat

/-- Instance (an étale algebra other than the unit): take the toric code as the complex
representations of two commuting involutions, with braiding twisted by the charge and the flux.
The functions on two points that the charge operator swaps form an étale algebra `ℂ × ℂ`. -/
theorem isEtale_chargeAlg : MonObj.IsEtale ToricRep.chargeAlg where
  isCommMonObj := inferInstance
  exists_section :=
    ⟨ToricRep.permSection (MonoidHom.fst ℤˣ ℤˣ), ToricRep.permSection_comp_mul _,
      ToricRep.whiskerLeft_permSection _, ToricRep.permSection_whiskerRight _⟩

/-- Non-instance (separable but not commutative): let the fermion's sign swap the two points
instead. In the toric code the function algebra still has the diagonal section of its
multiplication, a map of bimodules, yet it is not étale, because the fermion braids with itself
by minus the exchange of factors. This rules out a definition that omits commutativity. -/
theorem not_isEtale_fermionAlg : ¬ MonObj.IsEtale ToricRep.fermionAlg := by
  intro hA
  exact ToricRep.not_isCommMonObj_permAlg_fermionSign hA.isCommMonObj

/-- Non-instance (commutative but not separable): the dual numbers in the toric code, their
nilpotent having charge `-1`, form a commutative algebra whose multiplication admits no bimodule
section, so they are not étale. This rules out a definition that omits separability. -/
theorem not_isEtale_dualAlg : ¬ MonObj.IsEtale ToricRep.dualAlg := by
  intro hA
  obtain ⟨σ, hσ, hleft, hright⟩ := hA.exists_section
  exact ToricRep.dualAlg_no_section σ hσ hleft hright

end WittSanity

end CategoryTheory

/-!
## Which braided fusion categories are non-degenerate

A braided equivalence preserves non-degeneracy. For the pointed braided fusion category attached
to a sign form `b`, the condition reads: the pairing `b(a, c) b(c, a)` given by the double
braiding is non-degenerate. The toric code passes this test, and it has simple objects besides
the unit. Super vector spaces and the representations of `ℤ/2` fail it, since their braidings are
symmetric.
-/

namespace CategoryTheory

namespace WittSanity

universe v' u'

open MonoidalCategory
open BraidedCategory PointedFusion
open scoped PointedFusion.HMat
open scoped PointedFusion.GMat

section Transport

variable {K : Type w} [Field K]
variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [BraidedCategory B]

/-- The image of a transparent object under a braided equivalence is again transparent. -/
theorem isTransparent_obj_of_braidedEquivalence
    {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]
    (Φ : B ⥤ M) [Φ.Braided] [Φ.IsEquivalence] {T : B} (hT : IsTransparent T) :
    IsTransparent (Φ.obj T) := by
  intro W
  -- the tensorator of `Φ` carries one braiding to the other
  have slide (U V : B) :
      Functor.LaxMonoidal.μ Φ U V ≫ Φ.map (β_ U V).hom =
        (β_ (Φ.obj U) (Φ.obj V)).hom ≫ Functor.LaxMonoidal.μ Φ V U := by
    simp [Functor.map_braiding, Functor.Monoidal.μ_δ_assoc]
  have trivial_on_image (Z : B) :
      (β_ (Φ.obj T) (Φ.obj Z)).hom ≫ (β_ (Φ.obj Z) (Φ.obj T)).hom = 𝟙 _ := by
    have absorbed :
        ((β_ (Φ.obj T) (Φ.obj Z)).hom ≫ (β_ (Φ.obj Z) (Φ.obj T)).hom) ≫
          Functor.LaxMonoidal.μ Φ T Z = Functor.LaxMonoidal.μ Φ T Z := by
      rw [Category.assoc, ← slide Z T, ← Category.assoc, ← slide T Z, Category.assoc,
        ← Functor.map_comp, hT Z, Functor.map_id, Category.comp_id]
    have cancelled := congrArg (fun f => f ≫ Functor.OplaxMonoidal.δ Φ T Z) absorbed
    simpa only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] using cancelled
  -- every object of `M` is isomorphic to one in the image
  have e := Φ.objObjPreimageIso W
  refine (cancel_epi (Φ.obj T ◁ e.hom)).1 ?_
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left, ← Category.assoc, trivial_on_image,
    Category.id_comp, Category.comp_id]

/-- Non-degeneracy passes along braided equivalences: if a braided category is braided equivalent
to a non-degenerate braided fusion category, then each of its transparent simple objects is
isomorphic to the unit. -/
theorem nonempty_iso_unit_of_braidedEquivalence
    [Limits.HasZeroMorphisms B] (N : NondegenerateBraidedFusionCat.{w, v, u} K)
    (Φ : B ⥤ N.carrier) [Φ.Braided] [Φ.IsEquivalence]
    (S : B) [Simple S] (hS : IsTransparent S) :
    Nonempty (S ≅ 𝟙_ B) := by
  obtain ⟨j⟩ := N.nondegenerate (Φ.obj S) (simple_obj Φ S)
    (isTransparent_obj_of_braidedEquivalence Φ hS)
  exact ⟨Φ.preimageIso (j ≪≫ Functor.Monoidal.εIso Φ)⟩

end Transport

section Pointed

variable {G : Type} [AddCommGroup G]
variable [Fintype G] [DecidableEq G] (τ : SignForm G)

omit [Fintype G] in
/-- For a sign form `b`, the simple object of degree `a` in the associated pointed braided fusion
category is transparent if and only if `b(a, c) b(c, a) = 1` for all `c`, that is, its double
braiding with each simple object is trivial. -/
theorem isTransparent_simpleObj_iff (a : G) :
    IsTransparent (GMat.simpleObj τ a) ↔
      ∀ c, GMat.bc τ a c * GMat.bc τ c a = 1 := by
  refine ⟨fun ht c => ?_, fun hpair Y => Subtype.ext ?_⟩
  · have entry := congrFun
      (congrFun (congrArg Subtype.val (ht (GMat.simpleObj τ c))) (PUnit.unit, PUnit.unit))
      (PUnit.unit, PUnit.unit)
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm] at entry
    simpa [HMat.wperm] using entry
  · rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    exact HMat.wperm_congr (fun _ => rfl) fun p => hpair (Y.deg p.2)

omit [Fintype G] in
/-- Among the simple objects of the pointed category, those isomorphic to the unit are the ones
of degree `0`. -/
theorem nonempty_simpleObj_iso_unit_iff
    (a : G) : Nonempty (GMat.simpleObj τ a ≅ 𝟙_ (GMat τ)) ↔ a = 0 := by
  constructor
  · rintro ⟨j⟩
    exact GMat.deg_eq_of_iso (Y := GMat.simpleObj τ 0) j PUnit.unit PUnit.unit
  · rintro rfl
    exact ⟨Iso.refl (GMat.simpleObj τ 0)⟩

/-- The non-degenerate braided fusion category attached to a sign form `b` on a finite group of
exponent two whose double braiding `b(a, c) b(c, a)` is a non-degenerate pairing: its underlying
category is the pointed one. -/
def pointed
    (hτ : ∀ a, (∀ c, GMat.bc τ a c * GMat.bc τ c a = 1) → a = 0) :
    NondegenerateBraidedFusionCat.{0, 0, 1} ℂ :=
  { carrier := GMat τ
    nondegenerate := fun S hS ht => by
      obtain ⟨a, ⟨j⟩⟩ := GMat.exists_iso_simpleObj S
      have ha : a = 0 :=
        hτ a ((isTransparent_simpleObj_iff τ a).1 (isTransparent_of_iso j ht))
      subst ha
      exact ⟨j⟩ }

/-- **Non-degeneracy criterion for pointed categories.** There is a braided equivalence from the
pointed braided fusion category of a sign form `b` to a non-degenerate braided fusion category if
and only if the pairing `b(a, c) b(c, a)` is non-degenerate, meaning that `a = 0` is the only
element pairing trivially with all `c`. -/
theorem exists_braidedEquivalence_pointed_iff : (∃ N : NondegenerateBraidedFusionCat.{0, 0, 1} ℂ,
      ∃ Φ : GMat τ ⥤ N.carrier, ∃ _ : Φ.Braided, Φ.IsEquivalence) ↔
    ∀ a, (∀ c, GMat.bc τ a c * GMat.bc τ c a = 1) → a = 0 := by
  constructor
  · rintro ⟨N, Φ, _, _⟩ a ha
    have ht := (isTransparent_simpleObj_iff τ a).2 ha
    exact (nonempty_simpleObj_iso_unit_iff τ a).1
      (nonempty_iso_unit_of_braidedEquivalence N Φ _ ht)
  · intro hτ
    exact ⟨pointed τ hτ, 𝟭 (GMat τ), (inferInstance : (𝟭 (GMat τ)).Braided),
      (inferInstance : (𝟭 (GMat τ)).IsEquivalence)⟩

end Pointed

section Examples

open ToricCodePointed

/-- In the toric code, a charge whose double braiding with all charges is trivial must be `0`. -/
theorem toricSign_nondegenerate (x : ZMod 2 × ZMod 2)
    (hx : ∀ y, GMat.bc toricSign x y * GMat.bc toricSign y x = 1) : x = 0 := by
  have finite_check : ∀ p : ZMod 2 × ZMod 2,
      (∀ q, toricSign.b p q * toricSign.b q p = 1) → p = 0 := by decide
  refine finite_check x fun q => ?_
  exact_mod_cast hx q

/-- Example: the pointed category of `b(x, y) = (-1)^{x₁ y₂}` on `ℤ/2 × ℤ/2`, which is the toric
code, is non-degenerate as a braided fusion category. -/
theorem exists_braidedEquivalence_toricCode : ∃ N : NondegenerateBraidedFusionCat.{0, 0, 1} ℂ,
    ∃ Φ : ToricCode ⥤ N.carrier, ∃ _ : Φ.Braided, Φ.IsEquivalence :=
  (exists_braidedEquivalence_pointed_iff toricSign).mpr toricSign_nondegenerate

/-- Non-example: `sVec` is not braided equivalent to any non-degenerate braided fusion category.
The braiding of super vector spaces is symmetric, which makes the odd line a transparent simple
object that is not the unit. -/
theorem not_exists_braidedEquivalence_sVec : ¬ ∃ N : NondegenerateBraidedFusionCat.{0, 0, 1} ℂ,
    ∃ Φ : SVecFD ⥤ N.carrier, ∃ _ : Φ.Braided, Φ.IsEquivalence := by
  intro hex
  have symm_pair : ∀ q : ZMod 2, superSign.b 1 q * superSign.b q 1 = 1 := by decide
  have odd_zero : (1 : ZMod 2) = 0 :=
    (exists_braidedEquivalence_pointed_iff superSign).1 hex 1
      fun q => by exact_mod_cast symm_pair q
  exact absurd odd_zero (by decide)

/-- Non-example: `Rep(ℤ/2)` with its symmetric braiding is not braided equivalent to any
non-degenerate braided fusion category, because the sign representation is simple and transparent
without being the unit. -/
theorem not_exists_braidedEquivalence_repZ2 : ¬ ∃ N : NondegenerateBraidedFusionCat.{0, 0, 1} ℂ,
    ∃ Φ : RepZ2FD ⥤ N.carrier, ∃ _ : Φ.Braided, Φ.IsEquivalence := by
  intro hex
  have symm_pair : ∀ q : ZMod 2, trivialSign.b 1 q * trivialSign.b q 1 = 1 := by decide
  have sign_zero : (1 : ZMod 2) = 0 :=
    (exists_braidedEquivalence_pointed_iff trivialSign).1 hex 1
      fun q => by exact_mod_cast symm_pair q
  exact absurd sign_zero (by decide)

/-- Non-degenerate braided fusion categories other than vector spaces exist: in the toric code
the charge `e`, of degree `(1, 0)`, is a simple object not isomorphic to the unit. -/
theorem exists_simple_not_iso_unit : ∃ N : NondegenerateBraidedFusionCat.{0, 0, 1} ℂ,
    ∃ S : N.carrier, Simple S ∧ IsEmpty (S ≅ 𝟙_ N.carrier) := by
  have charge_ne : ¬ ((1, 0) : ZMod 2 × ZMod 2) = 0 := by decide
  have charge_simple : Simple (GMat.simpleObj toricSign (1, 0)) := inferInstance
  exact ⟨pointed toricSign toricSign_nondegenerate, GMat.simpleObj toricSign (1, 0),
    charge_simple,
    ⟨fun j => charge_ne ((nonempty_simpleObj_iso_unit_iff toricSign (1, 0)).1 ⟨j⟩)⟩⟩

end Examples

end WittSanity

end CategoryTheory
