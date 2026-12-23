import Canon.CategoryTheory.Monoidal.Tannakian
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Trace
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Data.Complex.Basic

namespace Given_71e4e80c

namespace Pinned

/-- The symmetric group on three letters. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

end Pinned

namespace GivenExample

open CategoryTheory MonoidalCategory in
def target : Prop :=
  NeutralTannakianCategory ℚ (FDRep ℚ Pinned.S3) ∧
    (∀ (ω : FiberFunctorOver ℚ ℚ (FDRep ℚ Pinned.S3)) (X : FDRep ℚ Pinned.S3),
      Module.finrank ℚ (ω.toFunctor.obj X) = Module.finrank ℚ X) ∧
    (∃ A : FDRep.AmbientSubcategory ℚ Pinned.S3, ∀ X : FDRep ℚ Pinned.S3,
      A.property X ↔ ∀ g ∈ alternatingGroup (Fin 3), ∀ v : X, X.ρ g v = v) ∧
    ∀ A : FDRep.AmbientSubcategory ℚ Pinned.S3, A.property (𝟙_ (FDRep ℚ Pinned.S3))

end GivenExample

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace GivenExample

universe v₁ v₂ u₁ u₂ u

/-- The forgetful functor is a fibre functor with values in `ℚ`. -/
noncomputable def forgetFiber : FiberFunctorOver ℚ ℚ (FDRep ℚ Pinned.S3) where
  toFunctor := Action.forget (FGModuleCat ℚ) Pinned.S3
  map_smul _ _ := rfl

theorem bij_unit : Function.Bijective fun c : ℚ => c • 𝟙 (𝟙_ (FDRep ℚ Pinned.S3)) := by
  constructor
  · intro a b h
    have h1 : a • (1 : ℚ) = b • (1 : ℚ) :=
      congrArg (fun f : 𝟙_ (FDRep ℚ Pinned.S3) ⟶ 𝟙_ (FDRep ℚ Pinned.S3) => f.hom.hom.hom (1 : ℚ)) h
    simpa using h1
  · intro f
    refine ⟨f.hom.hom.hom (1 : ℚ), ?_⟩
    ext
    show (f.hom.hom.hom (1 : ℚ)) • (1 : ℚ) = f.hom.hom.hom (1 : ℚ)
    simp

theorem part1 : NeutralTannakianCategory ℚ (FDRep ℚ Pinned.S3) where
  bijective_smul_id_unit := bij_unit
  exists_fiberFunctorOver := ⟨ℚ, inferInstance, inferInstance, ⟨forgetFiber⟩⟩
  nonempty_fiberFunctorOver_self := ⟨forgetFiber⟩

section
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal functor transports one of the zigzag identities of an exact pairing. -/
theorem map_zigzag (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ▷ F.obj X ≫ (α_ _ _ _).hom ≫
      F.obj X ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) = (λ_ _).hom ≫ (ρ_ _).inv := by
  have h : F.map (η_ X Y ▷ X) ≫ F.map (α_ X Y X).hom ≫ F.map (X ◁ ε_ X Y) =
      F.map (λ_ X).hom ≫ F.map (ρ_ X).inv := by
    simp only [← F.map_comp]; rw [ExactPairing.evaluation_coevaluation]
  rw [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor_inv] at h
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, cancel_epi] at h
  have h2 := h =≫ δ F X (𝟙_ C)
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h2
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h2]
  simp only [Functor.Monoidal.whiskerRight_ε_η_assoc, Functor.Monoidal.whiskerLeft_ε_η,
    Category.comp_id]

end

section LinAlg
open TensorProduct

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- auxiliary map `V ⊗ W → End V`, `v ⊗ w ↦ (x ↦ e (w ⊗ x) • v)` -/
noncomputable def auxPhi (e : W ⊗[k] V →ₗ[k] k) : V ⊗[k] W →ₗ[k] (V →ₗ[k] V) :=
  (dualTensorHom k V V) ∘ₗ (TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ
    (LinearMap.lTensor V (TensorProduct.curry e))

theorem auxPhi_apply (e : W ⊗[k] V →ₗ[k] k) (t : V ⊗[k] W) (x : V) :
    auxPhi e t x =
      TensorProduct.rid k V ((e.lTensor V) (TensorProduct.assoc k V W V (t ⊗ₜ[k] x))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [auxPhi]
  | add a b ha hb => simp [ha, hb, TensorProduct.add_tmul]

theorem trace_auxPhi [FiniteDimensional k V] (e : W ⊗[k] V →ₗ[k] k) (t : V ⊗[k] W) :
    LinearMap.trace k V (auxPhi e t) = e (TensorProduct.comm k V W t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [auxPhi, LinearMap.trace_eq_contract_apply]
  | add a b ha hb => simp [ha, hb]

theorem linalg_trace [FiniteDimensional k V] (t : V ⊗[k] W) (e : W ⊗[k] V →ₗ[k] k)
    (h : ∀ x : V,
      TensorProduct.rid k V ((e.lTensor V) (TensorProduct.assoc k V W V (t ⊗ₜ[k] x))) = x) :
    e (TensorProduct.comm k V W t) = (Module.finrank k V : k) := by
  have h1 : auxPhi e t = LinearMap.id := by
    ext x
    rw [auxPhi_apply, h]
    rfl
  rw [← trace_auxPhi, h1, LinearMap.trace_id]

end LinAlg

open TensorProduct in
/-- In finite-dimensional vector spaces, the ⸢categorical dimension⸣ computed from any pair
of maps satisfying one zigzag identity is the dimension. -/
theorem fg_trace {k : Type u} [Field k] (V W : FGModuleCat.{u} k)
    (coev : 𝟙_ (FGModuleCat.{u} k) ⟶ V ⊗ W) (ev : W ⊗ V ⟶ 𝟙_ (FGModuleCat.{u} k))
    (h : coev ▷ V ≫ (α_ V W V).hom ≫ V ◁ ev = (λ_ V).hom ≫ (ρ_ V).inv) :
    coev ≫ (β_ V W).hom ≫ ev = (Module.finrank k V : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  ext
  show ev.hom.hom (TensorProduct.comm k V W (coev.hom.hom (1 : k))) =
    (Module.finrank k V : k) • (1 : k)
  rw [smul_eq_mul, mul_one]
  refine linalg_trace (k := k) (V := V) (W := W) (coev.hom.hom (1 : k)) ev.hom.hom ?_
  intro x
  have h2 : (ev.hom.hom.lTensor V) (TensorProduct.assoc k V W V ((coev.hom.hom (1 : k)) ⊗ₜ[k] x))
      = ((1 : k) • x) ⊗ₜ[k] (1 : k) :=
    congrArg (fun f => f.hom.hom ((1 : k) ⊗ₜ[k] x)) h
  rw [h2]
  simp

/-- A braided monoidal functor to finite-dimensional vector spaces sends the categorical
dimension of a dualizable object `X` to the dimension of the image of `X`. -/
theorem map_dim {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] (F : C ⥤ FGModuleCat.{u} k) [F.Braided] (X Y : C) [ExactPairing X Y] :
    F.map (η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y) =
      (Module.finrank k (F.obj X) : k) • 𝟙 (F.obj (𝟙_ C)) := by
  have h1 := fg_trace (F.obj X) (F.obj Y) (ε F ≫ F.map (η_ X Y) ≫ δ F X Y)
    (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) (map_zigzag F X Y)
  simp only [Category.assoc] at h1
  rw [← Functor.LaxBraided.braided_assoc, Functor.Monoidal.δ_μ_assoc] at h1
  have h2 := congrArg (fun f => η F ≫ f ≫ ε F) h1
  simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.Monoidal.η_ε, Category.comp_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h2
  rw [← h2]
  simp only [Functor.map_comp]

/-- The categorical dimension of a representation is its dimension. -/
theorem catDim_eq (X : FDRep ℚ Pinned.S3) :
    η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ =
      (Module.finrank ℚ X : ℚ) • 𝟙 (𝟙_ (FDRep ℚ Pinned.S3)) := by
  have h1 : (Action.forget (FGModuleCat ℚ) Pinned.S3).map (η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) =
      (Module.finrank ℚ X : ℚ) • 𝟙 _ :=
    map_dim (Action.forget (FGModuleCat ℚ) Pinned.S3) X Xᘁ
  apply (Action.forget (FGModuleCat ℚ) Pinned.S3).map_injective
  rw [h1]
  rfl

theorem part2 (ω : FiberFunctorOver ℚ ℚ (FDRep ℚ Pinned.S3)) (X : FDRep ℚ Pinned.S3) :
    Module.finrank ℚ (ω.toFunctor.obj X) = Module.finrank ℚ X := by
  let _ : ω.toFunctor.Braided := ω.braided
  have h3 : ω.toFunctor.map (η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) =
      (Module.finrank ℚ (ω.toFunctor.obj X) : ℚ) • 𝟙 _ :=
    map_dim ω.toFunctor X Xᘁ
  rw [catDim_eq, ω.map_smul, ω.toFunctor.map_id] at h3
  have h4 := congrArg (fun f => ε ω.toFunctor ≫ f ≫ η ω.toFunctor) h3
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η] at h4
  have h5 : ((Module.finrank ℚ X : ℚ)) • (1 : ℚ) =
      (Module.finrank ℚ (ω.toFunctor.obj X) : ℚ) • (1 : ℚ) :=
    congrArg (fun f : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ) => f.hom.hom (1 : ℚ)) h4
  simp only [smul_eq_mul, mul_one] at h5
  exact_mod_cast h5.symm

/-- The property: the alternating group acts trivially. -/
def altProp : ObjectProperty (FDRep ℚ Pinned.S3) :=
  fun X => ∀ g ∈ alternatingGroup (Fin 3), ∀ v : X, X.ρ g v = v

theorem altProp_iff (X : FDRep ℚ Pinned.S3) :
    altProp X ↔ ∀ g ∈ alternatingGroup (Fin 3), Action.ρ X g = 𝟙 X.V := by
  constructor
  · intro h g hg
    exact FGModuleCat.hom_ext (LinearMap.ext fun v => h g hg v)
  · intro h g hg v
    show (Action.ρ X g).hom.hom v = v
    rw [h g hg]
    rfl

theorem altProp_sub : altProp.IsClosedUnderSubobjects := by
  constructor
  intro X Y f _ hY
  rw [altProp_iff] at hY ⊢
  intro g hg
  have h1 := f.comm g
  rw [hY g hg, Category.comp_id] at h1
  have : Mono f.hom := by
    change Mono ((Action.forget (FGModuleCat ℚ) Pinned.S3).map f)
    infer_instance
  rw [← cancel_mono f.hom, h1, Category.id_comp]

theorem altProp_quot : altProp.IsClosedUnderQuotients := by
  constructor
  intro X Y f _ hX
  rw [altProp_iff] at hX ⊢
  intro g hg
  have h1 := f.comm g
  rw [hX g hg, Category.id_comp] at h1
  have : Epi f.hom := by
    change Epi ((Action.forget (FGModuleCat ℚ) Pinned.S3).map f)
    infer_instance
  rw [← cancel_epi f.hom, ← h1, Category.comp_id]

theorem altProp_prod : altProp.IsClosedUnderBinaryProducts := by
  constructor
  rintro X ⟨h⟩
  rw [altProp_iff]
  intro g hg
  have hl := isLimitOfPreserves (Action.forget (FGModuleCat ℚ) Pinned.S3) h.isLimit
  apply hl.hom_ext
  intro j
  have hj := (altProp_iff _).1 (h.prop_diag_obj j) g hg
  have h1 := (h.π.app j).comm g
  rw [hj, Category.comp_id] at h1
  show Action.ρ X g ≫ (h.π.app j).hom = 𝟙 X.V ≫ (h.π.app j).hom
  rw [Category.id_comp]
  exact h1

theorem altProp_tensor (X Y : FDRep ℚ Pinned.S3) (hX : altProp X) (hY : altProp Y) :
    altProp (X ⊗ Y) := by
  rw [altProp_iff] at hX hY ⊢
  intro g hg
  rw [Action.tensor_ρ, hX g hg, hY g hg]
  simp

theorem altProp_dual (X : FDRep ℚ Pinned.S3) (hX : altProp X) : altProp Xᘁ := by
  rw [altProp_iff] at hX ⊢
  intro g hg
  rw [Action.rightDual_ρ, hX g⁻¹ (inv_mem hg)]
  simp

theorem altProp_unit : altProp (𝟙_ (FDRep ℚ Pinned.S3)) := by
  rw [altProp_iff]
  intro g hg
  rfl

theorem finrank_unit : Module.finrank ℚ (𝟙_ (FDRep ℚ Pinned.S3)) = 1 :=
  Module.finrank_self ℚ

theorem altProp_nontrivial :
    ∃ X : FDRep ℚ Pinned.S3, altProp X ∧ Module.finrank ℚ X ≠ 0 := by
  refine ⟨𝟙_ (FDRep ℚ Pinned.S3), altProp_unit, ?_⟩
  rw [finrank_unit]
  exact one_ne_zero

/-- The subcategory of representations on which the alternating group acts trivially. -/
noncomputable def altSub : FDRep.AmbientSubcategory ℚ Pinned.S3 where
  property := altProp
  isClosedUnderSubobjects := altProp_sub
  isClosedUnderQuotients := altProp_quot
  isClosedUnderBinaryProducts := altProp_prod
  tensor_mem := altProp_tensor
  dual_mem := altProp_dual
  exists_finrank_ne_zero := altProp_nontrivial

theorem part3 : ∃ A : FDRep.AmbientSubcategory ℚ Pinned.S3, ∀ X : FDRep ℚ Pinned.S3,
      A.property X ↔ ∀ g ∈ alternatingGroup (Fin 3), ∀ v : X, X.ρ g v = v :=
  ⟨altSub, fun _ => Iff.rfl⟩

theorem part4 (A : FDRep.AmbientSubcategory ℚ Pinned.S3) :
    A.property (𝟙_ (FDRep ℚ Pinned.S3)) := by
  obtain ⟨X, hX, hne⟩ := A.exists_finrank_ne_zero
  have hd := catDim_eq X
  have hne' : (Module.finrank ℚ X : ℚ) ≠ 0 := by exact_mod_cast hne
  have hmono : Mono (η_ X Xᘁ) := by
    refine (SplitMono.mk ((Module.finrank ℚ X : ℚ)⁻¹ • ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ)) ?_).mono
    rw [Linear.comp_smul, hd, smul_smul, inv_mul_cancel₀ hne', one_smul]
  have := A.isClosedUnderSubobjects
  exact A.property.prop_of_mono (η_ X Xᘁ) (A.tensor_mem _ _ hX (A.dual_mem _ hX))

theorem solution : GivenExample.target :=
  ⟨part1, part2, part3, part4⟩

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for `AmbientSubcategory`, read off its
proof term and written out. This is not taken from the source text. -/
noncomputable def example_AmbientSubcategory :=
  Exists.choose (And.left (And.right (And.right (GivenExample.solution))))

end Given_71e4e80c

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.MonoidalCategory

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Characterisation: in a braided rigid category, `Hom(X, Y)` represents `T ↦ (T ⊗ X ⟶ Y)`,
naturally in `T`. -/
theorem exists_natural_homEquiv_internalHomOfDual (X Y : C) :
    ∃ e : ∀ T : C, (T ⟶ internalHomOfDual X Y) ≃ (T ⊗ X ⟶ Y),
      ∀ {T T' : C} (g : T' ⟶ T) (h : T ⟶ internalHomOfDual X Y),
        e T' (g ≫ h) = g ▷ X ≫ e T h := by
  refine ⟨fun T => ((Iso.refl T).homCongr (β_ Y Xᘁ).symm).trans
    (tensorRightHomEquiv T X Xᘁ Y).symm, fun {T T'} g h => ?_⟩
  change (tensorRightHomEquiv T' X Xᘁ Y).symm ((Iso.refl T').inv ≫ (g ≫ h) ≫ (β_ Y Xᘁ).inv) =
    g ▷ X ≫ (tensorRightHomEquiv T X Xᘁ Y).symm ((Iso.refl T).inv ≫ h ≫ (β_ Y Xᘁ).inv)
  rw [Iso.refl_inv, Iso.refl_inv, Category.id_comp, Category.id_comp]
  exact (congrArg (tensorRightHomEquiv T' X Xᘁ Y).symm (Category.assoc g h (β_ Y Xᘁ).inv)).trans
    (tensorRightHomEquiv_symm_naturality (Y := X) (Y' := Xᘁ) g _)

end Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Degenerate case: the internal Hom into the unit is the dual, `Hom(X, 𝟙) ≅ X*`. -/
theorem nonempty_internalHomOfDual_unit_iso (X : C) :
    Nonempty (internalHomOfDual X (𝟙_ C) ≅ Xᘁ) :=
  ⟨ρ_ Xᘁ⟩

/-- In `Vec_K` the internal Hom has dimension `dim X · dim Y`. -/
theorem finrank_internalHomOfDual_fgModuleCat {K : Type u} [Field K] (X Y : FGModuleCat.{u} K) :
    Module.finrank K (internalHomOfDual X Y : FGModuleCat.{u} K) = Module.finrank K X * Module.finrank K Y := by
  change Module.finrank K (TensorProduct K (Module.Dual K X) Y) = _
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq]

end CategoryTheory.MonoidalCategory

namespace FDRep.AmbientSubcategory

variable {E : Type u} [Field E] {G : Type v} [Group G]

/-- Test (the source's first guiding example): all finite-dimensional representations form an
ambient category `Rep(G)`. -/
theorem exists_eq_top : ∃ S : FDRep.AmbientSubcategory E G, ∀ X, S.property X :=
  ⟨{ property := ⊤
     isClosedUnderSubobjects := ⟨fun _ _ _ => trivial⟩
     isClosedUnderQuotients := ⟨fun _ _ _ => trivial⟩
     isClosedUnderBinaryProducts := ⟨fun _ _ => trivial⟩
     tensor_mem := fun _ _ _ _ => trivial
     dual_mem := fun _ _ => trivial
     exists_finrank_ne_zero := ⟨𝟙_ (FDRep E G), trivial, by
       change Module.finrank E E ≠ 0
       rw [Module.finrank_self]
       exact one_ne_zero⟩ }, fun _ => trivial⟩

/-- Non-instance: the zero-dimensional representations (closed under every operation) do not
form an ambient category `Rep(G)`. -/
theorem not_forall_finrank_eq_zero (S : FDRep.AmbientSubcategory E G) :
    ¬ ∀ X, S.property X → Module.finrank E X = 0 := fun h =>
  let ⟨X, hX, hd⟩ := S.exists_finrank_ne_zero
  hd (h X hX)

/-- Characterisation: `Rep(G)` is strictly full (closed under isomorphisms). -/
theorem isClosedUnderIsomorphisms (S : FDRep.AmbientSubcategory E G) :
    S.property.IsClosedUnderIsomorphisms := by
  have := S.isClosedUnderSubobjects
  infer_instance

end FDRep.AmbientSubcategory

namespace CategoryTheory

namespace FiberFunctorOver

variable {k k' : Type w} [Field k] [Field k'] [Algebra k k']
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The identity of `Vec_k` is a fibre functor over `k`. -/
theorem nonempty_fgModuleCat_self : Nonempty (FiberFunctorOver k k (FGModuleCat.{w} k)) :=
  ⟨{ toFunctor := 𝟭 _
     map_smul := fun c f => by simp }⟩

/-- Characterisation: a fibre functor sends the unit object to a line. -/
theorem finrank_obj_unit (F : FiberFunctorOver k k' C) :
    Module.finrank k' (F.toFunctor.obj (𝟙_ C)) = 1 := by
  have := F.braided
  rw [← (FGModuleCat.isoToLinearEquiv (Functor.Monoidal.εIso F.toFunctor)).finrank_eq]
  exact Module.finrank_self k'

/-- Characterisation: a fibre functor reflects zero objects. -/
theorem isZero_of_isZero_obj (F : FiberFunctorOver k k' C) {X : C}
    (h : IsZero (F.toFunctor.obj X)) : IsZero X := by
  have := F.faithful
  have := F.additive
  rw [IsZero.iff_id_eq_zero]
  apply F.toFunctor.map_injective
  rw [F.toFunctor.map_id, F.toFunctor.map_zero]
  exact h.eq_of_src _ _

end FiberFunctorOver

section Vec

variable (k : Type w) [Field k]

/-- `End(𝟙) = k` in `Vec_k`. -/
theorem FGModuleCat.bijective_smul_id_unit :
    Function.Bijective fun c : k => c • 𝟙 (𝟙_ (FGModuleCat.{w} k)) := by
  constructor
  · intro c d h
    have h1 := congrArg (fun f : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k) =>
      f.hom.hom (1 : k)) h
    change c • (1 : k) = d • (1 : k) at h1
    simpa using h1
  · intro f
    refine ⟨f.hom.hom (1 : k), FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    have h1 := f.hom.hom.map_smul (x : k) (1 : k)
    change f.hom.hom (1 : k) • (x : k) = f.hom.hom x
    change f.hom.hom (x • (1 : k)) = x • f.hom.hom (1 : k) at h1
    rw [smul_eq_mul, mul_one] at h1
    rw [h1, smul_eq_mul, smul_eq_mul, mul_comm]

/-- `Vec_k` is a neutral Tannakian category over `k`, with the identity as fibre functor. -/
instance FGModuleCat.neutralTannakianCategory :
    NeutralTannakianCategory k (FGModuleCat.{w} k) where
  bijective_smul_id_unit := FGModuleCat.bijective_smul_id_unit k
  exists_fiberFunctorOver := ⟨k, inferInstance, inferInstance,
    FiberFunctorOver.nonempty_fgModuleCat_self⟩
  nonempty_fiberFunctorOver_self := FiberFunctorOver.nonempty_fgModuleCat_self

end Vec

namespace TannakianCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- `Vec_k` is a Tannakian category over `k`. -/
theorem fgModuleCat (K : Type w) [Field K] : TannakianCategory K (FGModuleCat.{w} K) :=
  inferInstance

/-- Degenerate case: the unit of a Tannakian category is not zero (the zero category is not
Tannakian). -/
theorem not_isZero_unit [TannakianCategory k C] : ¬ IsZero (𝟙_ C) := fun h =>
  one_ne_zero ((bijective_smul_id_unit (k := k) (C := C)).1
    (show (1 : k) • 𝟙 (𝟙_ C) = (0 : k) • 𝟙 (𝟙_ C) from h.eq_of_src _ _))

/-- Characterisation: a Tannakian category has a fibre functor over a field extension `k'` which
sends `𝟙` to a `k'`-line and reflects zero objects. -/
theorem exists_fiberFunctor_reflecting_zero [TannakianCategory k C] :
    ∃ (k' : Type w) (_ : Field k') (_ : Algebra k k') (F : FiberFunctorOver k k' C),
      Module.finrank k' (F.toFunctor.obj (𝟙_ C)) = 1 ∧
        ∀ X : C, IsZero (F.toFunctor.obj X) → IsZero X := by
  obtain ⟨k', _, _, ⟨F⟩⟩ := exists_fiberFunctorOver (k := k) (C := C)
  exact ⟨k', _, _, F, F.finrank_obj_unit, fun _ => F.isZero_of_isZero_obj⟩

end TannakianCategory

namespace NeutralTannakianCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- `Vec_k` is a neutral Tannakian category over `k`. -/
theorem fgModuleCat (K : Type w) [Field K] : NeutralTannakianCategory K (FGModuleCat.{w} K) :=
  inferInstance

/-- Characterisation: the Hom spaces of a neutral Tannakian category over `k` are
finite-dimensional over `k` (they embed `k`-linearly into `Hom_k(ω X, ω Y)`). -/
theorem finiteDimensional_hom [NeutralTannakianCategory k C] (X Y : C) :
    FiniteDimensional k (X ⟶ Y) := by
  obtain ⟨F⟩ := nonempty_fiberFunctorOver_self (k := k) (C := C)
  have := F.faithful
  have := F.additive
  let L : (X ⟶ Y) →ₗ[k] (F.toFunctor.obj X ⟶ F.toFunctor.obj Y) :=
    { toFun := F.toFunctor.map
      map_add' := fun _ _ => F.toFunctor.map_add
      map_smul' := fun c f => by simpa using F.map_smul c f }
  exact Module.Finite.of_injective L F.toFunctor.map_injective

end NeutralTannakianCategory

end CategoryTheory

namespace CategoryTheory.FiberFunctorOver

/-- Non-instance: no fibre functor over `ℂ` with values in `ℂ` acts on scalar endomorphisms by
complex conjugation, `F (c • 𝟙) = c̄ • 𝟙` (the complex-conjugate functor, not built here,
would be such an F). The scalar law `F (c • f) = c • F f` is what shuts it out; over `ℚ`
additivity alone would force it.
Catalogue: nt-def-fiber-functor. -/
theorem not_exists_map_smul_id_eq_star :
    ¬ ∃ F : FiberFunctorOver ℂ ℂ (FGModuleCat.{0} ℂ), ∀ (X : FGModuleCat.{0} ℂ) (c : ℂ),
      F.toFunctor.map (c • 𝟙 X) = star c • 𝟙 (F.toFunctor.obj X) := by
  rintro ⟨F, hF⟩
  have h : Complex.I • 𝟙 (F.toFunctor.obj (𝟙_ (FGModuleCat.{0} ℂ))) =
      star Complex.I • 𝟙 (F.toFunctor.obj (𝟙_ (FGModuleCat.{0} ℂ))) :=
    calc Complex.I • 𝟙 (F.toFunctor.obj (𝟙_ (FGModuleCat.{0} ℂ)))
        = algebraMap ℂ ℂ Complex.I • F.toFunctor.map (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) := by simp
      _ = F.toFunctor.map (Complex.I • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) := (F.map_smul _ _).symm
      _ = star Complex.I • 𝟙 (F.toFunctor.obj (𝟙_ (FGModuleCat.{0} ℂ))) := hF _ _
  have hne : 𝟙 (F.toFunctor.obj (𝟙_ (FGModuleCat.{0} ℂ))) ≠ 0 := fun h0 =>
    TannakianCategory.not_isZero_unit (k := ℂ) (C := FGModuleCat.{0} ℂ)
      (F.isZero_of_isZero_obj ((IsZero.iff_id_eq_zero _).2 h0))
  have h2 := congrArg Complex.im (smul_left_injective ℂ hne h)
  norm_num [Complex.star_def] at h2

end CategoryTheory.FiberFunctorOver
