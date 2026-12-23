import Canon.Analysis.InnerProductSpace.Hil
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The symmetric monoidal category of Hilbert spaces

The category `Hil` of complex Hilbert spaces and bounded linear maps is symmetric monoidal for
the completed tensor product, with the complex numbers as unit object; the structural
isomorphisms are isometries.

## Main definitions

* `Hil.tensorObj`, `Hil.tensorUnit`, `Hil.tmulL`: the tensor
  product, the unit object and the pure tensors.
* `Hil.associatorEquiv`, `Hil.leftUnitorEquiv`,
  `Hil.rightUnitorEquiv`, `Hil.braidingEquiv`: the structural isometries.
* `LinearMap.IsAmbialgebra`, `LinearMap.IsCStarFrobenius`: Frobenius functionals.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct ComplexOrder

noncomputable section

universe u v w p q

namespace Hil.Aux

open UniformSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def completionCongr (f : E →ₗᵢ[ℂ] F) (hf : DenseRange f) : Completion E ≃ₗᵢ[ℂ] Completion F :=
  let g := f.toContinuousLinearMap.completion
  have hn : ∀ a, ‖g a‖ = ‖a‖ := fun a => by
    induction a using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp g.continuous) continuous_norm
    | ih x => simp only [ContinuousLinearMap.completion_apply_coe,
        LinearIsometry.coe_toContinuousLinearMap, Completion.norm_coe, norm_map, g]
  let gi : Completion E →ₗᵢ[ℂ] Completion F := ⟨g.toLinearMap, hn⟩
  have hd : DenseRange gi := by
    have : (gi : Completion E → Completion F) ∘ ((↑) : E → Completion E) =
        ((↑) : F → Completion F) ∘ f := by
      funext x
      simp only [LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, Function.comp_apply,
        ContinuousLinearMap.completion_apply_coe, LinearIsometry.coe_toContinuousLinearMap, gi, g]
    refine (Completion.denseRange_coe.comp hf (Completion.continuous_coe _)).mono ?_
    rw [← this]; exact Set.range_comp_subset_range _ _
  have hs : Function.Surjective gi := by
    rw [← Set.range_eq_univ, ← hd.closure_range,
      gi.isometry.isClosedEmbedding.isClosed_range.closure_eq]
  LinearIsometryEquiv.ofSurjective gi hs

def completionCongrEquiv (e : E ≃ₗᵢ[ℂ] F) : Completion E ≃ₗᵢ[ℂ] Completion F :=
  completionCongr e.toLinearIsometry e.surjective.denseRange

def completionEquivSelf [CompleteSpace E] : Completion E ≃ₗᵢ[ℂ] E :=
  have hd : DenseRange (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)) := Completion.denseRange_coe
  have hs : Function.Surjective (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)) := by
    rw [← Set.range_eq_univ, ← hd.closure_range,
      (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)).isometry.isClosedEmbedding.isClosed_range.closure_eq]
  (LinearIsometryEquiv.ofSurjective _ hs).symm

abbrev innerProductSpaceComplexULift : InnerProductSpace ℂ (ULift.{u} ℂ) where
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := inner_conj_symm (𝕜 := ℂ) x.down y.down
  add_left x y z := inner_add_left (𝕜 := ℂ) x.down y.down z.down
  smul_left x y r := inner_smul_left (𝕜 := ℂ) x.down y.down r

attribute [local instance] innerProductSpaceComplexULift

variable (E F G) in
def completionAssoc :
    Completion (Completion (E ⊗[ℂ] F) ⊗[ℂ] G) ≃ₗᵢ[ℂ]
      Completion (E ⊗[ℂ] Completion (F ⊗[ℂ] G)) :=
  have hd₁ : DenseRange (TensorProduct.mapIsometry (Completion.toComplₗᵢ : E ⊗[ℂ] F →ₗᵢ[ℂ] _)
      (LinearIsometry.id : G →ₗᵢ[ℂ] G)) := by
    let R := LinearMap.range (TensorProduct.mapIsometry
      (Completion.toComplₗᵢ : E ⊗[ℂ] F →ₗᵢ[ℂ] _) (LinearIsometry.id : G →ₗᵢ[ℂ] G)).toLinearMap
    have hS : ∀ a z, a ⊗ₜ[ℂ] z ∈ R.topologicalClosure := fun a z => by
      refine Completion.denseRange_coe.induction_on a ?_ fun t => ?_
      · exact R.isClosed_topologicalClosure.preimage ((TensorProduct.mkL ℂ _ G).flip z).continuous
      · exact R.le_topologicalClosure ⟨t ⊗ₜ z, rfl⟩
    have htop : R.topologicalClosure = ⊤ := by
      rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
      rintro _ ⟨a, z, rfl⟩
      exact hS a z
    have hR : closure (R : Set (Completion (E ⊗[ℂ] F) ⊗[ℂ] G)) = Set.univ := by
      rw [← R.topologicalClosure_coe, htop, Submodule.top_coe]
    exact dense_iff_closure_eq.2 (by
      simpa only [R, LinearMap.coe_range, LinearIsometry.coe_toLinearMap] using hR)
  have hd₂ : DenseRange (TensorProduct.mapIsometry (LinearIsometry.id : E →ₗᵢ[ℂ] E)
      (Completion.toComplₗᵢ : F ⊗[ℂ] G →ₗᵢ[ℂ] _)) := by
    let R := LinearMap.range (TensorProduct.mapIsometry
      (LinearIsometry.id : E →ₗᵢ[ℂ] E) (Completion.toComplₗᵢ : F ⊗[ℂ] G →ₗᵢ[ℂ] _)).toLinearMap
    have hS : ∀ x b, x ⊗ₜ[ℂ] b ∈ R.topologicalClosure := fun x b => by
      refine Completion.denseRange_coe.induction_on b ?_ fun t => ?_
      · exact R.isClosed_topologicalClosure.preimage ((TensorProduct.mkL ℂ E _) x).continuous
      · exact R.le_topologicalClosure ⟨x ⊗ₜ t, rfl⟩
    have htop : R.topologicalClosure = ⊤ := by
      rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
      rintro _ ⟨x, b, rfl⟩
      exact hS x b
    have hR : closure (R : Set (E ⊗[ℂ] Completion (F ⊗[ℂ] G))) = Set.univ := by
      rw [← R.topologicalClosure_coe, htop, Submodule.top_coe]
    exact dense_iff_closure_eq.2 (by
      simpa only [R, LinearMap.coe_range, LinearIsometry.coe_toLinearMap] using hR)
  (completionCongr _ hd₁).symm.trans <|
    (completionCongrEquiv (TensorProduct.assocIsometry ℂ E F G)).trans (completionCongr _ hd₂)

variable (E) in
def completionLid [CompleteSpace E] : Completion (ULift.{u} ℂ ⊗[ℂ] E) ≃ₗᵢ[ℂ] E :=
  (completionCongrEquiv ((TensorProduct.congrIsometry (LinearIsometryEquiv.ulift ℂ ℂ)
    (LinearIsometryEquiv.refl ℂ E)).trans (TensorProduct.lidIsometry ℂ E))).trans
    completionEquivSelf

variable (E) in
def completionRid [CompleteSpace E] : Completion (E ⊗[ℂ] ULift.{u} ℂ) ≃ₗᵢ[ℂ] E :=
  (completionCongrEquiv ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E)
    (LinearIsometryEquiv.ulift ℂ ℂ)).trans (TensorProduct.ridIsometry ℂ E))).trans
    completionEquivSelf

end Hil.Aux

namespace Hil

open UniformSpace Aux

attribute [local instance] innerProductSpaceComplexULift

def tensorObj (X Y : Hil.{u}) : Hil.{u} := ⟨Completion (X ⊗[ℂ] Y)⟩

def tensorUnit : Hil.{u} := ⟨ULift.{u} ℂ⟩

def tensorHomL {X₁ Y₁ X₂ Y₂ : Hil.{u}} (f : X₁ →L[ℂ] Y₁) (g : X₂ →L[ℂ] Y₂) :
    tensorObj X₁ X₂ →L[ℂ] tensorObj Y₁ Y₂ :=
  (TensorProduct.mapL f g).completion

def associatorEquiv (X Y Z : Hil.{u}) :
    tensorObj (tensorObj X Y) Z ≃ₗᵢ[ℂ] tensorObj X (tensorObj Y Z) :=
  completionAssoc X Y Z

def leftUnitorEquiv (X : Hil.{u}) : tensorObj tensorUnit X ≃ₗᵢ[ℂ] X :=
  completionLid X

def rightUnitorEquiv (X : Hil.{u}) : tensorObj X tensorUnit ≃ₗᵢ[ℂ] X :=
  completionRid X

def Aux.isoOfLinearIsometryEquiv {X Y : Hil.{u}} (e : X ≃ₗᵢ[ℂ] Y) : X ≅ Y where
  hom := e.toLinearIsometry.toContinuousLinearMap
  inv := e.symm.toLinearIsometry.toContinuousLinearMap
  hom_inv_id := ContinuousLinearMap.ext fun x => e.symm_apply_apply x
  inv_hom_id := ContinuousLinearMap.ext fun y => e.apply_symm_apply y

instance : MonoidalCategoryStruct Hil.{u} where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := tensorHomL (ContinuousLinearMap.id ℂ X) g
  whiskerRight f Y := tensorHomL f (ContinuousLinearMap.id ℂ Y)
  tensorHom f g := tensorHomL f g
  tensorUnit := tensorUnit
  associator X Y Z := isoOfLinearIsometryEquiv (associatorEquiv X Y Z)
  leftUnitor X := isoOfLinearIsometryEquiv (leftUnitorEquiv X)
  rightUnitor X := isoOfLinearIsometryEquiv (rightUnitorEquiv X)

def tmulL (X Y : Hil.{u}) : X →L[ℂ] Y →L[ℂ] (X ⊗ Y : Hil.{u}) :=
  ContinuousLinearMap.compL ℂ Y (X ⊗[ℂ] Y) (Completion (X ⊗[ℂ] Y)) Completion.toComplL ∘L
    TensorProduct.mkL ℂ X Y

def braidingEquiv (X Y : Hil.{u}) :
    (X ⊗ Y : Hil.{u}) ≃ₗᵢ[ℂ] (Y ⊗ X : Hil.{u}) :=
  completionCongrEquiv (TensorProduct.commIsometry ℂ X Y)

local notation:max "ev(" f ", " x ")" => DFunLike.coe (F := _ →L[ℂ] _) f x

instance : MonoidalCategory Hil.{u} :=
  have ext₀ : ∀ {E F V : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V]
      {p q : Completion (E ⊗[ℂ] F) →L[ℂ] V},
      (∀ x y, p ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) = q (x ⊗ₜ[ℂ] y)) → p = q :=
    fun {_ _ _ _ _ _ _ _ _ p q} h => by
      ext a
      induction a using Completion.induction_on with
      | hp => exact isClosed_eq p.continuous q.continuous
      | ih t =>
        induction t using TensorProduct.induction_on with
        | zero => rw [Completion.coe_zero, map_zero, map_zero]
        | tmul x y => exact h x y
        | add s t hs ht => rw [Completion.coe_add, map_add, map_add, hs, ht]
  have ext₂ : ∀ {X Y V : Hil.{u}} {p q : X ⊗ Y ⟶ V},
      (∀ x y, ev(p, tmulL X Y x y) = ev(q, tmulL X Y x y)) → p = q := fun h => ext₀ h
  have ext₃ : ∀ {X Y Z V : Hil.{u}} {p q : (X ⊗ Y) ⊗ Z ⟶ V},
      (∀ x y z, ev(p, tmulL _ Z (tmulL X Y x y) z) = ev(q, tmulL _ Z (tmulL X Y x y) z)) →
        p = q := fun {X Y Z _ p q} h =>
    ext₂ fun a z => congr($(ext₂ (p := ContinuousLinearMap.comp p ((tmulL (X ⊗ Y) Z).flip z))
      (q := ContinuousLinearMap.comp q ((tmulL (X ⊗ Y) Z).flip z)) fun x y => h x y z) a)
  have ext₄ : ∀ {W X Y Z V : Hil.{u}} {p q : ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ V},
      (∀ w x y z, ev(p, tmulL _ Z (tmulL _ Y (tmulL W X w x) y) z) =
        ev(q, tmulL _ Z (tmulL _ Y (tmulL W X w x) y) z)) → p = q :=
    fun {W X Y Z _ p q} h => ext₃ fun a y z => congr($(ext₂
      (p := (ContinuousLinearMap.comp p ((tmulL _ Z).flip z)).comp ((tmulL (W ⊗ X) Y).flip y))
      (q := (ContinuousLinearMap.comp q ((tmulL _ Z).flip z)).comp ((tmulL (W ⊗ X) Y).flip y))
      fun w x => h w x y z) a)
  have comp_ev : ∀ {X Y Z : Hil.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X),
      ev(f ≫ g, x) = ev(g, ev(f, x)) := fun _ _ _ => rfl
  have id_ev : ∀ {X : Hil.{u}} (x : X), ev(𝟙 X, x) = x := fun _ => rfl
  have tensor_ev : ∀ {X₁ Y₁ X₂ Y₂ : Hil.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (x : X₁)
      (y : X₂), ev(f ⊗ₘ g, tmulL X₁ X₂ x y) = tmulL Y₁ Y₂ ev(f, x) ev(g, y) := fun f g x y =>
    (ContinuousLinearMap.completion_apply_coe (TensorProduct.mapL f g) (x ⊗ₜ y)).trans
      (congrArg _ (TensorProduct.mapL_tmul f g x y))
  have whiskerLeft_ev : ∀ {X Y₁ Y₂ : Hil.{u}} (g : Y₁ ⟶ Y₂) (x : X) (y : Y₁),
      ev(X ◁ g, tmulL X Y₁ x y) = tmulL X Y₂ x ev(g, y) := fun g x y => tensor_ev (𝟙 _) g x y
  have whiskerRight_ev : ∀ {X₁ X₂ Y : Hil.{u}} (f : X₁ ⟶ X₂) (x : X₁) (y : Y),
      ev(f ▷ Y, tmulL X₁ Y x y) = tmulL X₂ Y ev(f, x) y := fun f x y => tensor_ev f (𝟙 _) x y
  have congr_coe : ∀ {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : E →ₗᵢ[ℂ] F) (hf : DenseRange f)
      (x : E), completionCongr f hf x = (f x : Completion F) := fun f _ x =>
    ContinuousLinearMap.completion_apply_coe f.toContinuousLinearMap x
  have self_coe : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (x : E), completionEquivSelf (x : Completion E) = x := fun x => by
    simp only [completionEquivSelf, LinearIsometryEquiv.symm_apply_eq,
      LinearIsometryEquiv.coe_ofSurjective, Completion.coe_toComplₗᵢ]
  have assoc_ev : ∀ {X Y Z : Hil.{u}} (x : X) (y : Y) (z : Z),
      ev((α_ X Y Z).hom, tmulL _ Z (tmulL X Y x y) z) = tmulL X _ x (tmulL Y Z y z) :=
    fun {X Y Z} x y z => by
      change completionAssoc X Y Z
        ((((x ⊗ₜ[ℂ] y : X ⊗[ℂ] Y) : Completion (X ⊗[ℂ] Y)) ⊗ₜ[ℂ] z : _ ⊗[ℂ] Z) : Completion _) =
          ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : Y ⊗[ℂ] Z) : Completion (Y ⊗[ℂ] Z)) : X ⊗[ℂ] _) : Completion _)
      unfold completionAssoc
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
      rw [(LinearIsometryEquiv.symm_apply_eq _).2 (ContinuousLinearMap.completion_apply_coe
        (TensorProduct.mapIsometry (Completion.toComplₗᵢ : X ⊗[ℂ] Y →ₗᵢ[ℂ] _)
          (LinearIsometry.id : Z →ₗᵢ[ℂ] Z)).toContinuousLinearMap ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)).symm]
      exact (congrArg _ (ContinuousLinearMap.completion_apply_coe _ _)).trans
        (ContinuousLinearMap.completion_apply_coe _ _)
  have lid_ev : ∀ {X : Hil.{u}} (c : (𝟙_ Hil.{u} : Hil.{u}))
      (x : X), ev((λ_ X).hom, tmulL _ X c x) = (ULift.down c : ℂ) • x := fun {X} c x => by
    change completionLid X ((c ⊗ₜ[ℂ] x : ULift.{u} ℂ ⊗[ℂ] X) : Completion _) = _
    rw [completionLid, LinearIsometryEquiv.trans_apply, completionCongrEquiv]
    exact (congrArg completionEquivSelf (congr_coe _ _ (c ⊗ₜ[ℂ] x))).trans (self_coe _)
  have rid_ev : ∀ {X : Hil.{u}} (x : X) (c : (𝟙_ Hil.{u} :
      Hil.{u})), ev((ρ_ X).hom, tmulL X _ x c) = (ULift.down c : ℂ) • x :=
    fun {X} x c => by
      change completionRid X ((x ⊗ₜ[ℂ] c : X ⊗[ℂ] ULift.{u} ℂ) : Completion _) = _
      rw [completionRid, LinearIsometryEquiv.trans_apply, completionCongrEquiv]
      exact (congrArg completionEquivSelf (congr_coe _ _ (x ⊗ₜ[ℂ] c))).trans (self_coe _)
  { tensorHom_def f g := ext₂ fun x y => by
      simp only [tensor_ev, comp_ev, whiskerRight_ev, whiskerLeft_ev]
    id_tensorHom_id X Y := ext₂ fun x y => by simp only [tensor_ev, id_ev]
    tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := ext₂ fun x y => by
      simp only [tensor_ev, comp_ev]
    whiskerLeft_id X Y := ext₂ fun x y => by simp only [whiskerLeft_ev, id_ev]
    id_whiskerRight X Y := ext₂ fun x y => by simp only [whiskerRight_ev, id_ev]
    associator_naturality f₁ f₂ f₃ := ext₃ fun x y z => by
      simp only [comp_ev, tensor_ev, assoc_ev]
    leftUnitor_naturality f := ext₂ fun c x => by
      simp only [comp_ev, whiskerLeft_ev, lid_ev, map_smul]
    rightUnitor_naturality f := ext₂ fun x c => by
      simp only [comp_ev, whiskerRight_ev, rid_ev, map_smul]
    pentagon W X Y Z := ext₄ fun w x y z => by
      simp only [comp_ev, whiskerRight_ev, whiskerLeft_ev, assoc_ev]
    triangle X Y := ext₃ fun x c y => by
      simp only [comp_ev, assoc_ev, whiskerLeft_ev, lid_ev, map_smul, whiskerRight_ev, rid_ev,
        smul_apply] }

instance : SymmetricCategory Hil.{u} :=
  have ext₀ : ∀ {E F V : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V]
      {p q : Completion (E ⊗[ℂ] F) →L[ℂ] V},
      (∀ x y, p ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) = q (x ⊗ₜ[ℂ] y)) → p = q :=
    fun {_ _ _ _ _ _ _ _ _ p q} h => by
      ext a
      induction a using Completion.induction_on with
      | hp => exact isClosed_eq p.continuous q.continuous
      | ih t =>
        induction t using TensorProduct.induction_on with
        | zero => rw [Completion.coe_zero, map_zero, map_zero]
        | tmul x y => exact h x y
        | add s t hs ht => rw [Completion.coe_add, map_add, map_add, hs, ht]
  have ext₂ : ∀ {X Y V : Hil.{u}} {p q : X ⊗ Y ⟶ V},
      (∀ x y, ev(p, tmulL X Y x y) = ev(q, tmulL X Y x y)) → p = q := fun h => ext₀ h
  have ext₃ : ∀ {X Y Z V : Hil.{u}} {p q : (X ⊗ Y) ⊗ Z ⟶ V},
      (∀ x y z, ev(p, tmulL _ Z (tmulL X Y x y) z) = ev(q, tmulL _ Z (tmulL X Y x y) z)) →
        p = q := fun {X Y Z _ p q} h =>
    ext₂ fun a z => congr($(ext₂ (p := ContinuousLinearMap.comp p ((tmulL (X ⊗ Y) Z).flip z))
      (q := ContinuousLinearMap.comp q ((tmulL (X ⊗ Y) Z).flip z)) fun x y => h x y z) a)
  have ext₃' : ∀ {X Y Z V : Hil.{u}} {p q : X ⊗ (Y ⊗ Z) ⟶ V},
      (∀ x y z, ev(p, tmulL X _ x (tmulL Y Z y z)) = ev(q, tmulL X _ x (tmulL Y Z y z))) →
        p = q := fun {X Y Z _ p q} h =>
    ext₂ fun x a => congr($(ext₂ (p := ContinuousLinearMap.comp p (tmulL X (Y ⊗ Z) x))
      (q := ContinuousLinearMap.comp q (tmulL X (Y ⊗ Z) x)) fun y z => h x y z) a)
  have comp_ev : ∀ {X Y Z : Hil.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X),
      ev(f ≫ g, x) = ev(g, ev(f, x)) := fun _ _ _ => rfl
  have id_ev : ∀ {X : Hil.{u}} (x : X), ev(𝟙 X, x) = x := fun _ => rfl
  have tensor_ev : ∀ {X₁ Y₁ X₂ Y₂ : Hil.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (x : X₁)
      (y : X₂), ev(f ⊗ₘ g, tmulL X₁ X₂ x y) = tmulL Y₁ Y₂ ev(f, x) ev(g, y) := fun f g x y =>
    (ContinuousLinearMap.completion_apply_coe (TensorProduct.mapL f g) (x ⊗ₜ y)).trans
      (congrArg _ (TensorProduct.mapL_tmul f g x y))
  have whiskerLeft_ev : ∀ {X Y₁ Y₂ : Hil.{u}} (g : Y₁ ⟶ Y₂) (x : X) (y : Y₁),
      ev(X ◁ g, tmulL X Y₁ x y) = tmulL X Y₂ x ev(g, y) := fun g x y => tensor_ev (𝟙 _) g x y
  have whiskerRight_ev : ∀ {X₁ X₂ Y : Hil.{u}} (f : X₁ ⟶ X₂) (x : X₁) (y : Y),
      ev(f ▷ Y, tmulL X₁ Y x y) = tmulL X₂ Y ev(f, x) y := fun f x y => tensor_ev f (𝟙 _) x y
  have congr_coe : ∀ {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : E →ₗᵢ[ℂ] F) (hf : DenseRange f)
      (x : E), completionCongr f hf x = (f x : Completion F) := fun f _ x =>
    ContinuousLinearMap.completion_apply_coe f.toContinuousLinearMap x
  have assoc_ev : ∀ {X Y Z : Hil.{u}} (x : X) (y : Y) (z : Z),
      ev((α_ X Y Z).hom, tmulL _ Z (tmulL X Y x y) z) = tmulL X _ x (tmulL Y Z y z) :=
    fun {X Y Z} x y z => by
      change completionAssoc X Y Z
        ((((x ⊗ₜ[ℂ] y : X ⊗[ℂ] Y) : Completion (X ⊗[ℂ] Y)) ⊗ₜ[ℂ] z : _ ⊗[ℂ] Z) : Completion _) =
          ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : Y ⊗[ℂ] Z) : Completion (Y ⊗[ℂ] Z)) : X ⊗[ℂ] _) : Completion _)
      unfold completionAssoc
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
      rw [(LinearIsometryEquiv.symm_apply_eq _).2 (ContinuousLinearMap.completion_apply_coe
        (TensorProduct.mapIsometry (Completion.toComplₗᵢ : X ⊗[ℂ] Y →ₗᵢ[ℂ] _)
          (LinearIsometry.id : Z →ₗᵢ[ℂ] Z)).toContinuousLinearMap ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)).symm]
      exact (congrArg _ (ContinuousLinearMap.completion_apply_coe _ _)).trans
        (ContinuousLinearMap.completion_apply_coe _ _)
  have assoc_inv_ev : ∀ {X Y Z : Hil.{u}} (x : X) (y : Y) (z : Z),
      ev((α_ X Y Z).inv, tmulL X _ x (tmulL Y Z y z)) = tmulL _ Z (tmulL X Y x y) z :=
    fun x y z => by rw [← assoc_ev, ← comp_ev, Iso.hom_inv_id, id_ev]
  have braid_ev : ∀ {X Y : Hil.{u}} (x : X) (y : Y),
      ev((isoOfLinearIsometryEquiv (braidingEquiv X Y)).hom, tmulL X Y x y) = tmulL Y X y x :=
    fun {X Y} x y => congr_coe (TensorProduct.commIsometry ℂ X Y).toLinearIsometry
      (TensorProduct.commIsometry ℂ X Y).surjective.denseRange (x ⊗ₜ y)
  { braiding X Y := isoOfLinearIsometryEquiv (braidingEquiv X Y)
    braiding_naturality_right X _ _ f := ext₂ fun x y => by
      simp only [comp_ev, whiskerLeft_ev, whiskerRight_ev, braid_ev]
    braiding_naturality_left f Z := ext₂ fun x z => by
      simp only [comp_ev, whiskerLeft_ev, whiskerRight_ev, braid_ev]
    hexagon_forward X Y Z := ext₃ fun x y z => by
      simp only [comp_ev, assoc_ev, braid_ev, whiskerLeft_ev, whiskerRight_ev]
    hexagon_reverse X Y Z := ext₃' fun x y z => by
      simp only [comp_ev, assoc_inv_ev, braid_ev, whiskerLeft_ev, whiskerRight_ev]
    symmetry X Y := ext₂ fun x y => by simp only [comp_ev, braid_ev, id_ev] }

end Hil

namespace LinearMap

/-- A linear functional `μ` makes the finite-dimensional `K`-algebra `A` an *ambialgebra*: the
pairing `(a, b) ↦ μ (a * b)` is nondegenerate and symmetric.

See more: standard textbooks -/
structure IsAmbialgebra (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] (μ : A →ₗ[K] K) :
    Prop where
  /-- The algebra is finite-dimensional. -/
  finite : Module.Finite K A
  /-- The pairing `(a, b) ↦ μ (a * b)` is nondegenerate. -/
  nondegenerate : ((LinearMap.mul K A).compr₂ μ).Nondegenerate
  /-- The pairing is symmetric. -/
  symm : ∀ a b : A, μ (a * b) = μ (b * a)

/-- A linear functional `μ` on a C*-algebra `A` makes `(A, μ)` a *C*-Frobenius algebra* when `A`
is finite-dimensional, the bilinear form `(a, b) ↦ μ (a * b)` is nondegenerate, and
`μ (star a * a)` is a positive real number for every nonzero `a`.

See more: sawin-direct-sum-indecomposable-tqft p.3 -/
structure IsCStarFrobenius {A : Type*} [CStarAlgebra A] (μ : A →ₗ[ℂ] ℂ) : Prop where
  /-- The algebra is finite-dimensional. -/
  finite : FiniteDimensional ℂ A
  /-- The form `(a, b) ↦ μ (a * b)` is nondegenerate. -/
  nondegenerate : ((LinearMap.mul ℂ A).compr₂ μ).Nondegenerate
  /-- The number `μ (star a * a)` is real and positive for `a ≠ 0`. -/
  pos : ∀ a : A, a ≠ 0 → 0 < μ (star a * a)

end LinearMap

/-- The functional `x ↦ x / l` on the algebra `ℂ`, for a real number `l`. -/
def cLambdaCounit (l : ℝ) : ℂ →ₗ[ℂ] ℂ := ((l : ℂ)⁻¹) • LinearMap.id
