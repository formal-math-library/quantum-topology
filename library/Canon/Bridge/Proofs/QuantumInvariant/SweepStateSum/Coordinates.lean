/-
Coordinates of crossings with a strand that points down.
-/
import Canon.Bridge.Proofs.QuantumInvariant.SweepStateSum.Lines

/-!
# Crossings with a dual strand

In a ribbon category of modules the crossing of a module with a dual module is the crossing with
the module itself, turned by a right angle.  With a basis of the module its coefficients are those
of the other crossing; if the dual module comes from the lower right they also have a factor from
the second duality.

## Main definitions

* `Canon.SlicedTangle.basisVec`, `Canon.SlicedTangle.basisForm`: a basis whose indices are some of
  the elements of a type, extended by zero.
* `Canon.SlicedTangle.dualForm`: the evaluation at a vector of a basis, as a form on the dual.

## Main results

* `Canon.SlicedTangle.formTensor_crossing_dual_left`
* `Canon.SlicedTangle.formTensor_crossing_dual_right`
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v

noncomputable section

namespace Canon.SlicedTangle

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A strand over a pairing moves from its left leg to its right leg. -/
theorem braiding_hom_whiskerRight_pairing {A B : C} (Z : C) (e : A ⊗ B ⟶ 𝟙_ C) :
    (β_ A Z).hom ▷ B ≫ (α_ Z A B).hom ≫ Z ◁ e ≫ (ρ_ Z).hom =
      (α_ A Z B).hom ≫ A ◁ (β_ B Z).inv ≫ (α_ A B Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom := by
  have h : (β_ A Z).hom ▷ B ≫ (α_ Z A B).hom =
      (α_ A Z B).hom ≫ A ◁ (β_ B Z).inv ≫ (α_ A B Z).inv ≫ (β_ (A ⊗ B) Z).hom := by simp
  rw [reassoc_of% h, ← BraidedCategory.braiding_naturality_left_assoc]
  simp

/-- A strand under a pairing moves from its left leg to its right leg. -/
theorem braiding_inv_whiskerRight_pairing {A B : C} (Z : C) (e : A ⊗ B ⟶ 𝟙_ C) :
    (β_ Z A).inv ▷ B ≫ (α_ Z A B).hom ≫ Z ◁ e ≫ (ρ_ Z).hom =
      (α_ A Z B).hom ≫ A ◁ (β_ Z B).hom ≫ (α_ A B Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom := by
  have h : (β_ Z A).inv ▷ B ≫ (α_ Z A B).hom =
      (α_ A Z B).hom ≫ A ◁ (β_ Z B).hom ≫ (α_ A B Z).inv ≫ (β_ Z (A ⊗ B)).inv := by simp
  rw [reassoc_of% h, ← BraidedCategory.braiding_inv_naturality_left_assoc]
  simp

end Slide

section Forms

variable {k U V W : Type*} [CommRing k] [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]

/-- The form that pairs with a vector on the right. -/
def pairWith (e : U ⊗[k] V →ₗ[k] k) (v : V) : U →ₗ[k] k :=
  e ∘ₗ (TensorProduct.mk k U V).flip v

/-- The form that pairs with a vector on the left. -/
def pairFrom (e : U ⊗[k] V →ₗ[k] k) (u : U) : V →ₗ[k] k :=
  e ∘ₗ TensorProduct.mk k U V u

theorem formTensor_pairWith (e : U ⊗[k] V →ₗ[k] k) (f : W →ₗ[k] k) (v : V) (w : W ⊗[k] U) :
    formTensor f (pairWith e v) w = f (TensorProduct.rid k W
      (TensorProduct.map LinearMap.id e (TensorProduct.assoc k W U V (w ⊗ₜ v)))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul w u => simp [formTensor_tmul, pairWith, mul_comm]
  | add w w' h h' => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add, h, h']

theorem formTensor_pairFrom (e : U ⊗[k] V →ₗ[k] k) (f : W →ₗ[k] k) (u : U) (w : V ⊗[k] W) :
    formTensor (pairFrom e u) f w = f (TensorProduct.lid k W
      (TensorProduct.map e LinearMap.id ((TensorProduct.assoc k U V W).symm (u ⊗ₜ w)))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => simp [formTensor_tmul, pairFrom]
  | add w w' h h' => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, map_add, h, h']

theorem formTensor_smul_left (c : k) (φ : U →ₗ[k] k) (ψ : V →ₗ[k] k) :
    formTensor (c • φ) ψ = c • formTensor φ ψ :=
  TensorProduct.ext' fun u v => by simp [formTensor_tmul, mul_assoc]

theorem formTensor_unit (φ : U →ₗ[k] k) (ψ : V →ₗ[k] k) :
    formTensor φ (formTensor ψ LinearMap.id) ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.rid k V).symm.toLinearMap = formTensor φ ψ :=
  TensorProduct.ext' fun u v => by simp [formTensor_tmul]

variable {ι : Type*} {p : ι → Prop} [DecidablePred p] (b : Module.Basis {x // p x} k V)

/-- The vector of a basis with the index `x`, zero if there is none. -/
def basisVec (x : ι) : V := if h : p x then b ⟨x, h⟩ else 0

/-- The coordinate with the index `x`, zero if there is none. -/
def basisForm (x : ι) : V →ₗ[k] k := if h : p x then b.coord ⟨x, h⟩ else 0

theorem basisVec_of_mem {x : ι} (h : p x) : basisVec b x = b ⟨x, h⟩ := dif_pos h

theorem basisForm_of_mem {x : ι} (h : p x) : basisForm b x = b.coord ⟨x, h⟩ := dif_pos h

theorem basisForm_eq_zero {x : ι} (h : ¬ p x) : basisForm b x = 0 := dif_neg h

theorem basisForm_basisVec [DecidableEq ι] (x y : ι) :
    basisForm b x (basisVec b y) = if x = y ∧ p x then 1 else 0 := by
  by_cases hx : p x
  · by_cases hy : p y
    · simp [basisForm, basisVec, hx, hy, Finsupp.single_apply, eq_comm]
    · rw [if_neg fun h : x = y ∧ p x => hy (h.1 ▸ h.2)]
      simp [basisVec, hy]
  · simp [basisForm, hx]

variable [Fintype ι]

theorem sum_basisForm_smul (v : V) : ∑ x, basisForm b x v • basisVec b x = v := by
  rw [← Finset.sum_filter_of_ne (p := p) fun x _ h => by
      by_contra hx
      simp [basisForm, hx] at h,
    Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ Finset.univ.filter p ↔ p x)]
  conv_rhs => rw [← b.sum_repr v]
  exact Finset.sum_congr rfl fun x _ => by simp [basisForm, basisVec, x.2]

theorem eq_sum_basisForm (g : V →ₗ[k] k) :
    g = ∑ x, g (basisVec b x) • basisForm b x := by
  refine LinearMap.ext fun v => ?_
  conv_lhs => rw [← sum_basisForm_smul b v]
  simp [LinearMap.sum_apply, mul_comm]

theorem apply_eq_sum (g : V →ₗ[k] k) (v : V) :
    g v = ∑ x, g (basisVec b x) * basisForm b x v := by
  conv_lhs => rw [eq_sum_basisForm b g]
  simp [LinearMap.sum_apply]

end Forms

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
  {Q : ObjectProperty (Hopf.FDRep k A)} [Q.IsMonoidal]

section Pairing

variable (X Y : Q.FullSubcategory) [ExactPairing X Y]

theorem formTensor_coevaluation (f : X.obj.V →ₗ[k] k) (x : X.obj.V) :
    formTensor f (pairWith (U := Y.obj.V) (V := X.obj.V) (ε_ X Y).hom.1 x)
      ((η_ X Y).hom.1 (1 : k)) = f x := by
  refine (formTensor_pairWith _ f x _).trans ?_
  have h := LinearMap.congr_fun (congrArg (fun g : 𝟙_ Q.FullSubcategory ⊗ X ⟶ X => g.hom.1)
    (show η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = (λ_ X).hom by
      rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id]))
      ((1 : k) ⊗ₜ[k] x)
  exact (congrArg f h).trans (congrArg f (one_smul k x))

theorem formTensor_coevaluation' (g : Y.obj.V →ₗ[k] k) (y : Y.obj.V) :
    formTensor (pairFrom (U := Y.obj.V) (V := X.obj.V) (ε_ X Y).hom.1 y) g
      ((η_ X Y).hom.1 (1 : k)) = g y := by
  refine (formTensor_pairFrom _ g y _).trans ?_
  have h := LinearMap.congr_fun (congrArg (fun g : Y ⊗ 𝟙_ Q.FullSubcategory ⟶ Y => g.hom.1)
    (show Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom = (ρ_ Y).hom by
      rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]))
      (y ⊗ₜ[k] (1 : k))
  exact (congrArg g h).trans (congrArg g (one_smul k y))

end Pairing

variable [BraidedCategory Q.FullSubcategory]

/-- The crossing of two modules, the first one on top for `true` and the second one for `false`. -/
def crossing (X Y : Q.FullSubcategory) : Bool → (X ⊗ Y ⟶ Y ⊗ X)
  | true => (β_ X Y).hom
  | false => (β_ Y X).inv

theorem formTensor_crossing {X Y Z : Q.FullSubcategory} (e : X ⊗ Y ⟶ 𝟙_ Q.FullSubcategory)
    (f : Z.obj.V →ₗ[k] k) (x : X.obj.V) (y : Y.obj.V) (z : Z.obj.V) (o : Bool) :
    formTensor f (pairWith (U := X.obj.V) (V := Y.obj.V) e.hom.1 y)
        ((crossing X Z o).hom.1 (x ⊗ₜ[k] z)) =
      formTensor (pairFrom (U := X.obj.V) (V := Y.obj.V) e.hom.1 x) f
        ((crossing Z Y (!o)).hom.1 (z ⊗ₜ[k] y)) := by
  refine (formTensor_pairWith _ f y _).trans (Eq.trans ?_ (formTensor_pairFrom _ f x _).symm)
  cases o
  · exact congrArg f (LinearMap.congr_fun (congrArg (fun g : (X ⊗ Z) ⊗ Y ⟶ Z => g.hom.1)
      (braiding_inv_whiskerRight_pairing Z e)) ((x ⊗ₜ[k] z) ⊗ₜ[k] y))
  · exact congrArg f (LinearMap.congr_fun (congrArg (fun g : (X ⊗ Z) ⊗ Y ⟶ Z => g.hom.1)
      (braiding_hom_whiskerRight_pairing Z e)) ((x ⊗ₜ[k] z) ⊗ₜ[k] y))

variable [RightRigidCategory Q.FullSubcategory]

/-- The evaluation at a vector of a basis, as a form on the dual. -/
def dualForm {X : Q.FullSubcategory} {ι : Type*} {p : ι → Prop} [DecidablePred p]
    (b : Module.Basis {x // p x} k X.obj.V) (x : ι) : (Xᘁ : Q.FullSubcategory).obj.V →ₗ[k] k :=
  pairWith (U := (Xᘁ : Q.FullSubcategory).obj.V) (V := X.obj.V) (ε_ X Xᘁ).hom.1 (basisVec b x)

section Rotation

variable {X Z : Q.FullSubcategory} {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]
  (b : Module.Basis {x // p x} k X.obj.V) (o : Bool) (f : Z.obj.V →ₗ[k] k)
  (u : (Xᘁ : Q.FullSubcategory).obj.V) (z : Z.obj.V)

/-- A strand from the lower left that points down. -/
theorem formTensor_crossing_dual_left (x' : ι) :
    formTensor f (dualForm b x') ((crossing Xᘁ Z o).hom.1 (u ⊗ₜ[k] z)) =
      ∑ x, dualForm b x u * formTensor (basisForm b x) f
        ((crossing Z X (!o)).hom.1 (z ⊗ₜ[k] basisVec b x')) := by
  refine (formTensor_crossing (ε_ X Xᘁ) f u (basisVec b x') z o).trans ?_
  rw [eq_sum_basisForm b (pairFrom (U := (Xᘁ : Q.FullSubcategory).obj.V) (V := X.obj.V)
    (ε_ X Xᘁ).hom.1 u), formTensor_sum_left]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

variable [RibbonCategory Q.FullSubcategory] {g : ι → kˣ}
  (hg : ∀ x, pairFrom (U := X.obj.V) (V := (Xᘁ : Q.FullSubcategory).obj.V)
    (RibbonCategory.leftEvaluation X).hom.1 (basisVec b x) = (g x : k) • dualForm b x)

include hg in
/-- The evaluation of the second duality as a form on the module. -/
theorem pairWith_leftEvaluation :
    pairWith (U := X.obj.V) (V := (Xᘁ : Q.FullSubcategory).obj.V)
      (RibbonCategory.leftEvaluation X).hom.1 u =
        ∑ x, ((g x : k) * dualForm b x u) • basisForm b x := by
  refine (eq_sum_basisForm b _).trans (Finset.sum_congr rfl fun x _ => ?_)
  exact congrArg (· • basisForm b x) (LinearMap.congr_fun (hg x) u)

include hg in
/-- A strand from the lower right that points down. -/
theorem formTensor_crossing_dual_right (y' : ι) :
    formTensor (dualForm b y') f ((crossing Z Xᘁ o).hom.1 (z ⊗ₜ[k] u)) =
      ∑ y, (g y * (g y')⁻¹ : kˣ) * dualForm b y u * formTensor f (basisForm b y)
        ((crossing X Z (!o)).hom.1 (basisVec b y' ⊗ₜ[k] z)) := by
  have h := formTensor_crossing (RibbonCategory.leftEvaluation X) f (basisVec b y') u z (!o)
  rw [hg, pairWith_leftEvaluation b u hg, Bool.not_not, formTensor_sum_right, formTensor_smul_left]
    at h
  refine (inv_mul_eq_iff_eq_mul₀ (g y').ne_zero |>.2 h).symm.trans ?_
  rw [LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, Units.val_mul, Units.val_inv_eq_inv_val]
  ring

end Rotation

end Canon.SlicedTangle

end
