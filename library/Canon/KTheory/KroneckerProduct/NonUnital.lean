/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.KroneckerProduct
import Canon.Lemmas.KTheory.Banach.Functorial
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The equivariant `K_0` of algebras without unit and of tensor products

A group acts on an algebra `A` without unit by algebra maps `a g`, and on the algebra `A⁺` with a
unit adjoined by maps `α g` that extend them.  The group `K_0^G(A)` consists of the classes over
`A⁺` of rank zero.  For a second such algebra `B` the group acts on `A ⊗ B` too, and `(A ⊗ B)⁺` lies
in `A⁺ ⊗ B⁺`.

## Main definitions

* `KTheory.nonUnitalK0`: the group `K_0^G(A)`.
* `KTheory.nonUnitalK0Map`: the map of these groups that an equivariant map of algebras induces.
* `KTheory.tensorMaps`: the maps of two algebras with unit to their tensor product.
* `KTheory.tensorInclusion`: the inclusion of `(A ⊗ B)⁺` in `A⁺ ⊗ B⁺`.
-/

noncomputable section

open scoped TensorProduct

namespace KTheory

section Unital

variable {G R S : Type*} [Group G] [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
  (α : G →* (R →ₐ[ℂ] R)) (β : G →* (S →ₐ[ℂ] S))

/-- The action of a group on the tensor product of two algebras. -/
def tensorAction : G →* (R ⊗[ℂ] S →ₐ[ℂ] R ⊗[ℂ] S) where
  toFun g := Algebra.TensorProduct.map (α g) (β g)
  map_one' := by
    rw [map_one, map_one]
    exact Algebra.TensorProduct.map_id
  map_mul' g h := by
    rw [map_mul, map_mul]
    exact Algebra.TensorProduct.map_comp _ _ _ _

/-- The maps `r ↦ r ⊗ 1` and `s ↦ 1 ⊗ s` to the tensor product. -/
def tensorMaps : CommutingMaps α β (tensorAction α β) where
  left := Algebra.TensorProduct.includeLeft
  right := Algebra.TensorProduct.includeRight
  left_comm g r := by simp [tensorAction]
  right_comm g s := by simp [tensorAction]
  commute r s := by simp [Commute, SemiconjBy]

end Unital

variable {A B C A' B' : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
  [NonUnitalRing A'] [Module ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
  [NonUnitalRing B'] [Module ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']

/-- The tensor product of two maps of algebras, which need no unit. -/
def tensorMap (f : A →ₙₐ[ℂ] A') (g : B →ₙₐ[ℂ] B') : A ⊗[ℂ] B →ₙₐ[ℂ] A' ⊗[ℂ] B' where
  __ := TensorProduct.map (f : A →ₗ[ℂ] A') (g : B →ₗ[ℂ] B')
  map_zero' := map_zero _
  map_mul' x y := by
    change TensorProduct.map (f : A →ₗ[ℂ] A') (g : B →ₗ[ℂ] B') (x * y) =
      TensorProduct.map (f : A →ₗ[ℂ] A') (g : B →ₗ[ℂ] B') x *
        TensorProduct.map (f : A →ₗ[ℂ] A') (g : B →ₗ[ℂ] B') y
    induction x with
    | zero => simp
    | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
    | tmul a b =>
      induction y with
      | zero => simp
      | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
      | tmul a' b' => simp

/-- The tensor product of two maps on a tensor. -/
@[simp]
theorem tensorMap_tmul (f : A →ₙₐ[ℂ] A') (g : B →ₙₐ[ℂ] B') (a : A) (b : B) :
    tensorMap f g (a ⊗ₜ b) = f a ⊗ₜ g b :=
  rfl

variable (A B) in
/-- The map `(A ⊗ B)⁺ → A⁺ ⊗ B⁺` of algebras with a unit adjoined. -/
def tensorInclusion : Unitization ℂ (A ⊗[ℂ] B) →ₐ[ℂ] Unitization ℂ A ⊗[ℂ] Unitization ℂ B :=
  Unitization.lift
    (tensorMap (Unitization.inrNonUnitalAlgHom ℂ A) (Unitization.inrNonUnitalAlgHom ℂ B))

/-- A map of algebras without unit, extended to the algebras with a unit adjoined. -/
def unitExtension (f : A →ₙₐ[ℂ] B) : Unitization ℂ A →ₐ[ℂ] Unitization ℂ B :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ B).comp f)

/-- The extended map on the algebra. -/
@[simp]
theorem unitExtension_coe (f : A →ₙₐ[ℂ] B) (a : A) :
    unitExtension f (a : Unitization ℂ A) = (f a : Unitization ℂ B) := by
  simp [unitExtension]

variable {G : Type*} [Group G] {α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A)}
  {β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B)}
  {γ : G →* (Unitization ℂ C →ₐ[ℂ] Unitization ℂ C)} {a : G → A →ₙₐ[ℂ] A} {b : G → B →ₙₐ[ℂ] B}
  {c : G → C →ₙₐ[ℂ] C}

/-- An action that preserves the algebra keeps the scalar part. -/
theorem fst_action (ha : ∀ g x, α g (x : A) = (a g x : A)) (g : G) (x : Unitization ℂ A) :
    (α g x).fst = x.fst := by
  induction x with
  | inl_add_inr z x =>
    rw [map_add, ha, ← Unitization.algebraMap_eq_inl, AlgHom.commutes]
    simp

/-- An equivariant map stays equivariant with units adjoined. -/
theorem unitExtension_action (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hc : ∀ g z, γ g (z : C) = (c g z : C)) {f : A →ₙₐ[ℂ] C} (hf : ∀ g x, f (a g x) = c g (f x))
    (g : G) (x : Unitization ℂ A) : unitExtension f (α g x) = γ g (unitExtension f x) :=
  DFunLike.congr_fun (f := (unitExtension f).comp (α g)) (g := (γ g).comp (unitExtension f))
    (Unitization.algHom_ext'' fun x => by simp [ha, hc, hf]) x

/-- The action on `A ⊗ B`, with a unit adjoined, of a group that acts on `A` and `B`. -/
def nonUnitalTensorAction (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) :
    G →* (Unitization ℂ (A ⊗[ℂ] B) →ₐ[ℂ] Unitization ℂ (A ⊗[ℂ] B)) where
  toFun g := unitExtension (tensorMap (a g) (b g))
  map_one' := by
    have ha₁ : ∀ x, a 1 x = x := fun x => Unitization.inr_injective (R := ℂ) (by rw [← ha]; simp)
    have hb₁ : ∀ y, b 1 y = y := fun y => Unitization.inr_injective (R := ℂ) (by rw [← hb]; simp)
    refine Unitization.algHom_ext'' fun t => ?_
    rw [unitExtension_coe, AlgHom.one_apply]
    congr 1
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [map_add, ht, ht']
    | tmul x y => rw [tensorMap_tmul, ha₁, hb₁]
  map_mul' g h := by
    have haₘ : ∀ x, a (g * h) x = a g (a h x) := fun x =>
      Unitization.inr_injective (R := ℂ) (by rw [← ha, ← ha, ← ha]; simp)
    have hbₘ : ∀ y, b (g * h) y = b g (b h y) := fun y =>
      Unitization.inr_injective (R := ℂ) (by rw [← hb, ← hb, ← hb]; simp)
    refine Unitization.algHom_ext'' fun t => ?_
    rw [AlgHom.mul_apply, unitExtension_coe, unitExtension_coe, unitExtension_coe]
    congr 1
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [map_add, ht, ht', map_add, map_add]
    | tmul x y => simp only [tensorMap_tmul, haₘ, hbₘ]

/-- The action on `A ⊗ B`. -/
theorem nonUnitalTensorAction_coe (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) (g : G) (t : A ⊗[ℂ] B) :
    nonUnitalTensorAction ha hb g (t : Unitization ℂ (A ⊗[ℂ] B)) =
      (tensorMap (a g) (b g) t : A ⊗[ℂ] B) :=
  unitExtension_coe _ t

section K0

variable [TopologicalSpace G]

/-- The group `K_0^G(A)` of an algebra without unit: the classes over `A⁺` of rank zero. -/
def nonUnitalK0 (ha : ∀ g x, α g (x : A) = (a g x : A)) : AddSubgroup (equivariantK0 α) :=
  (equivariantK0.map (β := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (Unitization.fstHom ℂ A) (fst_action ha)).ker

/-- The map `K_0^G(A) → K_0^G(C)` that an equivariant map of algebras without unit induces. -/
def nonUnitalK0Map (ha : ∀ g x, α g (x : A) = (a g x : A)) (hc : ∀ g z, γ g (z : C) = (c g z : C))
    (f : A →ₙₐ[ℂ] C) (hf : ∀ g x, f (a g x) = c g (f x)) : nonUnitalK0 ha →+ nonUnitalK0 hc :=
  ((equivariantK0.map (unitExtension f) (unitExtension_action ha hc hf)).comp
    (nonUnitalK0 ha).subtype).codRestrict (nonUnitalK0 hc) fun x =>
      (k0_map_map_eq _ _ (Unitization.fstHom ℂ C) (fst_action hc) _ (fst_action ha) (fun x => by
        simp [unitExtension, Unitization.algebraMap_eq_inl]) x.1).trans x.2

end K0

end KTheory
