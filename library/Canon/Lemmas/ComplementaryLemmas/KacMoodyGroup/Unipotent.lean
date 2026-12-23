import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Moves
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Unipotent operators

The automorphisms `u` of a free module with a basis of weight vectors such that `u - 1` and
`u⁻¹ - 1` move weights only along a transitive relation form a group.
-/

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

/-- If the conjugates of the generators of a group lie in a second group, then the conjugates of all
elements do. -/
lemma conj_mem_of_mem_closure {G : Type*} [Group G] {S : Set G} {H : Subgroup G} {x : G}
    (h : ∀ g ∈ S, x * g * x⁻¹ ∈ H) {g : G} (hg : g ∈ Subgroup.closure S) : x * g * x⁻¹ ∈ H := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one =>
    rw [mul_one, mul_inv_cancel]
    exact one_mem H
  | mul a b _ _ ha hb =>
    rw [show x * (a * b) * x⁻¹ = x * a * x⁻¹ * (x * b * x⁻¹) by group]
    exact mul_mem ha hb
  | inv a _ ha =>
    rw [show x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ by group]
    exact inv_mem ha

section Ring

variable {S : Type*} [Ring S]

lemma mul_sub_one_eq (x y : S) : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by
  noncomm_ring

lemma conj_sub_one (v : Sˣ) (x : S) :
    v * x * (v⁻¹ : Sˣ) - 1 = v * ((x - 1) * (v⁻¹ : Sˣ)) := by
  rw [sub_mul, one_mul, mul_sub, Units.mul_inv, mul_assoc]

lemma conj_sub_self {u u' : S} (h : u * u' = 1) (x : S) :
    u * x * u' - x = ((u - 1) * x - x * (u - 1)) * u' := by
  rw [show (u - 1) * x - x * (u - 1) = u * x - x * u by noncomm_ring, sub_mul, mul_assoc x, h,
    mul_one]

lemma inv_sub_one (v : Sˣ) : ((v⁻¹ : Sˣ) : S) - 1 = -((v⁻¹ : Sˣ) * (v - 1)) := by
  rw [mul_sub, Units.inv_mul, mul_one, neg_sub]

end Ring

variable {R B Y : Type*} [CommRing R]

/-- The automorphisms `u` such that `u - 1` and `u⁻¹ - 1` move weights only along a transitive
relation. -/
def unipotentGroup (R : Type*) [CommRing R] (wt : B → Y) (r : Y → Y → Prop) [IsTrans Y r] :
    Subgroup (Module.End R (B →₀ R))ˣ where
  carrier := {u | Moves wt r ((u : Module.End R (B →₀ R)) - 1) ∧
    Moves wt r (((u⁻¹ : (Module.End R (B →₀ R))ˣ) : Module.End R (B →₀ R)) - 1)}
  one_mem' := by
    have h : Moves wt r ((1 : Module.End R (B →₀ R)) - 1) :=
      (congrArg (Moves wt r) (sub_self (1 : Module.End R (B →₀ R)))).mpr .zero
    exact ⟨h, h⟩
  mul_mem' {u v} hu hv := by
    have h {x y : Module.End R (B →₀ R)} (hx : Moves wt r (x - 1)) (hy : Moves wt r (y - 1)) :
        Moves wt r (x * y - 1) :=
      (congrArg (Moves wt r) (mul_sub_one_eq x y)).mpr
        (((hx.mul hy fun _ _ _ ↦ _root_.trans).add hx).add hy)
    refine ⟨h hu.1 hv.1, ?_⟩
    rw [mul_inv_rev]
    exact h hv.2 hu.2
  inv_mem' {u} hu := ⟨hu.2, (inv_inv u).symm ▸ hu.1⟩

variable {wt : B → Y} {r r' : Y → Y → Prop} [IsTrans Y r] [IsTrans Y r']
  {u v : (Module.End R (B →₀ R))ˣ}

/-- Unipotent operators keep weights or move them along the relation. -/
lemma moves_of_mem_unipotentGroup (hu : u ∈ unipotentGroup R wt r) :
    Moves wt (fun a b ↦ a = b ∨ r a b) (u : Module.End R (B →₀ R)) :=
  (congrArg (Moves wt _) (sub_add_cancel _ (1 : Module.End R (B →₀ R)))).mp
    ((hu.1.mono fun _ _ ↦ Or.inr).add (.one fun _ ↦ .inl rfl))

/-- The difference of an operator that keeps weights and its conjugate by a unipotent operator. -/
lemma moves_conj_sub (hu : u ∈ unipotentGroup R wt r) {x : Module.End R (B →₀ R)}
    (hx : Moves wt (· = ·) x) :
    Moves wt r ((u * x * (u⁻¹ : (Module.End R (B →₀ R))ˣ) : Module.End R (B →₀ R)) - x) := by
  have h1 := hu.1.mul (r'' := r) hx fun _ _ _ h h' ↦ h ▸ h'
  have h2 := hx.mul (r'' := r) hu.1 fun _ _ _ h h' ↦ h' ▸ h
  refine (congrArg (Moves wt _) (conj_sub_self u.mul_inv x)).mpr
    ((h1.sub h2).mul (moves_of_mem_unipotentGroup (inv_mem hu)) ?_)
  rintro a b c (rfl | h) h'
  exacts [h', _root_.trans h h']

/-- A criterion that needs `u - 1` and less about the inverse. -/
lemma mem_unipotentGroup {s : Y → Y → Prop} (hu : Moves wt r ((u : Module.End R (B →₀ R)) - 1))
    (hu' : Moves wt s ((u⁻¹ : (Module.End R (B →₀ R))ˣ) : Module.End R (B →₀ R)))
    (h : ∀ a b c, r a b → s b c → r a c) : u ∈ unipotentGroup R wt r := by
  have h1 := inv_sub_one (S := Module.End R (B →₀ R)) u
  exact ⟨hu, (congrArg (Moves wt r) h1).mpr (hu'.mul hu h).neg⟩

/-- Unipotent operators for a weaker relation. -/
lemma unipotentGroup_mono (h : ∀ a b, r a b → r' a b) :
    unipotentGroup R wt r ≤ unipotentGroup R wt r' := fun _ hu ↦ ⟨hu.1.mono h, hu.2.mono h⟩

/-- Conjugates of unipotent operators are unipotent. -/
lemma conj_mem_unipotentGroup {s s' : Y → Y → Prop}
    (hv : Moves wt s (v : Module.End R (B →₀ R)))
    (hv' : Moves wt s' ((v⁻¹ : (Module.End R (B →₀ R))ˣ) : Module.End R (B →₀ R)))
    (h : ∀ a b c d, s' a b → r b c → s c d → r' a d) (hu : u ∈ unipotentGroup R wt r) :
    v * u * v⁻¹ ∈ unipotentGroup R wt r' := by
  have h1 (x : (Module.End R (B →₀ R))ˣ) (hx : Moves wt r ((x : Module.End R (B →₀ R)) - 1)) :
      Moves wt r' (((v * x * v⁻¹ : (Module.End R (B →₀ R))ˣ) : Module.End R (B →₀ R)) - 1) := by
    have h2 := conj_sub_one v (x : Module.End R (B →₀ R))
    rw [Units.val_mul, Units.val_mul]
    have h3 := hx.mul (r'' := fun a c ↦ ∃ b, s' a b ∧ r b c) hv' fun _ b _ h' h'' ↦ ⟨b, h', h''⟩
    exact (congrArg (Moves wt r') h2).mpr (hv.mul h3 fun _ _ _ ⟨_, h', h''⟩ ↦ h _ _ _ _ h' h'')
  refine ⟨h1 u hu.1, ?_⟩
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  exact h1 _ hu.2

/-- An operator that is unipotent for two relations without common pairs is the identity. -/
lemma eq_one_of_mem_unipotentGroup (h : ∀ a b, r a b → ¬r' a b) (hu : u ∈ unipotentGroup R wt r)
    (hu' : u ∈ unipotentGroup R wt r') : u = 1 := by
  refine Units.ext (sub_eq_zero.1 (lhom_ext' fun b ↦ LinearMap.ext_ring (Finsupp.ext fun b' ↦ ?_)))
  by_contra hb
  exact h _ _ (hu.1 b b' hb) (hu'.1 b b' hb)

end ComplementaryLemmas.KacMoodyGroup
