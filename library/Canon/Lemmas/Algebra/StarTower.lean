import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The union of a tower of star-algebras

A tower is a sequence `A 0 → A 1 → A 2 → ⋯` of complex star-algebras with unital
star-homomorphisms `f n : A n →⋆ₐ[ℂ] A (n + 1)`. Its union `StarTower.Limit A f` is the direct
limit of the sequence, a complex star-algebra with star-homomorphisms `StarTower.of A f n` from
the levels, which are injective when the `f n` are, and whose ranges `StarTower.level A f n`
increase and exhaust it. Compatible linear maps of the levels extend to the union.

## Main definitions

* `StarTower.leHom A f h`: the composite `A m →⋆ₐ[ℂ] A n` of the connecting maps, for `m ≤ n`.
* `StarTower.Limit A f`: the union.
* `StarTower.of A f n`: the star-homomorphism of the level `n` into the union.
* `StarTower.liftLinear`: the extension of compatible linear maps.
* `StarTower.level A f n`: the range of the level `n`, a star-subalgebra of the union.

This file is a lemma library.
-/

universe v w

namespace StarTower

variable (A : ℕ → Type v) [∀ n, Ring (A n)] [∀ n, StarRing (A n)] [∀ n, Algebra ℂ (A n)]
  (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))

/-- The composite of the connecting maps from the level `m` to the level `n ≥ m`. -/
def leHom {m n : ℕ} (h : m ≤ n) : A m →⋆ₐ[ℂ] A n :=
  Nat.leRecOn (C := fun k => A m →⋆ₐ[ℂ] A k) h (fun {k} φ => (f k).comp φ) (StarAlgHom.id ℂ (A m))

/-- The connecting map from a level of the tower to itself is the identity. -/
@[simp]
theorem leHom_refl (n : ℕ) (a : A n) : leHom A f (le_refl n) a = a := by
  unfold leHom
  rw [Nat.leRecOn_self]
  rfl

/-- The connecting map into level `n + 1` is the connecting map into level `n` followed by `f n`. -/
theorem leHom_succ {m n : ℕ} (h : m ≤ n) (a : A m) :
    leHom A f (Nat.le_succ_of_le h) a = f n (leHom A f h a) := by
  unfold leHom
  rw [Nat.leRecOn_succ h]
  rfl

/-- The connecting map from level `n` to level `n + 1` is the step `f n`. -/
@[simp]
theorem leHom_self_succ (n : ℕ) (a : A n) : leHom A f (Nat.le_succ n) a = f n a := by
  rw [leHom_succ A f (le_refl n), leHom_refl]

/-- Connecting maps compose: for `l ≤ m ≤ n` the two maps compose to the map for `l ≤ n`. -/
theorem leHom_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) (a : A l) :
    leHom A f h' (leHom A f h a) = leHom A f (h.trans h') a := by
  induction h' with
  | refl => simp
  | step h' ih => rw [leHom_succ A f h', ih, ← leHom_succ]

/-- If every step `f n` of the tower is injective, so is every connecting map. -/
theorem leHom_injective (hf : ∀ n, Function.Injective (f n)) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (leHom A f h) := by
  induction h with
  | refl => exact fun a b hab => by simpa using hab
  | step h ih =>
    intro a b hab
    rw [leHom_succ A f h, leHom_succ A f h] at hab
    exact ih (hf _ hab)

/-- The connecting maps make the levels of the tower a directed system. -/
instance directedSystem : DirectedSystem A (fun _ _ h => leHom A f h) where
  map_self _ a := leHom_refl A f _ a
  map_map _ _ _ h h' a := leHom_trans A f h h' a

/-- The union of the tower: the direct limit of the levels along the connecting maps. -/
abbrev Limit : Type v :=
  DirectLimit A (fun _ _ h => leHom A f h)

/-- The star-homomorphism of the level `n` into the union. -/
noncomputable def of (n : ℕ) : A n →⋆ₐ[ℂ] Limit A f :=
  { DirectLimit.Algebra.of (R := ℂ) A (fun _ _ h => leHom A f h) n with
    map_star' := fun _ => (DirectLimit.star_def ..).symm }

/-- The canonical maps into the limit are compatible with the connecting maps. -/
theorem of_leHom {m n : ℕ} (h : m ≤ n) (a : A m) : of A f n (leHom A f h a) = of A f m a :=
  DirectLimit.Algebra.of_f (R := ℂ) (G := A) (f := fun _ _ h => leHom A f h) h a

/-- The canonical maps into the limit are compatible with the steps `f n` of the tower. -/
@[simp]
theorem of_f (n : ℕ) (a : A n) : of A f (n + 1) (f n a) = of A f n a := by
  rw [← leHom_self_succ A f n a, of_leHom]

/-- Every element of the union comes from a level. -/
theorem exists_of (x : Limit A f) : ∃ n a, of A f n a = x := by
  obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk (fun _ _ h => leHom A f h) x
  exact ⟨n, a, rfl⟩

/-- Two elements of the union come from one level. -/
theorem exists_of₂ (x y : Limit A f) : ∃ n a b, of A f n a = x ∧ of A f n b = y := by
  obtain ⟨m, a, rfl⟩ := exists_of A f x
  obtain ⟨n, b, rfl⟩ := exists_of A f y
  exact ⟨max m n, leHom A f (le_max_left m n) a, leHom A f (le_max_right m n) b,
    of_leHom A f _ a, of_leHom A f _ b⟩

/-- A property of the elements of the union holds when it holds for the elements of the
levels. -/
theorem induction_on {P : Limit A f → Prop} (x : Limit A f) (h : ∀ n a, P (of A f n a)) : P x := by
  obtain ⟨n, a, rfl⟩ := exists_of A f x
  exact h n a

/-- A property of pairs of elements of the union holds when it holds for the pairs of elements
of one level. -/
theorem induction_on₂ {P : Limit A f → Limit A f → Prop} (x y : Limit A f)
    (h : ∀ n a b, P (of A f n a) (of A f n b)) : P x y := by
  obtain ⟨n, a, b, rfl, rfl⟩ := exists_of₂ A f x y
  exact h n a b

/-- The levels embed in the union when the connecting maps are injective. -/
theorem of_injective (hf : ∀ n, Function.Injective (f n)) (n : ℕ) :
    Function.Injective (of A f n) :=
  DirectLimit.mk_injective (fun _ _ h => leHom A f h)
    (fun _ _ h => leHom_injective A f hf h) n

section Lift

variable {A f}
variable {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B]

/-- A family of functions compatible with the steps `f n` is compatible with every connecting map.
-/
theorem apply_leHom_of_forall {X : Type*} (g : ∀ n, A n → X)
    (hg : ∀ n a, g (n + 1) (f n a) = g n a) {m n : ℕ} (h : m ≤ n) (a : A m) :
    g n (leHom A f h a) = g m a := by
  induction h with
  | refl => rw [leHom_refl]
  | step h ih => rw [leHom_succ A f h, hg, ih]

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- Compatible linear maps of the levels extend to the union. -/
noncomputable def liftLinear (τ : ∀ n, A n →ₗ[ℂ] V) (hτ : ∀ n a, τ (n + 1) (f n a) = τ n a) :
    Limit A f →ₗ[ℂ] V :=
  DirectLimit.Module.lift ℂ ℕ A (fun _ _ h => leHom A f h) τ
    (fun _ _ h a => apply_leHom_of_forall (fun n => τ n) hτ h a)

/-- On each level, the linear map induced on the limit by a compatible family is that family. -/
@[simp]
theorem liftLinear_of (τ : ∀ n, A n →ₗ[ℂ] V) (hτ : ∀ n a, τ (n + 1) (f n a) = τ n a) (n : ℕ)
    (a : A n) : liftLinear τ hτ (of A f n a) = τ n a :=
  rfl

/-- The extension of compatible traces of the levels is a trace. -/
theorem liftLinear_mul_comm (τ : ∀ n, A n →ₗ[ℂ] V) (hτ : ∀ n a, τ (n + 1) (f n a) = τ n a)
    (h : ∀ n a b, τ n (a * b) = τ n (b * a)) (x y : Limit A f) :
    liftLinear τ hτ (x * y) = liftLinear τ hτ (y * x) := by
  refine induction_on₂ A f (P := fun x y => liftLinear τ hτ (x * y) = liftLinear τ hτ (y * x))
    x y fun n a b => ?_
  rw [← map_mul, ← map_mul, liftLinear_of, liftLinear_of, h]

/-- The extension of compatible functionals that commute with the star commutes with the
star. -/
theorem liftLinear_star (τ : ∀ n, A n →ₗ[ℂ] ℂ) (hτ : ∀ n a, τ (n + 1) (f n a) = τ n a)
    (h : ∀ n a, τ n (star a) = starRingEnd ℂ (τ n a)) (x : Limit A f) :
    liftLinear τ hτ (star x) = starRingEnd ℂ (liftLinear τ hτ x) := by
  refine induction_on A f
    (P := fun x => liftLinear τ hτ (star x) = starRingEnd ℂ (liftLinear τ hτ x)) x fun n a => ?_
  rw [← map_star, liftLinear_of, liftLinear_of, h]

/-- A property of the values `τ n (star a * a)` of compatible functionals of the levels passes
to their extension. -/
theorem liftLinear_star_mul_self (τ : ∀ n, A n →ₗ[ℂ] ℂ)
    (hτ : ∀ n a, τ (n + 1) (f n a) = τ n a) {P : ℂ → Prop} (h : ∀ n a, P (τ n (star a * a)))
    (x : Limit A f) : P (liftLinear τ hτ (star x * x)) := by
  refine induction_on A f (P := fun x => P (liftLinear τ hτ (star x * x))) x fun n a => ?_
  rw [← map_star, ← map_mul, liftLinear_of]
  exact h n a

/-- The extension of compatible faithful functionals of the levels is faithful. -/
theorem eq_zero_of_liftLinear_star_mul_self (τ : ∀ n, A n →ₗ[ℂ] ℂ)
    (hτ : ∀ n a, τ (n + 1) (f n a) = τ n a) (h : ∀ n a, τ n (star a * a) = 0 → a = 0)
    {x : Limit A f} (hx : liftLinear τ hτ (star x * x) = 0) : x = 0 := by
  refine induction_on A f (P := fun x => liftLinear τ hτ (star x * x) = 0 → x = 0) x
    (fun n a hx => ?_) hx
  rw [← map_star, ← map_mul, liftLinear_of] at hx
  rw [h n a hx, map_zero]

end Lift

variable [∀ n, StarModule ℂ (A n)]

/-- The level `n` of the union: the range of the star-homomorphism of `A n`. -/
noncomputable def level (n : ℕ) : StarSubalgebra ℂ (Limit A f) :=
  (of A f n).range

/-- The image of an element of the `n`-th algebra lies in the `n`-th level of the limit. -/
theorem of_mem_level (n : ℕ) (a : A n) : of A f n a ∈ level A f n :=
  ⟨a, rfl⟩

/-- The levels of the limit increase with `n`. -/
theorem level_mono : Monotone (level A f) := by
  intro m n h x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨leHom A f h a, of_leHom A f h a⟩

/-- Every element of the limit lies in some level. -/
theorem exists_mem_level (x : Limit A f) : ∃ n, x ∈ level A f n := by
  obtain ⟨n, a, rfl⟩ := exists_of A f x
  exact ⟨n, of_mem_level A f n a⟩

/-- A level of the limit is finite-dimensional when the algebras of the tower are. -/
instance finiteDimensional_level [∀ n, FiniteDimensional ℂ (A n)] (n : ℕ) :
    FiniteDimensional ℂ (level A f n) :=
  Module.Finite.range (of A f n).toAlgHom.toLinearMap

end StarTower
