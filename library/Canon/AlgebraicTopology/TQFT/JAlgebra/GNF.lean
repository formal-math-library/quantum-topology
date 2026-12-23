import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Colimit.Module
import Mathlib.LinearAlgebra.TensorProduct.Associator

open TensorProduct

noncomputable section
universe u v

variable {F : Type u} [Field F] {V W : ℕ → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

variable (F V) in
structure GNFAlgebra [∀ i, FiniteDimensional F (V i)] where
  mul : ∀ i j n, i + j = n → V i ⊗[F] V j →ₗ[F] V n
  comul : ∀ i j n, i + j = n → V n →ₗ[F] V i ⊗[F] V j
  one : V 0
  counit : V 0 →ₗ[F] F
  star : ∀ i, V i →ₗ[F] V i
  mul_assoc : ∀ i j k n (h : i + j + k = n) a b c,
    mul (i + j) k n h (mul i j (i + j) rfl (a ⊗ₜ b) ⊗ₜ c) =
      mul i (j + k) n (by omega) (a ⊗ₜ mul j k (j + k) rfl (b ⊗ₜ c))
  one_mul : ∀ j (a : V j), mul 0 j j (Nat.zero_add j) (one ⊗ₜ a) = a
  coassoc : ∀ i j k n (h : i + j + k = n) (x : V n),
    (comul i j (i + j) rfl).rTensor (V k) (comul (i + j) k n h x) =
      (TensorProduct.assoc F _ _ _).symm
        ((comul j k (j + k) rfl).lTensor (V i) (comul i (j + k) n (by omega) x))
  counit_comul : ∀ j (x : V j),
    TensorProduct.lid F (V j) (counit.rTensor (V j) (comul 0 j j (Nat.zero_add j) x)) = x
  frobenius : ∀ i j k n (h : i + j + k = n) (a : V i) (b : V (j + k)),
    (mul i j (i + j) rfl).rTensor (V k) ((TensorProduct.assoc F _ _ _).symm
      (a ⊗ₜ comul j k (j + k) rfl b)) = comul (i + j) k n h (mul i (j + k) n (by omega) (a ⊗ₜ b))
  star_star : ∀ i (x : V i), star i (star i x) = x
  star_mul : ∀ i j n (h : i + j = n) (a : V i) (b : V j),
    star n (mul i j n h (a ⊗ₜ b)) = mul j i n (by omega) (star j b ⊗ₜ star i a)
  comul_star : ∀ i j n (h : i + j = n) (x : V n), comul i j n h (star n x) =
    TensorProduct.map (star i) (star j) (TensorProduct.comm F _ _ (comul j i n (by omega) x))
  star_zero : ∀ x : V 0, star 0 x = x
  star_one : ∀ x : V 1, star 1 x = x

variable [∀ i, FiniteDimensional F (V i)] [∀ i, FiniteDimensional F (W i)]

structure GNFAlgebra.ModularSplitting (A : GNFAlgebra F V) where
  ω : ∀ i, V i →ₗ[F] V (i + 1)
  α : ∀ i, V (i + 1) →ₗ[F] V i
  ω_mul : ∀ i j n (h : i + j = n) (a : V i) (b : V j),
    ω n (A.mul i j n h (a ⊗ₜ b)) = A.mul i (j + 1) (n + 1) (by omega) (a ⊗ₜ ω j b)
  α_mul : ∀ i j n (h : i + j = n) (a : V i) (b : V (j + 1)),
    α n (A.mul i (j + 1) (n + 1) (by omega) (a ⊗ₜ b)) = A.mul i j n h (a ⊗ₜ α j b)
  comul_ω : ∀ i j n (h : i + j = n) (x : V n),
    A.comul i (j + 1) (n + 1) (by omega) (ω n x) = (ω j).lTensor (V i) (A.comul i j n h x)
  comul_α : ∀ i j n (h : i + j = n) (x : V (n + 1)),
    A.comul i j n h (α n x) = (α j).lTensor (V i) (A.comul i (j + 1) (n + 1) (by omega) x)
  α_ω : ∀ i (x : V i), α i (ω i x) = x

variable (F V) in
structure SplitGNFAlgebra extends GNFAlgebra F V where
  splitting : toGNFAlgebra.ModularSplitting

namespace SplitGNFAlgebra

structure Hom (A : SplitGNFAlgebra F V) (B : SplitGNFAlgebra F W) where
  toFun : ∀ i, V i →ₗ[F] W i
  map_mul : ∀ i j n (h : i + j = n) (a : V i) (b : V j),
    toFun n (A.mul i j n h (a ⊗ₜ b)) = B.mul i j n h (toFun i a ⊗ₜ toFun j b)
  map_comul : ∀ i j n (h : i + j = n) (x : V n),
    TensorProduct.map (toFun i) (toFun j) (A.comul i j n h x) = B.comul i j n h (toFun n x)
  map_one : toFun 0 A.one = B.one
  counit_map : ∀ x, B.counit (toFun 0 x) = A.counit x
  map_star : ∀ i x, toFun i (A.star i x) = B.star i (toFun i x)
  map_ω : ∀ i x, toFun (i + 1) (A.splitting.ω i x) = B.splitting.ω i (toFun i x)
  map_α : ∀ i x, toFun i (A.splitting.α i x) = B.splitting.α i (toFun (i + 1) x)

def omegaBar (A : SplitGNFAlgebra F V) (i : ℕ) : V i →ₗ[F] V (i + 1) :=
  A.star (i + 1) ∘ₗ A.splitting.ω i ∘ₗ A.star i

def transition (f : ∀ k, V k →ₗ[F] V (k + 1)) (i j : ℕ) (h : i ≤ j) : V i →ₗ[F] V j :=
  Nat.leRecOn h (fun {k} g => f k ∘ₗ g) LinearMap.id

instance directedSystem_transition (f : ∀ k, V k →ₗ[F] V (k + 1)) :
    DirectedSystem V (transition f · · ·) where
  map_self i x := by simp only [transition, Nat.leRecOn_self, LinearMap.id_apply]
  map_map := fun ⦃k j i⦄ hij hjk x => by
    induction k, hjk using Nat.le_induction with
    | base => simp only [transition, Nat.leRecOn_self, LinearMap.id_apply]
    | succ k hjk ih =>
      simp only [transition, Nat.leRecOn_succ hjk, Nat.leRecOn_succ (hij.trans hjk),
        LinearMap.comp_apply] at ih ⊢
      rw [ih]

abbrev directLimit (A : SplitGNFAlgebra F V) : Type v :=
  Module.DirectLimit V (transition A.splitting.ω)

abbrev conjDirectLimit (A : SplitGNFAlgebra F V) : Type v :=
  Module.DirectLimit V (transition A.omegaBar)

def leftAction (A : SplitGNFAlgebra F V) {i : ℕ} (a : V i) : A.directLimit →ₗ[F] A.directLimit :=
  Module.DirectLimit.lift F ℕ V _ (fun j => Module.DirectLimit.of F ℕ V _ (i + j) ∘ₗ
    A.mul i j (i + j) rfl ∘ₗ TensorProduct.mk F _ _ a) fun j k hjk x => by
    induction k, hjk using Nat.le_induction with
    | base => simp only [transition, Nat.leRecOn_self, LinearMap.id_apply]
    | succ k hjk ih =>
      have hs : ∀ z, transition A.splitting.ω (i + k) (i + k + 1) (Nat.le_succ _) z =
          A.splitting.ω (i + k) z := fun z => by
        simp only [transition, Nat.leRecOn_succ', LinearMap.comp_apply, LinearMap.id_apply]
      rw [← ih]
      simp only [transition, Nat.leRecOn_succ hjk, LinearMap.comp_apply, TensorProduct.mk_apply]
      refine (congrArg (Module.DirectLimit.of F ℕ V (transition A.splitting.ω) (i + k + 1))
        (A.splitting.ω_mul i k (i + k) rfl a _).symm).trans ?_
      rw [← hs]
      exact Module.DirectLimit.of_f

def rightAction (A : SplitGNFAlgebra F V) {i : ℕ} (b : V i) :
    A.conjDirectLimit →ₗ[F] A.conjDirectLimit :=
  Module.DirectLimit.lift F ℕ V _ (fun j => Module.DirectLimit.of F ℕ V _ (i + j) ∘ₗ
    A.mul j i (i + j) (Nat.add_comm j i) ∘ₗ (TensorProduct.mk F _ _).flip b) fun j k hjk x => by
    induction k, hjk using Nat.le_induction with
    | base => simp only [transition, Nat.leRecOn_self, LinearMap.id_apply]
    | succ k hjk ih =>
      have step : ∀ y : V k, Module.DirectLimit.of F ℕ V (transition A.omegaBar) (i + (k + 1))
          (A.mul (k + 1) i (i + (k + 1)) (Nat.add_comm _ _) (A.omegaBar k y ⊗ₜ b)) =
          Module.DirectLimit.of F ℕ V (transition A.omegaBar) (i + k)
            (A.mul k i (i + k) (Nat.add_comm _ _) (y ⊗ₜ b)) := fun y => by
        have h := Module.DirectLimit.of_f (R := F) (G := V) (f := transition A.omegaBar)
          (hij := Nat.le_succ (i + k)) (x := A.mul k i (i + k) (Nat.add_comm _ _) (y ⊗ₜ b))
        simp only [transition, Nat.leRecOn_succ', LinearMap.comp_apply, LinearMap.id_apply,
          omegaBar, A.star_mul, A.splitting.ω_mul, A.star_star] at h
        exact h
      rw [← ih]
      simp only [transition, Nat.leRecOn_succ hjk, LinearMap.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply]
      exact step _

def comulLimit (A : SplitGNFAlgebra F V) (i : ℕ) :
    A.directLimit →ₗ[F] V i ⊗[F] A.directLimit :=
  Module.DirectLimit.lift F ℕ V _ (fun j => (Module.DirectLimit.of F ℕ V _ j).lTensor (V i) ∘ₗ
    A.comul i j (i + j) rfl ∘ₗ transition A.splitting.ω j (i + j) (Nat.le_add_left j i))
    fun j k hjk x => by
    have hof : ∀ k, Module.DirectLimit.of F ℕ V (transition A.splitting.ω) (k + 1) ∘ₗ
        A.splitting.ω k = Module.DirectLimit.of F ℕ V (transition A.splitting.ω) k := fun k =>
      LinearMap.ext fun z => by
        have h := Module.DirectLimit.of_f (R := F) (G := V) (f := transition A.splitting.ω)
          (hij := Nat.le_succ k) (x := z)
        simpa only [transition, Nat.leRecOn_succ', LinearMap.comp_apply,
          LinearMap.id_apply] using h
    have key : ∀ k (hjk : j ≤ k) (y : V (i + j)),
        (Module.DirectLimit.of F ℕ V (transition A.splitting.ω) k).lTensor (V i)
          (A.comul i k (i + k) rfl (transition A.splitting.ω (i + j) (i + k) (by omega) y)) =
        (Module.DirectLimit.of F ℕ V (transition A.splitting.ω) j).lTensor (V i)
          (A.comul i j (i + j) rfl y) := fun k hjk y => by
      induction k, hjk using Nat.le_induction with
      | base => simp only [transition, Nat.leRecOn_self, LinearMap.id_apply]
      | succ k hjk ih =>
        rw [← ih, ← hof k, LinearMap.lTensor_comp_apply, ← A.splitting.comul_ω i k (i + k) rfl]
        simp only [transition, Nat.leRecOn_succ (Nat.add_le_add_left hjk i),
          LinearMap.comp_apply]
        rfl
    simp only [LinearMap.comp_apply]
    rw [DirectedSystem.map_map (f := (transition A.splitting.ω · · ·)),
      ← DirectedSystem.map_map (f := (transition A.splitting.ω · · ·))
        (Nat.le_add_left j i) (by omega : i + j ≤ i + k)]
    exact key k hjk _

def alphaLimit (A : SplitGNFAlgebra F V) (i : ℕ) :
    LinearMap.range (Module.DirectLimit.of F ℕ V (transition A.splitting.ω) (i + 1)) →ₗ[F]
      LinearMap.range (Module.DirectLimit.of F ℕ V (transition A.splitting.ω) i) :=
  have hinj : Function.Injective
      (Module.DirectLimit.of F ℕ V (transition A.splitting.ω) (i + 1)) := fun x y h => by
    obtain ⟨k, hk, e⟩ := Module.DirectLimit.exists_eq_of_of_eq h
    induction k, hk using Nat.le_induction with
    | base => simpa only [transition, Nat.leRecOn_self, LinearMap.id_apply] using e
    | succ k hk ih =>
      simp only [transition, Nat.leRecOn_succ hk, LinearMap.comp_apply] at e ih
      exact ih (by simpa only [A.splitting.α_ω] using congrArg (A.splitting.α k) e)
  (Module.DirectLimit.of F ℕ V _ i).rangeRestrict ∘ₗ A.splitting.α i ∘ₗ
    (LinearEquiv.ofInjective _ hinj).symm.toLinearMap

def starEquiv (A : SplitGNFAlgebra F V) : A.directLimit ≃ₗ[F] A.conjDirectLimit :=
  Module.DirectLimit.congr (fun i => LinearEquiv.ofInvolutive (A.star i) (A.star_star i))
    fun i j hij => LinearMap.ext fun x => by
      have he : ∀ n z, LinearEquiv.ofInvolutive (A.star n) (A.star_star n) z = A.star n z :=
        fun _ _ => rfl
      induction j, hij using Nat.le_induction with
      | base => simp only [transition, Nat.leRecOn_self, LinearMap.comp_apply, LinearMap.id_apply]
      | succ k hk ih =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, transition,
          Nat.leRecOn_succ hk] at ih ⊢
        rw [← ih]
        simp only [omegaBar, LinearMap.comp_apply, A.star_star]

end SplitGNFAlgebra
