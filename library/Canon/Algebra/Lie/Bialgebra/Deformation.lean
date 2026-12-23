import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.CategoryTheory.Monoidal.Semisimplification
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic


noncomputable section

universe u v

open TensorProduct

namespace LieBialgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

def derivation (B : LieBialgebra R L) : L →ₗ[R] L :=
  (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) ∘ₗ B.cobracket

def dualBracket (B : LieBialgebra R L) :
    Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L :=
  (TensorProduct.mk R (Module.Dual R L) (Module.Dual R L)).compr₂
    (LinearMap.lcomp R R B.cobracket ∘ₗ TensorProduct.dualDistrib R L L)














































end LieBialgebra

namespace LieAlgebra

variable (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V]

def ceCochains (n : ℕ) : Submodule R ((Fin n → V) → R) where
  carrier := {ω | ∃ f : V [⋀^Fin n]→ₗ[R] R, ⇑f = ω}
  add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, rfl⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by rintro c _ ⟨f, rfl⟩; exact ⟨c • f, rfl⟩

variable {R V}

def ceDifferential (β : V →ₗ[R] V →ₗ[R] V) :
    (n : ℕ) → ((Fin n → V) → R) →ₗ[R] ((Fin (n + 1) → V) → R)
  | 0 => 0
  | n + 1 => LinearMap.pi fun x => ∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
      (if (i : ℕ) ≤ j then (-1 : R) ^ ((i : ℕ) + j + 1) else 0) •
        LinearMap.proj (R := R) (φ := fun _ : Fin (n + 1) → V => R)
          (Fin.cons (β (x i) (x (i.succAbove j))) (x ∘ i.succAbove ∘ j.succAbove) : Fin (n + 1) → V)

end LieAlgebra

namespace LieBialgebra

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

def deformationCochains (n : ℕ) : Submodule R ((Fin n → L × Module.Dual R L) → R) :=
  LieAlgebra.ceCochains R (L × Module.Dual R L) n ⊓
    LinearMap.ker (LinearMap.funLeft R R fun (x : Fin n → L) i => (x i, (0 : Module.Dual R L))) ⊓
    LinearMap.ker (LinearMap.funLeft R R fun (ξ : Fin n → Module.Dual R L) i => ((0 : L), ξ i))

variable {R L}













end LieBialgebra

namespace LieAlgebra

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

open ExteriorAlgebra in
def IsSchoutenBracket
    (b : ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L) : Prop :=
  (∀ x y : L, b (ι R x) (ι R y) = ι R ⁅x, y⁆) ∧
  (∀ k l : ℕ, ∀ a ∈ ⋀[R]^k L, ∀ c ∈ ⋀[R]^l L, b a c = -((-1 : ℤ) ^ ((k + 1) * (l + 1)) • b c a)) ∧
  (∀ k l : ℕ, ∀ a ∈ ⋀[R]^k L, ∀ c ∈ ⋀[R]^l L, ∀ e,
    b a (c * e) = b a c * e + (-1 : ℤ) ^ ((k + 1) * l) • (c * b a e))

variable (L)

open ExteriorAlgebra in
def exteriorAd : L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L :=
  (CliffordAlgebra.foldr' (0 : QuadraticForm R L)
    (LinearMap.mk₂ R (fun (m : L) (p : ExteriorAlgebra R L × (L →ₗ[R] ExteriorAlgebra R L)) =>
      -(LinearMap.mulRight R p.1 ∘ₗ ι R ∘ₗ LieModule.toEnd R L L m) +
        LinearMap.mulLeft R (ι R m) ∘ₗ p.2)
      (fun _ _ _ => LinearMap.ext fun _ => by
        simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
          LieModule.toEnd_apply_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, add_mul]
        abel)
      (fun _ _ _ => LinearMap.ext fun _ => by
        simp only [map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, LieModule.toEnd_apply_apply, LinearMap.mulRight_apply,
          LinearMap.mulLeft_apply, smul_mul_assoc, smul_add, smul_neg])
      (fun _ _ _ => LinearMap.ext fun _ => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, LinearMap.neg_apply,
          LinearMap.comp_apply, LieModule.toEnd_apply_apply, LinearMap.mulRight_apply,
          LinearMap.mulLeft_apply, mul_add]
        abel)
      (fun _ _ _ => LinearMap.ext fun _ => by
        simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.add_apply, LinearMap.neg_apply,
          LinearMap.comp_apply, LinearMap.smul_apply, LieModule.toEnd_apply_apply,
          LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_smul_comm, smul_add, smul_neg]))
    (fun m a G => LinearMap.ext fun x => by
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, LieModule.toEnd_apply_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, zero_apply, zero_smul, LinearMap.zero_apply,
        mul_add, mul_neg, ← mul_assoc]
      rw [ι_sq_zero, zero_mul, add_zero, ← neg_add, ← add_mul, ι_add_mul_swap, zero_mul,
        neg_zero]) 0).flip

open ExteriorAlgebra in
def schoutenBracket :
    ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L →ₗ[R] ExteriorAlgebra R L :=
  CliffordAlgebra.foldr' (0 : QuadraticForm R L)
    (LinearMap.mk₂ R (fun (m : L) (p : ExteriorAlgebra R L × Module.End R (ExteriorAlgebra R L)) =>
      LinearMap.mulLeft R (ι R m) ∘ₗ p.2 +
        LinearMap.mulLeft R (CliffordAlgebra.involute p.1) ∘ₗ exteriorAd R L m)
      (fun _ _ _ => LinearMap.ext fun _ => by
        simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          add_mul]
        abel)
      (fun _ _ _ => LinearMap.ext fun _ => by
        simp only [map_smul, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.mulLeft_apply, smul_mul_assoc, smul_add])
      (fun _ _ _ => LinearMap.ext fun _ => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, add_mul]
        abel)
      (fun _ _ _ => LinearMap.ext fun _ => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, smul_mul_assoc,
          smul_add]))
    (fun m b H => LinearMap.ext fun c => by
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, map_mul, CliffordAlgebra.involute_ι, neg_mul, mul_add,
        ← mul_assoc, zero_apply, zero_smul, LinearMap.zero_apply]
      rw [ι_sq_zero, zero_mul, zero_add, add_neg_cancel])
    0

def loopShift (c : R) : Polynomial R ⊗[R] L →ₗ[R] Polynomial R ⊗[R] L :=
  (Polynomial.taylor c).rTensor L




















end LieAlgebra
