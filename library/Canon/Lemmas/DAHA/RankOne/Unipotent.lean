/-
Unipotent modules over the crossed product at `q = 1`.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.CrossedModule
import Mathlib.Data.Complex.Basic

/-!
# Unipotent modules at `q = 1`

On `N × N` let `X` add the first coordinate to the second, `Y` be the identity and `s` change the
sign of the second coordinate. The vectors `(x, 0)` are fixed by `s` and the symmetric elements act
on them by their values at the trivial character of the commutative torus, but `X` moves them.

## Main definitions

* `FurtherNotions.NonsymmetricModule.Unipotent N`: this module over the crossed product at `q = 1`.
-/

open Skein DAHA.RankOne

noncomputable section

namespace FurtherNotions.NonsymmetricModule

variable (N : Type*) [AddCommGroup N] [Module ℂ N]

/-- Two copies of `N`, for the unipotent action. -/
def Unipotent : Type _ := N × N

namespace Unipotent

instance : AddCommGroup (Unipotent N) := inferInstanceAs (AddCommGroup (N × N))

instance : Module ℂ (Unipotent N) := inferInstanceAs (Module ℂ (N × N))

/-- The operators `X (x, y) = (x, x + y)`, `Y = 1` and `s (x, y) = (x, -y)`. -/
def rep : TorusRep ℂ (1 : ℂˣ) (N × N) where
  X := ⟨(LinearMap.fst ℂ N N).prod (LinearMap.fst ℂ N N + LinearMap.snd ℂ N N),
    (LinearMap.fst ℂ N N).prod (LinearMap.snd ℂ N N - LinearMap.fst ℂ N N),
    by ext <;> simp, by ext <;> simp⟩
  Y := 1
  s := (LinearMap.fst ℂ N N).prod (-LinearMap.snd ℂ N N)
  s_mul_s := by ext <;> simp
  X_mul_Y := by simp
  s_mul_X := by ext <;> simp
  s_mul_Y := by simp

instance : Module (CrossedProduct ℂ (1 : ℂˣ)) (Unipotent N) :=
  Module.compHom (N × N) (rep N).crossedHom.toRingHom

instance : IsScalarTower ℂ (CrossedProduct ℂ (1 : ℂˣ)) (Unipotent N) where
  smul_assoc r a := LinearMap.congr_fun (map_smul (rep N).crossedHom r a)

/-- The inclusion `x ↦ (x, 0)`. -/
def inl : N →ₗ[ℂ] Unipotent N := LinearMap.inl ℂ N N

variable {N}

/-- The monomial at `(i, k)` adds `i` times the first coordinate to the second. -/
theorem rep_ofTorus_e (a : ℤ × ℤ) (x : N) :
    (rep N).crossedHom (ofTorus 1 (QuantumTorus.e _ detForm a)) (x, 0) = (x, a.1 • x) := by
  rw [TorusRep.crossedHom_ofTorus, TorusRep.torusHom_e, one_zpow, Units.val_one, one_smul,
    TorusRep.mono, show (rep N).Y = 1 from rfl, one_zpow, mul_one]
  induction a.1 using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Units.val_mul, Module.End.mul_apply, ih, add_smul, one_smul]
    rfl
  | pred i ih =>
    rw [sub_smul, one_smul, sub_eq_neg_add, zpow_add, zpow_neg_one, Units.val_mul,
      Module.End.mul_apply, ih]
    rfl

/-- The involution fixes the vectors `(x, 0)`. -/
theorem s_smul_inl (x : N) : s (1 : ℂˣ) • inl N x = inl N x := by
  show (rep N).crossedHom (s 1) (x, 0) = (x, 0)
  rw [TorusRep.crossedHom_s]
  exact Prod.ext rfl neg_zero

/-- The generator `X` moves the vectors `(x, 0)`. -/
theorem eq_zero_of_X_smul_inl {x : N} (h : X (1 : ℂˣ) • inl N x = inl N x) : x = 0 :=
  (one_smul ℤ x).symm.trans (congrArg Prod.snd ((rep_ofTorus_e (1, 0) x).symm.trans h))

/-- Symmetric elements act on the vectors `(x, 0)` by their values at the trivial character. -/
theorem ofTorus_smul_inl {f : QuantumTorus ℂ (1 : ℂˣ) detForm →ₐ[ℂ] ℂ}
    (hf : ∀ a, f (QuantumTorus.e _ detForm a) = 1)
    (w : QuantumTorus.symmetricSubalgebra (1 : ℂˣ) detForm) (x : N) :
    ofTorus (1 : ℂˣ) w • inl N x = f w • inl N x := by
  let L : QuantumTorus ℂ (1 : ℂˣ) detForm →ₗ[ℂ] N × N :=
    (LinearMap.applyₗ (x, 0)).comp ((rep N).crossedHom.comp (ofTorus (1 : ℂˣ))).toLinearMap
  have hL : ∀ a, L (QuantumTorus.e _ detForm a) = (x, a.1 • x) := fun a => rep_ofTorus_e a x
  have h1 : (LinearMap.fst ℂ N N).comp L = f.toLinearMap.smulRight x :=
    QuantumTorus.linearMap_ext fun a => by simp [hL, hf]
  have h2 : ((LinearMap.snd ℂ N N).comp L).comp
      (QuantumTorus.sigma (1 : ℂˣ) detForm).toLinearMap = -(LinearMap.snd ℂ N N).comp L :=
    QuantumTorus.linearMap_ext fun a => by simp [hL, QuantumTorus.sigma_e]
  have h3 : (L w).2 = -(L w).2 := (congrArg (fun z => (L z).2)
    (show QuantumTorus.sigma (1 : ℂˣ) detForm _ = _ from w.2).symm).trans
      (LinearMap.congr_fun h2 (w : QuantumTorus ℂ (1 : ℂˣ) detForm))
  have h4 : (2 : ℂ) • (L w).2 = 0 := (two_smul ℂ _).trans (eq_neg_iff_add_eq_zero.1 h3)
  exact Prod.ext (LinearMap.congr_fun h1 _)
    (((smul_eq_zero.1 h4).resolve_left two_ne_zero).trans (smul_zero (f w)).symm)

end Unipotent

end FurtherNotions.NonsymmetricModule

end
