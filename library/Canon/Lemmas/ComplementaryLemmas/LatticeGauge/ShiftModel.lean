/-
Shift operators twisted by a bicharacter.
-/
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Shift operators twisted by a bicharacter

Let `M` be a commutative group, `c` a biadditive form of `M` with values in `P`, `φ` a character
of `P` and `B` an algebra over `ℂ` on which `M` acts by endomorphisms `θ m`.  On the finitely
supported functions on `M` with values in `B` there are the shifts
`e_m ⊗ b ↦ φ(c(v, m)) e_{v + m} ⊗ b` and the diagonal operators `e_m ⊗ b ↦ e_m ⊗ θ_m(ξ) b`.

## Main results

* `ComplementaryLemmas.LatticeGauge.shiftOp_mul`: the shifts multiply as the elements of `M` add, up to
  the factor `φ(c(v, w))`.
* `ComplementaryLemmas.LatticeGauge.shiftOp_exchange`: two shifts commute up to `φ(c(v, w) - c(w, v))`.
* `ComplementaryLemmas.LatticeGauge.diagOp_mul_shiftOp`: a diagonal operator passes a shift through the
  action of `M`.
* `ComplementaryLemmas.LatticeGauge.linearIndependent_shiftOp`: the shifts are linearly independent.
-/

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

variable {M P B : Type*} [AddCommGroup M] [AddCommGroup P] [Ring B] [Algebra ℂ B]
  (φ : AddChar P ℂ) (c : M →+ M →+ P)

variable (B) in
/-- The shift by `v`, which sends `e_m ⊗ b` to `φ(c(v, m)) e_{v + m} ⊗ b`. -/
def shiftOp (v : M) : Module.End ℂ (M →₀ B) :=
  Finsupp.lsum ℂ fun m => φ (c v m) • Finsupp.lsingle (v + m)

theorem shiftOp_single (v m : M) (b : B) :
    shiftOp B φ c v (Finsupp.single m b) = Finsupp.single (v + m) (φ (c v m) • b) := by
  rw [shiftOp, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
    Finsupp.smul_single]

/-- The shift by `0` is the identity. -/
theorem shiftOp_zero : shiftOp B φ c 0 = 1 := by
  refine Finsupp.lhom_ext fun m b => ?_
  rw [shiftOp_single, map_zero, AddMonoidHom.zero_apply, AddChar.map_zero_eq_one, one_smul,
    zero_add, Module.End.one_apply]

/-- Shifts multiply as the elements of `M` add, up to the value of the bicharacter. -/
theorem shiftOp_mul (v w : M) :
    shiftOp B φ c v * shiftOp B φ c w = φ (c v w) • shiftOp B φ c (v + w) := by
  refine Finsupp.lhom_ext fun m b => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, shiftOp_single, shiftOp_single, shiftOp_single,
    Finsupp.smul_single, smul_smul, smul_smul, map_add c, map_add (c v), AddMonoidHom.add_apply,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, add_assoc, mul_assoc]

/-- Two shifts commute up to a value of the antisymmetrised form. -/
theorem shiftOp_exchange {v w : M} {p : P} (h : c v w = p + c w v) :
    shiftOp B φ c v * shiftOp B φ c w = φ p • (shiftOp B φ c w * shiftOp B φ c v) := by
  rw [shiftOp_mul, shiftOp_mul, smul_smul, ← AddChar.map_add_eq_mul, ← h, add_comm]

/-- The operator that acts on `e_m ⊗ B` by left multiplication with `θ_m(ξ)`. -/
def diagOp (θ : Multiplicative M →* (B →ₐ[ℂ] B)) : B →ₐ[ℂ] Module.End ℂ (M →₀ B) :=
  AlgHom.ofLinearMap
    { toFun := fun ξ => Finsupp.lsum ℂ fun m =>
        Finsupp.lsingle m ∘ₗ LinearMap.mulLeft ℂ (θ (Multiplicative.ofAdd m) ξ)
      map_add' := fun ξ η => by
        refine Finsupp.lhom_ext fun m b => ?_
        simp only [LinearMap.add_apply, Finsupp.lsum_single, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, Finsupp.lsingle_apply, map_add, add_mul]
      map_smul' := fun r ξ => by
        refine Finsupp.lhom_ext fun m b => ?_
        simp only [LinearMap.smul_apply, Finsupp.lsum_single, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, Finsupp.lsingle_apply, map_smul, smul_mul_assoc,
          Finsupp.smul_single, RingHom.id_apply] }
    (by
      refine Finsupp.lhom_ext fun m b => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.lsum_single, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, Finsupp.lsingle_apply, map_one, one_mul, Module.End.one_apply])
    (fun ξ η => by
      refine Finsupp.lhom_ext fun m b => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.lsum_single, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, Finsupp.lsingle_apply, map_mul, mul_assoc, Module.End.mul_apply])

theorem diagOp_single (θ : Multiplicative M →* (B →ₐ[ℂ] B)) (ξ : B) (m : M) (b : B) :
    diagOp θ ξ (Finsupp.single m b) =
      Finsupp.single m (θ (Multiplicative.ofAdd m) ξ * b) := by
  change Finsupp.lsum ℂ (fun m => Finsupp.lsingle m ∘ₗ
    LinearMap.mulLeft ℂ (θ (Multiplicative.ofAdd m) ξ)) (Finsupp.single m b) = _
  rw [Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.mulLeft_apply, Finsupp.lsingle_apply]

/-- A diagonal operator passes a shift through the action of `M`. -/
theorem diagOp_mul_shiftOp (θ : Multiplicative M →* (B →ₐ[ℂ] B)) (ξ : B) (v : M) :
    diagOp θ ξ * shiftOp B φ c v =
      shiftOp B φ c v * diagOp θ (θ (Multiplicative.ofAdd v) ξ) := by
  refine Finsupp.lhom_ext fun m b => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, shiftOp_single, diagOp_single, diagOp_single,
    shiftOp_single, mul_smul_comm, add_comm v m, ofAdd_add, map_mul, AlgHom.mul_apply]

/-- The diagonal operators determine the element of `B`. -/
theorem diagOp_injective (θ : Multiplicative M →* (B →ₐ[ℂ] B)) :
    Function.Injective (diagOp θ) := by
  intro ξ η h
  have h' := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single 0 1)) 0
  rwa [diagOp_single, diagOp_single, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one,
    mul_one, ofAdd_zero, map_one, AlgHom.one_apply, AlgHom.one_apply] at h'

/-- The shifts are linearly independent. -/
theorem linearIndependent_shiftOp [Nontrivial B] : LinearIndependent ℂ (shiftOp B φ c) := by
  classical
  have h : LinearIndependent ℂ fun v : M => (Finsupp.single v (1 : B) : M →₀ B) := by
    rw [linearIndependent_iff]
    intro l hl
    ext v
    have h' := DFunLike.congr_fun hl v
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply] at h'
    have h'' : (l.sum fun w b => (b • Finsupp.single w (1 : B)) v) = l v • (1 : B) := by
      refine (Finsupp.sum_eq_single v (fun w _ hw => ?_) fun _ => ?_).trans ?_
      · rw [Finsupp.smul_single, Finsupp.single_apply, if_neg hw]
      · rw [zero_smul, Finsupp.zero_apply]
      · rw [Finsupp.smul_single, Finsupp.single_eq_same]
    exact (smul_eq_zero.1 (h''.symm.trans h')).resolve_right one_ne_zero
  refine LinearIndependent.of_comp (LinearMap.applyₗ (Finsupp.single (0 : M) (1 : B))) ?_
  convert h using 1
  funext v
  rw [Function.comp_apply, LinearMap.applyₗ_apply_apply, shiftOp_single, map_zero,
    AddChar.map_zero_eq_one, one_smul, add_zero]

end ComplementaryLemmas.LatticeGauge
