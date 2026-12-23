/-
Twists of a morphism of p-DG algebras and twisted bimodules.
-/
import Canon.Algebra.PDG.Restrict
import Mathlib.Algebra.Algebra.Opposite

/-!
# Twists and twisted bimodules

A twisted bimodule along a morphism `φ : B → A` of p-DG algebras is a p-DG bimodule over `(B, A)`
that is `A` itself with a generator `g` of degree zero, on which `B` acts through `φ` and whose
differential is `∂ g = g c`.  Such a bimodule exists exactly when `c` is a twist of `φ` in the sense
of `PDG.IsTwist`.
-/

open PDG MulOpposite

namespace Checks.PDGBimodule

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ}

/-- A p-DG bimodule over `(B, A)`: the algebra `B` acts on the left, `A` on the right, degrees add
up, and the differential, of the degree of those of `A` and `B` and `p`-nilpotent, obeys the Leibniz
rule for both actions. -/
structure Bimodule (B A : Alg k p δ) where
  /-- The underlying type. -/
  carrier : Type u
  /-- The addition. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The action of the ground ring. -/
  [isModuleBase : Module k carrier]
  /-- The left action. -/
  [isModuleLeft : Module B.carrier carrier]
  /-- The right action. -/
  [isModuleRight : Module A.carrierᵐᵒᵖ carrier]
  [isScalarTowerLeft : IsScalarTower k B.carrier carrier]
  [isScalarTowerRight : IsScalarTower k A.carrierᵐᵒᵖ carrier]
  [isBimodule : SMulCommClass B.carrier A.carrierᵐᵒᵖ carrier]
  /-- The pieces of the grading. -/
  grading : ℤ → Submodule k carrier
  /-- The differential. -/
  d : carrier →ₗ[k] carrier
  /-- The bimodule is the direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal grading
  /-- Degrees add under the left action. -/
  smul_mem_left : ∀ ⦃i j : ℤ⦄ ⦃b : B.carrier⦄ ⦃x : carrier⦄,
    b ∈ B.grading i → x ∈ grading j → b • x ∈ grading (i + j)
  /-- Degrees add under the right action. -/
  smul_mem_right : ∀ ⦃i j : ℤ⦄ ⦃a : A.carrier⦄ ⦃x : carrier⦄,
    a ∈ A.grading i → x ∈ grading j → op a • x ∈ grading (j + i)
  /-- The differential has degree `δ`. -/
  map_mem : ∀ i, ∀ x ∈ grading i, d x ∈ grading (i + δ)
  /-- The Leibniz rule on the left. -/
  leibniz_left : ∀ (b : B.carrier) (x : carrier), d (b • x) = B.d b • x + b • d x
  /-- The Leibniz rule on the right. -/
  leibniz_right : ∀ (a : A.carrier) (x : carrier), d (op a • x) = op a • d x + op (A.d a) • x
  /-- The differential is `p`-nilpotent. -/
  pow_eq_zero : d ^ p = 0

instance (X : Bimodule B A) : AddCommGroup X.carrier := X.isAddCommGroup

instance (X : Bimodule B A) : Module k X.carrier := X.isModuleBase

instance (X : Bimodule B A) : Module B.carrier X.carrier := X.isModuleLeft

instance (X : Bimodule B A) : Module A.carrierᵐᵒᵖ X.carrier := X.isModuleRight

instance (X : Bimodule B A) : SMulCommClass B.carrier A.carrierᵐᵒᵖ X.carrier := X.isBimodule

/-- The p-DG bimodule `X` is the twisted bimodule of `φ` and `c`: as a graded bimodule it is `A`, on
which `B` acts through `φ`, with the generator `g` in degree zero, and `∂ g = g c`. -/
structure IsTwisted (φ : AlgHom B A) (c : A.carrier) (X : Bimodule B A) (g : X.carrier) : Prop where
  /-- The generator is free over `A`. -/
  bijective : Function.Bijective fun a : A.carrier => op a • g
  /-- The generator has degree zero. -/
  mem_iff : ∀ i a, op a • g ∈ X.grading i ↔ a ∈ A.grading i
  /-- The algebra `B` acts through `φ`. -/
  smul_gen : ∀ b : B.carrier, b • g = op (φ.toNonUnitalAlgHom b) • g
  /-- The differential of the generator. -/
  d_gen : X.d g = op c • g

variable {φ : AlgHom B A} {c : A.carrier}

/-- The differential of a twisted bimodule in terms of `A`. -/
theorem IsTwisted.d_smul {X : Bimodule B A} {g : X.carrier} (h : IsTwisted φ c X g)
    (a : A.carrier) : X.d (op a • g) = op (A.d a + c * a) • g := by
  rw [X.leibniz_right, h.d_gen, smul_smul, ← op_mul, ← add_smul, ← op_add, add_comm]

/-- If there is a twisted bimodule, `c` is a twist. -/
theorem IsTwisted.isTwist {X : Bimodule B A} {g : X.carrier} (h : IsTwisted φ c X g) :
    IsTwist φ c where
  map_one := h.bijective.1 (by
    change op (φ.toNonUnitalAlgHom 1) • g = op 1 • g
    rw [← h.smul_gen, one_smul, op_one, one_smul])
  map_mem i x hx := by
    rw [← h.mem_iff, ← h.d_smul]
    exact X.map_mem i _ ((h.mem_iff i x).2 hx)
  map_mul b x := h.bijective.1 (by
    have hb : ∀ (b : B.carrier) (y : A.carrier),
        b • op y • g = op (φ.toNonUnitalAlgHom b * y) • g := fun b y => by
      rw [smul_comm, h.smul_gen, smul_smul, ← op_mul]
    change op _ • g = op _ • g
    rw [← h.d_smul, ← hb, X.leibniz_left, h.d_smul, hb, hb, op_add (φ.toNonUnitalAlgHom _ * x),
      add_smul])
  pow_eq_zero := LinearMap.ext fun x => h.bijective.1 (by
    have hj : ∀ j : ℕ, (X.d ^ j) (op x • g) = op (((A.d + LinearMap.mulLeft k c) ^ j) x) • g :=
      fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, h.d_smul, pow_succ']; rfl
    change op _ • g = op _ • g
    rw [← hj, X.pow_eq_zero, LinearMap.zero_apply, LinearMap.zero_apply, op_zero, zero_smul])

/-- The algebra `A` with the differential `x ↦ ∂ x + c x`, on which `B` acts through `φ`. -/
def twisted (φ : AlgHom B A) (hc : IsTwist φ c) : Bimodule B A :=
  letI : Module B.carrier A.carrier := Module.compHom _ (φ.toUnital hc.map_one).toRingHom
  haveI : IsScalarTower k B.carrier A.carrier := ⟨fun r b x => by
    show φ.toNonUnitalAlgHom (r • b) * x = r • (φ.toNonUnitalAlgHom b * x)
    rw [map_smul, smul_mul_assoc]⟩
  haveI : SMulCommClass B.carrier A.carrierᵐᵒᵖ A.carrier := ⟨fun b a x =>
    (mul_assoc (φ.toNonUnitalAlgHom b) x a.unop).symm⟩
  { carrier := A.carrier
    grading := A.grading
    d := A.d + LinearMap.mulLeft k c
    isInternal := A.isPDGAlgebra.isInternal
    smul_mem_left := fun i _ b _ hb hx => A.isPDGAlgebra.graded.mul_mem (φ.map_mem i b hb) hx
    smul_mem_right := fun _ _ _ _ ha hx => A.isPDGAlgebra.graded.mul_mem hx ha
    map_mem := hc.map_mem
    leibniz_left := hc.map_mul
    leibniz_right := fun a x => by
      show A.d (x * a) + c * (x * a) = (A.d x + c * x) * a + x * A.d a
      rw [A.isPDGAlgebra.leibniz, add_mul, mul_assoc]
      abel
    pow_eq_zero := hc.pow_eq_zero }

/-- **The element `c` is a twist of `φ` exactly when there is a p-DG bimodule that is `A` with a
generator `g` of degree zero, `b g = g φ b` and `∂ g = g c`.** -/
theorem isTwist_iff_exists_isTwisted :
    IsTwist φ c ↔ ∃ (X : Bimodule B A) (g : X.carrier), IsTwisted φ c X g := by
  refine ⟨fun hc => ⟨twisted φ hc, (1 : A.carrier), ?_⟩, fun ⟨_, _, h⟩ => h.isTwist⟩
  have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  have hop : ∀ a : A.carrier,
      (op a • (show (twisted φ hc).carrier from (1 : A.carrier)) : (twisted φ hc).carrier) = a :=
    fun a => one_mul a
  refine ⟨?_, fun i a => ?_, fun b => ?_, ?_⟩
  · rw [show (fun a : A.carrier =>
      (op a • (show (twisted φ hc).carrier from (1 : A.carrier)) : (twisted φ hc).carrier)) = id
        from funext hop]
    exact Function.bijective_id
  · rw [hop]
    rfl
  · rw [hop]
    exact mul_one (φ.toNonUnitalAlgHom b)
  · rw [hop]
    change A.d 1 + c * 1 = c
    rw [h1, zero_add, mul_one]

end Checks.PDGBimodule
