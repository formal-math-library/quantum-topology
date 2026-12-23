/-
The graded algebra `H = k[∂]/(∂ᵖ)` whose modules are the p-complexes.
-/
import Canon.Lemmas.LinearAlgebra.BasisFiber
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Hopf algebra of p-complexes

`H = k[∂]/(∂ᵖ)` with `∂` of degree `δ`, and in characteristic `p` the comultiplication
`∂ ↦ 1 ⊗ ∂ + ∂ ⊗ 1` and the counit `∂ ↦ 0`.
-/

noncomputable section

open Polynomial TensorProduct

namespace Checks.PComplexHopf

universe u

variable (k : Type u) [CommRing k] (p : ℕ)

/-- The algebra `H = k[∂]/(∂ᵖ)`. -/
abbrev H : Type u := AdjoinRoot (X ^ p : k[X])

/-- The generator `∂` of `H`. -/
def del : H k p := AdjoinRoot.root (X ^ p : k[X])

/-- The relation of `H`. -/
theorem del_pow_self : del k p ^ p = 0 := by
  have h : AdjoinRoot.mk (X ^ p : k[X]) (X ^ p) = 0 := AdjoinRoot.mk_self
  rwa [map_pow, AdjoinRoot.mk_X] at h

/-- The piece of degree `n` of `H`, spanned by the `∂ⁱ` with `i δ = n`. -/
def piece (δ n : ℤ) : Submodule k (H k p) :=
  Submodule.span k {x | ∃ i : ℕ, (i : ℤ) * δ = n ∧ del k p ^ i = x}

variable {k p}

/-- The power `∂ⁱ` has degree `i δ`. -/
theorem del_pow_mem (δ : ℤ) (i : ℕ) : del k p ^ i ∈ piece k p δ (i * δ) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

/-- A property of the elements of `H` that is linear holds once it holds for the powers of `∂`. -/
theorem induction_on {P : H k p → Prop} (x : H k p) (hpow : ∀ i : ℕ, P (del k p ^ i))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : k) x, P x → P (c • x)) : P x := by
  have hb := (AdjoinRoot.powerBasis' (monic_X_pow (R := k) p)).basis.span_eq
  have hx : x ∈ Submodule.span k
      (Set.range (AdjoinRoot.powerBasis' (monic_X_pow (R := k) p)).basis) :=
    hb ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [PowerBasis.basis_eq_pow]
    exact hpow i
  | zero => simpa using hsmul 0 _ (hpow 0)
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

/-- `H` is the direct sum of its pieces. -/
theorem isInternal_piece (δ : ℤ) : DirectSum.IsInternal (piece k p δ) := by
  let b := (AdjoinRoot.powerBasis' (monic_X_pow (R := k) p)).basis
  suffices h : piece k p δ = fun n => Submodule.span k (b '' ((fun i => (i : ℤ) * δ) ⁻¹' {n})) from
    h ▸ b.isInternal_span_image_fiber fun i => (i : ℤ) * δ
  refine _root_.funext fun n => le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨i, hi, rfl⟩
    rcases lt_or_ge i p with h | h
    · rcases subsingleton_or_nontrivial k with hk | hk
      · have := Module.subsingleton k (H k p)
        exact Subsingleton.elim 0 (del k p ^ i) ▸ zero_mem _
      refine Submodule.subset_span ⟨⟨i, by simpa using h⟩, hi, ?_⟩
      exact PowerBasis.basis_eq_pow _ _
    · rw [← Nat.sub_add_cancel h, pow_add, del_pow_self, mul_zero]
      exact zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi, (PowerBasis.basis_eq_pow _ _).symm⟩

/-- Degrees add up in `H`. -/
theorem mul_mem_piece {δ m n : ℤ} {x y : H k p} (hx : x ∈ piece k p δ m)
    (hy : y ∈ piece k p δ n) : x * y ∈ piece k p δ (m + n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl, rfl⟩ := hy
      rw [← pow_add, ← add_mul, ← Nat.cast_add]
      exact del_pow_mem δ (i + j)
    | zero => simp
    | add y y' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add x x' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

variable {B : Type*} [Ring B] [Algebra k B]

/-- The map of algebras from `H` that sends `∂` to an element `b` with `bᵖ = 0`. -/
def lift (b : B) (hb : b ^ p = 0) : H k p →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (aeval b) fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, map_pow, aeval_X, hb, mul_zero]

/-- The value at `∂`. -/
@[simp]
theorem lift_del (b : B) (hb : b ^ p = 0) : lift b hb (del k p) = b :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X b)

variable (k p) [Fact p.Prime] [CharP k p]

/-- The comultiplication of `H`: `∂ ↦ 1 ⊗ ∂ + ∂ ⊗ 1`. -/
def comul : H k p →ₐ[k] H k p ⊗[k] H k p :=
  lift (1 ⊗ₜ del k p + del k p ⊗ₜ 1) (by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (1 ⊗ₜ[k] del k p) (del k p ⊗ₜ 1)
    have hp : (p : H k p ⊗[k] H k p) = 0 := by
      rw [← map_natCast (algebraMap k (H k p ⊗[k] H k p)), CharP.cast_eq_zero, map_zero]
    rw [hr, hp, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, del_pow_self]
    simp)

/-- The counit of `H`: `∂ ↦ 0`. -/
def counit : H k p →ₐ[k] k :=
  lift 0 (zero_pow (Fact.out : p.Prime).ne_zero)

end Checks.PComplexHopf
