/-
Groupoids on the spectrum of a field are transitive over their field of invariants.
-/
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination

/-!
# Groupoids over a field and their fields of invariants

Let `L` be a field and `(L, G)` a Hopf algebroid with source `algebraMap L G` and target `t`. If
`K` is the field on which source and target agree, the map `L ⊗[K] L → G` is injective. So the
image of the groupoid in `Spec L × Spec L` is the whole of `Spec (L ⊗[K] L)`: the residual gerbe
at a generic point is a gerbe over `K`. This is Sweedler's predual of the Jacobson–Bourbaki
theorem; it needs neither a slice nor a Galois extension.

Only two consequences of the structure are used: the counit, and the fact that a relation
`∑ aᵢ t(bᵢ) = 0` survives comultiplication followed by contracting the right factor with a
functional.
-/

open TensorProduct

namespace DerivedGeometry.SupportConditions

variable {L G : Type*} [Field L] [CommRing G] [Algebra L G] (t : L →+* G)

/-- The subfield of elements on which source and target agree. -/
abbrev invariantField : Subfield L := (algebraMap L G).eqLocusField t

/-- A relation between source and target of a Hopf algebroid over a field already holds in the
tensor square over the field of invariants. -/
theorem sum_tmul_eq_zero_of_groupoid
    (e : G →+* L) (hs : ∀ a, e (algebraMap L G a) = a) (ht : ∀ a, e (t a) = a)
    (hΔ : ∀ (n : ℕ) (a b : Fin n → L), ∑ i, algebraMap L G (a i) * t (b i) = 0 →
      ∀ f : G →ₗ[L] L, ∑ i, algebraMap L G (a i) * t (f (t (b i))) = 0)
    (n : ℕ) (a b : Fin n → L) (h : ∑ i, algebraMap L G (a i) * t (b i) = 0) :
    ∑ i, a i ⊗ₜ[invariantField t] b i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases ha : a 0 = 0
    · simp only [Fin.sum_univ_succ, ha, map_zero, zero_mul, zero_add, zero_tmul] at h ⊢
      exact ih _ _ h
    by_cases hind : LinearIndependent L fun i : Fin n => t (b i.succ)
    · -- contracting with the coordinates shows that the coefficients are invariant
      obtain ⟨f, hf⟩ : ∃ f : Fin n → G →ₗ[L] L,
          ∀ i j, f j (t (b i.succ)) = if i = j then 1 else 0 := by
        choose f hf using fun j => LinearMap.exists_extend ((Module.Basis.span hind).coord j)
        refine ⟨f, fun i j => ?_⟩
        have h₁ := LinearMap.congr_fun (hf j) (Module.Basis.span hind i)
        simpa [Module.Basis.coord_apply, Finsupp.single_apply, Module.Basis.span_apply,
          eq_comm] using h₁
      set c : Fin n → L := fun i => a i.succ / a 0 with hc
      have hb₀ : ∀ j, f j (t (b 0)) = -c j := fun j => by
        have h₁ := congrArg (f j) h
        simp only [Fin.sum_univ_succ, map_add, map_zero, map_sum, ← Algebra.smul_def,
          map_smul, smul_eq_mul, hf] at h₁
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h₁
        rw [hc]
        field_simp
        linear_combination h₁
      have hmem : ∀ j, c j ∈ invariantField t := fun j => by
        have h₁ := hΔ (n + 1) a b h (f j)
        simp only [Fin.sum_univ_succ, hb₀, hf, apply_ite t, map_one, map_zero, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_neg, mul_neg] at h₁
        change algebraMap L G (c j) = t (c j)
        have h₂ : algebraMap L G (a j.succ) = algebraMap L G (a 0) * algebraMap L G (c j) := by
          rw [← map_mul, hc, mul_div_cancel₀ _ ha]
        have hu : IsUnit (algebraMap L G (a 0)) := (IsUnit.mk0 _ ha).map _
        apply hu.mul_left_cancel
        linear_combination h₁ - h₂
      let d : Fin n → invariantField t := fun j => ⟨c j, hmem j⟩
      have hsum : ∑ i, a i ⊗ₜ[invariantField t] b i =
          a 0 ⊗ₜ[invariantField t] (b 0 + ∑ i, c i * b i.succ) := by
        rw [Fin.sum_univ_succ, tmul_add, tmul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [show a i.succ = d i • a 0 from (div_mul_cancel₀ _ ha).symm, smul_tmul]
        rfl
      have hzero : b 0 + ∑ i, c i * b i.succ = 0 := by
        have h₁ := congrArg e h
        simp only [Fin.sum_univ_succ, map_add, map_sum, map_mul, hs, ht, map_zero] at h₁
        have h₂ : a 0 * (b 0 + ∑ i, c i * b i.succ) = 0 := by
          rw [mul_add, Finset.mul_sum, ← h₁]
          refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
          rw [hc, ← mul_assoc, mul_div_cancel₀ _ ha]
        exact (mul_eq_zero.mp h₂).resolve_left ha
      rw [hsum, hzero, tmul_zero]
    · -- a shorter relation makes the right factors dependent over the invariants
      obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hind
      have hrel : ∑ i, algebraMap L G (c i) * t (b i.succ) = 0 := by
        simpa only [Algebra.smul_def] using hc
      have hdep : ¬ LinearIndependent (invariantField t) fun i : Fin n => b i.succ := fun hli => by
        obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hli).coord i₀)
        have hg' : ∀ i, g (b i.succ) = if i = i₀ then 1 else 0 := fun i => by
          have h₁ := LinearMap.congr_fun hg (Module.Basis.span hli i)
          simpa [Module.Basis.coord_apply, Finsupp.single_apply, Module.Basis.span_apply,
            eq_comm] using h₁
        have h₁ := congrArg
          ((TensorProduct.rid (invariantField t) L).toLinearMap ∘ₗ g.lTensor L) (ih c _ hrel)
        simp [hg'] at h₁
        exact hi₀ h₁
      obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
      let r : Fin (n + 1) → invariantField t := Fin.cons 0 fun i => g i / g j
      have hr : ∑ i, r i • b i = 0 := by
        simp only [Fin.sum_univ_succ, r, Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add,
          div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hg, smul_zero]
      let a' : Fin (n + 1) → L := fun i => a i - r i • a j.succ
      have hz : ∑ i, a i ⊗ₜ[invariantField t] b i = ∑ i, a' i ⊗ₜ[invariantField t] b i := by
        simp only [a', sub_tmul, Finset.sum_sub_distrib, smul_tmul, ← tmul_sum, hr, tmul_zero,
          sub_zero]
      have hr' : ∑ i, algebraMap L G (r i • a j.succ) * t (b i) = 0 := by
        have h₁ : ∀ i, algebraMap L G (r i • a j.succ) * t (b i) =
            algebraMap L G (a j.succ) * t (r i • b i) := fun i => by
          rw [Subfield.smul_def, Subfield.smul_def, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
            (r i).2]
          ring
        simp only [h₁, ← Finset.mul_sum, ← map_sum, hr, map_zero, mul_zero]
      have h' : ∑ i, algebraMap L G (a' i) * t (b i) = 0 := by
        simp only [a', map_sub, sub_mul, Finset.sum_sub_distrib, h, hr', sub_zero]
      have hj' : a' j.succ = 0 := by simp [a', r, div_self hj]
      rw [hz, Fin.sum_univ_succAbove _ j.succ, hj', zero_tmul, zero_add]
      refine ih _ _ ?_
      rwa [Fin.sum_univ_succAbove _ j.succ, hj', map_zero, zero_mul, zero_add] at h'

/-- Source and target of a Hopf algebroid over a field embed the tensor square of that field over
its invariants. -/
theorem injective_of_groupoid
    (e : G →+* L) (hs : ∀ a, e (algebraMap L G a) = a) (ht : ∀ a, e (t a) = a)
    (hΔ : ∀ (n : ℕ) (a b : Fin n → L), ∑ i, algebraMap L G (a i) * t (b i) = 0 →
      ∀ f : G →ₗ[L] L, ∑ i, algebraMap L G (a i) * t (f (t (b i))) = 0)
    (φ : L ⊗[invariantField t] L →+ G)
    (hφ : ∀ a b, φ (a ⊗ₜ b) = algebraMap L G a * t b) :
    Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).mpr fun z hz => ?_
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset z
  let σ := S.equivFin.symm
  have hz' : z = ∑ i, (σ i).1.1 ⊗ₜ[invariantField t] (σ i).1.2 := by
    rw [hS, σ.sum_comp (fun x : S => x.1.1 ⊗ₜ[invariantField t] x.1.2)]
    exact (Finset.sum_coe_sort S _).symm
  rw [hz']
  refine sum_tmul_eq_zero_of_groupoid t e hs ht hΔ _ _ _ ?_
  simpa only [hz', map_sum, hφ] using hz

end DerivedGeometry.SupportConditions
