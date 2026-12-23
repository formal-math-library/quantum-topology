import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The frame of a flat connection on the functions

Let `D` be a ring with a differential frame over `R`.  If functions `a i` are the coefficients of a
flat connection on `R`, the operators `∂ i - a i` form a frame again.

## Main results

* `DifferentialFrame.ringHom_ext`: ring maps out of `D` are determined by functions and frame.
* `DifferentialFrame.exists_leftInverse`: division by the operators of the frame.
* `DifferentialFrame.exists_frame_of_flat`: the frame of a flat connection.
-/

noncomputable section

open MvPolynomial

universe u v

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- Ring maps are determined by their values on the functions and the operators of the frame. -/
theorem ringHom_ext {A : Type*} [Ring A] {f g : D →+* A} (h : ∀ r, f (Φ.coeff r) = g (Φ.coeff r))
    (h' : ∀ i, f (Φ.op i) = g (Φ.op i)) : f = g := by
  refine RingHom.ext fun P => ?_
  induction P using Φ.operator_induction with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mono c α =>
    rw [map_mul, map_mul, h, opMonomial, map_monomialHom, map_monomialHom]
    congr 3
    exact funext h'

/-- Right multiplications with the operators of a frame have left inverses which commute with each
other multiplication. -/
theorem exists_leftInverse : ∃ q : Fin n → D →+ D, (∀ i P, q i (P * Φ.op i) = P) ∧
    ∀ i, ∀ j ≠ i, ∀ P, q i (P * Φ.op j) = q i P * Φ.op j := by
  refine ⟨fun i => AddMonoidHom.mk' (fun P => Φ.nf ((Φ.nf.symm P).divMonomial (Finsupp.single i 1)))
    fun P Q => by rw [map_add, add_divMonomial, map_add], fun i P => ?_, fun i j hj P => ?_⟩
  · obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    rw [AddMonoidHom.mk'_apply, ← nf_mul_X, AddEquiv.symm_apply_apply, mul_X_divMonomial]
  · obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    rw [AddMonoidHom.mk'_apply, ← nf_mul_X, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      ← nf_mul_X]
    refine congrArg Φ.nf (MvPolynomial.ext _ _ fun m => ?_)
    have h : j ∈ (Finsupp.single i 1 + m).support ↔ j ∈ m.support := by
      simp [Finsupp.single_eq_of_ne hj]
    rw [coeff_divMonomial, coeff_mul_X', coeff_mul_X', coeff_divMonomial, if_congr h rfl rfl]
    split_ifs with hm
    · rw [add_tsub_assoc_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hm)))]
    · rfl

/-- Operators are functions up to multiples of the operators of the frame. -/
theorem exists_eq_coeff_add_sum (P : D) :
    ∃ (r : R) (b : Fin n → D), P = Φ.coeff r + ∑ i, b i * Φ.op i := by
  induction P using Φ.operator_induction with
  | add P Q hP hQ =>
    obtain ⟨r, b, rfl⟩ := hP
    obtain ⟨s, c, rfl⟩ := hQ
    exact ⟨r + s, b + c, by simp [add_mul, Finset.sum_add_distrib]; abel⟩
  | mono c α =>
    rcases eq_or_ne α 0 with rfl | h
    · exact ⟨c, 0, by simp [opMonomial_zero]⟩
    · obtain ⟨β, i, rfl⟩ := exists_eq_add_single h
      refine ⟨0, Pi.single i (Φ.coeff c * Φ.opMonomial β), ?_⟩
      rw [map_zero, zero_add, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Pi.single_eq_same,
        opMonomial_add, opMonomial_single, mul_assoc]
      intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]

/-- **The frame of a flat connection on the functions.** -/
theorem exists_frame_of_flat {a : Fin n → R} (ha : ∀ i j, Φ.der i (a j) = Φ.der j (a i)) :
    ∃ Ψ : DifferentialFrame R D n, Ψ.coeff = Φ.coeff ∧ ∀ i, Ψ.op i = Φ.op i - Φ.coeff (a i) := by
  have h (b : Fin n → R) (hb : ∀ i j, Φ.der i (b j) = Φ.der j (b i)) : ∃ f : D →+* D,
      (∀ r, f (Φ.coeff r) = Φ.coeff r) ∧ ∀ i, f (Φ.op i) = Φ.op i - Φ.coeff (b i) := by
    refine ⟨Φ.lift Φ.coeff (fun i => Φ.op i - Φ.coeff (b i)) (fun i j => ?_) fun i f => ?_,
      Φ.lift_coeff _ _ _ _, Φ.lift_op _ _ _ _⟩
    · have h1 := (Φ.op_commute i j).eq
      have h2 := Φ.op_coeff i (b j)
      have h3 := Φ.op_coeff j (b i)
      have h4 : Φ.coeff (b i) * Φ.coeff (b j) = Φ.coeff (b j) * Φ.coeff (b i) := by
        rw [← map_mul, mul_comm, map_mul]
      rw [Commute, SemiconjBy, sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, h1, h2, h3,
        hb i j, h4]
      abel
    · rw [sub_mul, mul_sub, Φ.op_coeff, ← map_mul, ← map_mul, mul_comm (b i)]
      abel
  obtain ⟨f, hf, hf'⟩ := h a ha
  obtain ⟨g, hg, hg'⟩ := h (-a) fun i j => by simp [ha i j]
  let e : D ≃+* D := .ofRingHom f g
    (Φ.ringHom_ext (fun r => by simp [hf, hg]) fun i => by simp [hf, hf', hg'])
    (Φ.ringHom_ext (fun r => by simp [hf, hg]) fun i => by simp [hg, hf', hg'])
  exact ⟨Φ.mapEquiv e, RingHom.ext hf, hf'⟩

end DifferentialFrame

end
