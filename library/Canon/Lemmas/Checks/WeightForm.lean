/-
The invariant form on the weights of a simple Lie algebra, characterised.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Mathlib.Data.Real.Basic

/-!
# The invariant inner product on weights

For a simple Lie algebra Habiro and Lê take the invariant inner product with `(α, α) = 2` for every
short root `α`. The library's form `QuantumGroup.CartanDatum.weightForm` is given by a formula in
the Cartan matrix. This file proves that it is the only form on the weight lattice with these
properties.

## Main results

* `Checks.WeightForm.eq_weightForm_iff`: a real bilinear form on the weights is the library's form
  exactly when it is invariant under the Weyl group, positive on the roots and `2` on the roots of
  least length.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Checks.WeightForm

variable {I : Type*} {C : CartanDatum I} {B : (I → ℤ) →+ (I → ℤ) →+ ℝ}

/-- For an invariant form, `2 (α_i, y) = ⟨y, α_i^∨⟩ (α_i, α_i)`. -/
theorem two_mul_apply_simpleRoot (hB : ∀ w ∈ C.weylGroup, ∀ x y, B (w x) (w y) = B x y) (i : I)
    (y : I → ℤ) : 2 * B (C.simpleRoot i) y = y i * B (C.simpleRoot i) (C.simpleRoot i) := by
  have h := hB _ (C.simpleReflectionEquiv_mem i) (C.simpleRoot i) y
  have h1 : C.simpleReflection i (C.simpleRoot i) = -C.simpleRoot i := by
    have h2 : C.simpleRoot i i = 2 := C.cartan_diag i
    rw [simpleReflection, h2, two_smul]
    abel
  rw [simpleReflectionEquiv_apply, simpleReflectionEquiv_apply, h1, simpleReflection, map_sub,
    map_neg, AddMonoidHom.neg_apply, map_zsmul, AddMonoidHom.neg_apply, zsmul_eq_mul] at h
  linarith

/-- For an invariant form, `2 (y, α_i) = ⟨y, α_i^∨⟩ (α_i, α_i)`. -/
theorem two_mul_apply_simpleRoot_right (hB : ∀ w ∈ C.weylGroup, ∀ x y, B (w x) (w y) = B x y)
    (i : I) (y : I → ℤ) :
    2 * B y (C.simpleRoot i) = y i * B (C.simpleRoot i) (C.simpleRoot i) :=
  two_mul_apply_simpleRoot (B := B.flip) (fun w hw x y => hB w hw y x) i y

variable [Fintype I]

/-- For an invariant form of an indecomposable datum the square lengths of the simple roots are
proportional to the symmetrizers. -/
theorem d_mul_apply_simpleRoot (hI : C.IsIndecomposable)
    (hB : ∀ w ∈ C.weylGroup, ∀ x y, B (w x) (w y) = B x y) (i j : I) :
    C.d j * B (C.simpleRoot i) (C.simpleRoot i) = C.d i * B (C.simpleRoot j) (C.simpleRoot j) := by
  classical
  let S := Finset.univ.filter fun j =>
    C.d j * B (C.simpleRoot i) (C.simpleRoot i) = C.d i * B (C.simpleRoot j) (C.simpleRoot j)
  have hS : S = Finset.univ := by
    refine hI.2 S ⟨i, by simp [S]⟩ fun k hk l hl => ?_
    by_contra ha
    refine hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, ?_⟩)
    have hk' := (Finset.mem_filter.1 hk).2
    have h1 := two_mul_apply_simpleRoot hB k (C.simpleRoot l)
    have h2 := two_mul_apply_simpleRoot_right hB l (C.simpleRoot k)
    have h3 : (C.cartan k l : ℝ) * B (C.simpleRoot k) (C.simpleRoot k) =
        C.cartan l k * B (C.simpleRoot l) (C.simpleRoot l) := h1.symm.trans h2
    have h4 : (C.d k : ℝ) * C.cartan k l = C.d l * C.cartan l k := by exact_mod_cast C.symm k l
    have ha' : (C.cartan k l : ℝ) ≠ 0 := by exact_mod_cast ha
    have hd : (C.d k : ℝ) ≠ 0 := by exact_mod_cast (C.d_pos k).ne'
    refine mul_left_cancel₀ (mul_ne_zero hd ha') ?_
    linear_combination C.d l * C.cartan k l * hk' + C.d i * C.d l * h3 -
      C.d i * B (C.simpleRoot l) (C.simpleRoot l) * h4
  have hj : j ∈ S := hS ▸ Finset.mem_univ j
  exact (Finset.mem_filter.1 hj).2

variable [DecidableEq I]

/-- **The invariant inner product with `(α, α) = 2` for every short root.** For the datum of a
simple Lie algebra a real bilinear form on the weight lattice is the library's form exactly when it
is invariant under the Weyl group, positive on the roots, and `2` on every root of least length. -/
theorem eq_weightForm_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    (∀ x y, B x y = C.weightForm x y) ↔
      (∀ w ∈ C.weylGroup, ∀ x y, B (w x) (w y) = B x y) ∧
        (∀ β ∈ C.roots, 0 < B (C.toWeight β) (C.toWeight β)) ∧
        ∀ β ∈ C.roots, (∀ γ ∈ C.roots,
          B (C.toWeight β) (C.toWeight β) ≤ B (C.toWeight γ) (C.toWeight γ)) →
            B (C.toWeight β) (C.toWeight β) = 2 := by
  have hD := C.index_ne_zero hC
  have : Nonempty I := hI.1
  constructor
  · intro h
    simp only [h]
    refine ⟨fun w hw x y => by rw [C.weightForm_apply_apply_of_mem_weylGroup hw], fun β hβ => ?_,
      fun β hβ hmin => ?_⟩
    · exact_mod_cast two_pos.trans_le (C.two_le_weightForm_of_mem_roots hD hβ)
    · obtain ⟨γ, hγ, h2⟩ := C.exists_mem_roots_weightForm_eq_two hD
      have h1 := hmin γ hγ
      rw [h2] at h1
      exact_mod_cast le_antisymm (by exact_mod_cast h1) (C.two_le_weightForm_of_mem_roots hD hβ)
  · rintro ⟨hB, hpos, h2⟩ x y
    obtain ⟨i, hi⟩ := C.exists_d_eq_iInf
    have hdi : (0 : ℝ) < C.d i := by exact_mod_cast C.d_pos i
    have hprop := d_mul_apply_simpleRoot hI hB i
    have hpos' : ∀ j, 0 < B (C.simpleRoot j) (C.simpleRoot j) := fun j => by
      simpa only [C.toWeight_single] using hpos _ (C.single_mem_roots j)
    have hBi : B (C.simpleRoot i) (C.simpleRoot i) = 2 := by
      have h := h2 _ (C.single_mem_roots i)
      rw [C.toWeight_single] at h
      refine h fun γ hγ => ?_
      obtain ⟨w, hw, j, hj⟩ := C.exists_weylGroup_of_mem_roots hγ
      rw [hj, hB w hw]
      have hle : (C.d i : ℝ) ≤ C.d j := by exact_mod_cast hi ▸ C.iInf_d_le j
      refine le_of_mul_le_mul_left ?_ hdi
      rw [← hprop j]
      exact mul_le_mul_of_nonneg_right hle (hpos' i).le
    have hroot : ∀ j z, B (C.simpleRoot j) z = C.weightForm (C.simpleRoot j) z := fun j z => by
      have h := two_mul_apply_simpleRoot hB j z
      have hj := hprop j
      rw [hBi] at hj
      rw [C.weightForm_simpleRoot_left hD, ← hi]
      push_cast
      rw [eq_div_iff hdi.ne']
      linear_combination C.d i / 2 * h - z j / 2 * hj
    have hlat : ∀ β z, B (C.toWeight β) z = C.weightForm (C.toWeight β) z := fun β z => by
      rw [C.weightForm_toWeight_left hD, toWeight, map_sum, AddMonoidHom.finsetSum_apply, form]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, AddMonoidHom.smul_apply, zsmul_eq_mul, hroot, C.weightForm_simpleRoot_left hD]
      push_cast
      ring
    have hx : C.toWeight (C.cartan.adjugate.mulVec x) = C.index • x := by
      rw [C.toWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, index]
    have h := hlat (C.cartan.adjugate.mulVec x) y
    rw [hx, map_zsmul, AddMonoidHom.smul_apply, zsmul_eq_mul, C.weightForm_smul_left] at h
    push_cast at h
    exact mul_left_cancel₀ (by exact_mod_cast hD) h

end Checks.WeightForm
