import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Changing the frame of a ring of differential operators

An invertible matrix of functions takes the lifts `opⱼ` of a differential frame to
`∑ⱼ aᵢⱼ opⱼ`. When these commute they form a frame again: their monomials have as principal
symbols the images of the monomials under the linear change of the variables. On a group scheme
this takes coordinate derivations to invariant ones.

## Main results

* `DifferentialFrame.change`: the new frame.
-/

noncomputable section

open MvPolynomial

universe u v

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}
variable (Φ : DifferentialFrame R D n) (a : Matrix (Fin n) (Fin n) R)

/-- The new lifts. -/
def changeOp (i : Fin n) : D :=
  ∑ j, Φ.coeff (a i j) * Φ.op j

/-- The linear change of variables of a matrix. -/
def changeVariables : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => ∑ j, C (a i j) * X j

/-- Changes of variables compose as matrices multiply. -/
theorem changeVariables_comp (b : Matrix (Fin n) (Fin n) R) :
    (changeVariables b).comp (changeVariables a) = changeVariables (a * b) := by
  refine algHom_ext fun i => ?_
  simp only [changeVariables, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C,
    algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  exact Finset.sum_comm

/-- The trivial change of variables. -/
theorem changeVariables_one : changeVariables (1 : Matrix (Fin n) (Fin n) R) = AlgHom.id R _ := by
  refine algHom_ext fun i => ?_
  simp [changeVariables, Matrix.one_apply, apply_ite C]

/-- An invertible matrix changes the variables bijectively. -/
theorem changeVariables_bijective (ha : IsUnit a) : Function.Bijective (changeVariables a) := by
  obtain ⟨u, rfl⟩ := ha
  refine (AlgEquiv.ofAlgHom (changeVariables (u : Matrix (Fin n) (Fin n) R))
    (changeVariables (↑u⁻¹ : Matrix (Fin n) (Fin n) R)) ?_ ?_).bijective
  · rw [changeVariables_comp, Units.inv_mul, changeVariables_one]
  · rw [changeVariables_comp, Units.mul_inv, changeVariables_one]

/-- A change of variables keeps forms of a given degree. -/
theorem isHomogeneous_changeVariables {d : ℕ} {s : MvPolynomial (Fin n) R}
    (hs : s.IsHomogeneous d) : (changeVariables a s).IsHomogeneous d := by
  have h : ∀ i, (∑ j, C (a i j) * X j).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X R j).C_mul _
  simpa [changeVariables] using hs.aeval (g := fun i => ∑ j, C (a i j) * X j) h

variable (h : ∀ i j, Commute (Φ.changeOp a i) (Φ.changeOp a j))

/-- The new normal form of a monomial and its principal symbol. -/
theorem normalFormHom_change_monomial (α : Fin n →₀ ℕ) (c : R) :
    normalFormHom Φ.coeff (Φ.changeOp a) h (monomial α c) ∈ Φ.orderLT (α.degree + 1) ∧
      Φ.symbol α.degree (normalFormHom Φ.coeff (Φ.changeOp a) h (monomial α c)) =
        changeVariables a (monomial α c) := by
  have hop : ∀ i, Φ.changeOp a i = Φ.nf (∑ j, C (a i j) * X j) := fun i => by
    simp [changeOp, nf_C_mul]
  have hhom : ∀ i, (∑ j, C (a i j) * X j).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X R j).C_mul _
  have key : ∀ (m : ℕ) (β : Fin n →₀ ℕ), β.degree = m → ∀ c : R,
      normalFormHom Φ.coeff (Φ.changeOp a) h (monomial β c) ∈ Φ.orderLT (m + 1) ∧
        Φ.symbol m (normalFormHom Φ.coeff (Φ.changeOp a) h (monomial β c)) =
          changeVariables a (monomial β c) := by
    intro m
    induction m with
    | zero =>
      intro β hβ c
      rw [Finsupp.degree_eq_zero_iff] at hβ
      subst hβ
      have e : normalFormHom Φ.coeff (Φ.changeOp a) h (monomial 0 c) = Φ.coeff c := by
        rw [normalFormHom]
        erw [AddMonoidAlgebra.liftNC_single]
        simp
      rw [e, monomial_zero', ← Φ.nf_C, Φ.symbol_nf (isHomogeneous_C _ _)]
      exact ⟨Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT (isHomogeneous_C _ _)),
        by rw [changeVariables, aeval_C]; rfl⟩
    | succ m ih =>
      intro β hβ c
      obtain ⟨γ, i, rfl⟩ := exists_eq_add_single (α := β) fun h0 => by simp [h0] at hβ
      rw [map_add, Finsupp.degree_single, Nat.add_right_cancel_iff] at hβ
      obtain ⟨hmem, hsym⟩ := ih γ hβ c
      have e : normalFormHom Φ.coeff (Φ.changeOp a) h (monomial (γ + Finsupp.single i 1) c) =
          normalFormHom Φ.coeff (Φ.changeOp a) h (monomial γ c) * Φ.changeOp a i := by
        simp only [normalFormHom]
        erw [AddMonoidAlgebra.liftNC_single, AddMonoidAlgebra.liftNC_single]
        rw [mul_assoc, ofAdd_add, map_mul]
        congr 2
        show evalCommuting _ h (monomial (Finsupp.single i 1) 1) = _
        simp [evalCommuting, ← X_pow_eq_monomial]
      have hi : Φ.changeOp a i ∈ Φ.orderLT 2 :=
        hop i ▸ Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT (hhom i))
      refine ⟨?_, ?_⟩
      · rw [e]
        rw [show m + 1 + 1 = m + 2 from rfl]
        exact Φ.mul_mem_orderLT (a := m) (b := 2) hmem hi
      · rw [e, Φ.symbol_mul (b := 1) hmem hi, hsym, hop, Φ.symbol_nf (hhom i)]
        have hsplit : monomial (γ + Finsupp.single i 1) c = monomial γ c * X i := by
          rw [X, monomial_mul, mul_one]
        rw [hsplit, map_mul, changeVariables, aeval_X]
  exact key _ α rfl c

/-- New normal forms respect the order. -/
theorem normalFormHom_change_mem {d : ℕ} {s : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n d) :
    normalFormHom Φ.coeff (Φ.changeOp a) h s ∈ Φ.orderLT d :=
  polyLT_induction (P := fun s => normalFormHom Φ.coeff (Φ.changeOp a) h s ∈ Φ.orderLT d)
    (by rw [map_zero]; exact zero_mem _) (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
    (fun α c hα => Φ.orderLT_mono hα (Φ.normalFormHom_change_monomial a h α c).1) hs

/-- The principal symbol of the new normal form of a form. -/
theorem symbol_normalFormHom_change {d : ℕ} {s : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous d) :
    Φ.symbol d (normalFormHom Φ.coeff (Φ.changeOp a) h s) = changeVariables a s := by
  rw [s.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hd : α.degree = d := by
    by_contra hne
    exact mem_support_iff.1 hα (hs.coeff_eq_zero hne)
  exact hd ▸ (Φ.normalFormHom_change_monomial a h α _).2

/-- The new monomials form a basis. -/
theorem normalFormHom_change_bijective (ha : IsUnit a) :
    Function.Bijective (normalFormHom Φ.coeff (Φ.changeOp a) h) := by
  have hσ := changeVariables_bijective a ha
  have hsub : ∀ {d : ℕ} {s : MvPolynomial (Fin n) R}, s ∈ polyLT R n (d + 1) →
      s - homogeneousComponent d s ∈ polyLT R n d := fun {d s} hs => by
    refine mem_polyLT.2 fun α hα => ?_
    rw [coeff_sub, coeff_homogeneousComponent] at hα
    split_ifs at hα with hd
    · exact absurd (sub_self _) hα
    · have := mem_polyLT.1 hs α (by rwa [sub_zero] at hα)
      omega
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun P => ?_⟩
  · suffices ∀ d, s ∈ polyLT R n d → s = 0 from this _ (mem_polyLT_totalDegree s)
    intro d hd
    induction d with
    | zero => rwa [polyLT_zero, Submodule.mem_bot] at hd
    | succ d ih =>
      have h1 := Φ.symbol_eq_zero (Φ.normalFormHom_change_mem a h (hsub hd))
      rw [map_sub, hs, zero_sub, map_neg, neg_eq_zero,
        Φ.symbol_normalFormHom_change a h (homogeneousComponent_isHomogeneous d s)] at h1
      have h2 : homogeneousComponent d s = 0 := hσ.1 (by rw [h1, map_zero])
      exact ih (by simpa [h2] using hsub hd)
  · obtain ⟨d, hP⟩ := Φ.exists_mem_orderLT P
    suffices ∀ d, ∀ P ∈ Φ.orderLT d, ∃ s, normalFormHom Φ.coeff (Φ.changeOp a) h s = P from
      this _ P hP
    intro d
    induction d with
    | zero =>
      intro P hP
      rw [orderLT_zero, AddSubgroup.mem_bot] at hP
      exact ⟨0, by rw [map_zero, hP]⟩
    | succ d ih =>
      intro P hP
      obtain ⟨t, ht⟩ := hσ.2 (Φ.symbol d P)
      -- only the part of degree `d` of `t` matters
      have hlin : ∀ s, changeVariables a (homogeneousComponent d s) =
          homogeneousComponent d (changeVariables a s) := fun s => by
        induction s using MvPolynomial.induction_on' with
        | monomial α c =>
          rw [homogeneousComponent_of_mem (isHomogeneous_monomial c (rfl : α.degree = α.degree)),
            homogeneousComponent_of_mem
              (isHomogeneous_changeVariables a (isHomogeneous_monomial c rfl))]
          split_ifs <;> simp
        | add p q hp hq => simp only [map_add, hp, hq]
      have ht' : changeVariables a (homogeneousComponent d t) = Φ.symbol d P := by
        rw [hlin, ht, homogeneousComponent_eq_self (Φ.symbol_isHomogeneous d P)]
      set t' := homogeneousComponent d t
      have hhom : t'.IsHomogeneous d := homogeneousComponent_isHomogeneous d t
      have hmem : P - normalFormHom Φ.coeff (Φ.changeOp a) h t' ∈ Φ.orderLT d := by
        refine Φ.mem_orderLT_of_symbol_eq_zero (sub_mem hP
          (Φ.normalFormHom_change_mem a h (isHomogeneous_mem_polyLT hhom))) ?_
        rw [map_sub, Φ.symbol_normalFormHom_change a h hhom, ht', sub_self]
      obtain ⟨s, hs⟩ := ih _ hmem
      exact ⟨s + t', by rw [map_add, hs, sub_add_cancel]⟩

/-- The frame of an invertible combination of the lifts, when these commute. -/
def change (ha : IsUnit a) : DifferentialFrame R D n where
  coeff := Φ.coeff
  der i := ∑ j, a i j • Φ.der j
  op := Φ.changeOp a
  op_commute := h
  op_coeff i f := by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [changeOp, Finset.sum_mul, Finset.mul_sum, map_sum, mul_assoc, Φ.op_coeff, mul_add,
      Finset.sum_add_distrib]
    simp only [← mul_assoc, ← map_mul, Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply,
      smul_eq_mul, mul_comm f]
  normalForm_bijective := Φ.normalFormHom_change_bijective a h ha

end DifferentialFrame

end
