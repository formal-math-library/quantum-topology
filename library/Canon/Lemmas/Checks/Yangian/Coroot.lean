/-
The Lie algebra in its Yangian, and weights of a module as values on the simple coroots.
-/
import Canon.Lemmas.Checks.YangianWeightShift
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius

/-!
# The simple coroots in the Yangian

The elements `x^±_{i,0}` and `ξ_{i,0}` are, up to the symmetrizers, Chevalley generators: there is
a homomorphism from the enveloping algebra of the Lie algebra of the Cartan matrix under which
`d_i α_i^∨` goes to `ξ_{i,0}`.  So the weight of a vector is given by the values of the coroots.

## Main results

* `Checks.YangianCoroot.exists_enveloping`.
* `Checks.YangianCoroot.mem_weightSpace_iff`: a vector has weight `μ` when `α_i^∨` acts by `μ_i`.
-/

noncomputable section

namespace Checks.YangianCoroot

open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.Yangian

variable {I : Type*} (C : CartanDatum I)

/-! ### Chevalley generators scaled by the symmetrizers -/

section

variable {A : Type*} [Ring A]

/-- Brackets with one element, as an iterate. -/
theorem foldr_lie_ofFn (a y : A) (n : ℕ) :
    (List.ofFn fun _ : Fin n => a).foldr (fun b c => ⁅b, c⁆) y =
      (fun z => a * z - z * a)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, Function.iterate_succ_apply', Ring.lie_def]

variable [Algebra ℂ A]

/-- Brackets of a multiple of an element with a multiple of another one. -/
theorem iterate_smul (b c : ℂ) (a y : A) (n : ℕ) :
    (fun z => (c • a) * z - z * (c • a))^[n] (b • y) =
      (c ^ n * b) • (fun z => a * z - z * a)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, smul_mul_smul_comm,
      smul_mul_smul_comm, mul_comm (c ^ n * b), ← smul_sub, pow_succ', mul_assoc]

/-- Elements `H_i`, `E_i`, `F_i` of an algebra with the relations of `d_i h_i`, `e_i` and `d_i f_i`
are their images under a homomorphism from the enveloping algebra. -/
theorem exists_lift [DecidableEq I] (H E F : I → A) (hHH : ∀ i j, H i * H j - H j * H i = 0)
    (hEF : ∀ i, E i * F i - F i * E i = H i) (hEF' : ∀ i j, i ≠ j → E i * F j - F j * E i = 0)
    (hHE : ∀ i j, H i * E j - E j * H i = (C.pairing i j : ℂ) • E j)
    (hHF : ∀ i j, H i * F j - F j * H i = (-C.pairing i j : ℂ) • F j)
    (hE : ∀ i j, i ≠ j → (fun z => E i * z - z * E i)^[C.serreExp i j] (E j) = 0)
    (hF : ∀ i j, i ≠ j → (fun z => F i * z - z * F i)^[C.serreExp i j] (F j) = 0) :
    ∃ φ : C.Enveloping →ₐ[ℂ] A, (∀ i, (C.d i : ℂ) • φ (Enveloping.h C i) = H i) ∧
      (∀ i, φ (Enveloping.e C i) = E i) ∧ ∀ i, (C.d i : ℂ) • φ (Enveloping.f C i) = F i := by
  have hd : ∀ i, (C.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hexp : ∀ i j, i ≠ j → C.serreExp i j = (-C.cartan i j).toNat + 1 := fun i j hij => by
    have := C.cartan_nonpos i j hij
    rw [serreExp]
    omega
  have hp : ∀ i j, (C.d i : ℂ)⁻¹ * C.pairing i j = C.cartan i j := fun i j => by
    rw [CartanDatum.pairing, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ (hd i)]
  suffices h : ∃ φ : C.Enveloping →ₐ[ℂ] A, (∀ i, φ (Enveloping.h C i) = (C.d i : ℂ)⁻¹ • H i) ∧
      (∀ i, φ (Enveloping.e C i) = E i) ∧ ∀ i, φ (Enveloping.f C i) = (C.d i : ℂ)⁻¹ • F i by
    obtain ⟨φ, hH, hE, hF⟩ := h
    exact ⟨φ, fun i => by rw [hH, smul_inv_smul₀ (hd i)], hE,
      fun i => by rw [hF, smul_inv_smul₀ (hd i)]⟩
  refine Enveloping.exists_lift C _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i j => ?_) (fun i j => ?_) fun i j => ?_
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (C.d j : ℂ)⁻¹, ← smul_sub, hHH, smul_zero]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    split_ifs with hij
    · rw [← hij, hEF]
    · rw [hEF' i j hij, smul_zero]
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hHE, smul_smul, hp, Int.cast_smul_eq_zsmul]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (C.d j : ℂ)⁻¹, ← smul_sub, hHF, smul_smul,
      mul_comm (C.d i : ℂ)⁻¹, mul_assoc, mul_neg, hp, ← Int.cast_smul_eq_zsmul ℂ, smul_smul,
      ← neg_smul]
    congr 1
    ring
  · by_cases hij : i = j
    · subst hij
      rw [sub_self]
      exact Function.iterate_fixed (by simp) _
    · have h := hE i j hij
      rwa [hexp i j hij, Function.iterate_succ_apply] at h
  · by_cases hij : i = j
    · subst hij
      rw [sub_self]
      exact Function.iterate_fixed (by simp) _
    · have h := iterate_smul (C.d j : ℂ)⁻¹ (C.d i : ℂ)⁻¹ (F i) (F j) (C.serreExp i j)
      rwa [hF i j hij, smul_zero, hexp i j hij, Function.iterate_succ_apply] at h

end

/-! ### The Yangian -/

variable (ħ : ℂ)

/-- The Serre relation of the Lie algebra. -/
theorem iterate_lie_x (s : Bool) {i j : I} (hij : i ≠ j) :
    (fun z => x C ħ s i 0 * z - z * x C ħ s i 0)^[C.serreExp i j] (x C ħ s j 0) = 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.serre (C := C) (ħ := ħ) s i j hij (fun _ => 0) 0)
  simp only [foldr_lie_ofFn, Finset.sum_const, map_zero, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, map_smul] at h
  refine Eq.trans ?_ ((smul_eq_zero.1 h).resolve_left
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
  generalize C.serreExp i j = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_sub, map_mul, map_mul]
    rfl

/-- **The Lie algebra in the Yangian.**  There is a homomorphism from the enveloping algebra that
takes the Chevalley generators `d_i h_i`, `e_i` and `d_i f_i` to `ξ_{i,0}`, `x^+_{i,0}` and
`x^-_{i,0}`. -/
theorem exists_enveloping [DecidableEq I] :
    ∃ φ : C.Enveloping →ₐ[ℂ] Yangian C ħ,
      (∀ i, (C.d i : ℂ) • φ (Enveloping.h C i) = xi C ħ i 0) ∧
        (∀ i, φ (Enveloping.e C i) = x C ħ true i 0) ∧
          ∀ i, (C.d i : ℂ) • φ (Enveloping.f C i) = x C ħ false i 0 := by
  refine exists_lift C _ _ _ (fun i j => ?_) (fun i => ?_) (fun i j hij => ?_) (fun i j => ?_)
    (fun i j => ?_) (fun i j => iterate_lie_x C ħ true) fun i j => iterate_lie_x C ħ false
  · have h := RingQuot.mkAlgHom_rel ℂ (Rel.xi_xi (C := C) (ħ := ħ) i j 0 0)
    rwa [Ring.lie_def, map_sub, map_mul, map_mul, map_zero] at h
  · have h := RingQuot.mkAlgHom_rel ℂ (Rel.xPlus_xMinus (C := C) (ħ := ħ) i 0 0)
    rwa [Ring.lie_def, map_sub, map_mul, map_mul] at h
  · have h := RingQuot.mkAlgHom_rel ℂ (Rel.xPlus_xMinus_of_ne (C := C) (ħ := ħ) i j hij 0 0)
    rwa [Ring.lie_def, map_sub, map_mul, map_mul, map_zero] at h
  · exact (sub_eq_iff_eq_add'.2 (YangianWeightShift.xi_zero_mul_x true i j 0)).trans (by simp [sgn])
  · exact (sub_eq_iff_eq_add'.2 (YangianWeightShift.xi_zero_mul_x false i j 0)).trans
      (by simp [sgn])

variable {C ħ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

/-- **Weights are values on the coroots.**  A vector has weight `μ` exactly when every simple
coroot `α_i^∨ = h_i` acts on it by `μ_i`. -/
theorem mem_weightSpace_iff [DecidableEq I] {φ : C.Enveloping →ₐ[ℂ] Yangian C ħ}
    (hφ : ∀ i, (C.d i : ℂ) • φ (Enveloping.h C i) = xi C ħ i 0) {μ : I → ℂ} {v : V} :
    v ∈ weightSpace C ħ V μ ↔ ∀ i, φ (Enveloping.h C i) • v = μ i • v := by
  rw [YangianWeightShift.mem_weightSpace_iff]
  refine forall_congr' fun i => ?_
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  rw [← hφ, smul_assoc, mul_smul]
  exact (smul_right_injective V hd).eq_iff

end Checks.YangianCoroot

end
