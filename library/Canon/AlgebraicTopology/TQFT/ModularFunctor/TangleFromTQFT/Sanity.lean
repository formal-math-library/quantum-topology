import Canon.AlgebraicTopology.TQFT.ModularFunctor.TangleFromTQFT
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open Set Topology unitInterval ModularFunctor.LabelSet
open scoped TensorProduct DirectSum

noncomputable section

namespace TangleFromTQFTSanity

section TangleFunctor

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L] (V : ModularFunctor.WithDuality L)
  (Q : ∀ n, ModularFunctor.StandardSurface (n + 1))

/-- `W^x_x = V(A; x̂, x)` is a line (the annulus axiom), the hom space of the identity. -/
theorem finrank_homSpace_self (hA : (Q 1).toExtendedSurface.IsAnnulus) (x : L) :
    Module.finrank ℂ (V.homSpace Q x [x]) = 1 := by
  have h01 : (Q 1).numbering 0 ≠ (Q 1).numbering 1 := (Q 1).numbering.injective.ne (by decide)
  refine (V.annulus (ModularFunctor.homSurface Q x [x]) hA _ _ h01).1 ?_
  show (Fin.cons (dual x) [x].get : Fin ([x].length + 1) → L)
      ((Q 1).numbering.symm ((Q 1).numbering 0)) = dual ((Fin.cons (dual x) [x].get :
        Fin ([x].length + 1) → L) ((Q 1).numbering.symm ((Q 1).numbering 1)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- Degenerate case: `W^x_∅ = V(D, x̂)` is a line exactly for the trivial label (disk axiom). -/
theorem finrank_homSpace_nil (hD : (Q 0).toExtendedSurface.IsDisk) (x : L) :
    Module.finrank ℂ (V.homSpace Q x []) = 1 ↔ x = one := by
  have h := V.disk (ModularFunctor.homSurface Q x []) hD ((Q 0).numbering 0)
  have hl : (ModularFunctor.homSurface Q x []).label ((Q 0).numbering 0) = dual x := by
    show (Fin.cons (dual x) ([] : List L).get : Fin (([] : List L).length + 1) → L)
      ((Q 0).numbering.symm ((Q 0).numbering 0)) = dual x
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hl] at h
  constructor
  · intro h1
    by_contra hx
    have h0 := h.2 fun e => hx (by rw [← dual_dual x, e, dual_one])
    exact one_ne_zero (h1.symm.trans h0)
  · rintro rfl
    exact h.1 dual_one

/-- The normalised `k` of `SqrtS` exists exactly when `S(â) = S(a)` for all `a`. -/
theorem nonempty_sqrtS_iff :
    Nonempty (ModularFunctor.SqrtS V) ↔ ∀ a, (V.duality.S (dual a) : ℂ) = V.duality.S a := by
  constructor
  · rintro ⟨k⟩ a
    rw [← k.2.1, ← k.2.1, k.2.2]
  · intro hS
    refine ⟨⟨fun a => (V.duality.S a : ℂ) ^ ((2 : ℕ)⁻¹ : ℂ), fun a =>
      Complex.cpow_nat_inv_pow _ two_ne_zero, fun a => congrArg (· ^ ((2 : ℕ)⁻¹ : ℂ)) (hS a)⟩⟩

/-- Degenerate case: for `x ≠ 1`, `W^x_∅ = V(D, x̂) = 0` (disk axiom). -/
theorem finrank_homSpace_nil_of_ne (hD : (Q 0).toExtendedSurface.IsDisk) {x : L} (hx : x ≠ one) :
    Module.finrank ℂ (V.homSpace Q x []) = 0 := by
  have h := V.disk (ModularFunctor.homSurface Q x []) hD ((Q 0).numbering 0)
  have hl : (ModularFunctor.homSurface Q x []).label ((Q 0).numbering 0) = dual x := by
    show (Fin.cons (dual x) ([] : List L).get : Fin (([] : List L).length + 1) → L)
      ((Q 0).numbering.symm ((Q 0).numbering 0)) = dual x
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hl] at h
  exact h.2 fun e => hx (by rw [← dual_dual x, e, dual_one])

/-- The identity family `α_x = id` is a coupon label from `l` to `l`. -/
theorem couponLabel_id (l : List L) : ∃ α : V.CouponLabel Q l l, ∀ x w, α x w = w :=
  ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

/-- Stacking coupons: `α : l₁ → l₂` then `β : l₂ → l₃` give the label `β ∘ α : l₁ → l₃`, acting
on `W^x_{l₁}` as `w ↦ β_x (α_x w)`. -/
theorem couponLabel_comp (l₁ l₂ l₃ : List L) (α : V.CouponLabel Q l₁ l₂)
    (β : V.CouponLabel Q l₂ l₃) (x : L) (w : V.homSpace Q x l₁) :
    (show V.CouponLabel Q l₁ l₃ from fun y => β y ∘ₗ α y) x w = β x (α x w) :=
  rfl

/-- The labels of a coupon with no ends form a line, `⊕ₓ End(W^x_∅) = End(W^1_∅) = ℂ`
(disk axiom). -/
theorem finrank_couponLabel_nil (hD : (Q 0).toExtendedSurface.IsDisk) :
    Module.finrank ℂ (V.CouponLabel Q [] []) = 1 := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : ∀ x, FiniteDimensional ℂ (V.homSpace Q x []) := fun x => V.finiteDimensional _
  rw [Module.finrank_pi_fintype, Finset.sum_eq_single one]
  · rw [Module.finrank_linearMap, (finrank_homSpace_nil V Q hD one).2 rfl]
  · intro x _ hx
    rw [Module.finrank_linearMap, finrank_homSpace_nil_of_ne V Q hD hx, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ one) h

/-- `W^x_a = V(A; x̂, a)` is a line for `x = a` and `0` otherwise (annulus axiom). -/
theorem finrank_homSpace_single [DecidableEq L] (hA : (Q 1).toExtendedSurface.IsAnnulus)
    (x a : L) : Module.finrank ℂ (V.homSpace Q x [a]) = if x = a then 1 else 0 := by
  have h01 : (Q 1).numbering 0 ≠ (Q 1).numbering 1 := (Q 1).numbering.injective.ne (by decide)
  have h := V.annulus (ModularFunctor.homSurface Q x [a]) hA _ _ h01
  have hl : (ModularFunctor.homSurface Q x [a]).label ((Q 1).numbering 0) =
      dual ((ModularFunctor.homSurface Q x [a]).label ((Q 1).numbering 1)) ↔ x = a := by
    show (Fin.cons (dual x) [a].get : Fin ([a].length + 1) → L)
        ((Q 1).numbering.symm ((Q 1).numbering 0)) = dual ((Fin.cons (dual x) [a].get :
          Fin ([a].length + 1) → L) ((Q 1).numbering.symm ((Q 1).numbering 1))) ↔ x = a
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    show dual x = dual a ↔ x = a
    exact ⟨fun e => by rw [← dual_dual x, e, dual_dual], fun e => e ▸ rfl⟩
  split_ifs with hx
  · exact h.1 (hl.2 hx)
  · exact h.2 fun e => hx (hl.1 e)

/-- The labels of a coupon from `[a]` to `[b]` form a line `End(W^a_a)` when `a = b` and
are `0` when `a ≠ b` (`W^x_a ≠ 0` only for `x = a`), so the bottom and top sequences both count. -/
theorem finrank_couponLabel_single [DecidableEq L] (hA : (Q 1).toExtendedSurface.IsAnnulus)
    (a b : L) : Module.finrank ℂ (V.CouponLabel Q [a] [b]) = if a = b then 1 else 0 := by
  have : Fintype L := Fintype.ofFinite L
  have : ∀ x l, FiniteDimensional ℂ (V.homSpace Q x l) := fun x l => V.finiteDimensional _
  rw [Module.finrank_pi_fintype, Finset.sum_eq_single a]
  · rw [Module.finrank_linearMap, finrank_homSpace_single V Q hA, finrank_homSpace_single V Q hA,
      if_pos rfl, one_mul]
  · intro x _ hx
    rw [Module.finrank_linearMap, finrank_homSpace_single V Q hA, if_neg hx, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- `a ⊗ b ∈ V(-Y) ⊗ E` acts by `w ↦ ⟨w, a⟩♮ b`, the modified (not the plain) pairing. -/
theorem homOfVector_tmul (k : ModularFunctor.SqrtS V) {Y : LabeledExtendedSurface L} {E : Type}
    [AddCommGroup E] [Module ℂ E] (a : V.space Y.reverse) (b : E) (w : V.space Y) :
    ModularFunctor.homOfVector V k (a ⊗ₜ b) w = ModularFunctor.renormalizedPairing V k Y w a • b := by
  simp only [ModularFunctor.homOfVector, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.flip_apply, LinearMap.coe_rTensorHom, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul]

/-- Agreement with Walker §11 (p. 103): the modified pairing `⟨·, ·⟩♮ : V(Y, l) ⊗ V(-Y, l̂) → ℂ`
used here is `k(l) ⟨·, ·⟩`, the usual pairing of the modular functor scaled by
`k(l) = ∏ᵢ k(lᵢ)`, the square-root-of-`S` factor of the boundary labels.
Catalogue: qt-def-modified-pairing-on-a-modular-functor. -/
theorem renormalizedPairing_agreement (k : ModularFunctor.SqrtS V) (Y : LabeledExtendedSurface L)
    (w : V.space Y) (a : V.space Y.reverse) :
    ModularFunctor.renormalizedPairing V k Y w a = (∏ᶠ i, k.1 (Y.label i)) * V.duality.pairing Y w a := by
  simp only [ModularFunctor.renormalizedPairing, LinearMap.smul_apply, smul_eq_mul]

/-- Division by a nonzero `β` takes `β` to `1`. -/
theorem divideBy_self {M : Type} [AddCommGroup M] [Module ℂ M] {β : M} (hβ : β ≠ 0) :
    ModularFunctor.divideBy β β = 1 := by
  have h : ∃ φ : Module.Dual ℂ M, φ β = 1 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ M, φ β ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hβ ((Module.forall_dual_apply_eq_zero_iff ℂ β).1 hc)
    exact ⟨(φ β)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩
  rw [ModularFunctor.divideBy, dif_pos h]
  exact h.choose_spec

/-- The square law of the modified pairing: on a surface `Y` with finitely many boundary circles,
labelled `l`, `(⟨w, a⟩♮)² = S(l₁) ⋯ S(lₙ) ⟨w, a⟩²`, since `k(l)² = S(l₁) ⋯ S(lₙ)`. The plain
pairing, the pairing scaled by `S(l₁) ⋯ S(lₙ)` and the pairing scaled by `k(l)⁻¹` would give
the factor `1`, `S(l)²` or `S(l)⁻¹` in place of `S(l) = S(l₁) ⋯ S(lₙ)`.
Catalogue: qt-def-modified-pairing-on-a-modular-functor. -/
theorem renormalizedPairing_sq_eq (k : ModularFunctor.SqrtS V) (Y : LabeledExtendedSurface L)
    [Finite Y.toExtendedSurface.boundaryIndex] (w : V.space Y) (a : V.space Y.reverse) :
    ModularFunctor.renormalizedPairing V k Y w a ^ 2 =
      (∏ᶠ i, (V.duality.S (Y.label i) : ℂ)) * V.duality.pairing Y w a ^ 2 := by
  simp only [ModularFunctor.renormalizedPairing, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_pow, finprod_pow (Set.toFinite _)]
  simp only [k.2.1]

/-- The modified pairing is not the plain pairing: where `S(l₁) ⋯ S(lₙ) ≠ 1` for the boundary
labels `l` of `Y` and `⟨w, a⟩ ≠ 0`, `⟨w, a⟩♮ ≠ ⟨w, a⟩`.
Catalogue: qt-def-modified-pairing-on-a-modular-functor. -/
theorem renormalizedPairing_ne_pairing (k : ModularFunctor.SqrtS V) (Y : LabeledExtendedSurface L)
    [Finite Y.toExtendedSurface.boundaryIndex] (w : V.space Y) (a : V.space Y.reverse)
    (hS : ∏ᶠ i, (V.duality.S (Y.label i) : ℂ) ≠ 1) (hp : V.duality.pairing Y w a ≠ 0) :
    ModularFunctor.renormalizedPairing V k Y w a ≠ V.duality.pairing Y w a := by
  intro h
  have h2 := renormalizedPairing_sq_eq V k Y w a
  rw [h] at h2
  exact hS (mul_right_cancel₀ (pow_ne_zero 2 hp) (h2.symm.trans (one_mul _).symm))

end TangleFunctor

end TangleFromTQFTSanity
