/-
The reflection of Stendhal diagrams in the presentation by positions.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose
import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection

/-!
# Stendhal diagrams turned upside down

Turning diagrams upside down fixes the vertical strands, the dots and the crossings of the
presentation of `T^λ` by positions and reverses products, as every relation is symmetric.

## Main results

* `FloerLinks.Webster.exists_flip`: an isomorphism of `T^λ` with its opposite that fixes the
  vertical strands and is its own inverse.
-/

noncomputable section

universe u v

open MulOpposite

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [CommRing k]
  {P : KLRParameters D k} {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

section Commute

variable {A : Type*} [Ring A] [Algebra k A]

/-- Substituting the opposites of two commuting elements gives the opposite value. -/
theorem evalPair_op_of_commute (p : MvPolynomial (Fin 2) k) {a b : A} (h : Commute a b) :
    KLR.evalPair p (op a) (op b) = op (KLR.evalPair p a b) := by
  rw [KLR.evalPair, KLR.evalPair, Finset.op_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [op_smul, ← op_pow, ← op_pow, ← op_mul, (h.symm.pow_pow _ _).eq]

/-- Substituting the opposites of three commuting elements gives the opposite value. -/
theorem dividedDiff_op_of_commute (p : MvPolynomial (Fin 2) k) {a b c : A} (hab : Commute a b)
    (hac : Commute a c) (hbc : Commute b c) :
    KLR.dividedDiff p (op a) (op b) (op c) = op (KLR.dividedDiff p a b c) := by
  rw [KLR.dividedDiff, KLR.dividedDiff, Finset.op_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [op_smul]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul, Finset.op_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← op_pow, ← op_pow, ← op_pow, ← op_mul, ← op_mul,
    ((hbc.pow_pow _ _).mul_right (hab.symm.pow_pow _ _)).eq, (hac.symm.pow_pow _ _).eq]

/-- An element that commutes with two others commutes with the value at them. -/
theorem commute_evalPair (p : MvPolynomial (Fin 2) k) {d a b : A} (ha : Commute d a)
    (hb : Commute d b) : Commute d (KLR.evalPair p a b) :=
  Commute.sum_right _ _ _ fun _ _ => ((ha.pow_right _).mul_right (hb.pow_right _)).smul_right _

/-- An element that commutes with three others commutes with the divided difference at them. -/
theorem commute_dividedDiff (p : MvPolynomial (Fin 2) k) {d a b c : A} (ha : Commute d a)
    (hb : Commute d b) (hc : Commute d c) : Commute d (KLR.dividedDiff p a b c) :=
  Commute.sum_right _ _ _ fun _ _ => ((Commute.sum_right _ _ _ fun _ _ =>
    (ha.pow_right _).mul_right (hc.pow_right _)).mul_right (hb.pow_right _)).smul_right _

end Commute

/-- A crossing moves vertical strands to the exchanged ones. -/
theorem e_mul_tau_eq (a : ℕ) (w : Triple ν ℓ) :
    e P lam w * tau P lam ν a = tau P lam ν a * e P lam (w.swap a) := by
  rw [StendhalAlgebra.tau_mul_e, Triple.swap_swap]

/-- Three strands reversed by crossings. -/
theorem exists_reversed {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q r : Option I}
    (hw : w.1 = l₁ ++ p :: q :: r :: l₂) :
    ∃ u : Triple ν ℓ, u.1 = l₁ ++ r :: q :: p :: l₂ ∧
      e P lam w * (tau P lam ν l₁.length * tau P lam ν (l₁.length + 1) * tau P lam ν l₁.length -
          tau P lam ν (l₁.length + 1) * tau P lam ν l₁.length * tau P lam ν (l₁.length + 1)) =
        (tau P lam ν l₁.length * tau P lam ν (l₁.length + 1) * tau P lam ν l₁.length -
            tau P lam ν (l₁.length + 1) * tau P lam ν l₁.length * tau P lam ν (l₁.length + 1)) *
          e P lam u := by
  have h₀ := Triple.swap_val_append hw rfl
  have h₁ := Triple.swap_val_append (w := w.swap l₁.length) (l₁ := l₁ ++ [q]) (l₂ := l₂) (p := p)
    (q := r) (a := l₁.length + 1) (by simp [h₀]) (by simp)
  have h₂ := Triple.swap_val_append (w := (w.swap l₁.length).swap (l₁.length + 1))
    (l₁ := l₁) (l₂ := p :: l₂) (p := q) (q := r) (a := l₁.length) (by simp [h₁]) rfl
  have k₀ := Triple.swap_val_append (w := w) (l₁ := l₁ ++ [p]) (l₂ := l₂) (p := q) (q := r)
    (a := l₁.length + 1) (by simp [hw]) (by simp)
  have k₁ := Triple.swap_val_append (w := w.swap (l₁.length + 1)) (l₁ := l₁) (l₂ := q :: l₂)
    (p := p) (q := r) (a := l₁.length) (by simp [k₀]) rfl
  have k₂ := Triple.swap_val_append (w := (w.swap (l₁.length + 1)).swap l₁.length)
    (l₁ := l₁ ++ [r]) (l₂ := l₂) (p := p) (q := q) (a := l₁.length + 1) (by simp [k₁]) (by simp)
  refine ⟨_, h₂, ?_⟩
  have hu : ((w.swap (l₁.length + 1)).swap l₁.length).swap (l₁.length + 1) =
      ((w.swap l₁.length).swap (l₁.length + 1)).swap l₁.length :=
    Triple.ext (by rw [h₂, k₂]; simp)
  have move : ∀ (a : ℕ) (z : Triple ν ℓ) (y : StendhalAlgebra P lam ν),
      e P lam z * (tau P lam ν a * y) = tau P lam ν a * (e P lam (z.swap a) * y) := fun a z y => by
    rw [← mul_assoc, e_mul_tau_eq, mul_assoc]
  simp only [mul_sub, sub_mul, mul_assoc, move, e_mul_tau_eq]
  rw [hu]

variable (P lam ν) in
/-- The values of the reflection on the generators. -/
def flipGen (g : Gen ν ℓ) : (StendhalAlgebra P lam ν)ᵐᵒᵖ :=
  op (StendhalAlgebra.mk P lam ν (FreeAlgebra.ι k g))

/-- The values respect the relations. -/
theorem flipGen_rel ⦃c d : FreeAlgebra k (Gen ν ℓ)⦄ (h : Stendhal.Rel P lam ν c d) :
    FreeAlgebra.lift k (flipGen P lam ν) c = FreeAlgebra.lift k (flipGen P lam ν) d := by
  have ge (w : Triple ν ℓ) : flipGen P lam ν (.e w) = op (e P lam w) := rfl
  have gx (a : ℕ) : flipGen P lam ν (.x a) = op (x P lam ν a) := rfl
  have gt (a : ℕ) : flipGen P lam ν (.tau a) = op (tau P lam ν a) := rfl
  have hx (a : ℕ) (w : Triple ν ℓ) : Commute (e P lam w) (x P lam ν a) :=
    (StendhalAlgebra.x_mul_e P lam a w).symm
  have hxx (a b : ℕ) : Commute (x P lam ν a) (x P lam ν b) := StendhalAlgebra.x_mul_x P lam a b
  have mx (a : ℕ) (w : Triple ν ℓ) (y : StendhalAlgebra P lam ν) :
      e P lam w * (x P lam ν a * y) = x P lam ν a * (e P lam w * y) := by
    rw [← mul_assoc, (hx a w).eq, mul_assoc]
  have mt (a : ℕ) (w : Triple ν ℓ) (y : StendhalAlgebra P lam ν) :
      e P lam w * (tau P lam ν a * y) = tau P lam ν a * (e P lam (w.swap a) * y) := by
    rw [← mul_assoc, e_mul_tau_eq, mul_assoc]
  have hsq (a : ℕ) (w : Triple ν ℓ) : e P lam w * (tau P lam ν a * tau P lam ν a) =
      tau P lam ν a * tau P lam ν a * e P lam w := by
    rw [← mul_assoc, e_mul_tau_eq, mul_assoc, e_mul_tau_eq, Triple.swap_swap, ← mul_assoc]
  cases h with
  | e_mul_e w z =>
    simp only [map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ge, ← op_mul]
    rw [StendhalAlgebra.e_mul_e]
    split_ifs <;> simp_all
  | sum_e => simp [ge, ← Finset.op_sum, StendhalAlgebra.sum_e]
  | x_out a h => simp [gx, StendhalAlgebra.x_out P lam h]
  | tau_out a h => simp [gt, StendhalAlgebra.tau_out P lam h]
  | x_mul_e a w => simp [gx, ge, ← op_mul, StendhalAlgebra.x_mul_e]
  | tau_mul_e a w => simp [gt, ge, ← op_mul, e_mul_tau_eq]
  | x_red w l₁ l₂ hw =>
    simp [gx, ge, ← op_mul, (hx _ _).eq, StendhalAlgebra.x_red P lam hw rfl]
  | tau_red w l₁ l₂ hw =>
    simp [gt, ge, ← op_mul, e_mul_tau_eq,
      StendhalAlgebra.tau_red P lam (Triple.swap_val_append hw rfl) rfl]
  | x_mul_x a b => simp [gx, ← op_mul, StendhalAlgebra.x_mul_x P lam a b]
  | tau_mul_tau a b h => simp [gt, ← op_mul, StendhalAlgebra.tau_mul_tau P lam h]
  | tau_mul_x a b h h' => simp [gt, gx, ← op_mul, StendhalAlgebra.tau_mul_x P lam h h']
  | tau_mul_x_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, gt, gx, ge,
      ← op_mul, ← op_sub]
    simp only [mul_sub, mx, mt, (hx _ _).eq, e_mul_tau_eq]
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, StendhalAlgebra.x_mul_tau_left P lam
        (Triple.swap_val_append hw rfl) rfl]
    rcases eq_or_ne p q with rfl | hpq
    · rcases eq_or_ne p none with rfl | hp <;> simp [*, show w.swap l₁.length = w from
        Triple.ext ((Triple.swap_val_append hw rfl).trans hw.symm)]
    · simp [hpq, hpq.symm]
  | x_mul_tau_left w l₁ l₂ p q hw =>
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, gt, gx, ge,
      ← op_mul, ← op_sub]
    simp only [mul_sub, mx, mt, (hx _ _).eq, e_mul_tau_eq]
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, StendhalAlgebra.tau_mul_x_left P lam
        (Triple.swap_val_append hw rfl) rfl]
    rcases eq_or_ne p q with rfl | hpq
    · rcases eq_or_ne p none with rfl | hp <;> simp [*, show w.swap l₁.length = w from
        Triple.ext ((Triple.swap_val_append hw rfl).trans hw.symm)]
    · simp [hpq, hpq.symm]
  | tau_sq_black w l₁ l₂ i j hw =>
    simp only [map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply, gt, gx, ge,
      evalPair_op_of_commute _ (hxx _ _), ← op_mul]
    rw [hsq, StendhalAlgebra.tau_sq_black P lam hw rfl,
      (commute_evalPair _ (hx _ _) (hx _ _)).eq]
  | tau_sq_black_red w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, gt, gx, ge, ← op_pow, ← op_mul]
    rw [hsq, StendhalAlgebra.tau_sq_black_red P lam hw hm rfl, ((hx _ _).pow_right _).eq]
  | tau_sq_red_black w l₁ l₂ i m hw hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, gt, gx, ge, ← op_pow, ← op_mul]
    rw [hsq, StendhalAlgebra.tau_sq_red_black P lam hw hm rfl, ((hx _ _).pow_right _).eq]
  | braid_black w l₁ l₂ i j l hw =>
    simp only [map_mul, map_sub, apply_ite, map_zero, KLR.map_dividedDiff,
      FreeAlgebra.lift_ι_apply, gt, gx, ge,
      dividedDiff_op_of_commute _ (hxx _ _) (hxx _ _) (hxx _ _), ← op_mul, ← op_sub]
    obtain ⟨u, hu, he⟩ := exists_reversed (P := P) (lam := lam) hw
    simp only [← mul_assoc] at he ⊢
    rw [he, StendhalAlgebra.braid_black P lam hu rfl]
    rcases eq_or_ne i l with rfl | hil
    · simp [show u = w from Triple.ext (hu.trans hw.symm),
        (commute_dividedDiff (P.Q i j) (hx l₁.length w) (hx (l₁.length + 1) w)
          (hx (l₁.length + 2) w)).eq]
    · simp [hil, hil.symm]
  | braid_red_middle w l₁ l₂ i l m hw hm =>
    simp only [map_mul, map_sub, apply_ite, map_zero, map_sum, map_pow,
      FreeAlgebra.lift_ι_apply, gt, gx, ge, ← op_pow, ← op_mul, ← op_sub, ← Finset.op_sum]
    obtain ⟨u, hu, he⟩ := exists_reversed (P := P) (lam := lam) hw
    simp only [← mul_assoc] at he ⊢
    rw [he, StendhalAlgebra.braid_red_middle P lam hu hm rfl]
    rcases eq_or_ne i l with rfl | hil
    · have hcomm : Commute (e P lam w) (∑ c ∈ Finset.range (lam m i),
          x P lam ν l₁.length ^ c * x P lam ν (l₁.length + 2) ^ (lam m i - 1 - c)) :=
        Commute.sum_right _ _ _ fun _ _ =>
          ((hx _ _).pow_right _).mul_right ((hx _ _).pow_right _)
      simp only [show u = w from Triple.ext (hu.trans hw.symm), if_true, ← hcomm.eq]
      congr 2
      exact Finset.sum_congr rfl fun c _ => ((hxx _ _).pow_pow _ _).eq
    · simp [hil, hil.symm]
  | braid_red_outer w l₁ l₂ p q r hw h =>
    simp only [map_mul, map_sub, map_zero, FreeAlgebra.lift_ι_apply, gt, ge, ← op_mul, ← op_sub]
    obtain ⟨u, hu, he⟩ := exists_reversed (P := P) (lam := lam) hw
    simp only [← mul_assoc] at he ⊢
    rw [he, StendhalAlgebra.braid_red_outer P lam hu h.symm rfl, op_zero]

/-- The reflection of `T̃^λ`, a map to the opposite algebra. -/
def stendhalFlip : StendhalAlgebra P lam ν →ₐ[k] (StendhalAlgebra P lam ν)ᵐᵒᵖ :=
  StendhalAlgebra.lift (flipGen P lam ν) flipGen_rel

/-- The reflection of `T^λ`, a map to the opposite algebra. -/
def tensorFlip : TensorProductAlgebra P lam ν →ₐ[k] (TensorProductAlgebra P lam ν)ᵐᵒᵖ :=
  TensorProductAlgebra.descend ((AlgHom.op (ofStendhal P lam ν)).comp stendhalFlip) fun w hw => by
    rw [AlgHom.comp_apply, stendhalFlip, StendhalAlgebra.e, StendhalAlgebra.lift_mk,
      AlgHom.op_apply_apply, flipGen, unop_op]
    exact congrArg op (TensorProductAlgebra.e_eq_zero_of_isViolated P lam hw)

/-- The reflection fixes the image of each generator. -/
theorem tensorFlip_mk (g : Gen ν ℓ) :
    tensorFlip (ofStendhal P lam ν (StendhalAlgebra.mk P lam ν (FreeAlgebra.ι k g))) =
      op (ofStendhal P lam ν (StendhalAlgebra.mk P lam ν (FreeAlgebra.ι k g))) := by
  rw [tensorFlip, TensorProductAlgebra.descend_ofStendhal, AlgHom.comp_apply, stendhalFlip,
    StendhalAlgebra.lift_mk, flipGen]
  rfl

/-- The reflection is its own inverse. -/
theorem tensorFlip_tensorFlip (a : TensorProductAlgebra P lam ν) :
    (tensorFlip (tensorFlip a).unop).unop = a := by
  obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam a
  induction r using StendhalAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, algebraMap_apply, unop_op, AlgHom.commutes,
      algebraMap_apply, unop_op]
  | e w => rw [e, tensorFlip_mk, unop_op, tensorFlip_mk, unop_op]
  | x a => rw [x, tensorFlip_mk, unop_op, tensorFlip_mk, unop_op]
  | tau a => rw [tau, tensorFlip_mk, unop_op, tensorFlip_mk, unop_op]
  | add a b ha hb => simp only [map_add, unop_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, unop_mul, ha, hb]

/-- **Diagrams turned upside down**: an isomorphism with the opposite algebra that fixes the
vertical strands and is its own inverse. -/
theorem exists_flip (P : KLRParameters D k) (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ) :
    ∃ ψ : TensorProductAlgebra P lam ν ≃+* (TensorProductAlgebra P lam ν)ᵐᵒᵖ,
    (∀ w, ψ (TensorProductAlgebra.e P lam w) = op (TensorProductAlgebra.e P lam w)) ∧
      (∀ a, (ψ (ψ a).unop).unop = a) :=
  ⟨{ tensorFlip.toRingHom with
      invFun := fun a => (tensorFlip a.unop).unop
      left_inv := tensorFlip_tensorFlip
      right_inv := fun a => unop_injective (tensorFlip_tensorFlip a.unop) },
    fun _ => tensorFlip_mk _, tensorFlip_tensorFlip⟩

end FloerLinks.Webster

end
