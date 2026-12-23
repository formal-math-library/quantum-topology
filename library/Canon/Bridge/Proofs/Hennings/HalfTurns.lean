/-
The bracket of a rotational Gauss code depends on the half-turns only through their differences
at the crossings.
-/
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Lemmas.Hennings.SlicedSum
import Canon.Lemmas.Hennings.Presentation
import Canon.Lemmas.Hopf.Ribbon
import Canon.Other.Proofs.HopfAlgebra.Ribbon.Reverse
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Basic

/-!
# Half-turns and legs

The sum of the Hennings algorithm on a rotational Gauss code is linear in the tensor of the two
legs at every crossing.  So only the tensors `(S ^ a ⊗ S ^ b) R₂₁` matter, and by
`(S ⊗ S) R = R` they depend on the difference `b - a` alone.

## Main definitions

* `Hennings.codeValue`: the product over the components for given legs at the crossings.
* `Hennings.turnTensor`: the tensor `(S ^ a ⊗ S ^ b) R₂₁`.

## Main results

* `Hennings.bracket_eq_sum_codeValue`: the bracket as a sum of values of pairs of legs.
* `Hennings.turnTensor_eq_of_sub_eq`: the tensor depends on the difference of the half-turns.
* `Hennings.sum_piFinset_eq_of_tensor`: sums of multilinear functions of the pairs of legs
  depend on the tensors only.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra

namespace Hennings

section Tensor

variable {k H : Type*} [CommRing k] [Ring H] [Algebra k H]

/-- A function of pairs of legs at finitely many crossings that is linear in the tensor at each
crossing has, over any two families of legs with the same tensors, the same sum. -/
theorem sum_piFinset_eq_of_tensor {C κ : Type*} [Fintype C] [DecidableEq C] [Nonempty κ]
    [DecidableEq κ] (F : (C → H × H) → k)
    (hF : ∀ c f, ∃ Λ : H ⊗[k] H →ₗ[k] k, ∀ x y, F (Function.update f c (x, y)) = Λ (x ⊗ₜ y))
    (g : C → κ → H × H) (T T' : C → Finset κ)
    (h : ∀ c, ∑ j ∈ T c, (g c j).1 ⊗ₜ[k] (g c j).2 = ∑ j ∈ T' c, (g c j).1 ⊗ₜ[k] (g c j).2) :
    ∑ f ∈ Fintype.piFinset T, F (fun c => g c (f c)) =
      ∑ f ∈ Fintype.piFinset T', F (fun c => g c (f c)) := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have split : ∀ (T : C → Finset κ) (c : C),
      ∑ f ∈ Fintype.piFinset T, F (fun c => g c (f c)) =
        ∑ f ∈ Fintype.piFinset (Function.update T c {j₀}), ∑ j ∈ T c,
          F (Function.update (fun c => g c (f c)) c (g c j)) := by
    intro T c
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun f => (Function.update f c j₀, f c))
      (fun p => Function.update p.1 c p.2) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hf ⊢
      refine ⟨fun c' => ?_, hf c⟩
      by_cases e : c' = c
      · subst e; simp
      · simpa [Function.update_of_ne e] using hf c'
    · intro p hp
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro c'
      by_cases e : c' = c
      · subst e; simpa using hp.2
      · simpa [Function.update_of_ne e] using hp.1 c'
    · intro f _
      simp
    · intro p hp
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
      have := hp.1 c
      simp only [Function.update_self, Finset.mem_singleton] at this
      refine Prod.ext ?_ (by simp)
      simp only [Function.update_idem]
      rw [← this, Function.update_eq_self]
    · intro f _
      congr 1
      funext c'
      by_cases e : c' = c
      · subst e; simp
      · simp [Function.update_of_ne e]
  have hA : ∀ A : Finset C, ∑ f ∈ Fintype.piFinset T, F (fun c => g c (f c)) =
      ∑ f ∈ Fintype.piFinset (fun c => if c ∈ A then T' c else T c), F (fun c => g c (f c)) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert c A hc ih =>
      rw [ih, split _ c, split (fun c' => if c' ∈ insert c A then T' c' else T c') c]
      have e : Function.update (fun c' => if c' ∈ insert c A then T' c' else T c') c {j₀} =
          Function.update (fun c' => if c' ∈ A then T' c' else T c') c {j₀} := by
        funext c'
        by_cases e : c' = c
        · subst e; simp
        · simp [e]
      rw [e]
      refine Finset.sum_congr rfl fun f _ => ?_
      obtain ⟨Λ, hΛ⟩ := hF c (fun c' => g c' (f c'))
      simp only [if_neg hc, Finset.mem_insert_self, if_true, hΛ, ← map_sum, h c]
  simpa using hA Finset.univ

variable {n m : ℕ}

/-- The product over the components of the values of `lam` at `z i` times the legs met along the
component, later ones to the left. -/
def codeValue (lam : H →ₗ[k] k) (z : Fin n → H) (code : Fin n → List (Fin m × Bool))
    (f : Fin m → H × H) : k :=
  ∏ i, lam (z i * ((code i).reverse.map fun p => if p.2 then (f p.1).1 else (f p.1).2).prod)

/-- The value of a code is linear in the tensor of the legs at a crossing that is passed once
over and once under. -/
theorem exists_linearMap_codeValue (lam : H →ₗ[k] k) (z : Fin n → H)
    (code : Fin n → List (Fin m × Bool)) (c : Fin m)
    (hc : ∀ o : Bool, ((List.finRange n).flatMap code).countP (fun p => decide (p = (c, o))) = 1)
    (f : Fin m → H × H) :
    ∃ Λ : H ⊗[k] H →ₗ[k] k, ∀ x y,
      codeValue lam z code (Function.update f c (x, y)) = Λ (x ⊗ₜ y) := by
  let L : Fin n → List (Fin n ⊕ Fin m × Bool) := fun i =>
    Sum.inl i :: (code i).reverse.map Sum.inr
  let β : (Fin m → H × H) → Fin n ⊕ Fin m × Bool → H := fun f =>
    Sum.elim z fun p => if p.2 then (f p.1).1 else (f p.1).2
  have hval : ∀ f,
      codeValue lam z code f = wordsValue lam L (fun _ => 1) (β f) (List.finRange n) :=
    fun f => by
      unfold codeValue wordsValue
      rw [Fin.prod_univ_def]
      simp [L, β, Function.comp_def]
  let cl : Bool → Fin n ⊕ Fin m × Bool → Bool := fun o =>
    Sum.elim (fun _ => false) fun p => decide (p = (c, o))
  have hcl : ∀ o, ((List.finRange n).flatMap L).countP (cl o) = 1 := fun o => by
    rw [← hc o, List.countP_flatMap, List.countP_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, L, cl, List.countP_cons, List.countP_map,
      List.countP_reverse, Sum.elim_inl]
    simp [Function.comp_def]
  have hx : ∀ y, ∃ Λ : H →ₗ[k] k, ∀ x,
      codeValue lam z code (Function.update f c (x, y)) = Λ x := fun y => by
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_wordsValue lam L (fun _ => 1) (cl true)
      (fun _ => LinearMap.id) (β (Function.update f c (0, y))) _ (hcl true)
    refine ⟨Λ, fun x => ?_⟩
    rw [← hΛ x, hval]
    congr 1
    funext p
    rcases p with i | ⟨c', o⟩
    · simp [β, cl]
    · by_cases e : c' = c
      · subst e; cases o <;> simp [β, cl]
      · simp [β, cl, e]
  have hy : ∀ x, ∃ Λ : H →ₗ[k] k, ∀ y,
      codeValue lam z code (Function.update f c (x, y)) = Λ y := fun x => by
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_wordsValue lam L (fun _ => 1) (cl false)
      (fun _ => LinearMap.id) (β (Function.update f c (x, 0))) _ (hcl false)
    refine ⟨Λ, fun y => ?_⟩
    rw [← hΛ y, hval]
    congr 1
    funext p
    rcases p with i | ⟨c', o⟩
    · simp [β, cl]
    · by_cases e : c' = c
      · subst e; cases o <;> simp [β, cl]
      · simp [β, cl, e]
  refine ⟨TensorProduct.lift (LinearMap.mk₂ k
    (fun x y => codeValue lam z code (Function.update f c (x, y)))
    (fun x x' y => by obtain ⟨Λ, hΛ⟩ := hx y; simp [hΛ])
    (fun r x y => by obtain ⟨Λ, hΛ⟩ := hx y; simp [hΛ])
    (fun x y y' => by obtain ⟨Λ, hΛ⟩ := hy x; simp [hΛ])
    (fun r x y => by obtain ⟨Λ, hΛ⟩ := hy x; simp [hΛ])), fun x y => ?_⟩
  rw [TensorProduct.lift.tmul]
  rfl

end Tensor

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {G : Hˣ}

/-- For a pivotal unit, one more antipode before `S ^ a` gives `S ^ (a + 1)`. -/
theorem antipodePow_antipode (hG : Hopf.IsPivotalElem k (G : H)) (a : ℤ) (x : H) :
    antipodePow k G a (antipode k x) = antipodePow k G (a + 1) x := by
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
      one_mul]
  rcases Int.emod_two_eq_zero_or_one a with h0 | h1
  · have e1 : (a + 1) / 2 = a / 2 := by omega
    have e2 : (a + 1) % 2 = 1 := by omega
    simp [antipodePow, e1, e2, h0]
  · have e1 : (a + 1) / 2 = a / 2 + 1 := by omega
    have e2 : (a + 1) % 2 = 0 := by omega
    simp only [antipodePow, e1, e2, h1, if_true, one_ne_zero, if_false, hG.antipode_antipode,
      hinv]
    rw [zpow_add_one, neg_add, zpow_add, zpow_neg_one, Units.val_mul, Units.val_mul,
      ← Units.val_mul (G ^ (-(a / 2))), ((Commute.refl G).zpow_left _).inv_right.eq, Units.val_mul]
    simp only [mul_assoc]

/-- The tensor `(S ^ a ⊗ S ^ b) R₂₁`. -/
def turnTensor (G : Hˣ) (R : H ⊗[k] H) (a b : ℤ) : H ⊗[k] H :=
  TensorProduct.map (antipodePowLin G a) (antipodePowLin G b) (Canon.tensorFlip k R)

@[simp] theorem antipodePowLin_apply (G : Hˣ) (a : ℤ) (x : H) :
    antipodePowLin (k := k) G a x = antipodePow k G a x := rfl

/-- The antipode on both legs shifts both powers. -/
theorem map_antipodePowLin_comp_antipode (hG : Hopf.IsPivotalElem k (G : H)) (a b : ℤ)
    (z : H ⊗[k] H) :
    TensorProduct.map (antipodePowLin G a) (antipodePowLin G b)
        (TensorProduct.map (antipode k) (antipode k) z) =
      TensorProduct.map (antipodePowLin G (a + 1)) (antipodePowLin G (b + 1)) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [antipodePow_antipode hG]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {R : H ⊗[k] H} {v : H}

/-- One more half-turn of both legs keeps the tensor. -/
theorem turnTensor_add_one (hG : Hopf.IsPivotalElem k (G : H)) (hR : Canon.IsUniversalRMatrix R)
    (a b : ℤ) : turnTensor G R (a + 1) (b + 1) = turnTensor G R a b := by
  have hflip : ∀ z : H ⊗[k] H, Canon.tensorFlip k (TensorProduct.map (antipode k) (antipode k) z) =
      TensorProduct.map (antipode k) (antipode k) (Canon.tensorFlip k z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Canon.tensorFlip]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [turnTensor, ← map_antipodePowLin_comp_antipode hG, ← hflip, hR.map_antipode_antipode]
  rfl

/-- The tensor depends on the difference of the two numbers of half-turns alone. -/
theorem turnTensor_eq_of_sub_eq (hG : Hopf.IsPivotalElem k (G : H))
    (hR : Canon.IsUniversalRMatrix R) {a b a' b' : ℤ} (h : b - a = b' - a') :
    turnTensor G R a b = turnTensor G R a' b' := by
  have key : ∀ (a e : ℤ), turnTensor G R a (a + e) = turnTensor G R 0 e := fun a e => by
    induction a using Int.induction_on with
    | zero => simp
    | succ j ih => rw [← ih, ← turnTensor_add_one hG hR (j : ℤ)]; congr 1; omega
    | pred j ih =>
      rw [← ih, ← turnTensor_add_one hG hR (-(j : ℤ) - 1) (-(j : ℤ) - 1 + e)]
      congr 1 <;> omega
  rw [show b = a + (b - a) by omega, key, h, show b' = a' + (b' - a') by omega, key]
  congr 1
  omega

/-- The powers of the antipode on the element at a crossing of the reverse structure. -/
theorem map_antipodePowLin_crossingElement_reverse (hG : Hopf.IsPivotalElem k (G : H))
    (hv : Canon.IsRibbonElement R v) (o : Bool) (a b : ℤ) :
    TensorProduct.map (antipodePowLin G a) (antipodePowLin G b)
        (Canon.BeadCalculus.crossingElement hv.reverse o) =
      turnTensor G R a (b + if o then 1 else 0) := by
  have hR := hv.isUniversalRMatrix
  cases o
  · have hq : ((hv.reverse.isUniversalRMatrix.isUnit.unit⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) =
        Canon.tensorFlip k R := by
      refine Units.inv_eq_of_mul_eq_one_left ?_
      rw [IsUnit.unit_spec, Canon.IsUniversalRMatrix.reverseElement, ← map_mul,
        hR.isUnit.mul_val_inv, map_one]
    simp [Canon.BeadCalculus.crossingElement, hq, turnTensor]
  · simp only [Canon.BeadCalculus.crossingElement, if_true, turnTensor,
      Canon.IsUniversalRMatrix.reverseElement, hR.inv_eq_antipode_rTensor]
    clear hR hv
    induction R using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Canon.tensorFlip, antipodePow_antipode hG]
    | add x y hx hy => simp only [map_add, hx, hy]

variable {ι : Type*} [Fintype ι] {n m : ℕ}

/-- The bracket of a code in which every crossing has one number of half-turns on its over and
one on its under strand, as a sum of values of pairs of legs. -/
theorem bracket_eq_sum_codeValue (hG : Hopf.IsPivotalElem k (G : H)) (lam : H →ₗ[k] k)
    (s t : ι → H) (pos : Fin m → Bool) (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ))
    (ho hu : Fin m → ℤ) (hcode : ∀ i, ∀ p ∈ code i, p.2.2 = if p.2.1 then ho p.1 else hu p.1) :
    bracket lam G s t pos W code = ∑ f : Fin m → ι,
      codeValue lam (fun i => ((G ^ (1 - W i) : Hˣ) : H))
        (fun i => (code i).map fun p => (p.1, p.2.1)) fun c =>
        (antipodePow k G (ho c) (t (f c)),
          antipodePow k G (hu c + if pos c then 1 else 0) (s (f c))) := by
  unfold bracket codeValue word
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_
  rw [← List.map_reverse, List.map_map]
  congr 3
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply]
  have e := hcode i p (List.mem_reverse.1 hp)
  obtain ⟨c, o, h⟩ := p
  simp only at e
  subst e
  cases o <;> cases hpos : pos c <;> simp [bead, hpos, antipodePow_antipode hG]

end Hennings

end
