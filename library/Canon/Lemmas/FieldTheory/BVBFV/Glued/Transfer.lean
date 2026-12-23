/-
Passing identities in seam fields from the first functional to the second.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Bracket
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedQuadratic

/-!
# Transfer along common fields

A function of a field of the first kind which is a combination of pairings with fields of the
second kind is transferred to the same combination of the second functional on these fields; by
nondegeneracy the zero function is transferred only to zero.

## Main definitions and results

* `BVBFV.SeamData.Transfers`: the relation, linear, with `BVBFV.SeamData.Transfers.eq_zero`.
* `BVBFV.SeamData.glued_right_left_eq`: the joining term in its second form.
* `BVBFV.GradedMap.prodMap`: two vector fields on a product.
-/

open Finset

universe u

noncomputable section

namespace BVBFV

variable {W₁ W₂ : GradedSpace.{u}}

/-- Two vector fields as one on the product. -/
def GradedMap.prodMap {s : ℤ} (L₁ : GradedMap W₁ W₁ s) (L₂ : GradedMap W₂ W₂ s) :
    GradedMap (W₁.prod W₂) (W₁.prod W₂) s where
  components
    | Sum.inl i => (L₁.components i).map fun c => ⟨Sum.inl c.1, c.2⟩
    | Sum.inr i => (L₂.components i).map fun c => ⟨Sum.inr c.1, c.2⟩
  degree_eq
    | Sum.inl i, c, hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      exact L₁.degree_eq i k hk
    | Sum.inr i, c, hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      exact L₂.degree_eq i k hk

/-- The product field on an entry of the first factor. -/
theorem GradedMap.prodMap_apply_left {s : ℤ} (L₁ : GradedMap W₁ W₁ s) (L₂ : GradedMap W₂ W₂ s)
    (x : W₁.Point) :
    (L₁.prodMap L₂).apply (leftEntry W₂ x) = (L₁.apply x).map (leftEntry W₂) := by
  show ((L₁.components x.1).map _).map _ = ((L₁.components x.1).map _).map _
  refine (List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm)
  exact List.map_congr_left fun c _ => rfl

/-- The product field on an entry of the second factor. -/
theorem GradedMap.prodMap_apply_right {s : ℤ} (L₁ : GradedMap W₁ W₁ s) (L₂ : GradedMap W₂ W₂ s)
    (x : W₂.Point) :
    (L₁.prodMap L₂).apply (rightEntry W₁ x) = (L₂.apply x).map (rightEntry W₁) := by
  show ((L₂.components x.1).map _).map _ = ((L₂.components x.1).map _).map _
  refine (List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm)
  exact List.map_congr_left fun c _ => rfl

namespace SeamData

variable {D : Type} [Fintype D] (d : SeamData W₁ W₂ D)

/-- The function `Φ` of fields of the first kind of a type is transferred to the number `z`. -/
def Transfers (q : D) (c : List W₂.Point) (Φ : d.A q → ℂ) (z : ℂ) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (k : τ → ℂ) (J : τ → d.B q),
    (∀ a, Φ a = ∑ t, k t * (d.P q a (J t) : ℂ)) ∧
      z = ∑ t, k t * d.S₂ (d.secondPoint q (J t) :: c)

variable {d} {q : D} {c : List W₂.Point}

/-- The pairing with a field is transferred to the value on it. -/
theorem transfers_pairing (J : d.B q) :
    d.Transfers q c (fun a => (d.P q a J : ℂ)) (d.S₂ (d.secondPoint q J :: c)) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => J, fun a => by simp, by simp⟩

/-- The first functional against an entry is transferred to its partner. -/
theorem transfers_partner (y : W₁.Point) :
    d.Transfers q c (fun a => d.S₁ [d.first q a, y])
      (d.lam * d.S₂ (d.secondPoint q (d.partner y q) :: c)) :=
  ⟨Unit, inferInstance, fun _ => d.lam, fun _ => d.partner y q,
    fun a => by simp [d.partner_spec], by simp⟩

/-- Transfer respects scalars. -/
theorem Transfers.const_mul {Φ : d.A q → ℂ} {z : ℂ} (h : d.Transfers q c Φ z) (r : ℂ) :
    d.Transfers q c (fun a => r * Φ a) (r * z) := by
  obtain ⟨τ, hτ, k, J, hΦ, rfl⟩ := h
  refine ⟨τ, hτ, fun t => r * k t, J, fun a => ?_, ?_⟩
  · simp only [hΦ, mul_sum, mul_assoc]
  · simp only [mul_sum, mul_assoc]

/-- Transfer respects sums. -/
theorem Transfers.add {Φ Φ' : d.A q → ℂ} {z z' : ℂ} (h : d.Transfers q c Φ z)
    (h' : d.Transfers q c Φ' z') : d.Transfers q c (fun a => Φ a + Φ' a) (z + z') := by
  obtain ⟨τ, hτ, k, J, hΦ, rfl⟩ := h
  obtain ⟨τ', hτ', k', J', hΦ', rfl⟩ := h'
  exact ⟨τ ⊕ τ', inferInstance, Sum.elim k k', Sum.elim J J',
    fun a => by simp [hΦ, hΦ', Fintype.sum_sum_type], by simp [Fintype.sum_sum_type]⟩

/-- The zero function is transferred to zero. -/
theorem transfers_zero : d.Transfers q c (fun _ => 0) 0 :=
  ⟨Fin 0, inferInstance, Fin.elim0, fun t => t.elim0, fun a => by simp, by simp⟩

/-- Transfer respects finite sums. -/
theorem transfers_sum {ι : Type*} (s : Finset ι) {Φ : ι → d.A q → ℂ} {z : ι → ℂ}
    (h : ∀ i ∈ s, d.Transfers q c (Φ i) (z i)) :
    d.Transfers q c (fun a => ∑ i ∈ s, Φ i a) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using transfers_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Transfer respects sums over lists. -/
theorem transfers_list_sum {ι : Type*} (l : List ι) {Φ : ι → d.A q → ℂ} {z : ι → ℂ}
    (h : ∀ i, d.Transfers q c (Φ i) (z i)) :
    d.Transfers q c (fun a => (l.map fun i => Φ i a).sum) (l.map z).sum := by
  induction l with
  | nil => exact transfers_zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i).add ih

/-- **Only zero is transferred from zero.** -/
theorem Transfers.eq_zero {Φ : d.A q → ℂ} {z : ℂ} (h : d.Transfers q c Φ z)
    (h0 : ∀ a, Φ a = 0) : z = 0 := by
  obtain ⟨τ, hτ, k, J, hΦ, rfl⟩ := h
  let T : d.B q →ₗ[ℝ] ℂ :=
    { toFun := fun J => d.S₂ (d.secondPoint q J :: c)
      map_add' := fun J J' => by
        simp only [secondPoint, map_add]
        exact d.quadratic₂.1.1 [] c _ _ _
      map_smul' := fun r J => by
        simp only [secondPoint, map_smul, RingHom.id_apply]
        exact d.quadratic₂.1.2.1 [] c _ r _ }
  let M : MultilinearMap ℝ (fun _ : Unit => d.B q) ℂ :=
    MultilinearMap.ofSubsingleton ℝ (d.B q) ℂ () T
  refine Eq.trans ?_ (sum_mul_apply_eq_zero (P := fun _ : Unit => d.P q)
    (fun _ => d.nondegenerate q) k (fun t _ => J t) (fun β => ?_) M)
  · rfl
  · simp only [Fintype.univ_unit, Finset.prod_singleton]
    exact (hΦ _).symm.trans (h0 _)

variable (d)

/-- The first functional against a field of the first kind, in the other order. -/
theorem S₁_swap_first (x : W₁.Point) (q : D) (a : d.A q) :
    d.S₁ [x, d.first q a] = koszulSign ℂ 1 (d.parity q) * d.S₁ [d.first q a, x] := by
  have hswap : d.S₁ [x, d.first q a] =
      koszulSign ℂ (W₁.degree x.1) (W₁.degree (d.first q a).1) * d.S₁ [d.first q a, x] :=
    d.quadratic₁.1.2.2 [] [] x (d.first q a)
  rw [hswap, d.partner_spec]
  rcases d.partner_eq_zero_or_parity x q with h | h
  · simp [h]
  · rw [d.degree_first, koszulSign_comm, h, koszulSign_comm 1]
    congr 1
    simp only [koszulSign]
    refine congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) ((Int.negOnePow_eq_iff _ _).2 ?_)
    rw [show d.parity q * d.parity q - d.parity q * 1 = (d.parity q - 1) * (d.parity q - 1 + 1) by
      ring]
    exact Int.even_mul_succ_self _

/-- A value on a partner joins only entries of the parity of the type. -/
theorem koszulSign_parity_mul (y : W₁.Point) (q : D) (c : List W₂.Point) (b : ℤ) :
    koszulSign ℂ b (d.parity q) * d.S₂ (d.secondPoint q (d.partner y q) :: c) =
      koszulSign ℂ b (W₁.degree y.1) * d.S₂ (d.secondPoint q (d.partner y q) :: c) := by
  rcases d.partner_eq_zero_or_parity y q with h | h
  · rw [h, d.apply_second_zero d.quadratic₂.1, mul_zero, mul_zero]
  · rw [h]

/-- **The joining term with the entry of the second space first.** -/
theorem glued_right_left_eq (u : W₂.Point) (a : W₁.Point) :
    d.glued [rightEntry W₁ u, leftEntry W₂ a] =
      ∑ q, d.crossCoefficient q * d.S₂ [u, d.secondPoint q (d.partner a q)] := by
  rw [glued_right_left, cross, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have hswap : d.S₂ [u, d.secondPoint q (d.partner a q)] =
      koszulSign ℂ (W₂.degree u.1) (d.parity q) * d.S₂ [d.secondPoint q (d.partner a q), u] := by
    rw [← d.degree_second]
    exact d.quadratic₂.1.2.2 [] [] u _
  rw [hswap, d.koszulSign_parity_mul a q [u]]
  ring

end SeamData

end BVBFV
