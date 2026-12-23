import Canon.Lemmas.ComplementaryLemmas.WeakHopf.Cochains

/-!
# The co-Hochschild complex of a pair

The cofaces fulfil the cosimplicial rules after multiplication by `Δ(1)`, so the differential has
square zero on cochains.
-/

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

section Sum

variable (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The alternating double sum over the faces vanishes. -/
theorem sum_sum_eq_zero (N : ℕ) (a : ℕ → ℕ → M) (h : ∀ i k, i ≤ k → k ≤ N → a (k + 1) i = a i k) :
    ∑ j ∈ Finset.range (N + 2), ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ (i + j) • a j i = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun p _ => if p.2 < p.1 then (p.2, p.1 - 1) else (p.2 + 1, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    dsimp only
    split_ifs with hij
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, h i k (by omega) (by omega), show i + (k + 1) = (k + i) + 1 by ring,
        pow_succ]
      simp
    · rw [h j i (by omega) (by omega), show j + (i + 1) = (i + j) + 1 by ring, pow_succ]
      simp
  · rintro ⟨j, i⟩ hp _
    dsimp only
    split_ifs with hij <;> intro e <;> simp only [Prod.mk.injEq] at e <;> omega
  · rintro ⟨j, i⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    dsimp only
    split_ifs with hij <;> simp only [Finset.mem_product, Finset.mem_range] <;> omega
  · rintro ⟨j, i⟩ hp
    by_cases hij : i < j
    · simp only [if_pos hij]
      rw [if_neg (by omega), Nat.sub_add_cancel (by omega)]
    · simp only [if_neg hij]
      rw [if_pos (by omega), Nat.add_sub_cancel]

end Sum

section Cosimplicial

variable {R A : Type*} [CommRing R] [Ring A] [WeakHopfAlgebra R A]

theorem comulLast_rTensor {T T' : Type*} [Semiring T] [Algebra R T] [Semiring T'] [Algebra R T']
    (g : T →ₗ[R] T') (x : T ⊗[R] A) :
    comulLast R A T' (g.rTensor A x) = (g.rTensor A).rTensor A (comulLast R A T x) := by
  have h : ∀ (t : T) (s : A ⊗[R] A), (TensorProduct.assoc R T' A A).symm (g t ⊗ₜ s) =
      (g.rTensor A).rTensor A ((TensorProduct.assoc R T A A).symm (t ⊗ₜ s)) := by
    intro t s
    induction s with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul a b => simp
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t a => exact h t _

theorem comulLast_comulLast {T : Type*} [Semiring T] [Algebra R T] (x : T ⊗[R] A) :
    comulLast R A (T ⊗[R] A) (comulLast R A T x) =
      (comulLast R A T).rTensor A (comulLast R A T x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t a =>
    let F : (A ⊗[R] A) ⊗[R] A →ₗ[R] ((T ⊗[R] A) ⊗[R] A) ⊗[R] A :=
      ((TensorProduct.assoc R T A A).symm.toLinearMap ∘ₗ
        TensorProduct.mk R T (A ⊗[R] A) t).rTensor A
    have h1 : ∀ s : A ⊗[R] A,
        comulLast R A (T ⊗[R] A) ((TensorProduct.assoc R T A A).symm (t ⊗ₜ s)) =
        F ((TensorProduct.assoc R A A A).symm ((comul (R := R)).lTensor A s)) := by
      have h3 : ∀ (b : A) (s : A ⊗[R] A), (TensorProduct.assoc R (T ⊗[R] A) A A).symm
          ((t ⊗ₜ b) ⊗ₜ s) = F ((TensorProduct.assoc R A A A).symm (b ⊗ₜ s)) := by
        intro b s
        induction s with
        | zero => simp
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
        | tmul c d => simp [F]
      intro s
      induction s with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul b c => exact h3 b _
    have h2 : ∀ s : A ⊗[R] A, (comulLast R A T).rTensor A
        ((TensorProduct.assoc R T A A).symm (t ⊗ₜ s)) = F ((comul (R := R)).rTensor A s) := by
      intro s
      induction s with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul b c => simp [F, comulLast]
    refine (h1 _).trans (Eq.trans ?_ (h2 _).symm)
    rw [← Coalgebra.coassoc_apply, LinearEquiv.symm_apply_apply]

theorem comulLast_tmul_one {T : Type*} [Semiring T] [Algebra R T] (D : A →ₗ[R] T) (x : T) :
    comulLast R A T (x ⊗ₜ 1) * extend (extend D) 1 =
      ((x ⊗ₜ[R] (1 : A)) ⊗ₜ[R] (1 : A)) * extend (extend D) 1 := by
  have h1 : comulLast R A T (x ⊗ₜ 1) =
      ((x ⊗ₜ[R] (1 : A)) ⊗ₜ[R] (1 : A)) * comulLast R A T (1 ⊗ₜ 1) := by
    have h2 : ∀ s : A ⊗[R] A, (TensorProduct.assoc R T A A).symm (x ⊗ₜ s) =
        ((x ⊗ₜ[R] (1 : A)) ⊗ₜ[R] (1 : A)) * (TensorProduct.assoc R T A A).symm (1 ⊗ₜ s) := by
      intro s
      induction s with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
      | tmul b c => simp
    exact h2 _
  rw [h1, mul_assoc, ← comulLast_extend, ← comulLast_mul, ← Algebra.TensorProduct.one_def, one_mul]

theorem rTensor_rTensor_mul {T T' T₁ T₂ : Type*} [Semiring T] [Algebra R T] [Semiring T']
    [Algebra R T'] [Semiring T₁] [Algebra R T₁] [Semiring T₂] [Algebra R T₂]
    {D : A →ₗ[R] T'} (hD : ∀ a b, D (a * b) = D a * D b) {g₁ : T →ₗ[R] T₁} {g₂ : T₁ →ₗ[R] T'}
    {k₁ : T →ₗ[R] T₂} {k₂ : T₂ →ₗ[R] T'} (h : ∀ t, g₂ (g₁ t) * D 1 = k₂ (k₁ t) * D 1)
    (x : T ⊗[R] A) : g₂.rTensor A (g₁.rTensor A x) * extend D 1 =
      k₂.rTensor A (k₁.rTensor A x) * extend D 1 := by
  have h1 : g₂.rTensor A (g₁.rTensor A x) * (D 1 ⊗ₜ 1) =
      k₂.rTensor A (k₁.rTensor A x) * (D 1 ⊗ₜ 1) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul t a => simp [h]
  rw [← tmul_one_mul_extend_one hD, ← mul_assoc, h1, mul_assoc]

/-- The cosimplicial rule for the cofaces, after multiplication by `Δ(1)`. -/
theorem coface_coface (n : ℕ) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n + 2) (x : tensorPow R A n) :
    coface R A (n + 1) (k + 1) (coface R A n i x) * iteratedComul R A (n + 2) 1 =
      coface R A (n + 1) i (coface R A n k x) * iteratedComul R A (n + 2) 1 := by
  have hΔ : iteratedComul R A 1 = comul := by
    rw [iteratedComul, iteratedComul, LinearMap.rTensor_id, LinearMap.id_comp]
  induction n generalizing i k with
  | zero =>
    match i, k, hik, hk with
    | 0, 0, _, _ =>
      have h : (comul (R := R) (1 : A) ⊗ₜ[R] x) * extend (iteratedComul R A 1) 1 =
          (((1 : A) ⊗ₜ[R] (1 : A)) ⊗ₜ[R] x) * extend (iteratedComul R A 1) 1 := by
        rw [← tmul_one_mul_extend_one (iteratedComul_mul 1), hΔ, ← mul_assoc, ← mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          comul_mul_comul_one, ← Algebra.TensorProduct.one_def, one_mul]
      exact h
    | 0, 1, _, _ =>
      rfl
    | 1, 1, _, _ =>
      congr 1
      exact Coalgebra.coassoc_symm_apply (R := R) x
    | 0, 2, _, _ => rfl
    | 1, 2, _, _ => rfl
    | 2, 2, _, _ => exact (comulLast_tmul_one (iteratedComul R A 0) x).symm
    | i + 3, k, h, h' => omega
  | succ n ih =>
    obtain hk | rfl := Nat.le_or_eq_of_le_succ hk
    · obtain hk | rfl := Nat.le_or_eq_of_le_succ hk
      · have e₁ : coface R A (n + 1) i x = (coface R A n i).rTensor A x := by
          rw [coface_succ_of_le (by omega)]
        have e₂ : coface R A (n + 1) k x = (coface R A n k).rTensor A x := by
          rw [coface_succ_of_le hk]
        rw [e₁, e₂, coface_succ_of_le (n := n + 1) (j := k + 1) (by omega),
          coface_succ_of_le (n := n + 1) (j := i) (by omega)]
        exact rTensor_rTensor_mul (iteratedComul_mul (n + 2)) (fun t => ih hik (by omega) t) x
      · congr 1
        obtain hi | rfl := Nat.le_or_eq_of_le_succ hik
        · rw [coface_succ_last, coface_succ_last, coface_succ_of_le (n := n) hi,
            coface_succ_of_le (n := n + 1) (by omega), coface_succ_of_le (n := n) hi]
          exact comulLast_rTensor _ x
        · rw [coface_succ_last, coface_succ_last, coface_succ_of_le (n := n + 1) le_rfl,
            coface_succ_last]
          exact comulLast_comulLast x
    · rw [coface_last, coface_last]
      obtain hi | rfl := Nat.le_or_eq_of_le_succ hik
      · rw [coface_succ_of_le (n := n + 1) hi]
        rfl
      · rw [coface_last, coface_succ_last]
        exact (comulLast_tmul_one (iteratedComul R A (n + 1)) x).symm

variable {B : Subalgebra R A}

/-- The differential of a cochain of positive degree is a cochain. -/
theorem coHochschildDifferential_mem_succ (hB : IsCoclosed B) {n : ℕ} {f : tensorPow R A n}
    (hf : f ∈ coHochschildCochains R A B (n + 1)) :
    (coHochschildDifferential R A (n + 1) f : tensorPow R A (n + 1)) ∈
      coHochschildCochains R A B (n + 2) := by
  have h := (mem_coHochschildCochains_succ hB).mp hf
  rw [coHochschildDifferential_succ hB h.2]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ ((mem_coHochschildCochains_succ hB).mpr ⟨?_, ?_⟩)
  · rw [mul_assoc, ← iteratedComul_mul, mul_one]
  · intro b hb
    rw [← mul_assoc, coface_comm hB j h.2 hb, mul_assoc, mul_assoc, ← iteratedComul_mul,
      ← iteratedComul_mul, mul_one, one_mul]

theorem coface_one_mul (n j : ℕ) :
    coface R A n j (iteratedComul R A n 1) * iteratedComul R A (n + 1) 1 =
      iteratedComul R A (n + 1) 1 := by
  rcases Nat.lt_or_ge (n + 1) j with h | h
  · rw [coface_of_lt h, coface_last]
    exact tmul_one_mul_extend_one (iteratedComul_mul n)
  · exact coface_iteratedComul_mul h one_mem_source

/-- The differential has square zero on cochains of positive degree. -/
theorem coHochschildDifferential_comp_succ (hB : IsCoclosed B) {n : ℕ} {f : tensorPow R A n}
    (hf : f ∈ coHochschildCochains R A B (n + 1)) :
    coHochschildDifferential R A (n + 2) (coHochschildDifferential R A (n + 1) f) = 0 := by
  have h := (mem_coHochschildCochains_succ hB).mp hf
  have h' := (mem_coHochschildCochains_succ hB).mp (coHochschildDifferential_mem_succ hB hf)
  have h1 : ∀ i j : ℕ, coface R A (n + 1) j (coface R A n i f * iteratedComul R A (n + 1) 1) *
      iteratedComul R A (n + 2) 1 =
        coface R A (n + 1) j (coface R A n i f) * iteratedComul R A (n + 2) 1 := fun i j => by
    rw [coface_mul, mul_assoc, coface_one_mul]
  rw [coHochschildDifferential_succ hB h'.2, coHochschildDifferential_succ hB h.2]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (sum_sum_eq_zero R (n + 2)
    (fun j i => coface R A (n + 1) j (coface R A n i f) * iteratedComul R A (n + 2) 1)
    fun i k hik hk => coface_coface n hik hk f)
  rw [map_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_mul_assoc, smul_smul, h1, pow_add, mul_comm]

/-- The antipode keeps the elements of the target base that commute with the pair in the
commutant. -/
theorem antipode_comm (hB : IsCoclosed B) {z : A} (hz : z ∈ LinearMap.range (targetCounitalMap R A))
    (hc : ∀ b ∈ B, b * z = z * b) {b : A} (hb : b ∈ B) :
    b * antipode R z = antipode R z * b := by
  let ε₂ : A ⊗[R] A →ₗ[R] A := rightSlice (counit (R := R))
  have h1 : ∀ a ∈ B, (1 ⊗ₜ[R] z) * comul a = comul (R := R) a * (1 ⊗ₜ[R] z) := by
    intro a ha
    obtain ⟨S, hS⟩ := hB.exists_sum ha
    rw [hS, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hc _ i.2.2,
      one_mul, mul_one]
  have h2 : ∀ t : A ⊗[R] A, ε₂ (t * (1 ⊗ₜ[R] z)) =
      rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R z) t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a c => simp [ε₂, rightSlice_tmul]
  have h3 : ∀ a : A, ε₂ ((antipode R z ⊗ₜ[R] 1) * comul a) = antipode R z * a := by
    intro a
    have h4 : ∀ t : A ⊗[R] A, ε₂ ((antipode R z ⊗ₜ[R] 1) * t) = antipode R z * ε₂ t := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
      | tmul a c => simp [ε₂, rightSlice_tmul]
    rw [h4]
    simp [ε₂, rightSlice]
  have h5 : ∀ a : A, (1 ⊗ₜ[R] z) * comul (R := R) a = (antipode R z ⊗ₜ[R] 1) * comul a := by
    intro a
    rw [← comul_one_mul_comul, ← mul_assoc, one_tmul_mul_comul_one hz, mul_assoc,
      comul_one_mul_comul]
  have h6 : ∀ a ∈ B, rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R z) (comul a) =
      antipode R z * a := fun a ha => by
    rw [← h2, ← h1 a ha, h5, h3]
  rw [← h6 b hb, rightSlice_comul, h6 1 B.one_mem, mul_one]

/-- The differential of a cochain of degree zero is a cochain. -/
theorem coHochschildDifferential_mem_zero (hB : IsCoclosed B) {z : A}
    (hz : z ∈ coHochschildCochains R A B 0) :
    (coHochschildDifferential R A 0 z : A) ∈ coHochschildCochains R A B 1 := by
  have hc : ∀ b ∈ B, b * z = z * b := hz.2
  refine (mem_coHochschildCochains_succ (n := 0) hB).mpr ⟨mul_one _, fun b hb => ?_⟩
  change b * (z - antipode R z) = (z - antipode R z) * b
  rw [mul_sub, sub_mul, hc b hb, antipode_comm hB hz.1 hc hb]

/-- The differential of a cochain of degree zero is a cocycle. -/
theorem coHochschildDifferential_comp_zero (hB : IsCoclosed B) {z : A}
    (hz : z ∈ coHochschildCochains R A B 0) :
    coHochschildDifferential R A 1 (coHochschildDifferential R A 0 z) = 0 := by
  have hc : ∀ b ∈ B, b * z = z * b := hz.2
  have hs : antipode R z ∈ LinearMap.range (sourceCounitalMap R A) := by
    rw [← sourceCounitalMap_of_mem_target hz.1]
    exact LinearMap.mem_range_self _ _
  have h1 : ∀ b ∈ B, b * (z - antipode R z) = (z - antipode R z) * b := fun b hb => by
    rw [mul_sub, sub_mul, hc b hb, antipode_comm hB hz.1 hc hb]
  refine (coHochschildDifferential_one hB h1).trans ?_
  rw [map_sub, comul_of_mem_target hz.1, comul_of_mem_source hs, tmul_sub, sub_tmul, sub_mul,
    sub_mul, one_tmul_mul_comul_one hz.1]
  abel

/-- The cochains of a pair form a complex. -/
theorem coHochschildDifferential_comp (hB : IsCoclosed B) (n : ℕ) {f : tensorPow R A (n - 1)}
    (hf : f ∈ coHochschildCochains R A B n) :
    coHochschildDifferential R A (n + 1) (coHochschildDifferential R A n f) = 0 := by
  match n, f, hf with
  | 0, f, hf => exact coHochschildDifferential_comp_zero hB hf
  | n + 1, f, hf => exact coHochschildDifferential_comp_succ hB hf

/-- The coboundaries of a pair are cocycles. -/
theorem coHochschildCoboundaries_le (hB : IsCoclosed B) (n : ℕ) :
    coHochschildCoboundaries R B n ≤ coHochschildCocycles R B n := by
  match n with
  | 0 => exact bot_le
  | 1 =>
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    exact ⟨coHochschildDifferential_mem_zero hB hz, coHochschildDifferential_comp_zero hB hz⟩
  | n + 2 =>
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    exact ⟨coHochschildDifferential_mem_succ hB hf, coHochschildDifferential_comp_succ hB hf⟩

end Cosimplicial

end ComplementaryLemmas.WeakHopf
