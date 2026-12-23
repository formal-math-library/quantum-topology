/-
Independent classes of order four in the algebraic concordance group.
-/
import Canon.Lemmas.AlgebraicConcordance.WitnessBlocks
import Canon.Lemmas.AlgebraicConcordance.WitnessLattice
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Classes of order four

The matrices with rows `1, 1` and `0, -n`, `n = X² + Y²`, are four times metabolic: a symmetric
integer `4 × 4` matrix `M` with `M² + M = n` gives a metaboliser.  When a prime `q = 3 mod 4`
divides `4 n + 1` exactly once and no other `4 n + 1` of the sum, twice the sum is not metabolic,
because a vector of the radical modulo `q` would give `a² + b² = 0` modulo `q`.

## Main results

* `AlgConc.Witness.hasMetaboliser_four_twist`: four copies are metabolic.
* `AlgConc.Witness.exists_orderFour_family`: the family with twice no finite sum metabolic.
-/

open Module Matrix

namespace AlgConc.Witness

/-- Four copies of the matrix with rows `1, 1` and `0, -(X² + Y²)` have a metaboliser. -/
theorem hasMetaboliser_four_twist (X Y : ℤ) :
    HasMetaboliser (Matrix.toBilin'
      ((blockDiagonal' fun _ : Fin 4 => twist 1 (-(X ^ 2 + Y ^ 2))).map
        (Int.cast : ℤ → ℚ))) := by
  set M : Matrix (Fin 4) (Fin 4) ℚ :=
    !![0, 0, X, -Y; 0, 0, Y, X; X, Y, -1, 0; -Y, X, 0, -1] with hM
  let f : (Fin 4 → ℚ) →ₗ[ℚ] ((Σ _ : Fin 4, Fin 2) → ℚ) :=
    LinearMap.pi fun p => if p.2 = 0 then (LinearMap.proj p.1).comp M.mulVecLin
      else LinearMap.proj p.1
  have hinj : Function.Injective f := fun x y h => funext fun i => by
    simpa [f] using congrFun h ⟨i, 1⟩
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [Matrix.toBilin'_apply', dotProduct_twistSum_mulVec]
    simp [f, hM, mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card]
    simp

/-- A symmetric nondegenerate form has no isotropic subspace beyond half the dimension. -/
theorem two_mul_finrank_le_of_nondegenerate {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate)
    (W : Submodule F V) (hW : ∀ x ∈ W, ∀ y ∈ W, B x y = 0) :
    2 * finrank F W ≤ finrank F V := by
  have h := LinearMap.BilinForm.finrank_orthogonal hB W
  have h1 : finrank F W ≤ finrank F (B.orthogonal W) :=
    Submodule.finrank_mono fun x hx => LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy =>
      hW y hy x hx
  have h2 := W.finrank_le
  omega

/-- If a prime `q = 3 mod 4` divides `4 n + 1` for one index exactly once and for no other
index, then the sum of two copies of each matrix has no metaboliser. -/
theorem not_hasMetaboliser_two_twistSum {o : Type*} [Fintype o] [DecidableEq o] (n : o → ℕ)
    (k : o) {q : ℕ} [Fact q.Prime] (hq : q % 4 = 3) (hk : q ∣ 4 * n k + 1)
    (hk2 : ¬ q ^ 2 ∣ 4 * n k + 1) (hne : ∀ i, i ≠ k → ¬ q ∣ 4 * n i + 1) :
    ¬ HasMetaboliser (Matrix.toBilin'
      ((blockDiagonal' fun i : o × Fin 2 => twist 1 (-(n i.1 : ℤ))).map
        (Int.cast : ℤ → ℚ))) := by
  classical
  intro hmet
  obtain ⟨W, hWd, hWx, hWiso⟩ := exists_isotropic_mod_prime hmet q
  set J := (o × Fin 2) ⊕ {i : (o × Fin 2) // i.1 ≠ k}
  -- the coordinates that survive in the quotient by the radical
  let φ : ((Σ _ : (o × Fin 2), Fin 2) → ZMod q) →ₗ[ZMod q] (J → ZMod q) :=
    LinearMap.pi (Sum.elim
      (fun i => (2 : ZMod q) • LinearMap.proj (⟨i, 0⟩ : Σ _ : o × Fin 2, Fin 2) +
        LinearMap.proj ⟨i, 1⟩)
      fun i => LinearMap.proj ⟨i.1, 1⟩)
  let d : J → ZMod q := Sum.elim (fun _ => 1) fun i => -((4 * n i.1.1 + 1 : ℕ) : ZMod q)
  have hN : ((4 * n k + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hk
  have hd : ∀ j, d j ≠ 0 := by
    rintro (i | i)
    · exact one_ne_zero
    · show -((4 * n i.1.1 + 1 : ℕ) : ZMod q) ≠ 0
      rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
      exact hne _ i.2
  have hnd : (Matrix.toBilin' (diagonal d)).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => hd j)
  have key : ∀ u v, Matrix.toBilin' (diagonal d) (φ u) (φ v) =
      2 * (u ⬝ᵥ (blockDiagonal' fun i : (o × Fin 2) => twist 1 (-(n i.1 : ℤ))).map
          (Int.cast : ℤ → ZMod q) *ᵥ v +
        v ⬝ᵥ (blockDiagonal' fun i : (o × Fin 2) => twist 1 (-(n i.1 : ℤ))).map
          (Int.cast : ℤ → ZMod q) *ᵥ u) := by
    intro u v
    rw [Matrix.toBilin'_apply', dotProduct_twistSum_mulVec, dotProduct_twistSum_mulVec,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    simp only [dotProduct, mulVec_diagonal, J, Fintype.sum_sum_type]
    have e : ∑ i : {i : o × Fin 2 // i.1 ≠ k},
        φ u (Sum.inr i) * (d (Sum.inr i) * φ v (Sum.inr i)) =
        ∑ i : (o × Fin 2), -((4 * n i.1 + 1 : ℕ) : ZMod q) * u ⟨i, 1⟩ * v ⟨i, 1⟩ := by
      simp only [φ, d, LinearMap.pi_apply, Sum.elim_inr, LinearMap.proj_apply]
      rw [← Finset.sum_subtype (Finset.univ.filter fun i : (o × Fin 2) => i.1 ≠ k) (by simp)
        (fun i : (o × Fin 2) => u ⟨i, 1⟩ * (-((4 * n i.1 + 1 : ℕ) : ZMod q) * v ⟨i, 1⟩)),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 = k
      · simp only [hi, ne_eq, not_true_eq_false, if_false, hN, neg_zero, zero_mul]
      · simp only [hi, ne_eq, not_false_eq_true, if_true]
        ring
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [φ, d]
    ring
  have hrange := two_mul_finrank_le_of_nondegenerate hnd (W.map φ) (by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [key, hWiso u hu v hv, hWiso v hv u hu, add_zero, mul_zero])
  -- a vector of the metaboliser in the radical
  obtain ⟨u, hu, hu0, hφ⟩ : ∃ u ∈ W, u ≠ 0 ∧ φ u = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (φ.comp W.subtype) :=
      (injective_iff_map_eq_zero _).2 fun x hx => by
        by_contra hne
        exact hcon x x.2 (fun h => hne (Subtype.ext h)) hx
    have e : finrank (ZMod q) (W.map φ) = finrank (ZMod q) W := by
      rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]
    have hJ : Fintype.card J + 2 = 2 * Fintype.card (o × Fin 2) := by
      have h1 : Fintype.card {i : (o × Fin 2) // i.1 = k} = 2 := by
        rw [Fintype.card_congr (show {i : (o × Fin 2) // i.1 = k} ≃ Fin 2 from
          { toFun := fun i => i.1.2
            invFun := fun c => ⟨(k, c), rfl⟩
            left_inv := fun ⟨⟨a, c⟩, h⟩ => by subst h; rfl
            right_inv := fun _ => rfl }), Fintype.card_fin]
      have h2 := Fintype.card_subtype_compl (fun i : (o × Fin 2) => i.1 = k)
      have h3 := Fintype.card_subtype_le (fun i : (o × Fin 2) => i.1 = k)
      simp only [J, Fintype.card_sum, ne_eq]
      omega
    rw [e, finrank_fintype_fun_eq_card] at hrange
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hWd
    omega
  obtain ⟨x, hx, hx0⟩ := hWx u hu
  have hU : ∀ i : (o × Fin 2), 2 * u ⟨i, 0⟩ + u ⟨i, 1⟩ = 0 := fun i => by
    simpa [φ] using congrFun hφ (Sum.inl i)
  have hQ : ∀ i : (o × Fin 2), i.1 ≠ k → u ⟨i, 1⟩ = 0 := fun i hi => by
    simpa [φ] using congrFun hφ (Sum.inr ⟨i, hi⟩)
  have h4 : ∑ i : (o × Fin 2), ((2 * x ⟨i, 0⟩ + x ⟨i, 1⟩) ^ 2 -
      (4 * (n i.1 : ℤ) + 1) * x ⟨i, 1⟩ ^ 2) = 0 := by
    have h := dotProduct_twistSum_mulVec (R := ℤ) (fun _ : o × Fin 2 => 1)
      (fun i => -(n i.1 : ℤ)) x x
    simp only [Int.cast_id] at h
    rw [show (blockDiagonal' fun i : (o × Fin 2) => twist 1 (-(n i.1 : ℤ))).map (Int.cast : ℤ → ℤ) =
      blockDiagonal' fun i : o × Fin 2 => twist 1 (-(n i.1 : ℤ)) from
        Matrix.ext fun a b => by simp] at h
    rw [hx0] at h
    rw [← mul_zero (4 : ℤ), h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsq : ∀ {z : ℤ}, (z : ZMod q) = 0 → (q : ℤ) ^ 2 ∣ z ^ 2 := fun hz =>
    pow_dvd_pow_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz) 2
  have hdvd : (q : ℤ) ^ 2 ∣
      ∑ i ∈ (Finset.univ.filter fun i : (o × Fin 2) => i.1 = k),
        (4 * (n i.1 : ℤ) + 1) * x ⟨i, 1⟩ ^ 2 := by
    have hrest : (q : ℤ) ^ 2 ∣ ∑ i : (o × Fin 2), ((2 * x ⟨i, 0⟩ + x ⟨i, 1⟩) ^ 2 -
        if i.1 = k then 0 else (4 * (n i.1 : ℤ) + 1) * x ⟨i, 1⟩ ^ 2) := by
      refine Finset.dvd_sum fun i _ => dvd_sub (hsq ?_) ?_
      · push_cast
        rw [hx, hx, hU]
      · split_ifs with hi
        · exact dvd_zero _
        · exact (hsq (by rw [hx, hQ i hi])).mul_left _
    rw [Finset.sum_filter]
    have e : (∑ i : o × Fin 2, if i.1 = k then (4 * (n i.1 : ℤ) + 1) * x ⟨i, 1⟩ ^ 2 else 0) =
        (∑ i : o × Fin 2, ((2 * x ⟨i, 0⟩ + x ⟨i, 1⟩) ^ 2 -
          if i.1 = k then 0 else (4 * (n i.1 : ℤ) + 1) * x ⟨i, 1⟩ ^ 2)) -
        ∑ i : o × Fin 2, ((2 * x ⟨i, 0⟩ + x ⟨i, 1⟩) ^ 2 -
          (4 * (n i.1 : ℤ) + 1) * x ⟨i, 1⟩ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [e, h4, sub_zero]
    exact hrest
  have hfilter : (Finset.univ.filter fun i : (o × Fin 2) => i.1 = k) = {(k, 0), (k, 1)} := by
    ext ⟨a, c⟩
    fin_cases c <;> simp
  rw [hfilter, Finset.sum_pair (by simp), ← mul_add] at hdvd
  have hqP : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have hq2 : (q : ℤ) ∣ x ⟨(k, 0), 1⟩ ^ 2 + x ⟨(k, 1), 1⟩ ^ 2 := by
    obtain ⟨m, hm⟩ := hk
    have hm' : (4 * (n k : ℤ) + 1) = q * m := by exact_mod_cast hm
    have hmq : ¬ (q : ℤ) ∣ m := fun h => hk2 (by
      rw [hm, pow_two]
      exact Nat.mul_dvd_mul_left _ (Int.natCast_dvd_natCast.1 h))
    rw [hm', pow_two, mul_assoc, mul_dvd_mul_iff_left hqP.ne_zero] at hdvd
    exact (hqP.dvd_or_dvd hdvd).resolve_left hmq
  have hsum : u ⟨(k, 0), 1⟩ ^ 2 + u ⟨(k, 1), 1⟩ ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hq2
    push_cast at this
    rwa [hx, hx] at this
  have hboth : u ⟨(k, 0), 1⟩ = 0 ∧ u ⟨(k, 1), 1⟩ = 0 := by
    by_cases h0 : u ⟨(k, 0), 1⟩ = 0
    · exact ⟨h0, by simpa [h0] using hsum⟩
    · exfalso
      refine ZMod.mod_four_ne_three_of_sq_eq_neg_one
        (y := u ⟨(k, 1), 1⟩ / u ⟨(k, 0), 1⟩) ?_ hq
      rw [div_pow, div_eq_iff (pow_ne_zero _ h0)]
      linear_combination hsum
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos this
    omega
  refine hu0 (funext fun p => ?_)
  obtain ⟨⟨a, c⟩, j⟩ := p
  have h1 : u ⟨(a, c), 1⟩ = 0 := by
    by_cases ha : a = k
    · subst ha
      fin_cases c
      · exact hboth.1
      · exact hboth.2
    · exact hQ (a, c) ha
  fin_cases j
  · have := hU (a, c)
    rw [h1, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left h2q
  · exact h1

/-- For a prime `q = 3 mod 4` some `4 (X² + Y²) + 1` is divisible by `q` exactly once. -/
theorem exists_sq_add_sq_exact (q : ℕ) [Fact q.Prime] (hq : q % 4 = 3) :
    ∃ X Y : ℕ, q ∣ 4 * (X ^ 2 + Y ^ 2) + 1 ∧ ¬ q ^ 2 ∣ 4 * (X ^ 2 + Y ^ 2) + 1 := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos this
    omega
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq q (-1 / 4 : ZMod q)
  -- arrange that the first coordinate is a unit
  obtain ⟨X, Y, hdvd, hX⟩ : ∃ X Y : ℕ, q ∣ 4 * (X ^ 2 + Y ^ 2) + 1 ∧ ¬ q ∣ X := by
    have key : ∀ a b : ZMod q, a ^ 2 + b ^ 2 = -1 / 4 → a ≠ 0 →
        ∃ X Y : ℕ, q ∣ 4 * (X ^ 2 + Y ^ 2) + 1 ∧ ¬ q ∣ X := fun a b h ha => by
      refine ⟨a.val, b.val, (ZMod.natCast_eq_zero_iff _ _).1 ?_, fun hd => ha ?_⟩
      · push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
        have h4 : (4 : ZMod q) ≠ 0 := by
          rw [show (4 : ZMod q) = 2 * 2 by norm_num]
          exact mul_ne_zero h2 h2
        field_simp
        ring
      · rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff _ _).2 hd]
    by_cases ha : a = 0
    · refine key b a (by rw [add_comm, hab]) fun hb => ?_
      have h4 : (4 : ZMod q) ≠ 0 := by
        rw [show (4 : ZMod q) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      rw [ha, hb] at hab
      rw [eq_div_iff h4] at hab
      simp at hab
    · exact key a b hab ha
  by_cases hsq : q ^ 2 ∣ 4 * (X ^ 2 + Y ^ 2) + 1
  · refine ⟨X + q, Y, ?_, fun h => ?_⟩
    · rw [show 4 * ((X + q) ^ 2 + Y ^ 2) + 1 =
        (4 * (X ^ 2 + Y ^ 2) + 1) + q * (8 * X + 4 * q) by ring]
      exact dvd_add hdvd (Nat.dvd_mul_right _ _)
    · rw [show 4 * ((X + q) ^ 2 + Y ^ 2) + 1 =
        (4 * (X ^ 2 + Y ^ 2) + 1) + (q * (8 * X) + q ^ 2 * 4) by ring] at h
      have h' := (Nat.dvd_add_left (Nat.dvd_mul_right (q ^ 2) 4)).1
        ((Nat.dvd_add_right hsq).1 h)
      rw [pow_two, Nat.mul_dvd_mul_iff_left (Fact.out : q.Prime).pos] at h'
      rcases (Fact.out : q.Prime).dvd_mul.1 h' with h8 | h8
      · have h8' : q ∣ 2 := (Fact.out : q.Prime).dvd_of_dvd_pow (n := 3) (by norm_num; exact h8)
        have := Nat.le_of_dvd two_pos h8'
        omega
      · exact hX h8
  · exact ⟨X, Y, hdvd, hsq⟩

/-- Beyond every bound there are numbers `X² + Y²` and primes as needed for order four. -/
theorem exists_orderFour_step (B : ℕ) :
    ∃ X Y q : ℕ, q.Prime ∧ q % 4 = 3 ∧ B < q ∧ q ∣ 4 * (X ^ 2 + Y ^ 2) + 1 ∧
      ¬ q ^ 2 ∣ 4 * (X ^ 2 + Y ^ 2) + 1 := by
  obtain ⟨q, hq, hqp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (q := 4) (a := 3) (by norm_num) (by norm_num)
  have : Fact q.Prime := ⟨hqp⟩
  obtain ⟨X, Y, h1, h2⟩ := exists_sq_add_sq_exact q hmod
  exact ⟨X, Y, q, hqp, hmod, hq, h1, h2⟩

/-- **A family of classes of order four.**  Four copies of each matrix are metabolic, and two
copies of each of finitely many, at least one, are not. -/
theorem exists_orderFour_family :
    ∃ n : ℕ → ℕ,
      (∀ k, HasMetaboliser (Matrix.toBilin'
        ((blockDiagonal' fun _ : Fin 4 => twist 1 (-(n k : ℤ))).map (Int.cast : ℤ → ℚ)))) ∧
      ∀ s : Finset ℕ, s.Nonempty → ¬ HasMetaboliser (Matrix.toBilin'
        ((blockDiagonal' fun i : s × Fin 2 => twist 1 (-(n i.1 : ℤ))).map
          (Int.cast : ℤ → ℚ))) := by
  choose X Y q hqp hq4 hB hq1 hq2 using exists_orderFour_step
  -- the bounds, each beyond the numbers built so far
  let B : ℕ → ℕ := fun k => Nat.rec 0 (fun _ b => b + (4 * (X b ^ 2 + Y b ^ 2) + 1)) k
  have hmono : Monotone B := monotone_nat_of_le_succ fun k => Nat.le_add_right _ _
  refine ⟨fun k => X (B k) ^ 2 + Y (B k) ^ 2, fun k => ?_, fun s hs => ?_⟩
  · simpa using hasMetaboliser_four_twist (X (B k)) (Y (B k))
  · have hk := s.max'_mem hs
    have : Fact (q (B (s.max' hs))).Prime := ⟨hqp _⟩
    refine not_hasMetaboliser_two_twistSum (fun i : s => X (B i) ^ 2 + Y (B i) ^ 2)
      ⟨s.max' hs, hk⟩ (q := q (B (s.max' hs))) (hq4 _) (hq1 _) (hq2 _) fun i hi hdvd => ?_
    have hlt : (i : ℕ) + 1 ≤ s.max' hs :=
      lt_of_le_of_ne (s.le_max' _ i.2) fun h => hi (Subtype.ext h)
    have h1 : 4 * (X (B i) ^ 2 + Y (B i) ^ 2) + 1 ≤ B (s.max' hs) :=
      (Nat.le_add_left _ (B i)).trans (hmono hlt)
    have h2 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have h3 := hB (B (s.max' hs))
    omega

end AlgConc.Witness
