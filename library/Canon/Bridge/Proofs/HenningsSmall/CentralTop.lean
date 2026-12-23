import Canon.Bridge.Proofs.HenningsSmall.SmallIntegral
import Canon.Bridge.Proofs.HenningsSmall.Truncated
import Canon.Models.QuantumSl2.SmallCentral
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.FieldTheory.Separable

/-!
# The left integral vanishes on the centre of `U'`

Let `x` be central in `U' = U_q(sl₂)/(E^ℓ, F^ℓ)` and let `P_a(K)` be its diagonal coefficients in
`F^a K^b E^a`. The commutation with `E` says that `P_{a+1}` is a divided difference of `P_a` at
the nodes `qK q^(-2j) + (qK)⁻¹ q^(2j)`. As all `ℓ` nodes enter the last one, `P_{ℓ-1}` is
invariant under `K ↦ q⁻² K`, so the image of `x` in `u_q(sl₂)` is killed by the left integral.
-/

noncomputable section

open UqSl2

namespace HenningsSmall

section DividedDifference

variable {ι k : Type*} [DecidableEq ι] [Field k]

/-- The divided difference of `f` at the nodes `y r`, `r ∈ S`. -/
def dividedDiff (y f : ι → k) (S : Finset ι) : k :=
  ∑ r ∈ S, f r * (∏ s ∈ S.erase r, (y r - y s))⁻¹

/-- The recursion of divided differences. -/
theorem dividedDiff_insert_sub {y f : ι → k} (hy : Function.Injective y) {a b : ι} {T : Finset ι}
    (hab : a ≠ b) (ha : a ∉ T) (hb : b ∉ T) :
    (y b - y a) * dividedDiff y f (insert a (insert b T)) =
      dividedDiff y f (insert b T) - dividedDiff y f (insert a T) := by
  have hne : ∀ {r s : ι}, r ≠ s → y r - y s ≠ 0 := fun h => sub_ne_zero.2 (hy.ne h)
  have ha' : a ∉ insert b T := by simp [hab, ha]
  have e1 : ∀ r ∈ T, (insert a (insert b T)).erase r = insert a (insert b (T.erase r)) := by
    intro r hr
    rw [Finset.erase_insert_of_ne (fun e => ha (by rwa [e])),
      Finset.erase_insert_of_ne (fun e => hb (by rwa [e]))]
  have e2 : ∀ {c : ι}, c ∉ T → ∀ r ∈ T, (insert c T).erase r = insert c (T.erase r) :=
    fun hc r hr => Finset.erase_insert_of_ne (fun e => hc (by rwa [e]))
  simp only [dividedDiff, Finset.sum_insert ha', Finset.sum_insert ha, Finset.sum_insert hb,
    Finset.erase_insert ha', Finset.erase_insert ha, Finset.erase_insert hb]
  rw [Finset.erase_insert_of_ne hab, Finset.erase_insert hb, Finset.prod_insert hb,
    Finset.prod_insert ha, mul_add, mul_add, Finset.mul_sum]
  have hT : ∑ r ∈ T, (y b - y a) *
      (f r * (∏ s ∈ (insert a (insert b T)).erase r, (y r - y s))⁻¹) =
      ∑ r ∈ T, f r * (∏ s ∈ (insert b T).erase r, (y r - y s))⁻¹ -
        ∑ r ∈ T, f r * (∏ s ∈ (insert a T).erase r, (y r - y s))⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hra : r ≠ a := fun e => ha (by rwa [← e])
    have hrb : r ≠ b := fun e => hb (by rwa [← e])
    have h1 := hne hra
    have h2 := hne hrb
    have ha'' : a ∉ insert b (T.erase r) := by simp [hab, ha]
    have hb'' : b ∉ T.erase r := fun e => hb (Finset.mem_of_mem_erase e)
    have ha3 : a ∉ T.erase r := fun e => ha (Finset.mem_of_mem_erase e)
    rw [e1 r hr, e2 hb r hr, e2 ha r hr, Finset.prod_insert ha'', Finset.prod_insert hb'',
      Finset.prod_insert ha3]
    have hP : ∏ s ∈ T.erase r, (y r - y s) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s hs => hne (Finset.ne_of_mem_erase hs).symm
    field_simp
    ring
  rw [hT]
  have hA : ∏ s ∈ T, (y a - y s) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s hs => hne fun e => ha (by rwa [e])
  have hB : ∏ s ∈ T, (y b - y s) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s hs => hne fun e => hb (by rwa [e])
  have h3 := hne hab
  have h4 := hne hab.symm
  field_simp
  ring

variable {ℓ : ℕ} [NeZero ℓ]

/-- A table of divided differences over all residues ends in a constant row. -/
theorem eq_of_dividedDiff_table {y : ZMod ℓ → k} (hy : Function.Injective y)
    (Q : ℕ → ZMod ℓ → k)
    (hQ : ∀ n, n + 1 < ℓ → ∀ j : ZMod ℓ,
      (y (j + ((n + 1 : ℕ) : ZMod ℓ)) - y j) * Q (n + 1) j = Q n (j + 1) - Q n j)
    (i j : ZMod ℓ) : Q (ℓ - 1) i = Q (ℓ - 1) j := by
  have hwin : ∀ n, n < ℓ → ∀ j : ZMod ℓ, Q n j = dividedDiff y (Q 0)
      ((Finset.range (n + 1)).image fun r : ℕ => j + (r : ZMod ℓ)) := by
    intro n
    induction n with
    | zero => intro _ j; simp [dividedDiff]
    | succ n ih =>
      intro hn j
      set T := (Finset.range n).image fun r : ℕ => j + 1 + (r : ZMod ℓ) with hT
      have hinj : ∀ r s : ℕ, r < ℓ → s < ℓ → (r : ZMod ℓ) = (s : ZMod ℓ) → r = s :=
        fun r s hr hs e => by
          rw [← ZMod.val_natCast_of_lt hr, ← ZMod.val_natCast_of_lt hs, e]
      have hab : j ≠ j + ((n + 1 : ℕ) : ZMod ℓ) := fun e => by
        have := hinj 0 (n + 1) (by omega) hn (by
          rw [Nat.cast_zero]; linear_combination e)
        omega
      have ha : j ∉ T := by
        simp only [hT, Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro r hr e
        have := hinj (r + 1) 0 (by omega) (by omega) (by push_cast; linear_combination e)
        omega
      have hb : j + ((n + 1 : ℕ) : ZMod ℓ) ∉ T := by
        simp only [hT, Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro r hr e
        have := hinj (r + 1) (n + 1) (by omega) (by omega) (by
          push_cast at e ⊢; linear_combination e)
        omega
      have h0 : (Finset.range (n + 1)).image (fun r : ℕ => j + (r : ZMod ℓ)) = insert j T := by
        rw [Finset.range_add_one', Finset.image_insert, Finset.map_eq_image, Finset.image_image]
        simp only [Nat.cast_zero, add_zero, hT]
        congr 1
        refine Finset.image_congr fun r _ => ?_
        simp only [Function.comp_apply]
        show j + ((r + 1 : ℕ) : ZMod ℓ) = _
        push_cast; ring
      have h1 : (Finset.range (n + 1)).image (fun r : ℕ => j + 1 + (r : ZMod ℓ)) =
          insert (j + ((n + 1 : ℕ) : ZMod ℓ)) T := by
        rw [Finset.range_add_one, Finset.image_insert]
        congr 1
        push_cast; ring
      have h2 : (Finset.range (n + 2)).image (fun r : ℕ => j + (r : ZMod ℓ)) =
          insert j (insert (j + ((n + 1 : ℕ) : ZMod ℓ)) T) := by
        rw [Finset.range_add_one, Finset.image_insert, h0, Finset.insert_comm]
      have e := dividedDiff_insert_sub (f := Q 0) hy hab ha hb
      rw [← h2, ← h1, ← h0, ← ih (by omega) j, ← ih (by omega) (j + 1), ← hQ n hn j] at e
      exact (mul_left_cancel₀ (sub_ne_zero.2 (hy.ne hab.symm)) e).symm
  have huniv : ∀ j : ZMod ℓ, (Finset.range (ℓ - 1 + 1)).image (fun r : ℕ => j + (r : ZMod ℓ)) =
      Finset.univ := fun j => Finset.eq_univ_of_forall fun s => Finset.mem_image.2
    ⟨(s - j).val, by
      rw [Finset.mem_range, Nat.sub_add_cancel NeZero.one_le]; exact ZMod.val_lt _, by
      rw [ZMod.natCast_zmod_val]; ring⟩
  rw [hwin _ (Nat.sub_lt (NeZero.pos ℓ) Nat.one_pos) i,
    hwin _ (Nat.sub_lt (NeZero.pos ℓ) Nat.one_pos) j, huniv, huniv]

end DividedDifference

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [IsSmallRoot q ℓ]

omit [IsSmallRoot q ℓ] in
/-- `E K^b = q^(-2b) K^b E` in `U_q(sl₂)`. -/
theorem E_mul_Kunit_zpow (b : ℤ) :
    (gen .E : U q) * ((Kunit ^ b : (U q)ˣ) : U q) =
      ((q ^ (-2 * b) : kˣ) : k) • (((Kunit ^ b : (U q)ˣ) : U q) * gen .E) := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ← mul_assoc, ih, smul_mul_assoc, mul_assoc,
      SmallBasis.Kunit_val, E_mul_K, mul_smul_comm, smul_smul, ← mul_assoc, ← Units.val_mul,
      ← zpow_add]
    congr 3
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ← mul_assoc, ih, smul_mul_assoc, mul_assoc,
      show ((Kunit⁻¹ : (U q)ˣ) : U q) = gen .Kinv from rfl, E_mul_Kinv, mul_smul_comm, smul_smul,
      ← mul_assoc, ← Units.val_mul, ← zpow_natCast q 2, ← zpow_add]
    congr 3
    push_cast
    ring

/-- The top form on a monomial `F^a K^b E^c` of the basis of `u_q(sl₂)`. -/
theorem topForm_smallPbw [NeZero ℓ] (hζ : IsPrimitiveRoot (q : k) ℓ)
    (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    topForm q hζ (smallPbw q ℓ σ) =
      if (σ.1 : ℕ) = ℓ - 1 ∧ (σ.2.2 : ℕ) = ℓ - 1 ∧ σ.2.1 + 1 = 0 then (ℓ : k) else 0 := by
  rw [smallPbw, map_mul (toSmall q ℓ), map_mul (toSmall q ℓ), map_pow (toSmall q ℓ),
    map_pow (toSmall q ℓ), map_pow (toSmall q ℓ), topForm_monomial hζ, ZMod.natCast_zmod_val]

variable (q ℓ) in
/-- The value at `τ` of the coefficient of `F^a K^b E^c` as a Laurent polynomial in `K`. -/
def laurentEval (hℓ : 2 ≤ ℓ) (τ : kˣ) (a c : ℕ) : TruncU q ℓ →ₗ[k] k :=
  (truncPbwBasis q ℓ hℓ).constr k fun σ =>
    if (σ.1 : ℕ) = a ∧ (σ.2.2 : ℕ) = c then ((τ ^ σ.2.1 : kˣ) : k) else 0

/-- The value of `laurentEval` on a monomial of `U_q(sl₂)`. -/
theorem laurentEval_pbw (hℓ : 2 ≤ ℓ) (τ : kˣ) {a c : ℕ} (ha : a < ℓ) (hc : c < ℓ)
    (i : ℕ) (b : ℤ) (j : ℕ) :
    laurentEval q ℓ hℓ τ a c (toTrunc q ℓ (pbw (i, b, j))) =
      if i = a ∧ j = c then ((τ ^ b : kˣ) : k) else 0 := by
  rw [toTrunc_pbw]
  split_ifs with h1 h2 h3
  · rw [laurentEval, ← truncPbwBasis_eq hℓ, Module.Basis.constr_basis, if_pos h2]
  · rw [laurentEval, ← truncPbwBasis_eq hℓ, Module.Basis.constr_basis, if_neg h2]
  · exact absurd ⟨h3.1 ▸ ha, h3.2 ▸ hc⟩ h1
  · exact map_zero _

/-- The commutation of a central element with `E` on the diagonal coefficients. -/
theorem laurentEval_eq_add (hℓ : 2 ≤ ℓ) {x : TruncU q ℓ}
    (hx : Commute x (toTrunc q ℓ (gen .E))) (τ : kˣ) {a : ℕ} (ha : a + 1 < ℓ) :
    laurentEval q ℓ hℓ τ a a x =
      laurentEval q ℓ hℓ (q ^ (-2 : ℤ) * τ) a a x +
        qc q * ((∑ i ∈ Finset.range (a + 1), qm q ^ i) * (τ : k) -
          (∑ i ∈ Finset.range (a + 1), qp q ^ i) * (τ : k)⁻¹) *
          laurentEval q ℓ hℓ τ (a + 1) (a + 1) x := by
  have hq := SmallBasis.sq_ne_one q ℓ hℓ
  have hleft : laurentEval q ℓ hℓ τ a (a + 1) ∘ₗ LinearMap.mulLeft k (toTrunc q ℓ (gen .E)) =
      laurentEval q ℓ hℓ (q ^ (-2 : ℤ) * τ) a a +
        (qc q * ((∑ i ∈ Finset.range (a + 1), qm q ^ i) * (τ : k) -
          (∑ i ∈ Finset.range (a + 1), qp q ^ i) * (τ : k)⁻¹)) •
          laurentEval q ℓ hℓ τ (a + 1) (a + 1) := by
    refine truncPbw_ext hℓ fun ⟨i, b, j⟩ => ?_
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, truncPbw]
    rw [laurentEval_pbw hℓ _ (by omega) (by omega), laurentEval_pbw hℓ _ ha ha, ← map_mul]
    have hEK : (gen .E : U q) * (Kunit ^ b : (U q)ˣ).val =
        ((q ^ (-2 * b) : kˣ) : k) • ((Kunit ^ b : (U q)ˣ).val * gen .E) := E_mul_Kunit_zpow b
    rcases i with _ | i
    · rw [show gen .E * pbw (0, b, j) = ((q ^ (-2 * b) : kˣ) : k) • (pbw (0, b, j + 1) : U q) by
        simp only [pbw, pow_zero, one_mul]
        rw [← mul_assoc, hEK, smul_mul_assoc, mul_assoc,
          ← pow_succ'], map_smul, map_smul, laurentEval_pbw hℓ _ (by omega) ha]
      simp only [smul_eq_mul, mul_ite, mul_zero, add_left_inj]
      rw [if_neg (show ¬((0 : ℕ) = a + 1 ∧ j = a + 1) by omega), add_zero, mul_zpow,
        Units.val_mul, ← zpow_mul]
    · have hpbw : gen .E * pbw (i + 1, b, j) =
          ((q ^ (-2 * b) : kˣ) : k) • (pbw (i + 1, b, j + 1) : U q) +
          qc q • ((∑ r ∈ Finset.range (i + 1), qm q ^ r) • (pbw (i, b + 1, j) : U q) -
            (∑ r ∈ Finset.range (i + 1), qp q ^ r) • pbw (i, b - 1, j)) := by
        simp only [pbw]
        rw [← mul_assoc, ← mul_assoc, E_mul_F_pow_succ hq, add_mul, add_mul]
        congr 1
        · rw [mul_assoc _ (gen .E), hEK, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
            mul_assoc _ (gen .E), ← pow_succ']
        · simp only [smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_assoc (gen .F ^ i)]
          rw [show b + 1 = 1 + b by ring, show b - 1 = -1 + b by ring, zpow_add, zpow_add,
            zpow_one, zpow_neg_one, Units.val_mul, Units.val_mul, SmallBasis.Kunit_val]
          rfl
      rw [hpbw]
      simp only [map_add, map_smul, map_sub]
      rw [laurentEval_pbw hℓ _ (by omega) ha, laurentEval_pbw hℓ _ (by omega) ha,
        laurentEval_pbw hℓ _ (by omega) ha]
      simp only [smul_eq_mul, add_left_inj]
      rcases eq_or_ne i a with rfl | hia
      · simp only [true_and, if_neg (show ¬(i + 1 = i ∧ j = i) by omega), mul_zero, zero_add]
        split_ifs
        · simp only [zpow_add, zpow_sub, zpow_one, Units.val_mul, Units.val_inv_eq_inv_val]
          ring
        · ring
      · rw [if_neg (fun e : i = a ∧ j = a + 1 => hia e.1),
          if_neg (fun e : i = a ∧ j = a + 1 => hia e.1),
          if_neg (fun e : i = a ∧ j = a + 1 => hia e.1)]
        simp only [mul_zero, sub_zero, add_zero, mul_ite]
        rw [mul_zpow, Units.val_mul, ← zpow_mul]
  have hright : laurentEval q ℓ hℓ τ a (a + 1) ∘ₗ LinearMap.mulRight k (toTrunc q ℓ (gen .E)) =
      laurentEval q ℓ hℓ τ a a := by
    refine truncPbw_ext hℓ fun ⟨i, b, j⟩ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, truncPbw]
    rw [← map_mul, show pbw ((i : ℕ), b, (j : ℕ)) * gen .E =
      (pbw ((i : ℕ), b, (j : ℕ) + 1) : U q) by simp [pbw, pow_succ, mul_assoc],
      laurentEval_pbw hℓ _ (by omega) ha, laurentEval_pbw hℓ _ (by omega) (by omega)]
    simp
  have e := congrArg (laurentEval q ℓ hℓ τ a (a + 1)) hx.eq
  have e1 := LinearMap.congr_fun hright x
  have e2 := LinearMap.congr_fun hleft x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e1 e2
  rw [← e1, e, e2]

/-- The top diagonal coefficient of a central element is invariant under `K ↦ q⁻² K`. -/
theorem laurentEval_top_eq (hℓ : 3 ≤ ℓ) {x : TruncU q ℓ}
    (hx : Commute x (toTrunc q ℓ (gen .E))) (τ : kˣ) (hτ : (τ : k) ^ (2 * ℓ) ≠ 1)
    (hq : (q : k) ^ ℓ = 1) :
    laurentEval q ℓ (by omega) (q ^ (-2 : ℤ) * τ) (ℓ - 1) (ℓ - 1) x =
      laurentEval q ℓ (by omega) τ (ℓ - 1) (ℓ - 1) x := by
  have : NeZero ℓ := ⟨by omega⟩
  have hℓ2 : 2 ≤ ℓ := by omega
  set ω : kˣ := q ^ (-2 : ℤ) with hω
  have hωk : (ω : k) = qm q := rfl
  have hωℓ : ω ^ ℓ = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hωk, SmallBasis.qm_pow_ell, Units.val_one])
  have hωp : IsPrimitiveRoot (ω : k) ℓ := hωk ▸ SmallR.qm_isPrimitiveRoot (q := q) (ℓ := ℓ)
  have hc : (q : k) - (q : k)⁻¹ ≠ 0 := SmallR.sub_inv_ne_zero (q := q) (ℓ := ℓ) (by omega)
  set node : ZMod ℓ → k := fun j =>
    ((q * τ * ω ^ j.val : kˣ) : k) + (((q * τ * ω ^ j.val)⁻¹ : kˣ) : k) with hnode
  have hinj : Function.Injective node := by
    intro r s e
    set u : kˣ := q * τ * ω ^ r.val
    set w : kˣ := q * τ * ω ^ s.val
    have e' : ((u : k) - w) * ((u : k) * w - 1) = 0 := by
      have e2 : (u : k) + (u : k)⁻¹ = (w : k) + (w : k)⁻¹ := by simpa [hnode, u, w] using e
      have := u.ne_zero
      have := w.ne_zero
      field_simp at e2
      linear_combination e2
    rcases mul_eq_zero.1 e' with h | h
    · have h2 : (ω : k) ^ r.val = (ω : k) ^ s.val := by
        simpa [u, w, mul_ne_zero q.ne_zero τ.ne_zero, sub_eq_zero] using h
      exact ZMod.val_injective ℓ (hωp.pow_inj (ZMod.val_lt r) (ZMod.val_lt s) h2)
    · refine absurd ?_ hτ
      have h2 := congrArg (fun t : k => t ^ ℓ) (sub_eq_zero.1 h)
      simp only [u, w, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul, one_pow,
        mul_comm _ ℓ] at h2
      simp only [pow_mul, hωp.pow_eq_one, one_pow, hq, one_mul, mul_one] at h2
      rw [mul_comm 2 ℓ, pow_mul, sq]
      exact h2
  set Q : ℕ → ZMod ℓ → k := fun n j => laurentEval q ℓ hℓ2 (ω ^ j.val * τ) n n x *
    ((((q : k) - (q : k)⁻¹) ^ 2) ^ n)⁻¹ with hQ
  have hshift : ∀ (n : ℕ) (j : ZMod ℓ), ω ^ (j + (n : ZMod ℓ)).val = ω ^ n * ω ^ j.val := by
    intro n j
    rw [← pow_add, pow_eq_pow_mod (n + j.val) hωℓ, ← ZMod.val_natCast, Nat.cast_add,
      ZMod.natCast_zmod_val, add_comm]
  have htable := eq_of_dividedDiff_table hinj Q (fun n hn j => ?_) 1 0
  · simp only [hQ, mul_eq_mul_right_iff, inv_eq_zero, pow_ne_zero _ (pow_ne_zero _ hc),
      or_false, ZMod.val_zero, pow_zero, one_mul] at htable
    rwa [ZMod.val_one'' (by omega), pow_one] at htable
  · have hrec := laurentEval_eq_add hℓ2 hx (ω ^ j.val * τ) hn
    have hj1 : ω ^ (j + 1).val = ω * ω ^ j.val := by simpa using hshift 1 j
    simp only [hQ, hnode, hshift (n + 1) j, hj1, mul_assoc ω, ← hω] at hrec ⊢
    rw [hrec]
    have hm := geom_sum_mul (qm q) (n + 1)
    have hp := geom_sum_mul (qp q) (n + 1)
    have hqc : qc q = ((q : k) - (q : k)⁻¹)⁻¹ := by
      simp [qc]
    have hqm : qm q = ((q : k) ^ 2)⁻¹ := by
      simp [qm, Units.val_inv_eq_inv_val, zpow_neg]
    have hqp : qp q = (q : k) ^ 2 := by simp [qp]
    have hS1 : (∑ i ∈ Finset.range (n + 1), qm q ^ i) * ((q : k) - (q : k)⁻¹) =
        (q : k) * (1 - qm q ^ (n + 1)) := by
      rw [hqm] at hm ⊢
      have := q.ne_zero
      field_simp at hm ⊢
      linear_combination -hm
    have hS2 : (∑ i ∈ Finset.range (n + 1), qp q ^ i) * ((q : k) - (q : k)⁻¹) =
        (q : k)⁻¹ * (qp q ^ (n + 1) - 1) := by
      rw [hqp] at hp ⊢
      have := q.ne_zero
      field_simp at hp ⊢
      linear_combination hp
    have hpow : (qm q ^ (n + 1))⁻¹ = qp q ^ (n + 1) := by rw [hqm, hqp, inv_pow, inv_inv]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, hωk, mul_inv,
      hpow, pow_succ ((((q : k) - (q : k)⁻¹)) ^ 2) n, hqc]
    generalize (∑ i ∈ Finset.range (n + 1), qm q ^ i) = Sm at hS1
    generalize (∑ i ∈ Finset.range (n + 1), qp q ^ i) = Sp at hS2
    generalize qm q ^ (n + 1) = A at hS1
    generalize qp q ^ (n + 1) = B at hS2
    generalize (q : k) - (q : k)⁻¹ = c at hS1 hS2 hc
    have e1 : Sm = (q : k) * (1 - A) / c := by rw [eq_div_iff hc]; exact hS1
    have e2 : Sp = (q : k)⁻¹ * (B - 1) / c := by rw [eq_div_iff hc]; exact hS2
    rw [e1, e2]
    have := q.ne_zero
    have := τ.ne_zero
    field_simp
    ring

variable [NeZero ℓ] [CharZero k]

/-- The top form of `u_q(sl₂)` vanishes on the image of the centre of `U'`. -/
theorem topForm_truncToSmall_eq_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ)
    {x : TruncU q ℓ} (hx : Commute x (toTrunc q ℓ (gen .E))) :
    topForm q hζ (truncToSmall q ℓ x) = 0 := by
  classical
  have hℓ2 : 2 ≤ ℓ := by omega
  set top : Fin ℓ := ⟨ℓ - 1, by omega⟩
  set B := truncPbwBasis q ℓ hℓ2 with hB
  set co : ℤ → k := fun b => B.repr x (top, b, top) with hco
  set S : Finset ℤ := (B.repr x).support.image fun σ => σ.2.1
  have hexp : ∀ φ : TruncU q ℓ →ₗ[k] k,
      (∀ σ, φ (truncPbw q ℓ σ) ≠ 0 → σ.1 = top ∧ σ.2.2 = top) →
      φ x = ∑ b ∈ S, co b * φ (truncPbw q ℓ (top, b, top)) := by
    intro φ hφ
    conv_lhs => rw [← B.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum]
    simp only [map_smul, smul_eq_mul, hB, truncPbwBasis_eq, hco]
    refine (Finset.sum_subset (s₂ := S.map ⟨fun b => (top, b, top), fun a b h => by simpa using h⟩
      ∪ ((truncPbwBasis q ℓ hℓ2).repr x).support) Finset.subset_union_right fun σ _ hσ => ?_).trans
      ?_
    · simp [Finsupp.notMem_support_iff.1 hσ]
    · refine ((Finset.sum_subset Finset.subset_union_left fun σ hσ hσ' => ?_).symm).trans
        (Finset.sum_map _ _ _)
      by_contra hne
      obtain ⟨h1, h2⟩ := hφ σ (right_ne_zero_of_mul hne)
      refine hσ' (Finset.mem_map.2 ⟨σ.2.1, Finset.mem_image.2 ⟨σ, Finsupp.mem_support_iff.2
        (left_ne_zero_of_mul hne), rfl⟩, ?_⟩)
      obtain ⟨a, b, c⟩ := σ
      subst h1 h2
      rfl
  have hev : ∀ τ : kˣ, laurentEval q ℓ hℓ2 τ (ℓ - 1) (ℓ - 1) x =
      ∑ b ∈ S, co b * ((τ ^ b : kˣ) : k) := fun τ => by
    rw [hexp]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [laurentEval, ← truncPbwBasis_eq hℓ2, Module.Basis.constr_basis, if_pos ⟨rfl, rfl⟩]
    · intro σ h
      rw [laurentEval, ← truncPbwBasis_eq hℓ2, Module.Basis.constr_basis, ite_ne_right_iff] at h
      exact ⟨Fin.ext h.1.1, Fin.ext h.1.2⟩
  set two : kˣ := Units.mk0 2 two_ne_zero
  set d : ℤ → k := fun b => co b * (((q ^ (-2 : ℤ)) ^ b : kˣ) - 1 : k) * ((two ^ b : kˣ) : k)
  have hd : ∀ b ∈ S, d b = 0 := by
    have hli := (linearIndependent_monoidHom (Multiplicative ℕ) k).comp
      (fun b : ℤ => powersHom k ((two ^ b : kˣ) : k)) (fun a b h => by
        have e := congrArg (fun f : Multiplicative ℕ →* k => f (Multiplicative.ofAdd 1)) h
        simp only [powersHom_apply, toAdd_ofAdd, pow_one, Units.val_zpow_eq_zpow_val, two,
          Units.val_mk0] at e
        have e' : ((2 : ℚ) ^ a : ℚ) = 2 ^ b := Rat.cast_injective (α := k) (by
          push_cast; exact e)
        exact zpow_right_injective₀ (by norm_num) (by norm_num) e')
    refine linearIndependent_iff'.1 hli S d (funext fun m => ?_)
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
    have hτ : ((two ^ (m + 1) : kˣ) : k) ^ (2 * ℓ) ≠ 1 := by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul]
      exact_mod_cast (Nat.one_lt_two_pow (n := (m + 1) * (2 * ℓ)) (by positivity)).ne'
    have e := laurentEval_top_eq hℓ hx _ hτ hζ.pow_eq_one
    rw [hev, hev, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, powersHom_apply, toAdd_ofAdd,
      smul_eq_mul, Pi.zero_apply, d]
    refine (Finset.sum_congr rfl fun b _ => ?_).trans e
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, mul_zpow,
      ← zpow_natCast, ← zpow_mul, mul_comm ((m + 1 : ℕ) : ℤ)]
    push_cast
    rw [mul_add, zpow_add₀ two.ne_zero, mul_one]
    ring
  have hπ : topForm q hζ (truncToSmall q ℓ x) =
      ∑ b ∈ S, co b * topForm q hζ (truncToSmall q ℓ (truncPbw q ℓ (top, b, top))) := by
    refine hexp (topForm q hζ ∘ₗ (truncToSmall q ℓ).toLinearMap) fun σ h => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, truncToSmall_truncPbw,
      topForm_smallPbw hζ, ite_ne_right_iff] at h
    exact ⟨Fin.ext h.1.1, Fin.ext h.1.2.1⟩
  rw [hπ]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [truncToSmall_truncPbw, topForm_smallPbw hζ]
  split_ifs with h
  · have hb' : ((((q ^ (-2 : ℤ)) ^ b : kˣ) : k) - 1) ≠ 0 := by
      rw [sub_ne_zero, ← zpow_mul, Units.val_zpow_eq_zpow_val, Ne,
        hζ.zpow_eq_one_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hb1 : ((b : ℤ) : ZMod ℓ) = -1 := eq_neg_of_add_eq_zero_left h.2.2
      rw [neg_mul, neg_eq_zero, hb1, mul_neg, mul_one, neg_eq_zero]
      intro e
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 ℓ).1 (by exact_mod_cast e))
      omega
    have := hd b hb
    simp only [d, mul_eq_zero, Units.ne_zero, or_false, hb', hco] at this
    simp [hco, this]
  · exact mul_zero _

end HenningsSmall

end
