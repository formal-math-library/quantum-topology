/-
Stable families of joint eigenvectors obtained by adding boxes.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Raising
import Canon.Lemmas.DAHA.TypeA.Stable.StableOperators
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues
import Mathlib.Data.List.GetD

/-!
# Raised families

A raised family carries a list of slots `(e, ρ)`; it gives in every rank a joint eigenvector of
the `Y` with the eigenvalue `q^(-e) v^(2 ρ - n)` at a slot, divisible by the variables of the
slots, with the normalised evaluation and the twist recorded.

## Main definitions

* `DAHA.TypeA.slotPoint`: the eigenvalues of a list of slots.
* `DAHA.TypeA.IsRaised`: the raised families.

## Main results

* `DAHA.TypeA.isRaised_nil`, `DAHA.TypeA.IsRaised.exists_cons`: the start and the new slot.
* `DAHA.TypeA.IsRaised.exists_rotate`: a box added to every slot of an end segment.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v c : Kˣ} {A : Subring K}

/-- The product of the first `m` variables. -/
def leadingProd (K : Type*) [Field K] (n m : ℕ) : Laurent K n :=
  ∏ j ∈ Finset.range m, laurentVar K n j

/-- The eigenvalue at a slot: `q^(-e) v^(2 ρ - n)` at `(e, ρ)` and the tail beyond. -/
def slotPoint (q v : Kˣ) (n : ℕ) (ls : List (ℕ × ℕ)) (i : ℕ) : Kˣ :=
  if i < ls.length then
    q ^ (-((ls.getD i (0, 0)).1 : ℤ)) * v ^ (2 * ((ls.getD i (0, 0)).2 : ℤ) - n)
  else v ^ ((n : ℤ) - 2 * ((i : ℤ) - ls.length))

/-- A stable family whose product with the leading variables is, in every rank, a joint
eigenvector with the eigenvalues of the slots, of degree `d`, with normalised value `R` and twist
`κ`. -/
def IsRaised (A : Subring K) (q v c : Kˣ) (ls : List (ℕ × ℕ)) (d : ℕ) (R : ℕ → K) (κ : ℕ → Kˣ)
    (φ : Family K) : Prop :=
  φ ∈ stableFamilies A v ls.length ∧ ∀ n, ls.length ≤ n + 1 →
    IsEigen q v (fun i => (slotPoint q v n ls i : K)) (leadingProd K n ls.length * φ n) ∧
      (∀ j, ls.length ≤ j → j < n →
        (heckeUnit (n := n) v j).val (leadingProd K n ls.length * φ n) =
          (v : K) • (leadingProd K n ls.length * φ n)) ∧
      leadingProd K n ls.length * φ n ∈ degreePart K n d ∧
      ((v ^ (n * d) : Kˣ) : K) * evalRho v (leadingProd K n ls.length * φ n) = R n ∧
      minusTwist (q := q) (e := 1) (v := v) c (leadingProd K n ls.length * φ n) =
        (κ n : K) • (leadingProd K n ls.length * φ n)

/-! ### Auxiliary facts -/

/-- An exchange inside or beyond the first `m` variables fixes their product. -/
theorem simpleSwap_leadingProd {i : Fin n} {m : ℕ} (hm : m ≤ n + 1) (h : (i : ℕ) + 1 ≠ m) :
    simpleSwap i (leadingProd K n m) = leadingProd K n m := by
  rw [leadingProd, map_prod, Finset.prod_congr rfl fun j hj => simpleSwap_laurentVar i
    (show j ≤ n by rw [Finset.mem_range] at hj; omega)]
  rcases Nat.lt_or_ge ((i : ℕ) + 1) m with h' | h'
  · refine Equiv.Perm.prod_comp _ (Finset.range m) (laurentVar K n) fun a ha => ?_
    rw [Finset.mem_coe, Finset.mem_range]
    simp only [Set.mem_ofPred_eq, Equiv.swap_apply_def] at ha
    split_ifs at ha <;> omega
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- `T_0 ⋯ T_(p-1)` passes a factor that their exchanges fix. -/
theorem up_mul_of_symmetric (v : Kˣ) {p : ℕ} (hp : p ≤ n) {g : Laurent K n}
    (hg : ∀ i : Fin n, (i : ℕ) < p → simpleSwap i g = g) (f : Laurent K n) :
    (Words.up (heckeUnit (n := n) v) p).val (g * f) =
      g * (Words.up (heckeUnit (n := n) v) p).val f := by
  induction p generalizing f with
  | zero => simp [Words.up]
  | succ p ih =>
    rw [Words.up, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
      heckeUnit_apply v (show p < n by omega), heckeUnit_apply v (show p < n by omega),
      demazureLusztig_mul v _ (hg ⟨p, by omega⟩ p.lt_succ_self),
      ih (by omega) fun i hi => hg i (by omega)]

/-- The shift of the leading variables, followed by `X_1`. -/
theorem laurentVar_mul_shift_leadingProd (q : Kˣ) {m : ℕ} (hm : m ≤ n) :
    laurentVar K n 0 * scaledShift q 1 (leadingProd K n m) = leadingProd K n (m + 1) := by
  rw [leadingProd, leadingProd, map_prod, Finset.prod_range_succ', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [shift_laurentVar q (by omega), if_neg (by omega)]

/-- The degree of `T f` and of `T⁻¹ f`. -/
theorem heckeUnit_mem_degreePart (v : Kˣ) {i : ℕ} {f : Laurent K n} {d : ℤ}
    (hi : i < n) (hf : f ∈ degreePart K n d) :
    (heckeUnit (n := n) v i).val f ∈ degreePart K n d ∧
      ((heckeUnit (n := n) v i)⁻¹).val f ∈ degreePart K n d := by
  rw [heckeUnit_apply v hi, heckeUnit_inv_apply v hi]
  exact ⟨demazureLusztig_mem_degreePart v _ hf,
    sub_mem (demazureLusztig_mem_degreePart v _ hf) (Submodule.smul_mem _ _ hf)⟩

/-- The degree after consecutive `T`. -/
theorem chain_mem_degreePart (v : Kˣ) {p k : ℕ} (hk : p + k ≤ n) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) :
    (Words.down (fun i => heckeUnit (n := n) v (p + i)) k).val f ∈ degreePart K n d ∧
      (Words.up (fun i => heckeUnit (n := n) v (p + i)) k).val f ∈ degreePart K n d ∧
      ((Words.up (fun i => heckeUnit (n := n) v (p + i)) k)⁻¹).val f ∈ degreePart K n d := by
  induction k generalizing f with
  | zero => simp [Words.down, Words.up, hf]
  | succ k ih =>
    simp only [Words.down, Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply]
    have hlt : p + k < n := by omega
    exact ⟨(heckeUnit_mem_degreePart v hlt (ih (by omega) hf).1).1,
      (ih (by omega) (heckeUnit_mem_degreePart v hlt hf).1).2.1,
      (heckeUnit_mem_degreePart v hlt (ih (by omega) hf).2.2).2⟩

/-- The degree grows by one with a variable. -/
theorem laurentVar_mul_mem_degreePart (k : ℕ) {f : Laurent K n} {d : ℕ}
    (hf : f ∈ degreePart K n d) : laurentVar K n k * f ∈ degreePart K n (d + 1 : ℕ) := by
  have h := mon_mul_mem_degreePart (eps (Fin.ofNat (n + 1) k)) hf
  simp only [eps, Finset.sum_pi_single', Finset.mem_univ, if_true] at h
  rw [show ((d + 1 : ℕ) : ℤ) = 1 + (d : ℤ) by push_cast; ring]
  exact h

/-- `Y_(i+1)` on the constant polynomial. -/
theorem polynomialRep_y_one {i : ℕ} (hi : i ≤ n) :
    scaledRep n q 1 v (y i : (ScaledAlgebra n q 1 v)ˣ) (1 : Laurent K n) =
      ((v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) • 1 := by
  induction i with
  | zero =>
    have hd : ∀ k ≤ n, (Words.down (fun j => heckeUnit (n := n) v (0 + j)) k).val 1 =
        (v : K) ^ k • (1 : Laurent K n) := fun k hk => by
      induction k with
      | zero => simp [Words.down]
      | succ k ih =>
        rw [Words.down, Units.val_mul, Module.End.mul_apply, ih (by omega), map_smul,
          heckeUnit_apply v (show 0 + k < n by omega), demazureLusztig_apply_one, smul_smul,
          pow_succ]
    have h := up_polynomialRep_y (q := q) (e := 1) (v := v) (Nat.zero_le n) (1 : Laurent K n)
    rw [Nat.sub_zero, hd n le_rfl, map_smul, map_one (scaledShift (n := n) q (1 : Kˣ))] at h
    simpa [Words.up] using h
  | succ i ih =>
    have hT : ∀ j < n, ((heckeUnit (n := n) v j)⁻¹).val (1 : Laurent K n) = (↑v⁻¹ : K) • 1 :=
      fun j hj => by
        rw [heckeUnit_inv_apply v hj, demazureLusztig_apply_one, ← sub_smul]
        simp
    simp only [y, Units.val_mul, map_mul, Module.End.mul_apply, polynomialRep_tUnit_inv_apply]
    rw [hT i hi, map_smul, ih (by omega), map_smul, map_smul, hT i hi, smul_smul, smul_smul,
      ← Units.val_mul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add, ← zpow_add]
    congr 3
    push_cast
    ring

/-! ### Start and steps -/

/-- The constants are a raised family without slots. -/
theorem isRaised_nil (A : Subring K) (q v c : Kˣ) :
    IsRaised A q v c [] 0 (fun _ => 1) (fun _ => 1) 1 := by
  refine ⟨one_mem _, fun n _ => ?_⟩
  have h1 : leadingProd K n ([] : List (ℕ × ℕ)).length * (1 : Family K) n = 1 := by
    simp [leadingProd]
  rw [h1]
  refine ⟨fun i hi => ?_, fun j _ hj => ?_, ?_, ?_, ?_⟩
  · rw [polynomialRep_y_one hi]
    simp [slotPoint]
  · rw [heckeUnit_apply v hj, demazureLusztig_apply_one]
  · rw [← mon_zero]
    exact mon_mem_degreePart (by simp)
  · simp
  · rw [Units.val_one, one_smul]
    simp [minusTwist]

variable (hv : (v : K) ^ 2 ≠ 1) (hq : c * c = q) (hqA : ((q⁻¹ : Kˣ) : K) ∈ A)

include hv hq hqA in
/-- A new slot at the front. -/
theorem IsRaised.exists_cons (ht : (v : K) ^ 2 ∈ A) {ls : List (ℕ × ℕ)} {d : ℕ} {R : ℕ → K}
    {κ : ℕ → Kˣ} {φ : Family K} (h : IsRaised A q v c ls d R κ φ) :
    ∃ φ', IsRaised A q v c ((1, ls.length) :: ls) (d + 1)
      (fun n => R n * ((v : K) ^ 2) ^ ls.length)
      (fun n => κ n * (c⁻¹ * v ^ (2 * (ls.length : ℤ) - n))) φ' := by
  obtain ⟨hφ, h⟩ := h
  obtain ⟨φ', hφ', hs⟩ := exists_shift ht hqA hφ
  refine ⟨φ', by simpa using hφ', fun n hn => ?_⟩
  simp only [List.length_cons] at hn ⊢
  set s := ls.length with hs'
  obtain ⟨he, hT, hd, hR, hκ⟩ := h n (by omega)
  set f := leadingProd K n s * φ n
  have hzn : (slotPoint q v n ls n : K) = ((v ^ (2 * (s : ℤ) - n) : Kˣ) : K) := by
    rw [slotPoint, if_neg (by omega)]
    congr 2
    ring
  obtain ⟨-, he', hT', hev, htw⟩ := zeroStep hv hq (show s ≤ n by omega) he hT hzn
  have hfe : leadingProd K n (s + 1) * φ' n = laurentVar K n 0 * scaledShift q 1 f := by
    rw [hs n (by omega), map_mul, ← mul_assoc,
      laurentVar_mul_shift_leadingProd q (show s ≤ n by omega)]
  have hf' := (zeroStep hv hq (show s ≤ n by omega) he hT hzn).1
  rw [hf'] at he' hT' hev htw
  rw [hfe]
  refine ⟨he'.congr fun i hi => ?_, fun j h1 h2 => hT' j (by omega) h2, ?_, ?_, ?_⟩
  · rcases i with - | i
    · rw [if_pos rfl, hzn, slotPoint, if_pos (by simp), ← Units.val_mul]
      simp
    · rw [if_neg (by omega), Nat.add_sub_cancel]
      congr 1
      simp only [slotPoint, List.length_cons, List.getD_cons_succ, ← hs']
      split_ifs <;> first | rfl | omega | (congr 1; push_cast; ring)
  · exact laurentVar_mul_mem_degreePart 0 (shift_mem_degreePart q 1 hd)
  · rw [hev, hzn, ← hR, ← pow_mul, ← Units.val_pow_eq_pow_val, ← mul_assoc, ← Units.val_mul,
      mul_right_comm _ _ ((v ^ (2 * s) : Kˣ) : K), ← Units.val_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add]
    congr 1
    push_cast
    ring
  · rw [htw _ hκ, hzn, Units.val_mul, Units.val_mul]

include hv hq hqA in
/-- A box added to the last slot, which moves to the front. -/
theorem IsRaised.exists_move (ht : (v : K) ^ 2 ∈ A) (hgen : IndependentParameters q v)
    {l : List (ℕ × ℕ)} {e ρ : ℕ} (he0 : 0 < e) {d : ℕ} {R : ℕ → K}
    {κ : ℕ → Kˣ} {φ : Family K} (h : IsRaised A q v c (l ++ [(e, ρ)]) d R κ φ) :
    ∃ φ', IsRaised A q v c ((e + 1, ρ) :: l) (d + 1)
      (fun n => R n * (((q ^ (-(e : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ ρ -
        ((v : K) ^ 2) ^ (n + 1)))
      (fun n => κ n * (c⁻¹ * (q ^ (-(e : ℤ)) * v ^ (2 * (ρ : ℤ) - n)))) φ' := by
  obtain ⟨hφ, h⟩ := h
  simp only [List.length_append, List.length_singleton] at hφ h
  set p := l.length with hp'
  obtain ⟨W, hW, hWe⟩ := exists_stableShiftOp ht hqA (p := p)
    (mul_mem (familyVar_mem A v p.lt_succ_self) hφ)
  obtain ⟨U, hU, hUe⟩ := exists_smul_up ht p.lt_succ_self hφ
  refine ⟨W - familyConst ((v : K) ^ 2) * (familyVar K 0 * U), ?_, fun n hn => ?_⟩
  · simp only [List.length_cons, ← hp']
    exact sub_mem hW (mul_mem (familyConst_mem v _ ht) (mul_mem (familyVar_mem A v p.succ_pos) hU))
  simp only [List.length_cons, ← hp'] at hn ⊢
  obtain ⟨he, hT, hd, hR, hκ⟩ := h n hn
  set f := leadingProd K n (p + 1) * φ n with hf
  set w : Kˣ := q ^ (-(e : ℤ)) * v ^ (2 * (ρ : ℤ) - n) with hw
  set z : ℕ → K := fun i => (slotPoint q v n (l ++ [(e, ρ)]) i : K) with hz
  have hzp : z p = (w : K) := by
    rw [hz, hw]
    simp [slotPoint, hp']
  have hz' : ∀ j, p < j → j ≤ n → z j = ((v ^ ((n : ℤ) + 2 * p + 2 - 2 * j) : Kˣ) : K) :=
    fun j h1 _ => by
      simp only [hz, slotPoint, List.length_append, List.length_singleton, ← hp']
      rw [if_neg (by omega)]
      congr 2
      push_cast
      ring
  have ha : ∀ m : ℤ, z p ≠ ((v ^ m : Kˣ) : K) := fun m hm => by
    rw [hzp] at hm
    have h0 := (hgen.eq_zero (a := -(e : ℤ)) (b := 2 * (ρ : ℤ) - n - m) (by
      rw [zpow_sub v (2 * (ρ : ℤ) - n) m, ← mul_assoc, ← hw, Units.ext hm, mul_inv_cancel])).1
    omega
  have hne : z p ≠ 0 := by rw [hzp]; exact w.ne_zero
  obtain ⟨he', hT', hev, htw⟩ := nonzeroStep hv hq (show p ≤ n by omega) he
    (fun j h1 h2 => hT j (by omega) h2) hz' ha hne
  set f' := laurentVar K n 0 * (((v ^ (n - p) : Kˣ) : K) •
      scaledShift q 1 (((Words.up (fun i => heckeUnit (n := n) v (p + i)) (n - p))⁻¹).val f) -
    (v : K) ^ 2 • (((v ^ p : Kˣ) : K) • (Words.up (heckeUnit (n := n) v) p).val f)) with hf'
  have hfe : leadingProd K n (p + 1) *
      (W - familyConst ((v : K) ^ 2) * (familyVar K 0 * U)) n = f' := by
    have h1 : f = leadingProd K n p * (laurentVar K n p * φ n) := by
      rw [hf, leadingProd, leadingProd, Finset.prod_range_succ, mul_assoc]
    have h2 : ((v ^ p : Kˣ) : K) • (Words.up (heckeUnit (n := n) v) p).val f =
        leadingProd K n (p + 1) * U n := by
      rw [hUe n hn, mul_smul_comm, hf, up_mul_of_symmetric v (show p ≤ n by omega)
        fun i hi => simpleSwap_leadingProd hn (by omega)]
    have h3 : ((v ^ (n - p) : Kˣ) : K) •
        scaledShift q 1 (((Words.up (fun i => heckeUnit (n := n) v (p + i)) (n - p))⁻¹).val f) =
        scaledShift q 1 (leadingProd K n p) * W n := by
      rw [hWe n (by omega), stableShiftOp_apply, h1, upFromInv_mul v (by omega)
        fun i hi => simpleSwap_leadingProd (show p ≤ n + 1 by omega) (by omega), map_mul,
        ← mul_smul_comm]
      rfl
    rw [hf', h2, h3, mul_sub (laurentVar K n 0),
      ← mul_assoc (laurentVar K n 0) (scaledShift q 1 (leadingProd K n p)),
      laurentVar_mul_shift_leadingProd q (show p ≤ n by omega), Algebra.smul_def]
    show leadingProd K n (p + 1) *
      (W n - algebraMap K _ ((v : K) ^ 2) * (laurentVar K n 0 * U n)) = _
    ring
  rw [hfe]
  refine ⟨he'.congr fun i hi => ?_, fun j h1 h2 => hT' j (by omega) h2, ?_, ?_, ?_⟩
  · rcases i with - | i
    · rw [if_pos rfl, hzp, slotPoint, if_pos (by simp), ← Units.val_mul, hw, ← mul_assoc,
        ← zpow_neg_one, ← zpow_add]
      congr 3
      simp
    · rw [if_neg (by omega), Nat.add_sub_cancel, hz]
      simp only [slotPoint, List.length_append, List.length_cons, List.length_nil, zero_add,
        ← hp', List.getD_cons_succ]
      split_ifs <;> first
        | omega
        | rfl
        | (congr 2; ring; done)
        | (rw [List.getD_append l [(e, ρ)] (0, 0) i (show i < l.length by omega)])
  · refine laurentVar_mul_mem_degreePart 0 (sub_mem (Submodule.smul_mem _ _
      (shift_mem_degreePart q 1 (chain_mem_degreePart v (by omega) hd).2.2)) ?_)
    have := (chain_mem_degreePart v (p := 0) (k := p) (by omega) hd).2.1
    simp only [Nat.zero_add] at this
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ this)
  · have hpow : ((v ^ n : Kˣ) : K) * (w : K) =
        ((q ^ (-(e : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ ρ := by
      rw [hw, ← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul,
        mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 3
      push_cast
      ring
    have hsplit : ((v ^ (n * (d + 1)) : Kˣ) : K) =
        ((v ^ (n * d) : Kˣ) : K) * ((v ^ n : Kˣ) : K) := by
      rw [← Units.val_mul, ← pow_add, mul_add, mul_one]
    have hN : ((v ^ n : Kˣ) : K) * ((v ^ (n + 2) : Kˣ) : K) = ((v : K) ^ 2) ^ (n + 1) := by
      rw [← Units.val_mul, ← pow_add, ← pow_mul, ← Units.val_pow_eq_pow_val]
      congr 2
      omega
    rw [hev, hzp, hsplit, ← hR, ← hpow, ← hN]
    ring
  · rw [htw _ hκ, hzp, Units.val_mul (κ n), Units.val_mul c⁻¹]

include hv hq hqA in
/-- A box added to each slot of an end segment, which moves to the front. -/
theorem IsRaised.exists_rotate (ht : (v : K) ^ 2 ∈ A) (hgen : IndependentParameters q v)
    (b : List (ℕ × ℕ)) (hb : ∀ x ∈ b, 0 < x.1) {a : List (ℕ × ℕ)} {d : ℕ} {R : ℕ → K}
    {κ : ℕ → Kˣ} {φ : Family K} (h : IsRaised A q v c (a ++ b) d R κ φ) :
    ∃ φ', IsRaised A q v c (b.map (fun x => (x.1 + 1, x.2)) ++ a) (d + b.length)
      (fun n => R n * (b.map fun x => ((q ^ (-(x.1 : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ x.2 -
        ((v : K) ^ 2) ^ (n + 1)).prod)
      (fun n => κ n *
        (b.map fun x => c⁻¹ * (q ^ (-(x.1 : ℤ)) * v ^ (2 * (x.2 : ℤ) - n))).prod) φ' := by
  induction b using List.reverseRecOn generalizing a d R κ φ with
  | nil => exact ⟨φ, by simpa using h⟩
  | append_singleton b x ih =>
    rw [← List.append_assoc] at h
    obtain ⟨φ₁, h₁⟩ := h.exists_move hv hq hqA ht hgen (hb x (by simp))
    rw [← List.cons_append] at h₁
    obtain ⟨φ₂, h₂⟩ := ih (fun y hy => hb y (by simp [hy])) h₁
    refine ⟨φ₂, ?_⟩
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.length_append, List.length_singleton, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at h₂ ⊢
    convert h₂ using 1 <;> first
      | omega
      | (funext n; ring; done)
      | (funext n; rw [mul_assoc (κ n), mul_comm _ (c⁻¹ * _)])

end DAHA.TypeA
