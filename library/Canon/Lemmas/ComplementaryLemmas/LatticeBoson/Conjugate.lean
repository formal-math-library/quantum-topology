import Canon.Algebra.Vertex.Rational.Fusion
import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Adjoint

/-!
# Conjugate sectors

The pairing of opposite momenta is an invariant pairing of the sectors `k` and `-k`.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

variable {N : ℕ}

theorem natAbs_sq_cast (i : ℤ) : (i.natAbs : ℂ) ^ 2 = i ^ 2 := by
  rw [← Int.cast_natCast i.natAbs, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]

theorem natAbs_negOnePow (i : ℤ) :
    (((N * i : ℤ).negOnePow : ℤ) : ℂ) = (-1) ^ (N * i.natAbs ^ 2) := by
  have h : (N * i : ℤ).negOnePow = ((N * i.natAbs ^ 2 : ℕ) : ℤ).negOnePow := by
    rw [Int.negOnePow_eq_iff]
    push_cast
    rw [sq_abs, show (N * i - N * i ^ 2 : ℤ) = -(N * (i * (i - 1))) by ring]
    exact ((Int.even_mul_pred_self i).mul_left _).neg
  rw [h, Int.cast_negOnePow_natCast]

variable [NeZero N]

theorem HasAdjoint.smul {h : ℕ} {a : FockSum} (ha : HasAdjoint N h a) (x : ℂ) :
    HasAdjoint N h (x • a) := by
  obtain ⟨K, c, rfl, hK, h0, h1, hB⟩ := ha
  refine ⟨K, fun j => x • c j, rfl, fun j hj => ?_, fun j => ?_, fun j => ?_, fun n u v => ?_⟩ <;>
    dsimp only
  · rw [hK j hj, smul_zero]
  · rw [map_smul, h0, smul_comm]
  · rw [map_smul, h1, smul_comm]
  · simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, hB]
    rw [← Finset.smul_sum, mul_smul_comm]

theorem HasAdjoint.add {h : ℕ} {a b : FockSum} (ha : HasAdjoint N h a) (hb : HasAdjoint N h b) :
    HasAdjoint N h (a + b) := by
  obtain ⟨K, c, rfl, hK, h0, h1, hB⟩ := ha
  obtain ⟨K', c', rfl, hK', h0', h1', hB'⟩ := hb
  refine ⟨max K K', fun j => c j + c' j, rfl, fun j hj => ?_, fun j => ?_, fun j => ?_,
    fun n u v => ?_⟩ <;> dsimp only
  · rw [hK j (le_of_max_le_left hj), hK' j (le_of_max_le_right hj), add_zero]
  · rw [map_add, h0, h0', smul_add]
  · rw [map_add, h1, h1', smul_add]
  · have h : ∀ {K : ℕ} {c : ℕ → FockSum} (_ : ∀ j, K ≤ j → c j = 0) {M : ℕ} (_ : K ≤ M),
        ∑ j ∈ Finset.range K, form N u (ncoeff (stateField N (c j)) (2 * h - 2 - n - j) v) =
          ∑ j ∈ Finset.range M, form N u (ncoeff (stateField N (c j)) (2 * h - 2 - n - j) v) :=
      fun hK _ hM => Finset.sum_subset (Finset.range_mono hM) fun j _ hj => by
        rw [hK j (by simpa using hj), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply,
          map_zero]
    simp only [map_add, Pi.add_apply, LinearMap.add_apply, hB, hB']
    rw [h hK (le_max_left K K'), h hK' (le_max_right K K'), Finset.sum_add_distrib, mul_add]

theorem hasAdjoint_zero (h : ℕ) : HasAdjoint N h 0 :=
  ⟨0, fun _ => 0, rfl, fun _ _ => rfl, fun _ => by rw [map_zero, smul_zero],
    fun _ => by rw [map_zero, smul_zero], fun n u v => by simp⟩

theorem HasAdjoint.sum {h : ℕ} {ι : Type*} {s : Finset ι} {a : ι → FockSum}
    (ha : ∀ i ∈ s, HasAdjoint N h (a i)) : HasAdjoint N h (∑ i ∈ s, a i) :=
  Finset.sum_induction _ (HasAdjoint N h) (fun _ _ => HasAdjoint.add) (hasAdjoint_zero h) ha

theorem HasAdjoint.oscillator {h : ℕ} {a : FockSum} (ha : HasAdjoint N h a) (k : ℕ) :
    HasAdjoint N (h + k + 1) (currentMode (root N) (-k - 1) a) := by
  induction k generalizing h a with
  | zero => simpa using ha.current
  | succ k ih =>
    have h1 := translationSum_currentMode (root N) (-k - 1) a
    have h2 : currentMode (root N) (-(k + 1 : ℕ) - 1) a =
        ((k : ℂ) + 1)⁻¹ • (translationSum (root N) (currentMode (root N) (-k - 1) a) +
          (-1 : ℂ) • currentMode (root N) (-k - 1) (translationSum (root N) a)) := by
      rw [h1, eq_inv_smul_iff₀ (Nat.cast_add_one_ne_zero k), ← Int.cast_smul_eq_zsmul ℂ,
        show -(k : ℤ) - 1 - 1 = -(k + 1 : ℕ) - 1 by push_cast; ring]
      push_cast
      module
    rw [h2]
    refine ((ih ha).translation.add ?_).smul _
    have h3 := (ih ha.translation).smul (-1)
    rwa [show h + 1 + k + 1 = h + k + 1 + 1 by ring] at h3

/-- The adjoints of the modes of a vertex operator whose charge lies in the lattice. -/
theorem hasAdjoint_single_one (i : ℤ) :
    HasAdjoint N (N * i.natAbs ^ 2) (Finsupp.single (2 * N * i) 1) := by
  refine ⟨1, fun j => if j = 0 then Finsupp.single (2 * N * i) 1 else 0, if_pos rfl,
    fun j hj => if_neg (by omega), fun j => ?_, fun j => ?_, fun n u v => ?_⟩ <;> dsimp only
  · cases j with
    | zero =>
      have h := ncoeff_conformal_single N 1 (2 * N * i)
      rw [if_neg one_ne_zero, if_pos rfl, intCast_div_root, mul_pow, root_sq, Nat.cast_one] at h
      rw [if_pos rfl, h, Nat.cast_mul, Nat.cast_pow, natAbs_sq_cast]
      congr 1
      push_cast
      ring
    | succ j => rw [if_neg j.succ_ne_zero, map_zero, smul_zero]
  · rw [if_neg j.succ_ne_zero, smul_zero]
    split_ifs with hj
    · exact (ncoeff_conformal_single N 2 (2 * N * i)).trans
        ((if_neg two_ne_zero).trans (if_neg (by norm_num)))
    · exact map_zero _
  · rw [Finset.sum_range_one, if_pos rfl, stateField_single_one, ncoeff_vertexField,
      ncoeff_vertexField, form_vertexMode, zsmul_eq_mul, natAbs_negOnePow,
      show 2 * ((N * i.natAbs ^ 2 : ℕ) : ℤ) - 2 - n - (0 : ℕ) = 2 * (N * i ^ 2) - 2 - n by
        push_cast
        rw [sq_abs, sub_zero] ]

theorem hasAdjoint_monomial (i : ℤ) (s : ℕ →₀ ℕ) :
    HasAdjoint N (N * i.natAbs ^ 2 + level s) (Finsupp.single (2 * N * i) (monomial s 1)) := by
  induction hd : s.degree generalizing s with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff s).1 hd, map_zero, add_zero, monomial_zero', C_1]
    exact hasAdjoint_single_one i
  | succ d ih =>
    obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by
      by_contra! h
      rw [show s = 0 from Finsupp.ext h, map_zero] at hd
      omega
    have hs : s - Finsupp.single k 1 + Finsupp.single k 1 = s :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk))
    have h := ih (s - Finsupp.single k 1) (by
      have := congrArg Finsupp.degree hs
      rw [map_add, Finsupp.degree_single] at this
      omega)
    have h' := h.oscillator k
    rw [currentMode_single, mode_neg, X, monomial_mul, hs, one_mul] at h'
    convert h' using 1
    conv_lhs => rw [← hs]
    rw [map_add, level, Finsupp.weight_single, one_smul]
    ring

/-- All states of the lattice have adjoints. -/
theorem hasAdjoint_of_mem_sector {h : ℕ} {a : FockSum} (ha : a ∈ sector N 0)
    (h0 : ncoeff (stateField N conformal) 1 a = (h : ℂ) • a) : HasAdjoint N h a := by
  rw [← a.sum_single]
  refine HasAdjoint.sum fun j hj => ?_
  obtain ⟨i, rfl⟩ := exists_eq_of_cast_eq_zero N (ha hj)
  rw [← support_sum_monomial_coeff (a _), Finsupp.single_finsetSum]
  refine HasAdjoint.sum fun s hs => ?_
  have hw : N * i.natAbs ^ 2 + level s = h := by
    by_contra hne
    refine mem_support_iff.1 hs (coeff_eq_zero_of_ncoeff_conformal_one N h0 ?_)
    rw [weight_two_mul, Rat.cast_natCast]
    exact Nat.cast_injective.ne hne
  have h1 := (hasAdjoint_monomial (N := N) i s).smul (coeff s (a (2 * N * i)))
  rwa [hw, Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one] at h1

/-- The modes of a quasi-primary state are their own adjoints, up to the sign of the weight. -/
theorem form_ncoeff {h : ℕ} {a : FockSum} (ha : a ∈ sector N 0)
    (h0 : ncoeff (stateField N conformal) 1 a = (h : ℂ) • a)
    (h1 : ncoeff (stateField N conformal) 2 a = 0) (n : ℤ) (u v : FockSum) :
    form N (ncoeff (stateField N a) (n + h - 1) u) v =
      (-1) ^ h * form N u (ncoeff (stateField N a) (-n + h - 1) v) := by
  obtain ⟨K, c, rfl, hK, -, hc, hB⟩ := hasAdjoint_of_mem_sector ha h0
  have hc0 : ∀ j, c (j + 1) = 0 := fun j => by
    induction j with
    | zero => simpa [h1] using (hc 0).symm
    | succ j ih =>
      have h2 := hc (j + 1)
      rw [ih, map_zero, eq_comm] at h2
      exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_add_one_ne_zero _)
  have hzero : ∀ j, c j = 0 → ∀ m : ℤ, form N u (ncoeff (stateField N (c j)) m v) = 0 :=
    fun j hj m => by
      rw [hj, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, map_zero]
  rw [hB, Finset.sum_eq_single 0 (fun j _ hj => ?_) fun hj => hzero _ (hK 0 (by simpa using hj)) _,
    show 2 * (h : ℤ) - 2 - (n + h - 1) - (0 : ℕ) = -n + h - 1 by push_cast; ring]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact hzero _ (hc0 j) _

/-- The sectors `k` and `-k` are conjugate. -/
theorem isConjugate_action (k : ZMod (2 * N)) :
    (latticeAlgebra N).IsConjugate (action N k) (action N (-k)) := by
  refine ⟨(form N).domRestrict₁₂ _ _, fun a h h0 h1 n u v => ?_, fun u hu => ?_, fun v hv => ?_⟩
  · have h0' := congrArg Subtype.val h0
    have h1' := congrArg Subtype.val h1
    rw [field_latticeAlgebra, coe_ncoeff_action_conformalVector] at h0' h1'
    have h2 := form_ncoeff a.2 h0' h1' n u v
    rwa [← coe_ncoeff_action, ← coe_ncoeff_action] at h2
  · refine Subtype.ext (Finsupp.ext fun j => ?_)
    by_cases hj : (j : ZMod (2 * N)) = k
    · refine eq_zero_of_fockForm_left fun g => ?_
      have hv : Finsupp.single (-j) g ∈ sector N (-k) := by
        have h := single_mem_sector N (-j) g
        rwa [Int.cast_neg, hj] at h
      have h : form N u (Finsupp.single (-j) g) = 0 := hu ⟨_, hv⟩
      rw [form_single_right, neg_neg] at h
      exact (smul_eq_zero.1 h).resolve_left (pairingSign_ne_zero N j)
    · exact (Finsupp.mem_supported' ℂ _).1 u.2 j hj
  · refine Subtype.ext (Finsupp.ext fun j => ?_)
    by_cases hj : (j : ZMod (2 * N)) = -k
    · refine eq_zero_of_fockForm_right fun f => ?_
      have hu : Finsupp.single (-j) f ∈ sector N k := by
        have h := single_mem_sector N (-j) f
        rwa [Int.cast_neg, hj, neg_neg] at h
      have h : form N (Finsupp.single (-j) f) v = 0 := hv ⟨_, hu⟩
      rw [form_single, neg_neg] at h
      exact (smul_eq_zero.1 h).resolve_left (pairingSign_ne_zero N (-j))
    · exact (Finsupp.mem_supported' ℂ _).1 v.2 j hj

end ComplementaryLemmas.LatticeBoson
