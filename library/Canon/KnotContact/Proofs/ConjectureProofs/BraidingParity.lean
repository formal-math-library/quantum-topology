/-
The braiding of symmetric powers under the change of sign of the parameter.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.BraidExpansion
import Canon.Lemmas.Homfly.SymmetricColoured.ModelBraiding

/-!
# The braiding at `-v`

With `W x y = ∑_(c < d) x_c y_d` the entry of the braiding of `x ^ a ⊗ x ^ b` at `x ^ p ⊗ x ^ q`
changes under `v ↦ -v` by the sign `(-1) ^ (|a| |b| + W a b + W p q)`, and so does the entry of
the inverse braiding. In each case the content of the pair is preserved and the degrees of the two
factors are exchanged.
-/

noncomputable section

open Homfly.SymColour Finsupp

namespace ConjectureProofs.AENV

variable {K : Type*} [Field K]

/-- Signs with exponents of one parity agree. -/
theorem negOne_zpow_congr {m n : ℤ} (h : Even (m - n)) : (-1 : K) ^ m = (-1 : K) ^ n := by
  rw [show m = (m - n) + n by ring, zpow_add₀ (by simp), h.neg_one_zpow, one_mul]

/-- Powers of a negated unit. -/
theorem val_neg_zpow (v : Kˣ) (m : ℤ) :
    (((-v) ^ m : Kˣ) : K) = (-1 : K) ^ m * ((v ^ m : Kˣ) : K) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_neg, ← neg_one_mul,
    mul_zpow]

/-- A quantum integer at the negated parameter. -/
theorem qInt_neg_unit (v : Kˣ) (m : ℤ) : qInt (-v) m = (-1 : K) ^ (m + 1) * qInt v m := by
  simp only [qInt, val_neg_zpow, Units.val_neg, inv_neg, zpow_neg (-1 : K)]
  rw [zpow_add₀ (by simp), zpow_one, ← inv_zpow, inv_neg, inv_one, ← mul_sub, neg_sub_neg,
    ← neg_sub (v : K), div_neg]
  ring

/-- The number of the pairs of boxes of two monomials with the colour of the first below that of
the second. -/
def pairW : (ℕ →₀ ℕ) →+ (ℕ →₀ ℕ) →+ ℕ :=
  liftAddHom fun c => multiplesHom _ (liftAddHom fun d => multiplesHom ℕ (if c < d then 1 else 0))

/-- The pairing of two single colours. -/
theorem pairW_single (c d m m' : ℕ) :
    pairW (single c m) (single d m') = if c < d then m * m' else 0 := by
  simp [pairW]

/-- The pairing of a monomial with a neighbour of a colour. -/
theorem pairW_single_succ_right (i : ℕ) (x : ℕ →₀ ℕ) :
    pairW x (single (i + 1) 1) = pairW x (single i 1) + x i := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, AddMonoidHom.add_apply, hf, hg, Finsupp.add_apply]; ring
  | single c m =>
    rw [pairW_single, pairW_single, single_apply, mul_one]
    split_ifs <;> omega

/-- The pairing of a neighbour of a colour with a monomial. -/
theorem pairW_single_succ_left (i : ℕ) (y : ℕ →₀ ℕ) :
    pairW (single i 1) y = pairW (single (i + 1) 1) y + y (i + 1) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, Finsupp.add_apply]; ring
  | single c m =>
    rw [pairW_single, pairW_single, single_apply, one_mul]
    split_ifs <;> omega

/-- Lowering the second monomial. -/
theorem pairW_lowerMono_right (i : ℕ) (x : ℕ →₀ ℕ) {y : ℕ →₀ ℕ} (hy : y i ≠ 0) :
    pairW x (lowerMono i y) = pairW x y + x i := by
  conv_rhs => rw [show y = (y - single i 1) + single i 1 from
    (tsub_add_cancel_of_le (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hy))).symm]
  rw [lowerMono, map_add, map_add, pairW_single_succ_right]
  ring

/-- Lowering the first monomial. -/
theorem pairW_lowerMono_left (i : ℕ) {x : ℕ →₀ ℕ} (y : ℕ →₀ ℕ) (hx : x i ≠ 0) :
    pairW (lowerMono i x) y + y (i + 1) = pairW x y := by
  conv_rhs => rw [show x = (x - single i 1) + single i 1 from
    (tsub_add_cancel_of_le (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx))).symm]
  rw [lowerMono, map_add pairW, map_add pairW, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
    pairW_single_succ_left i y]
  ring

/-- Lowering keeps the degree. -/
theorem degree_lowerMono (i : ℕ) {x : ℕ →₀ ℕ} (hx : x i ≠ 0) :
    (lowerMono i x).degree = x.degree := by
  conv_rhs => rw [show x = (x - single i 1) + single i 1 from
    (tsub_add_cancel_of_le (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx))).symm]
  simp [lowerMono]

/-- The colour from which the recursion raises has a box afterwards. -/
theorem raiseMono_apply_ne_zero (i : ℕ) (b : ℕ →₀ ℕ) : raiseMono i b i ≠ 0 := by
  simp [raiseMono]

/-- The diagonal change of signs of a combination of pairs. -/
def pairGauge (K : Type*) [Field K] :
    ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) →ₗ[K] ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :=
  Finsupp.linearCombination K fun p => single p ((-1 : K) ^ (pairW p.1 p.2 : ℤ))

/-- The gauge on a single pair. -/
theorem pairGauge_single (p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) (c : K) :
    pairGauge K (single p c) = single p ((-1 : K) ^ (pairW p.1 p.2 : ℤ) * c) := by
  simp [pairGauge, mul_comm]

/-- The pairs of a content whose first member has a given degree. -/
def pairsOf (c : ℕ →₀ ℕ) (d : ℕ) : Set ((ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :=
  {p | p.1 + p.2 = c ∧ p.1.degree = d}

/-- **The generator on pairs at the negated parameter**, with its effect on the degrees. -/
theorem lowerPair_neg (v : Kˣ) (i : ℕ) {c : ℕ →₀ ℕ} {d : ℕ} {S : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K}
    (hS : S ∈ supported K K (pairsOf c d)) :
    lowerPair (-v) i (pairGauge K S) =
        (-1 : K) ^ ((c i : ℤ) + 1) • pairGauge K (lowerPair v i S) ∧
      lowerPair v i S ∈ supported K K (pairsOf (lowerMono i c) d) := by
  refine ⟨?_, ?_⟩
  · rw [supported_eq_span_single] at hS
    refine LinearMap.eqOn_span' (f := (lowerPair (-v) i).comp (pairGauge K))
      (g := (-1 : K) ^ ((c i : ℤ) + 1) • (pairGauge K).comp (lowerPair v i)) ?_ hS
    rintro _ ⟨⟨p, q⟩, ⟨hpq, -⟩, rfl⟩
    have hc : (c i : ℤ) = p i + q i := by
      rw [← hpq]
      simp
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, pairGauge_single, mul_one,
      lowerPair_single, map_add, qInt_neg_unit, val_neg_zpow, smul_add, smul_single,
      smul_eq_mul, rootDegree]
    congr 1
    · rcases eq_or_ne (p i) 0 with h | h
      · simp [h, qInt_zero]
      · congr 1
        have hW := pairW_lowerMono_left i q h
        simp only [← mul_assoc, ← zpow_add₀ (show (-1 : K) ≠ 0 by simp)]
        rw [mul_right_comm _ (qInt v _)]
        simp only [← zpow_add₀ (show (-1 : K) ≠ 0 by simp)]
        rw [negOne_zpow_congr (n := (c i : ℤ) + 1 + pairW (lowerMono i p) q)]
        · ring
        · rw [← hW]
          exact ⟨(q (i + 1) : ℤ) - q i, by push_cast; linarith⟩
    · rcases eq_or_ne (q i) 0 with h | h
      · simp [h, qInt_zero]
      · congr 1
        have hW := pairW_lowerMono_right i p h
        simp only [← mul_assoc, ← zpow_add₀ (show (-1 : K) ≠ 0 by simp)]
        rw [negOne_zpow_congr (n := (c i : ℤ) + 1 + pairW p (lowerMono i q))]
        · ring
        · rw [hW]
          exact ⟨-(p i : ℤ), by push_cast; linarith⟩
  · have h1 := lowerPair_mem_supported (v := v) i c
      (supported_mono (fun p (hp : p ∈ pairsOf c d) => hp.1) hS)
    have h2 : lowerPair v i S ∈ supported K K {p | p.1.degree = d} := by
      rw [← sum_single S, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun p hp => ?_
      have hd : p.1.degree = d := (hS hp).2
      rw [lowerPair_single]
      refine Submodule.add_mem _ ?_ ?_
      · rcases eq_or_ne (p.1 i) 0 with h | h
        · simp [h, qInt_zero]
        · exact Submodule.smul_mem _ _ (single_mem_supported K _
            ((degree_lowerMono i h).trans hd))
      · exact Submodule.smul_mem _ _ (single_mem_supported K _ hd)
    exact fun p hp => ⟨h1 hp, h2 hp⟩

/-- **The braiding at the negated parameter**, with the degrees of the pairs of its image. -/
theorem symBraid_neg (v : Kˣ) (a b : ℕ →₀ ℕ) :
    symBraid (-v) a b =
        (-1 : K) ^ ((a.degree : ℤ) * b.degree + pairW a b) • pairGauge K (symBraid v a b) ∧
      symBraid v a b ∈ supported K K (pairsOf (a + b) b.degree) := by
  induction h : pathWeight b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rw [symBraid, symBraid]
    split_ifs with hb
    · refine ⟨?_, single_mem_supported K _ ⟨add_comm b a, rfl⟩⟩
      obtain ⟨m, rfl⟩ : ∃ m, b = single 0 m := ⟨_, support_subset_singleton.1 hb⟩
      have ha : pairW (single 0 m) a + m * a 0 = m * a.degree := by
        clear h ih hb
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg =>
          simp only [map_add, Finsupp.add_apply]
          rw [mul_add, mul_add, ← hf, ← hg]
          ring
        | single c e =>
          rw [pairW_single, degree_single, single_apply]
          split_ifs <;> simp_all
      have ha' : pairW a (single 0 m) = 0 := by
        clear ha h ih hb
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg => simp [hf, hg]
        | single c e => simp [pairW_single]
      have hcast : (pairW (single 0 m) a : ℤ) + m * a 0 = m * a.degree := by exact_mod_cast ha
      rw [pairGauge_single, smul_single, smul_eq_mul, val_neg_zpow, ← mul_assoc,
        ← zpow_add₀ (show (-1 : K) ≠ 0 by simp), single_eq_same, degree_single, ha']
      congr 2
      exact negOne_zpow_congr ⟨-(pairW (single 0 m) a : ℤ), by push_cast; linarith⟩
    · dsimp only
      have hne := apply_lastStep_succ_ne_zero hb
      set i := lastStep b with hi
      set b' := raiseMono i b with hb'
      have hlt : pathWeight b' < n := h ▸ pathWeight_raiseMono_lt hne
      have hb0 : b' i ≠ 0 := raiseMono_apply_ne_zero i b
      have hlow : lowerMono i b' = b := lowerMono_raiseMono hne
      have hdeg : b'.degree = b.degree := by rw [← hlow, degree_lowerMono i hb0]
      have hW : (pairW a b : ℤ) = pairW a b' + a i := by
        rw [← hlow, pairW_lowerMono_right i a hb0]
        push_cast
        rfl
      have hcon : lowerMono i (a + b') = a + b := by
        rw [← hlow, lowerMono, lowerMono]
        ext e
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
        split_ifs <;> subst_vars <;> omega
      obtain ⟨e1, s1⟩ := ih _ hlt a b' rfl
      obtain ⟨l1, m1⟩ := lowerPair_neg v i s1
      refine ⟨?_, Submodule.smul_mem _ _ (Submodule.sub_mem _ (hdeg ▸ hcon ▸ m1) ?_)⟩
      · rw [e1, map_smul, l1, qInt_neg_unit, qInt_neg_unit, val_neg_zpow, mul_inv, ← inv_zpow,
          inv_neg, inv_one, hdeg]
        simp only [map_sub, map_smul, smul_sub, smul_smul]
        congr 1
        · congr 1
          generalize (qInt v (b' i : ℤ))⁻¹ = r
          calc _ = (-1 : K) ^ ((b' i : ℤ) + 1) *
                (-1 : K) ^ ((a.degree : ℤ) * b.degree + pairW a b') *
                (-1 : K) ^ (((a + b' : ℕ →₀ ℕ) i : ℤ) + 1) * r := by ring
            _ = _ := by
              simp only [← zpow_add₀ (show (-1 : K) ≠ 0 by simp)]
              rw [negOne_zpow_congr (n := (a.degree : ℤ) * b.degree + pairW a b) (by
                simp only [Finsupp.add_apply, Nat.cast_add]
                exact ⟨(b' i : ℤ) + 1, by linarith⟩)]
        · rcases eq_or_ne (a i) 0 with ha | ha
          · simp [ha, qInt_zero]
          obtain ⟨e2, -⟩ := ih _ hlt (lowerMono i a) b' rfl
          have hW2 : (pairW (lowerMono i a) b' : ℤ) + b' (i + 1) = pairW a b' := by
            exact_mod_cast pairW_lowerMono_left i b' ha
          rw [e2, degree_lowerMono i ha, hdeg, smul_smul]
          congr 1
          simp only [rootDegree]
          generalize (qInt v (b' i : ℤ))⁻¹ = r, qInt v (a i : ℤ) = s,
            ((v ^ (-((b' i : ℤ) - b' (i + 1))) : Kˣ) : K) = t
          calc _ = (-1 : K) ^ ((b' i : ℤ) + 1) * (-1 : K) ^ (-((b' i : ℤ) - b' (i + 1))) *
                (-1 : K) ^ ((a i : ℤ) + 1) *
                (-1 : K) ^ ((a.degree : ℤ) * b.degree + pairW (lowerMono i a) b') *
                  (r * t * s) := by
                  ring
            _ = _ := by
              simp only [← zpow_add₀ (show (-1 : K) ≠ 0 by simp)]
              rw [negOne_zpow_congr (n := (a.degree : ℤ) * b.degree + pairW a b) (by
                exact ⟨1, by linarith⟩)]; ring
      · rcases eq_or_ne (a i) 0 with ha | ha
        · simp [ha, qInt_zero]
        refine Submodule.smul_mem _ _ ?_
        have hcon' : lowerMono i a + b' = a + b := by
          rw [← hlow, lowerMono, lowerMono]
          ext e
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
          split_ifs <;> subst_vars <;> omega
        rw [← hcon', ← hdeg]
        exact (ih _ hlt _ b' rfl).2

/-- **The inverse braiding at the negated parameter**, with the degrees of the pairs of its
image. -/
theorem symBraidInv_neg (v : Kˣ) (b a : ℕ →₀ ℕ) :
    symBraidInv (-v) b a =
        (-1 : K) ^ ((b.degree : ℤ) * a.degree + pairW b a) • pairGauge K (symBraidInv v b a) ∧
      symBraidInv v b a ∈ supported K K (pairsOf (b + a) a.degree) := by
  induction h : pathWeight b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rw [symBraidInv, symBraidInv]
    split_ifs with hb
    · refine ⟨?_, single_mem_supported K _ ⟨add_comm a b, rfl⟩⟩
      obtain ⟨m, rfl⟩ : ∃ m, b = single 0 m := ⟨_, support_subset_singleton.1 hb⟩
      have ha : pairW (single 0 m) a + m * a 0 = m * a.degree := by
        clear h ih hb
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg =>
          simp only [map_add, Finsupp.add_apply]
          rw [mul_add, mul_add, ← hf, ← hg]
          ring
        | single c e =>
          rw [pairW_single, degree_single, single_apply]
          split_ifs <;> simp_all
      have ha' : pairW a (single 0 m) = 0 := by
        clear ha h ih hb
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg => simp [hf, hg]
        | single c e => simp [pairW_single]
      have hcast : (pairW (single 0 m) a : ℤ) + m * a 0 = m * a.degree := by exact_mod_cast ha
      rw [pairGauge_single, smul_single, smul_eq_mul, val_neg_zpow, ← mul_assoc,
        ← zpow_add₀ (show (-1 : K) ≠ 0 by simp), single_eq_same, degree_single, ha']
      congr 2
      exact negOne_zpow_congr ⟨-(m : ℤ) * a.degree, by push_cast; linarith⟩
    · dsimp only
      have hne := apply_lastStep_succ_ne_zero hb
      set i := lastStep b with hi
      set b' := raiseMono i b with hb'
      have hlt : pathWeight b' < n := h ▸ pathWeight_raiseMono_lt hne
      have hb0 : b' i ≠ 0 := raiseMono_apply_ne_zero i b
      have hlow : lowerMono i b' = b := lowerMono_raiseMono hne
      have hdeg : b'.degree = b.degree := by rw [← hlow, degree_lowerMono i hb0]
      have hW : (pairW b a : ℤ) + a (i + 1) = pairW b' a := by
        rw [← hlow]
        exact_mod_cast pairW_lowerMono_left i a hb0
      have hcon : lowerMono i (b' + a) = b + a := by
        rw [← hlow, lowerMono, lowerMono]
        ext e
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
        split_ifs <;> subst_vars <;> omega
      obtain ⟨e1, s1⟩ := ih _ hlt b' a rfl
      obtain ⟨l1, m1⟩ := lowerPair_neg v i s1
      refine ⟨?_, Submodule.smul_mem _ _ (Submodule.sub_mem _ (hcon ▸ m1) ?_)⟩
      · rw [e1, map_smul, l1, qInt_neg_unit, qInt_neg_unit, val_neg_zpow, mul_inv, ← inv_zpow,
          inv_neg, inv_one, hdeg]
        simp only [map_sub, map_smul, smul_sub, smul_smul, rootDegree]
        generalize (qInt v (b' i : ℤ))⁻¹ = r, ((v ^ ((a i : ℤ) - a (i + 1)) : Kˣ) : K) = t
        congr 1
        · congr 1
          calc _ = (-1 : K) ^ ((b' i : ℤ) + 1) * (-1 : K) ^ ((a i : ℤ) - a (i + 1)) *
                (-1 : K) ^ ((b.degree : ℤ) * a.degree + pairW b' a) *
                (-1 : K) ^ (((b' + a : ℕ →₀ ℕ) i : ℤ) + 1) * (r * t) := by ring
            _ = _ := by
              simp only [← zpow_add₀ (show (-1 : K) ≠ 0 by simp)]
              rw [negOne_zpow_congr (n := (b.degree : ℤ) * a.degree + pairW b a) (by
                simp only [Finsupp.add_apply, Nat.cast_add]
                exact ⟨(b' i : ℤ) + 1 + a i, by linarith⟩)]
        · rcases eq_or_ne (a i) 0 with ha | ha
          · simp [ha, qInt_zero]
          obtain ⟨e2, -⟩ := ih _ hlt b' (lowerMono i a) rfl
          have hW2 : (pairW b' (lowerMono i a) : ℤ) = pairW b' a + b' i := by
            exact_mod_cast pairW_lowerMono_right i b' ha
          rw [e2, degree_lowerMono i ha, hdeg, smul_smul]
          congr 1
          generalize qInt v (a i : ℤ) = s
          calc _ = (-1 : K) ^ ((b' i : ℤ) + 1) * (-1 : K) ^ ((a i : ℤ) - a (i + 1)) *
                (-1 : K) ^ ((a i : ℤ) + 1) *
                (-1 : K) ^ ((b.degree : ℤ) * a.degree + pairW b' (lowerMono i a)) *
                  (r * t * s) := by ring
            _ = _ := by
              simp only [← zpow_add₀ (show (-1 : K) ≠ 0 by simp)]
              rw [negOne_zpow_congr (n := (b.degree : ℤ) * a.degree + pairW b a) (by
                exact ⟨(b' i : ℤ) + 1 + a i, by linarith⟩)]
      · rcases eq_or_ne (a i) 0 with ha | ha
        · simp [ha, qInt_zero]
        refine Submodule.smul_mem _ _ ?_
        have hcon' : b' + lowerMono i a = b + a := by
          rw [← hlow, lowerMono, lowerMono]
          ext e
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
          split_ifs <;> subst_vars <;> omega
        rw [← hcon', ← degree_lowerMono i ha]
        exact (ih _ hlt b' _ rfl).2

end ConjectureProofs.AENV

end
