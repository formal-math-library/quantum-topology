/-
The Macdonald operator on symmetric polynomials as a difference operator.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Conjugation

/-!
# The operator `δ₁` on symmetric polynomials

With `∂_j` the substitution `X_j ↦ q X_j` and `t = v²`, the Macdonald operator preserves
symmetric polynomials and acts on them by
`∑_j ∏_{l ≠ j} (t X_j - X_l) / (X_j - X_l) ∂_j`.

The partial sums over `j, l ≥ k` of this expression are the sums of the last terms of
`Y_1⁻¹ + ⋯ + Y_N⁻¹`: one letter `T⁻¹` takes the partial sum from `k + 1` to `k`.

## Main results

* `DAHA.TypeA.simpleSwap_macdonaldOperator`: symmetric polynomials are preserved.
* `DAHA.TypeA.incl_macdonaldOperator`: the formula for `δ₁` on symmetric polynomials.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

/-- The Macdonald operator preserves symmetric polynomials. -/
theorem simpleSwap_macdonaldOperator {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    (i : Fin n) : simpleSwap i (macdonaldOperator n q v f) = macdonaldOperator n q v f := by
  rw [macdonaldOperator_eq_yLaurent, LinearMap.smul_apply, map_smul,
    simpleSwap_polynomialRep_yLaurent (simpleSwap_invertVars simpleSwap_variableSum) hf]

/-- The substitution `X_(j+1) ↦ q X_(j+1)`. -/
def scaleCoord (q : Kˣ) (j : Fin (n + 1)) : Laurent K n →ₐ[K] Laurent K n :=
  AddMonoidAlgebra.lift K (Laurent K n) (Exponent n)
    { toFun := fun a => AddMonoidAlgebra.single a.toAdd ((q ^ a.toAdd j : Kˣ) : K)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp [AddMonoidAlgebra.single_mul_single, zpow_add] }

/-- The coefficients of the substituted polynomial. -/
theorem coeff_scaleCoord (q : Kˣ) (j : Fin (n + 1)) (f : Laurent K n) (b : Exponent n) :
    (scaleCoord q j f).coeff b = ((q ^ b j : Kˣ) : K) * f.coeff b := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, mul_add]
  | single a c =>
    classical
    simp only [scaleCoord, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, AddMonoidAlgebra.smul_single, smul_eq_mul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]

/-- The exchanges permute the substitutions. -/
theorem simpleSwap_scaleCoord (q : Kˣ) (i : Fin n) (j : Fin (n + 1)) (f : Laurent K n) :
    simpleSwap i (scaleCoord q j f) =
      scaleCoord q (Equiv.swap i.castSucc i.succ j) (simpleSwap i f) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  simp only [simpleSwap, AddMonoidAlgebra.coeff_domCongr, coeff_scaleCoord]
  rfl

/-- On symmetric polynomials the inverse of `π` scales the last variable. -/
theorem shiftInv_of_symmetric {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    (shiftUnit q (1 : Kˣ))⁻¹.val f = scaleCoord q (Fin.last n) f := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  rw [coeff_shiftInv, coeff_scaleCoord]
  exact congrArg _ (coeff_comp_perm hf b _)

variable (K n) in
/-- The variable `X_(j+1)` as a rational function. -/
abbrev rationalVar (j : Fin (n + 1)) : Rational K n := incl K n (mon (eps j))

/-- The exchanges permute the variables. -/
theorem rationalSwap_var (i : Fin n) (j : Fin (n + 1)) :
    rationalSwap i (rationalVar K n j) =
      rationalVar K n (Equiv.swap i.castSucc i.succ j) := by
  rw [rationalSwap_mon]
  refine congrArg (fun a => incl K n (mon a)) (funext fun l => ?_)
  simp [swapExponent, eps, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- Distinct variables differ. -/
theorem rationalVar_sub_ne {j l : Fin (n + 1)} (h : j ≠ l) :
    rationalVar K n j - rationalVar K n l ≠ 0 := fun h0 => by
  have h1 : (mon (eps j) : Laurent K n) = mon (eps l) :=
    IsFractionRing.injective (Laurent K n) (Rational K n) (sub_eq_zero.1 h0)
  have h2 : eps j j = eps l j :=
    congrFun (AddMonoidAlgebra.single_left_injective one_ne_zero h1) j
  simp [eps, h.symm] at h2

/-- The factor `(t X_j - X_l) / (X_j - X_l)`. -/
def pairFactor (v : Kˣ) (j l : Fin (n + 1)) : Rational K n :=
  (const ((v : K) ^ 2) * rationalVar K n j - rationalVar K n l) /
    (rationalVar K n j - rationalVar K n l)

/-- The product of the factors of `j` over the variables from the `k`-th on. -/
def tailFactor (v : Kˣ) (k : ℕ) (j : Fin (n + 1)) : Rational K n :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => k ≤ (l : ℕ) ∧ l ≠ j), pairFactor v j l

/-- The part of the difference operator in the variables from the `k`-th on. -/
def tailDelta (q v : Kˣ) (k : ℕ) (f : Laurent K n) : Rational K n :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => k ≤ (j : ℕ)),
    tailFactor v k j * incl K n (scaleCoord q j f)

/-- The exchanges permute the factors. -/
theorem rationalSwap_pairFactor (v : Kˣ) (i : Fin n) (j l : Fin (n + 1)) :
    rationalSwap i (pairFactor v j l) =
      pairFactor v (Equiv.swap i.castSucc i.succ j) (Equiv.swap i.castSucc i.succ l) := by
  simp only [pairFactor, map_div₀, map_sub, map_mul, rationalSwap_var, rationalSwap_const]

/-- The exchange of two earlier variables fixes a product of later factors. -/
theorem rationalSwap_tailFactor (v : Kˣ) (i : Fin n) {k : ℕ} (hk : (i : ℕ) + 1 < k)
    (j : Fin (n + 1)) :
    rationalSwap i (tailFactor v k j) =
      tailFactor v k (Equiv.swap i.castSucc i.succ j) := by
  rw [tailFactor, map_prod, tailFactor]
  have hfix : ∀ l : Fin (n + 1), k ≤ (l : ℕ) → Equiv.swap i.castSucc i.succ l = l := fun l hl =>
    Equiv.swap_apply_of_ne_of_ne (fun e => by simp [e] at hl; omega)
      (fun e => by simp [e] at hl; omega)
  refine Finset.prod_congr (Finset.filter_congr fun l _ => ?_) fun l hl => ?_
  · refine and_congr_right fun hl => not_congr ?_
    rw [← Equiv.apply_eq_iff_eq (Equiv.swap i.castSucc i.succ), hfix l hl]
  · have hl' : k ≤ (l : ℕ) := (Finset.mem_filter.1 hl).2.1
    rw [rationalSwap_pairFactor, hfix l hl']

/-- The exchange fixes the sum over later variables. -/
theorem rationalSwap_tailDelta (v : Kˣ) (i : Fin n) {k : ℕ} (hk : (i : ℕ) + 1 < k)
    {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    rationalSwap i (tailDelta q v k f) = tailDelta q v k f := by
  rw [tailDelta, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : k ≤ (j : ℕ) := (Finset.mem_filter.1 hj).2
  have hfix : Equiv.swap i.castSucc i.succ j = j :=
    Equiv.swap_apply_of_ne_of_ne (fun e => by simp [e] at hj'; omega)
      (fun e => by simp [e] at hj'; omega)
  rw [map_mul, rationalSwap_tailFactor v i hk, rationalSwap_incl, simpleSwap_scaleCoord, hf, hfix]

/-- The operator `v T⁻¹` in the variables of the two places. -/
def scaledInvT (v : Kˣ) (i : Fin n) (g : Rational K n) : Rational K n :=
  ((const ((v : K) ^ 2) * rationalVar K n i.castSucc - rationalVar K n i.succ) * rationalSwap i g -
      (const ((v : K) ^ 2) - 1) * rationalVar K n i.castSucc * g) /
    (rationalVar K n i.castSucc - rationalVar K n i.succ)

/-- `v T⁻¹` is the operator `scaledInvT`. -/
theorem incl_smul_heckeUnit_inv (v : Kˣ) {i : ℕ} (hi : i < n) (g : Laurent K n) :
    incl K n ((v : K) • ((heckeUnit (n := n) v i)⁻¹).val g) =
      scaledInvT v ⟨i, hi⟩ (incl K n g) := by
  set j : Fin n := ⟨i, hi⟩
  have hab := rationalVar_sub_ne (K := K) (j := j.castSucc) (l := j.succ)
    (Fin.castSucc_lt_succ).ne
  have hb : rationalVar K n j.succ ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
    exact fun h => one_ne_zero (AddMonoidAlgebra.single_eq_zero.1 h)
  have hz : incl K n (mon (root j)) = rationalVar K n j.castSucc / rationalVar K n j.succ := by
    rw [eq_div_iff hb, ← map_mul, mon_mul, root, sub_add_cancel]
  have hc : const (↑v⁻¹ : K) = (const (v : K) : Rational K n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [const, const, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  have hv : (const (v : K) : Rational K n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      ((map_ne_zero _).2 v.ne_zero)
  rw [heckeUnit_inv_apply v hi, Algebra.smul_def, Algebra.smul_def, map_mul, map_sub, map_mul,
    map_sub, map_sub, incl_demazureLusztig, rationalT, scaledInvT, hz,
    show incl K n (algebraMap K (Laurent K n) (v : K)) = const (v : K) from rfl,
    show incl K n (algebraMap K (Laurent K n) (↑v⁻¹ : K)) = const (↑v⁻¹ : K) from rfl, hc,
    show (const ((v : K) ^ 2) : Rational K n) = const (v : K) ^ 2 by
      rw [const, const, map_pow, map_pow]]
  field_simp
  ring

/-- The step on the two new variables, for `t = τ`. -/
theorem step_new {R : Type*} [Field R] {τ a b p p' F F' : R} (h : a - b ≠ 0) :
    τ * (p * F') + ((τ * a - b) * (p' * F) - (τ - 1) * a * (p * F')) / (a - b) =
      (τ * a - b) / (a - b) * p' * F + (τ * b - a) / (b - a) * p * F' := by
  have h' : b - a ≠ 0 := fun h0 => h (by linear_combination -h0)
  field_simp
  ring

/-- The step on a later variable, for `t = τ`. -/
theorem step_old {R : Type*} [Field R] {τ a b c : R} (h : a - b ≠ 0) (ha : c - a ≠ 0)
    (hb : c - b ≠ 0) :
    τ * ((τ * c - b) / (c - b)) + ((τ * a - b) * ((τ * c - a) / (c - a)) -
        (τ - 1) * a * ((τ * c - b) / (c - b))) / (a - b) - τ =
      (τ * c - a) / (c - a) * ((τ * c - b) / (c - b)) := by
  field_simp
  ring

/-- One letter carries the sums from the place `k + 1` on to the sum from the place `k` on. -/
theorem tailDelta_step (v : Kˣ) {k : ℕ} (hk : k < n) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) :
    const ((v : K) ^ 2) * tailDelta q v (k + 1) f +
        scaledInvT v ⟨k, hk⟩ (tailDelta q v (k + 1) f) -
        const ((v : K) ^ 2) * tailDelta q v (k + 2) f = tailDelta q v k f := by
  set τ : Rational K n := const ((v : K) ^ 2) with hτ
  set i : Fin n := ⟨k, hk⟩ with hidef
  set a := i.castSucc with ha
  set b := i.succ with hb
  set Z := rationalVar K n
  set F : Fin (n + 1) → Rational K n := fun j => incl K n (scaleCoord q j f)
  set S := Finset.univ.filter (fun j : Fin (n + 1) => k + 2 ≤ (j : ℕ))
  set E := tailFactor (n := n) v (k + 2)
  have hab : a ≠ b := (Fin.castSucc_lt_succ).ne
  have hS : ∀ j ∈ S, j ≠ a ∧ j ≠ b := fun j hj => by
    have := (Finset.mem_filter.1 hj).2
    constructor <;> rintro rfl <;> simp [ha, hb, hidef] at this
  have hsetb : Finset.univ.filter (fun j : Fin (n + 1) => k + 1 ≤ (j : ℕ)) = insert b S := by
    ext j
    simp [S, hb, hidef, Fin.ext_iff]
    omega
  have hseta : Finset.univ.filter (fun j : Fin (n + 1) => k ≤ (j : ℕ)) =
      insert a (insert b S) := by
    ext j
    simp [S, ha, hb, hidef, Fin.ext_iff]
    omega
  have hbS : b ∉ S := fun h => (hS b h).2 rfl
  have haS : a ∉ insert b S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hab, fun h => (hS a h).1 rfl⟩
  have hEb : tailFactor v (k + 1) b = E b := by
    refine Finset.prod_congr (Finset.filter_congr fun l _ => ?_) fun _ _ => rfl
    simp [hb, hidef, Fin.ext_iff]
    omega
  have hEj : ∀ j ∈ S, tailFactor v (k + 1) j = pairFactor v j b * E j := fun j hj => by
    rw [tailFactor, show Finset.univ.filter (fun l : Fin (n + 1) => k + 1 ≤ (l : ℕ) ∧ l ≠ j) =
      insert b (Finset.univ.filter fun l : Fin (n + 1) => k + 2 ≤ (l : ℕ) ∧ l ≠ j) by
        ext l
        have := (Finset.mem_filter.1 hj).2
        simp [hb, hidef, Fin.ext_iff]
        omega, Finset.prod_insert (by simp [hb, hidef])]
    rfl
  have hDb : tailFactor v k b = pairFactor v b a * E b := by
    rw [tailFactor, show Finset.univ.filter (fun l : Fin (n + 1) => k ≤ (l : ℕ) ∧ l ≠ b) =
      insert a (Finset.univ.filter fun l : Fin (n + 1) => k + 2 ≤ (l : ℕ) ∧ l ≠ b) by
        ext l
        simp [ha, hb, hidef, Fin.ext_iff]
        omega, Finset.prod_insert (by simp [ha, hidef])]
    rfl
  have hDa : tailFactor v k a = pairFactor v a b * E a := by
    rw [tailFactor, show Finset.univ.filter (fun l : Fin (n + 1) => k ≤ (l : ℕ) ∧ l ≠ a) =
      insert b (Finset.univ.filter fun l : Fin (n + 1) => k + 2 ≤ (l : ℕ) ∧ l ≠ a) by
        ext l
        simp [ha, hb, hidef, Fin.ext_iff]
        omega, Finset.prod_insert (by simp [hb, hidef])]
    rfl
  have hDj : ∀ j ∈ S, tailFactor v k j = pairFactor v j a * pairFactor v j b * E j := fun j hj => by
    rw [tailFactor, show Finset.univ.filter (fun l : Fin (n + 1) => k ≤ (l : ℕ) ∧ l ≠ j) =
      insert a (insert b
        (Finset.univ.filter fun l : Fin (n + 1) => k + 2 ≤ (l : ℕ) ∧ l ≠ j)) by
        ext l
        have := (Finset.mem_filter.1 hj).2
        simp [ha, hb, hidef, Fin.ext_iff]
        omega,
      Finset.prod_insert (by simp [ha, hb, hidef]), Finset.prod_insert (by simp [hb, hidef]),
      ← mul_assoc]
    rfl
  have hsF : ∀ j, rationalSwap i (F j) = F (Equiv.swap a b j) := fun j => by
    simp only [F, rationalSwap_incl, simpleSwap_scaleCoord, hf, ha, hb]
  have hsEb : rationalSwap i (E b) = E a := by
    rw [rationalSwap_tailFactor v i (by simp [hidef]), ← hb, ← ha, Equiv.swap_apply_right]
  have hsEj : ∀ j ∈ S, rationalSwap i (E j) = E j := fun j hj => by
    rw [rationalSwap_tailFactor v i (by simp [hidef]), ← hb, ← ha,
      Equiv.swap_apply_of_ne_of_ne (hS j hj).1 (hS j hj).2]
  have hsG : ∀ j ∈ S, rationalSwap i (pairFactor v j b) = pairFactor v j a := fun j hj => by
    rw [rationalSwap_pairFactor, ← hb, ← ha,
      Equiv.swap_apply_of_ne_of_ne (hS j hj).1 (hS j hj).2, Equiv.swap_apply_right]
  have h1 : tailDelta q v (k + 1) f = E b * F b + ∑ j ∈ S, pairFactor v j b * E j * F j := by
    rw [tailDelta, hsetb, Finset.sum_insert hbS, hEb]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [hEj j hj])
  have h0 : tailDelta q v k f = pairFactor v a b * E a * F a + (pairFactor v b a * E b * F b +
      ∑ j ∈ S, pairFactor v j a * pairFactor v j b * E j * F j) := by
    rw [tailDelta, hseta, Finset.sum_insert haS, Finset.sum_insert hbS, hDa, hDb]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun j hj => by rw [hDj j hj]))
  have h2 : tailDelta q v (k + 2) f = ∑ j ∈ S, E j * F j := rfl
  have hs1 : rationalSwap i (tailDelta q v (k + 1) f) =
      E a * F a + ∑ j ∈ S, pairFactor v j a * E j * F j := by
    rw [h1, map_add, map_mul, map_sum, hsEb, hsF, Equiv.swap_apply_right]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    rw [map_mul, map_mul, hsG j hj, hsEj j hj, hsF,
      Equiv.swap_apply_of_ne_of_ne (hS j hj).1 (hS j hj).2]
  have hne : Z a - Z b ≠ 0 := rationalVar_sub_ne hab
  have hlast : ∑ j ∈ S, pairFactor v j a * pairFactor v j b * E j * F j =
      ∑ j ∈ S, (τ * (pairFactor v j b * E j * F j) +
        ((τ * Z a - Z b) / (Z a - Z b) * (pairFactor v j a * E j * F j) -
          (τ - 1) * Z a / (Z a - Z b) * (pairFactor v j b * E j * F j)) - τ * (E j * F j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have e := step_old (τ := τ) hne (rationalVar_sub_ne (hS j hj).1)
      (rationalVar_sub_ne (hS j hj).2)
    simp only [pairFactor, ← hτ]
    linear_combination -(E j * F j) * e
  have hfirst := step_new (τ := τ) (p := E b) (p' := E a) (F := F a) (F' := F b) hne
  rw [h0, h2, scaledInvT, hs1, h1, hlast, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← ha, ← hb]
  simp only [pairFactor, ← hτ] at hfirst ⊢
  linear_combination hfirst

/-- **The formula for `δ₁`**: on a symmetric polynomial the Macdonald operator is
`∑_j ∏_{l ≠ j} (t X_j - X_l) / (X_j - X_l) ∂_j`. -/
theorem incl_macdonaldOperator {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    incl K n (macdonaldOperator n q v f) =
      ∑ j : Fin (n + 1), (∏ l ∈ Finset.univ.erase j, pairFactor v j l) *
        incl K n (scaleCoord q j f) := by
  have hc2 : ∀ (c : K) (x : Laurent K n), const c * incl K n x = incl K n (c • x) := fun c x => by
    rw [const, Algebra.smul_def, map_mul]
  set τ : Rational K n := const ((v : K) ^ 2) with hτ
  set W : ℕ → Rational K n := fun m => incl K n (((v ^ (n + m) : Kˣ) : K) •
    (Words.down (heckeUnit (n := n) v) m * (Words.down (heckeUnit (n := n) v) n)⁻¹ *
      (shiftUnit q 1)⁻¹).val f) with hW
  set S : ℕ → Rational K n := fun m => ∑ l ∈ Finset.Ico m (n + 1), W l with hSdef
  have hτ0 : τ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    ((map_ne_zero _).2 (pow_ne_zero _ v.ne_zero))
  have hS : ∀ m, m ≤ n + 1 → S m = τ ^ m * tailDelta q v m f := by
    intro m hm
    induction hd : n + 1 - m using Nat.strong_induction_on generalizing m with
    | _ d ih =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hm'
      · rw [hSdef, tailDelta, Finset.sum_eq_zero fun j hj => absurd j.2
          (Nat.not_lt.2 (Finset.mem_filter.1 hj).2)]
        simp
      have hstep : S m = W m + S (m + 1) := Finset.sum_eq_sum_Ico_succ_bot hm' _
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm') with rfl | hmn
      · have he : Finset.univ.filter (fun j : Fin (m + 1) => m ≤ (j : ℕ)) = {Fin.last m} := by
          ext j; simp [Fin.ext_iff]; omega
        have hE : tailFactor v m (Fin.last m) = 1 := by
          refine Finset.prod_eq_one fun l hl => ?_
          have h := (Finset.mem_filter.1 hl).2
          exact absurd (Fin.ext (by have := l.2; simp; omega)) h.2
        rw [hstep, hSdef]
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero, tailDelta, he,
          Finset.sum_singleton, hE, one_mul, hW, mul_inv_cancel,
          shiftInv_of_symmetric hf]
        rw [← hc2, hτ, const, const, ← map_pow, ← map_pow]
        simp [← pow_mul, two_mul]
      · have h1 := ih (n + 1 - (m + 1)) (by omega) (m + 1) (by omega) rfl
        have h2 := ih (n + 1 - (m + 2)) (by omega) (m + 2) (by omega) rfl
        have hW' : W (m + 1) = τ ^ (m + 1) * tailDelta q v (m + 1) f -
            τ ^ (m + 2) * tailDelta q v (m + 2) f := by
          rw [← h1, ← h2, eq_sub_iff_add_eq]
          exact (Finset.sum_eq_sum_Ico_succ_bot (by omega) _).symm
        have hWm : τ * W m = scaledInvT v ⟨m, hmn⟩ (W (m + 1)) := by
          simp only [hW]
          rw [← incl_smul_heckeUnit_inv v hmn, hτ, hc2,
            map_smul ((heckeUnit (n := n) v m)⁻¹).val, smul_smul, smul_smul, ← Module.End.mul_apply,
            ← Units.val_mul (heckeUnit (n := n) v m)⁻¹,
            show (heckeUnit (n := n) v m)⁻¹ * (Words.down (heckeUnit (n := n) v) (m + 1) *
                (Words.down (heckeUnit (n := n) v) n)⁻¹ * (shiftUnit q 1)⁻¹) =
              Words.down (heckeUnit (n := n) v) m * (Words.down (heckeUnit (n := n) v) n)⁻¹ *
                (shiftUnit q 1)⁻¹ by simp [Words.down, mul_assoc]]
          congr 2
          push_cast
          ring
        have hlin : scaledInvT v ⟨m, hmn⟩ (W (m + 1)) =
            τ ^ (m + 1) * (scaledInvT v ⟨m, hmn⟩ (tailDelta q v (m + 1) f) -
              τ * tailDelta q v (m + 2) f) := by
          have hτs : rationalSwap (⟨m, hmn⟩ : Fin n) τ = τ := rationalSwap_const _ _
          have hab := rationalVar_sub_ne (K := K) (j := (⟨m, hmn⟩ : Fin n).castSucc)
            (l := (⟨m, hmn⟩ : Fin n).succ) (Fin.castSucc_lt_succ).ne
          rw [hW', scaledInvT, scaledInvT, map_sub, map_mul, map_mul, map_pow, map_pow, hτs,
            rationalSwap_tailDelta v _ (k := m + 2) (by simp) hf, ← hτ]
          field_simp
          ring
        refine mul_left_cancel₀ hτ0 ?_
        rw [hstep, h1, mul_add, hWm, hlin, ← tailDelta_step v hmn hf, ← hτ]
        ring
  have h := hS 0 (Nat.zero_le _)
  rw [pow_zero, one_mul] at h
  refine Eq.trans ?_ (h.trans (Finset.sum_congr (by simp) fun j _ => ?_))
  · rw [macdonaldOperator_eq, LinearMap.smul_apply, LinearMap.sum_apply, hSdef]
    simp only [Finset.smul_sum, map_sum, ← Finset.range_eq_Ico, hW]
    refine Finset.sum_congr rfl fun l hl => congrArg _ ?_
    rw [polynomialRep_yInv_symmetric hf (Nat.le_of_lt_succ (Finset.mem_range.1 hl)), smul_smul,
      ← Units.val_mul, ← pow_add]
  · rw [tailFactor]
    congr 2
    ext l
    simp

end DAHA.TypeA
