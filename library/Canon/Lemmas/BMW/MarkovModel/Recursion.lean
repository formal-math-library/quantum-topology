import Canon.Lemmas.BMW.MarkovModel.Expectation
import Canon.Lemmas.BMW.MarkovModel.Murphy
import Canon.Lemmas.BMW.MarkovModel.Graph
import Mathlib.Tactic.FieldSimp

/-!
# The recursion of the expectations of the resolvents of the Jucys–Murphy elements

Let `y = L k`, `y' = L (k + 1)`, `g = g k`, `e = e k` in a model, and let `R`, `R'`, `S` be the
inverses of `u - y`, `u - y'`, `u - r⁻² y⁻¹`. The exchange relations of `y` and `y'` with `g`
express `g R g⁻¹` through `R'`, and the expectation does not see this conjugation. This gives a
linear equation between `cond (k + 1) R'` and `cond k R`. On an element on which `y` and
`cond k R` act by numbers, `cond (k + 1) R'` then acts by the number predicted by
`BMW.murphyFactor` and `BMW.murphyShift`.

## Main results

* `BMW.MarkovModel.cond_resolvent`: the equation.
* `BMW.MarkovModel.cond_resolvent_mul`: its form on an eigenvector.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  (M : MarkovModel r q B)

/-- What commutes with `u - y` commutes with its inverse. -/
theorem commute_of_resolvent {u : ℂ} {a y R : B} (hR : R * (u • 1 - y) = 1)
    (hR' : (u • 1 - y) * R = 1) (h : Commute a y) : Commute a R := by
  have h' : Commute a (u • 1 - y) := ((Commute.one_right a).smul_right u).sub_right h
  show a * R = R * a
  calc a * R = R * ((u • 1 - y) * a) * R := by rw [← mul_assoc R, hR, one_mul]
    _ = R * a * ((u • 1 - y) * R) := by rw [← h'.eq]; simp only [mul_assoc]
    _ = R * a := by rw [hR', mul_one]

/-- The scalar `1 - η² u v (u - v)⁻²` is not zero away from `q^{±2} v`. -/
theorem resolvent_factor_ne_zero {u v : ℂ} (h1 : u - v ≠ 0) (h3 : u - (q : ℂ) ^ 2 * v ≠ 0)
    (h4 : u - ((q : ℂ) ^ 2)⁻¹ * v ≠ 0) :
    1 - eta q ^ 2 * u * v * (u - v)⁻¹ ^ 2 ≠ 0 := by
  intro h
  apply mul_ne_zero h3 h4
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  simp only [eta] at h
  field_simp at h ⊢
  linear_combination h

/-- The scalar identity behind the recursion of the generating functions. -/
theorem scalar_recursion (hη : eta q ≠ 0) {u v p : ℂ} (h0 : u ≠ 0) (h1 : u - v ≠ 0)
    (h2 : u - ((r : ℂ) ^ 2 * v)⁻¹ ≠ 0) (h3 : u - (q : ℂ) ^ 2 * v ≠ 0)
    (h4 : u - ((q : ℂ) ^ 2)⁻¹ * v ≠ 0) (h5 : u ^ 2 - ((r : ℂ) ^ 2)⁻¹ ≠ 0) :
    (1 - eta q ^ 2 * u * v * (u - v)⁻¹ ^ 2) *
        ((p + murphyShift r q u) * murphyFactor r q v u - murphyShift r q u) =
      p + eta q * (r : ℂ) * (u - v)⁻¹ ^ 2 * v - eta q ^ 2 * loop r q * (u - v)⁻¹ ^ 2 * v -
        eta q ^ 2 * ((r : ℂ) ^ 2 * v)⁻¹ * (u - ((r : ℂ) ^ 2 * v)⁻¹)⁻¹ * (u - v)⁻¹ ^ 2 * v -
        eta q * ((r : ℂ) ^ 2 * v)⁻¹ * (u - ((r : ℂ) ^ 2 * v)⁻¹)⁻¹ *
          ((r : ℂ)⁻¹ * (u - ((r : ℂ) ^ 2 * v)⁻¹)⁻¹ -
            eta q * ((r : ℂ) ^ 2 * v)⁻¹ * (u - ((r : ℂ) ^ 2 * v)⁻¹)⁻¹ * (u - v)⁻¹ +
            eta q * p * ((r : ℂ) ^ 2 * v)⁻¹ * (u - ((r : ℂ) ^ 2 * v)⁻¹)⁻¹ -
            eta q * (u - v)⁻¹ + eta q * p) := by
  have hc : 1 - eta q ^ 2 * u * v * (u - v)⁻¹ ^ 2 ≠ 0 := resolvent_factor_ne_zero h1 h3 h4
  have hx := loop_mul_eta (r := r) hη
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have hs : ∀ z : ℂ, (u - (q : ℂ) ^ 2 * z) * (u - ((q : ℂ) ^ 2)⁻¹ * z) =
      (u - z) ^ 2 - eta q ^ 2 * u * z := fun z => by
    linear_combination (-2 * u * z) * mul_inv_cancel₀ hq +
      z ^ 2 * mul_inv_cancel₀ (pow_ne_zero 2 hq)
  have hw : ((r : ℂ) ^ 2)⁻¹ = v * ((r : ℂ) ^ 2 * v)⁻¹ ∨ v = 0 := by
    rcases eq_or_ne v 0 with hv | hv
    · exact Or.inr hv
    · exact Or.inl (by field_simp)
  generalize hwdef : ((r : ℂ) ^ 2 * v)⁻¹ = w at h2 hw
  have hF : murphyFactor r q v u = (u - v) ^ 2 * ((u - w) ^ 2 - eta q ^ 2 * u * w) /
      ((u - w) ^ 2 * ((u - v) ^ 2 - eta q ^ 2 * u * v)) := by
    rw [murphyFactor, hwdef, ← hs v, ← hs w]
    ring
  have hd : (u - v) ^ 2 - eta q ^ 2 * u * v ≠ 0 := by rw [← hs]; exact mul_ne_zero h3 h4
  have hF' : (1 - eta q ^ 2 * u * v * (u - v)⁻¹ ^ 2) * murphyFactor r q v u =
      1 - eta q ^ 2 * u * w * (u - w)⁻¹ ^ 2 := by
    rw [hF]
    generalize eta q = t at hd ⊢
    field_simp
  have hk : w * (u - v)⁻¹ * (u - w)⁻¹ * (w * (u - w)⁻¹ + 1) -
      v * (u - v)⁻¹ ^ 2 * (w * (u - w)⁻¹ + 1) =
      -(u ^ 2 * (u ^ 2 - ((r : ℂ) ^ 2)⁻¹)⁻¹ *
        (v * (u - v)⁻¹ ^ 2 - w * (u - w)⁻¹ ^ 2)) := by
    rcases hw with hw | hw
    · rw [hw] at h5 ⊢
      have hk0 := inv_mul_cancel₀ h5
      generalize (u ^ 2 - v * w)⁻¹ = c at hk0 ⊢
      field_simp
      linear_combination (u ^ 2 * (v - w)) * hk0
    · subst hw
      have : w = 0 := by rw [← hwdef]; simp
      subst this
      simp
  have hA : murphyShift r q u * eta q * u =
      (r : ℂ)⁻¹ - eta q * u ^ 2 * (u ^ 2 - ((r : ℂ) ^ 2)⁻¹)⁻¹ := by
    rw [murphyShift, show ((q : ℂ) - (q : ℂ)⁻¹) = eta q from rfl, sub_mul, sub_mul,
      mul_assoc _ (eta q) u, div_mul_cancel₀ _ (mul_ne_zero hη h0), div_eq_mul_inv]
    ring
  have hb : w * (u - w)⁻¹ + 1 = u * (u - w)⁻¹ := by
    field_simp
    ring
  linear_combination (p + murphyShift r q u) * hF' +
    eta q * (v * (u - v)⁻¹ ^ 2 - w * (u - w)⁻¹ ^ 2) * hA +
    eta q * v * (u - v)⁻¹ ^ 2 * hx - eta q ^ 2 * hk +
    eta q ^ 2 * p * (w * (u - w)⁻¹) * hb

/-- The equation between the expectations of the resolvents of two successive Jucys–Murphy
elements. Here `S` is the inverse of `u - r⁻² y⁻¹`. -/
theorem cond_resolvent (hx : loop r q ≠ 0) (hη : eta q ≠ 0) (k : ℕ) {u : ℂ} {R R' S : B}
    (hRm : R ∈ M.level (k + 1)) (hSm : S ∈ M.level (k + 1))
    (hR : R * (u • 1 - (M.L k : B)) = 1) (hR₂ : (u • 1 - (M.L k : B)) * R = 1)
    (hR' : R' * (u • 1 - (M.L (k + 1) : B)) = 1) (hR'₂ : (u • 1 - (M.L (k + 1) : B)) * R' = 1)
    (hS : S * (u • 1 - ((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B)) = 1)
    (hS₂ : (u • 1 - ((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B)) * S = 1) :
    M.cond k R = M.cond (k + 1) R' -
      eta q • (R * ((r : ℂ) • (R * (M.L k : B)) +
        eta q • ((u • M.cond (k + 1) R' - loop r q • 1) * (R * (M.L k : B))) -
        eta q • (((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B) * S * (R * (M.L k : B))))) +
      eta q • (((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B) * S *
        ((r : ℂ)⁻¹ • S - eta q • (((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B) * S * R) +
          eta q • (M.cond k R * (((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B) * S)) -
          eta q • R + eta q • M.cond k R)) := by
  obtain ⟨g, hg⟩ : ∃ a : B, a = M.G k := ⟨_, rfl⟩
  obtain ⟨gi, hgi⟩ : ∃ a : B, a = (((M.G k)⁻¹ : Bˣ) : B) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ a : B, a = M.E k := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ a : B, a = M.L k := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ a : B, a = M.L (k + 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ a : B, a = ((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ a : B, a = M.cond k R := ⟨_, rfl⟩
  rw [← hw] at hS hS₂ ⊢
  rw [← hy] at hR hR₂ ⊢
  rw [← hy'] at hR' hR'₂
  rw [← hP]
  have hyy : Commute y y' := hy ▸ hy' ▸ M.commute_L_L_succ hη k
  have hwy' : Commute w y' :=
    hw ▸ hy' ▸ ((M.commute_L_L_succ hη k).units_inv_left.smul_left _)
  have hRy' : Commute R y' := hy' ▸ (M.commute_L hη hRm).symm
  have hSy' : Commute S y' := hy' ▸ (M.commute_L hη hSm).symm
  have hR'w : Commute w R' := commute_of_resolvent hR' hR'₂ hwy'
  have hRR' : Commute R R' := commute_of_resolvent hR' hR'₂ hRy'
  have hSw : Commute w S := commute_of_resolvent hS hS₂ (Commute.refl w)
  have hy'R' : Commute y' R' := commute_of_resolvent hR' hR'₂ (Commute.refl y')
  have hyR : y * R = u • R - 1 := by
    rw [← hR₂, sub_mul, smul_mul_assoc, one_mul, sub_sub_cancel]
  have hy'R : y' * R' = u • R' - 1 := by
    rw [← hR'₂, sub_mul, smul_mul_assoc, one_mul, sub_sub_cancel]
  have hgy : g * y = y' * g - eta q • y' + eta q • (w * e) := by
    rw [hg, hy, hy', hw, he, M.G_mul_L hη k, smul_mul_assoc, smul_smul]
  have hyg : y * g = g * y' - eta q • y' + eta q • (e * w) := by
    rw [hg, hy, hy', hw, he, M.L_mul_G hη k, mul_smul_comm, smul_smul]
  have hey' : e * y' = e * w := by rw [hw, he, hy', mul_smul_comm]; exact M.E_mul_L_succ hη k
  have hy'e : y' * e = w * e := by rw [hw, he, hy', smul_mul_assoc]; exact M.L_succ_mul_E hη k
  have hPm : P ∈ M.level k := hP ▸ M.cond_mem k R
  have hPe : P * e = e * P := by rw [he]; exact (M.commute_E_of_mem le_rfl hPm).eq
  have heRe : e * R * e = P * e := by rw [he, hP]; exact M.E_mul_mul_E hx hRm
  have heR' : e * R' = e * S := by
    have h : e * S * (u • 1 - y') = e := by
      rw [mul_assoc, (((Commute.one_right S).smul_right u).sub_right hSy').eq, ← mul_assoc,
        mul_sub, hey', ← mul_sub, mul_assoc, hS₂, mul_one]
    calc e * R' = e * S * (u • 1 - y') * R' := by rw [h]
      _ = e * S := by rw [mul_assoc, hR'₂, mul_one]
  have hR'e : R' * e = S * e := by
    have h : (u • 1 - y') * (S * e) = e := by
      rw [← mul_assoc, ← (((Commute.one_right S).smul_right u).sub_right hSy').eq, mul_assoc,
        sub_mul, hy'e, ← sub_mul, ← mul_assoc, hS, one_mul]
    calc R' * e = R' * ((u • 1 - y') * (S * e)) := by rw [h]
      _ = S * e := by rw [← mul_assoc, hR', one_mul]
  have h1 : g * R = R' * g - eta q • (R' * y' * R) + eta q • (R' * w * e * R) := by
    have h : (u • 1 - y') * (g * R) = g - eta q • (y' * R) + eta q • (w * e * R) := by
      have t : y' * g = g * y + eta q • y' - eta q • (w * e) := by rw [hgy]; abel
      rw [sub_mul, smul_mul_assoc, one_mul, ← mul_assoc, t, sub_mul, add_mul, mul_assoc g y, hyR,
        mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc]
      abel
    have h' := congrArg (fun t => R' * t) h
    simp only [← mul_assoc, hR', one_mul, mul_sub, mul_add, mul_smul_comm] at h'
    exact h'
  have h2 : R * g = g * R' - eta q • (R * y' * R') + eta q • (R * e * w * R') := by
    have h : (u • 1 - y) * (g * R') = g + eta q • (y' * R') - eta q • (e * w * R') := by
      rw [sub_mul, smul_mul_assoc, one_mul, ← mul_assoc, hyg, add_mul, sub_mul, mul_assoc g y',
        hy'R, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, ← hy'R]
      abel
    have h' := congrArg (fun t => R * t) h
    simp only [← mul_assoc, hR, one_mul, mul_sub, mul_add, mul_smul_comm] at h'
    rw [h']
    abel
  have hewR' : e * w * R' = e * (w * S) := by
    rw [mul_assoc, hR'w.eq, ← mul_assoc, heR', mul_assoc, hSw.eq]
  obtain ⟨X, hX⟩ : ∃ a : B,
      a = (r : ℂ)⁻¹ • S - eta q • (w * S * R) + eta q • (P * (w * S)) := ⟨_, rfl⟩
  have heRg : e * R * g = e * X := by
    have t1 : e * g * R' = (r : ℂ)⁻¹ • (e * S) := by
      rw [show e * g = (r : ℂ)⁻¹ • e by rw [he, hg]; exact M.E_mul_G k, smul_mul_assoc, heR']
    have t2 : e * R * y' * R' = e * (w * S * R) := by
      rw [mul_assoc e R y', hRy'.eq, ← mul_assoc, hey', mul_assoc _ R R', hRR'.eq, ← mul_assoc,
        hewR', mul_assoc]
    have t3 : e * R * e * w * R' = e * (P * (w * S)) := by
      rw [heRe, mul_assoc P, mul_assoc, hewR', ← mul_assoc, hPe, mul_assoc]
    have h' := congrArg (fun t => e * t) h2
    simp only [mul_add, mul_sub, mul_smul_comm, ← mul_assoc] at h'
    rw [h', t1, t2, t3, hX]
    simp only [mul_add, mul_sub, mul_smul_comm]
  obtain ⟨Y, hY⟩ : ∃ a : B, a = X - eta q • R + eta q • P := ⟨_, rfl⟩
  have hgie : gi = g - eta q • 1 + eta q • e := by rw [hgi, hg, he]; exact M.G_inv_eq k
  have heRgi : e * R * gi = e * Y := by
    rw [hgie, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, heRg, heRe, hPe, hY,
      mul_add, mul_sub, mul_smul_comm, mul_smul_comm]
  have hwm : w ∈ M.level (k + 1) := hw ▸ Subalgebra.smul_mem _ (M.L_mem k).2 _
  have hym : y ∈ M.level (k + 1) := hy ▸ (M.L_mem k).1
  have hPm' : P ∈ M.level (k + 1) := M.mem_level_of_le (Nat.le_succ k) hPm
  have hwSm : w * S ∈ M.level (k + 1) := mul_mem hwm hSm
  have hXm : X ∈ M.level (k + 1) := hX ▸
    add_mem (sub_mem (Subalgebra.smul_mem _ hSm _) (Subalgebra.smul_mem _ (mul_mem hwSm hRm) _))
      (Subalgebra.smul_mem _ (mul_mem hPm' hwSm) _)
  have hYm : Y ∈ M.level (k + 1) := hY ▸
    add_mem (sub_mem hXm (Subalgebra.smul_mem _ hRm _)) (Subalgebra.smul_mem _ hPm' _)
  have hwe : R' * w * e = w * S * e := by rw [← hR'w.eq, mul_assoc, hR'e, mul_assoc]
  have h1' : R' * g = g * R + eta q • (R' * y' * R) - eta q • (w * S * e * R) := by
    rw [h1, hwe]
    abel
  have h4 : R' * y' * gi = g * (R * y) + eta q • ((R' * y') * (R * y)) -
      eta q • (w * S * e * (R * y)) := by
    have t : y' * gi = g * y := by
      rw [hy', hgi, hg, hy, M.L_succ_val, Units.mul_inv_cancel_right]
    rw [mul_assoc R' y' gi, t, ← mul_assoc, h1']
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc]
  have h5 : g * R * gi = R' - eta q • (R * (R' * y' * gi)) + eta q • (w * S * e * Y) := by
    have t'' : R' * y' * R = R * (R' * y') := by
      rw [mul_assoc, ← hRy'.eq, ← mul_assoc, ← hRR'.eq, mul_assoc]
    have hgg : g * gi = 1 := by rw [hg, hgi]; exact Units.mul_inv _
    rw [h1, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, hwe, t'', mul_assoc R' g, hgg,
      mul_one, mul_assoc (w * S * e) R gi, mul_assoc R (R' * y')]
    congr 2
    rw [mul_assoc (w * S) e, ← mul_assoc e R gi, heRgi, ← mul_assoc]
  have hR'y' : R' * y' = u • R' - 1 := by rw [← hy'R'.eq, hy'R]
  have hcE : ∀ a b : B, a ∈ M.level (k + 1) → b ∈ M.level (k + 1) →
      M.cond (k + 1) (a * e * b) = a * b := fun a b ha hb => by
    rw [he, M.cond_mul_right hb, M.cond_mul_left ha, M.cond_E hx, mul_one]
  calc P = M.cond (k + 1) (g * R * gi) := by rw [hP, hg, hgi]; exact (M.cond_conj hx hRm).symm
    _ = _ := by
      rw [h5, h4, map_add, map_sub, map_smul, map_smul, hcE _ _ hwSm hYm, M.cond_mul_left hRm,
        map_sub, map_add, map_smul, map_smul, M.cond_mul_right (mul_mem hRm hym),
        M.cond_mul_right (mul_mem hRm hym), hcE _ _ hwSm (mul_mem hRm hym), hg, M.cond_G hx,
        smul_mul_assoc, one_mul, hR'y', map_sub, map_smul, M.cond_one, hY, hX]

/-- On an element on which `y` and `cond k R` act by numbers, `cond (k + 1) R'` acts by the
number given by the recursion of the generating functions. -/
theorem cond_resolvent_mul (hx : loop r q ≠ 0) (hη : eta q ≠ 0) (k : ℕ) {u : ℂ} {R R' S : B}
    (hRm : R ∈ M.level (k + 1)) (hSm : S ∈ M.level (k + 1))
    (hR : R * (u • 1 - (M.L k : B)) = 1) (hR₂ : (u • 1 - (M.L k : B)) * R = 1)
    (hR' : R' * (u • 1 - (M.L (k + 1) : B)) = 1) (hR'₂ : (u • 1 - (M.L (k + 1) : B)) * R' = 1)
    (hS : S * (u • 1 - ((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B)) = 1)
    (hS₂ : (u • 1 - ((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B)) * S = 1)
    {T : B} {v p : ℂ} (hv : (M.L k : B) * T = v • T) (hv0 : v ≠ 0)
    (hp : M.cond k R * T = p • T) (h0 : u ≠ 0) (h1 : u - v ≠ 0)
    (h2 : u - ((r : ℂ) ^ 2 * v)⁻¹ ≠ 0) (h3 : u - (q : ℂ) ^ 2 * v ≠ 0)
    (h4 : u - ((q : ℂ) ^ 2)⁻¹ * v ≠ 0) (h5 : u ^ 2 - ((r : ℂ) ^ 2)⁻¹ ≠ 0) :
    M.cond (k + 1) R' * T =
      ((p + murphyShift r q u) * murphyFactor r q v u - murphyShift r q u) • T := by
  have hwT : (((M.L k)⁻¹ : Bˣ) : B) * T = v⁻¹ • T := by
    have h := congrArg (fun t => (((M.L k)⁻¹ : Bˣ) : B) * t) hv
    simp only [Units.inv_mul_cancel_left, mul_smul_comm] at h
    rw [eq_inv_smul_iff₀ hv0]
    exact h.symm
  have hRT : R * T = (u - v)⁻¹ • T := by
    have h : (u • 1 - (M.L k : B)) * T = (u - v) • T := by
      rw [sub_mul, smul_mul_assoc, one_mul, hv, sub_smul]
    have h' := congrArg (fun t => R * t) h
    simp only [← mul_assoc, hR, one_mul, mul_smul_comm] at h'
    rw [eq_inv_smul_iff₀ h1]
    exact h'.symm
  have hST : S * T = (u - ((r : ℂ) ^ 2 * v)⁻¹)⁻¹ • T := by
    have h : (u • 1 - ((r : ℂ) ^ 2)⁻¹ • (((M.L k)⁻¹ : Bˣ) : B)) * T =
        (u - ((r : ℂ) ^ 2 * v)⁻¹) • T := by
      rw [sub_mul, smul_mul_assoc u, one_mul, smul_mul_assoc, hwT, smul_smul, ← mul_inv, sub_smul]
    have h' := congrArg (fun t => S * t) h
    simp only [← mul_assoc, hS, one_mul, mul_smul_comm] at h'
    rw [eq_inv_smul_iff₀ h2]
    exact h'.symm
  have hWy : Commute (M.L k : B) (M.cond (k + 1) R') := by
    show _ * _ = _ * _
    rw [← M.cond_mul_left (M.L_mem k).1, ← M.cond_mul_right (M.L_mem k).1,
      (commute_of_resolvent hR' hR'₂ (M.commute_L_L_succ hη k)).eq]
  have hWR : Commute (M.cond (k + 1) R') R := commute_of_resolvent hR hR₂ hWy.symm
  have hRW : R * (M.cond (k + 1) R' * T) = (u - v)⁻¹ • (M.cond (k + 1) R' * T) := by
    rw [← mul_assoc, ← hWR.eq, mul_assoc, hRT, mul_smul_comm]
  have h := congrArg (fun t => t * T) (M.cond_resolvent hx hη k hRm hSm hR hR₂ hR' hR'₂ hS hS₂)
  rw [← smul_right_injective B (resolvent_factor_ne_zero h1 h3 h4) |>.eq_iff, smul_smul,
    scalar_recursion hη h0 h1 h2 h3 h4 h5]
  generalize eta q = t at h ⊢
  generalize loop r q = x at h ⊢
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, mul_add, mul_sub, mul_smul_comm,
    one_mul, hv, hp, hRT, hST, hRW, hwT, smul_add, smul_sub, smul_smul] at h
  linear_combination (norm := module) -h

end MarkovModel

end BMW
