import Canon.Lemmas.BMW.MarkovModel.Graph
import Canon.Lemmas.BMW.MarkovModel.Residues

/-!
# Quantum dimensions in shifted rows

For shifted rows `L i` and a root factor `h`, the Weyl product
`∏ h (L i) * ∏_{i < j} (cos θ L j - cos θ L i)` changes by `BMW.Residues.weylRatio` when one row is
moved by two.  The sum of these ratios is the leading coefficient of the partial fraction
decomposition, and the product of the row factors changes along such a move by the factor
`BMW.murphyFactor` of the recursion of the generating functions.

## Main definitions

* `BMW.Residues.weylProd θ h L`: the Weyl product.

## Main results

* `BMW.Residues.weylProd_update`, `BMW.Residues.weylProd_pos`.
* `BMW.Residues.sum_weylRatio`: the leading coefficient of the decomposition.
* `BMW.Residues.rowsProd_update`: the recursion along a move of one row.
-/

open Filter Topology Finset Complex

namespace BMW

namespace Residues

variable {k : ℕ} (θ : ℝ) (h : ℝ → ℝ)

/-- The Weyl product of the shifted rows `L`. -/
noncomputable def weylProd (L : Fin k → ℝ) : ℝ :=
  (∏ i, h (L i)) * ∏ p ∈ (univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
    (Real.cos (θ * L p.2) - Real.cos (θ * L p.1))

/-- The product over the pairs of rows, split at a row. -/
theorem prod_pairs_split (c : Fin k → ℝ) (i : Fin k) :
    ∏ p ∈ (univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2), (c p.2 - c p.1) =
      (∏ p ∈ (univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i),
          (c p.2 - c p.1)) *
        ∏ j ∈ univ.erase i, (if i < j then -1 else 1) * (c i - c j) := by
  have hsplit : (univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2) =
      (univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i) ∪
        (univ.erase i).image fun j => if i < j then (i, j) else (j, i) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_erase, and_true]
    constructor
    · intro hab
      by_cases ha : a = i
      · subst ha
        exact Or.inr ⟨b, hab.ne', if_pos hab⟩
      by_cases hb : b = i
      · subst hb
        exact Or.inr ⟨a, ha, if_neg hab.le.not_gt⟩
      exact Or.inl ⟨hab, ha, hb⟩
    · rintro (⟨hab, -, -⟩ | ⟨j, hj, hp⟩)
      · exact hab
      · by_cases hij : i < j
        · rw [if_pos hij, Prod.mk.injEq] at hp
          exact hp.1 ▸ hp.2 ▸ hij
        · rw [if_neg hij, Prod.mk.injEq] at hp
          exact hp.1 ▸ hp.2 ▸ lt_of_le_of_ne (not_lt.1 hij) hj
  have hinj : Set.InjOn (fun j => if i < j then (i, j) else (j, i)) (univ.erase i : Finset _) := by
    intro a ha b hb e
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at ha hb
    by_cases h1 : i < a <;> by_cases h2 : i < b <;>
      simp only [h1, h2, if_true, if_false, Prod.mk.injEq] at e
    · exact e.2
    · exact absurd e.1.symm hb
    · exact absurd e.1 ha
    · exact e.1
  rw [hsplit, prod_union, prod_image hinj]
  · congr 1
    refine prod_congr rfl fun j hj => ?_
    by_cases hij : i < j <;> simp [hij]
  · rw [disjoint_left]
    intro p hp hp'
    obtain ⟨j, -, rfl⟩ := mem_image.1 hp'
    have := (mem_filter.1 hp).2
    by_cases hij : i < j <;> simp [hij] at this

/-- The Weyl product after a move of the row `i`, for distinct cosines: it is multiplied by the
ratio, for a root factor with `h (ε x) = ε h x`. -/
theorem weylProd_update (L : Fin k → ℝ) (i : Fin k) (y x : ℝ)
    (hc : ∀ j, j ≠ i → Real.cos (θ * L i) ≠ Real.cos (θ * L j))
    (hh : h y / h (L i) = h (x + 2) / h x) (hcos : Real.cos (θ * y) = Real.cos (θ * (x + 2)))
    (hi : h (L i) ≠ 0) :
    weylProd θ h (Function.update L i y) = weylProd θ h L * weylRatio θ h L i x := by
  have hsame : ∀ j, j ≠ i → Function.update L i y j = L j := fun j hj => Function.update_of_ne hj ..
  rw [weylProd, weylProd, prod_pairs_split (fun j => Real.cos (θ * Function.update L i y j)) i,
    prod_pairs_split (fun j => Real.cos (θ * L j)) i, weylRatio, ← hh,
    ← mul_prod_erase univ (fun j => h (Function.update L i y j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => h (L j)) (mem_univ i), Function.update_self,
    prod_congr rfl fun j hj => by rw [hsame j (ne_of_mem_erase hj)],
    prod_congr (s₂ := univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i) rfl
      fun p hp => by
        rw [hsame _ (mem_filter.1 hp).2.2.1, hsame _ (mem_filter.1 hp).2.2.2],
    prod_congr (s₂ := univ.erase i)
      (f := fun j => (if i < j then (-1 : ℝ) else 1) *
        (Real.cos (θ * y) - Real.cos (θ * Function.update L i y j))) rfl
      fun j hj => by rw [hsame j (ne_of_mem_erase hj)],
    prod_mul_distrib, prod_mul_distrib, hcos, prod_div_distrib]
  have hne : ∏ j ∈ univ.erase i, (Real.cos (θ * L i) - Real.cos (θ * L j)) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hc j (ne_of_mem_erase hj))
  field_simp

/-- The Weyl product is positive for strictly decreasing rows inside a half period with positive
root factors. -/
theorem weylProd_pos {L : Fin k → ℝ} (hh : ∀ i, 0 < h (L i))
    (hL : ∀ i j, i < j → Real.cos (θ * L i) < Real.cos (θ * L j)) : 0 < weylProd θ h L :=
  mul_pos (prod_pos fun i _ => hh i)
    (prod_pos fun _ hp => sub_pos.2 (hL _ _ (mem_filter.1 hp).2))

variable {θ h} {β γ κ : ℂ}

/-- **The leading coefficient**: the residues of the decomposition sum to `1`. -/
theorem sum_weylRatio (hθ : θ ≠ 0) (hcont : Continuous h) {L : Fin k → ℝ}
    (hc : ∀ i j, i ≠ j → Real.cos (θ * L i) ≠ Real.cos (θ * L j))
    (hN : ∀ x : ℝ, phase θ x ^ 2 ≠ 1 → h x ≠ 0 →
      (phase θ x ^ 2 + β * phase θ x + γ) * (1 - phase θ (-2)) / (phase θ x ^ 2 - 1) =
        κ * ((h (x + 2) / h x : ℝ) : ℂ))
    (hh : ∀ i, h (L i) ≠ 0 ∧ h (-L i) ≠ 0) :
    κ * phase θ (-2) ^ (k - 1) *
          ∑ i, ((weylRatio θ h L i (L i) : ℂ) + (weylRatio θ h L i (-L i) : ℂ)) +
        -γ / phase θ (-2) * phase θ (-2) ^ (2 * k) +
        (phase θ (-2) + β * phase θ (-1) + γ) / (2 * phase θ (-2)) * phase θ (-2) ^ k +
        (phase θ (-2) - β * phase θ (-1) + γ) / (2 * phase θ (-2)) * phase θ (-2) ^ k = 1 := by
  set p := phase θ (-2) with hp
  set s := phase θ (-1) with hs
  let F : ℂ → ℂ := fun w => (1 + β * w + γ * w ^ 2) / (1 - p * w ^ 2) *
    ∏ i, ((1 - phase θ (L i - 2) * w) * (1 - phase θ (-L i - 2) * w) /
      ((1 - phase θ (L i) * w) * (1 - phase θ (-L i) * w)))
  let G : ℂ → ℂ := fun w => κ * p ^ (k - 1) *
      ∑ i, ((weylRatio θ h L i (L i) : ℂ) / (1 - phase θ (L i) * w) +
        (weylRatio θ h L i (-L i) : ℂ) / (1 - phase θ (-L i) * w)) +
    (-γ / p * p ^ (2 * k)) +
    (p + β * s + γ) / (2 * p) * p ^ k / (1 - s * w) +
    (p - β * s + γ) / (2 * p) * p ^ k / (1 + s * w)
  have hF : ContinuousAt F 0 := by
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))
      (tendsto_finsetProd _ fun i _ => ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))
  have hG : ContinuousAt G 0 := by
    refine ((((continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
      ((ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)).add
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))))).add continuousAt_const).add
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))).add
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)))
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F w = G w := by
    have hbad : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ a : (Fin k × Bool) ⊕ Fin 3, w * node θ L a ≠ 1 :=
      eventually_all.2 fun a => by
        have hc : Continuous fun w : ℂ => w * node θ L a := by fun_prop
        exact (hc.tendsto' 0 0 (zero_mul _)).eventually_ne zero_ne_one
    filter_upwards [hbad.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
    replace hw0 : w ≠ 0 := hw0
    have hy : ∀ a, w⁻¹ ≠ node θ L a := fun a e => hw a (by rw [← e, mul_inv_cancel₀ hw0])
    have := congrArg (fun t => w⁻¹ * t) (partial_fraction hθ hcont hc hN hh hy)
    simp only [← hp, ← hs] at this
    have key : ∀ a c : ℂ, w⁻¹ * (a / (w⁻¹ - c)) = a / (1 - c * w) := fun a c => by
      rw [show w⁻¹ - c = w⁻¹ * (1 - c * w) by rw [mul_sub, mul_one]; field_simp, ← mul_div_assoc,
        mul_div_mul_left _ _ (inv_ne_zero hw0)]
    convert this using 1
    · simp only [F, rowsProd, rowFactor]
      have hprod : ∀ i, ((1 - phase θ (L i - 2) * w) * (1 - phase θ (-L i - 2) * w) /
          ((1 - phase θ (L i) * w) * (1 - phase θ (-L i) * w))) =
          (w⁻¹ - phase θ (L i - 2)) * (w⁻¹ - phase θ (-L i - 2)) /
            ((w⁻¹ - phase θ (L i)) * (w⁻¹ - phase θ (-L i))) := fun i => by
        field_simp
      rw [prod_congr rfl fun i _ => hprod i, ← mul_assoc]
      congr 1
      field_simp
    · simp only [G, mul_add, key, mul_sum, ← mul_assoc]
      congr 1
      · congr 1
        · congr 1
          · refine sum_congr rfl fun i _ => ?_
            rw [← key (weylRatio θ h L i (L i) : ℂ), ← key (weylRatio θ h L i (-L i) : ℂ)]
            ring
          · field_simp
      · rw [show 1 + s * w = 1 - -s * w by ring, ← key, sub_neg_eq_add]
  have := tendsto_nhds_unique ((hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    (hG.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [F, G] using this.symm

/-- The factor of a row is even in its length. -/
theorem rowFactor_neg (L : ℝ) (y : ℂ) : rowFactor θ (-L) y = rowFactor θ L y := by
  rw [rowFactor, rowFactor, neg_neg]
  ring

/-- **The recursion along a move of one row**: if `u = v y` with `r² v² = q²` and
`exp (-2 i θ) = q⁻²`, raising `L` by two multiplies its row factor by the factor of the recursion
at the eigenvalue `v exp (i θ L)`. -/
theorem rowFactor_add_two (r q : ℂˣ) {v : ℂ} (hv : (r : ℂ) ^ 2 * v ^ 2 = (q : ℂ) ^ 2)
    (hp : phase θ (-2) = ((q : ℂ) ^ 2)⁻¹) (L : ℝ) {y : ℂ}
    (hy : ∀ e ∈ ({0, 2, -2} : Finset ℝ), y ≠ phase θ (L + e) ∧ y ≠ phase θ (-L + e)) :
    rowFactor θ (L + 2) y =
      rowFactor θ L y * murphyFactor r q (v * phase θ L) (v * y) := by
  have hv0 : v ≠ 0 := fun h0 => pow_ne_zero 2 q.ne_zero (by rw [← hv, h0]; ring)
  have hr : ((r : ℂ) ^ 2)⁻¹ = v ^ 2 * ((q : ℂ) ^ 2)⁻¹ := by
    rw [← hv]
    field_simp
  have h2 : phase θ 2 = (q : ℂ) ^ 2 := by
    rw [← inv_inj, ← hp, phase_neg]
  obtain ⟨a1, a2⟩ := hy 0 (by simp)
  obtain ⟨b1, -⟩ := hy 2 (by simp)
  obtain ⟨c1, c2⟩ := hy (-2) (by simp)
  rw [phase_add] at b1 c1 c2
  rw [add_zero] at a1 a2
  rw [rowFactor, rowFactor, murphyFactor, add_sub_cancel_right, show -(L + 2) - 2 = -L + -2 + -2
    by ring, sub_eq_add_neg L, show -L - 2 = -L + -2 by ring, show -(L + 2) = -L + -2 by ring,
    phase_add θ (-L + -2), phase_add θ L 2, phase_add θ L (-2), phase_add θ (-L),
    phase_neg θ L, hp, h2, show ((r : ℂ) ^ 2 * (v * phase θ L))⁻¹ =
      v * ((q : ℂ) ^ 2)⁻¹ * (phase θ L)⁻¹ by
        rw [mul_inv, mul_inv, hr, sq v]; field_simp]
  rw [hp, phase_neg] at c2
  rw [phase_neg] at a2
  rw [h2] at b1
  rw [hp] at c1
  have e1 := sub_ne_zero.2 a1
  have e2 := sub_ne_zero.2 a2
  have e3 := sub_ne_zero.2 b1
  have e4 := sub_ne_zero.2 c1
  have e5 := sub_ne_zero.2 c2
  have hq : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  set t := phase θ L with ht
  set Q := (q : ℂ) ^ 2 with hQ
  have hden : ((v * y - v * Q⁻¹ * t⁻¹) ^ 2 * (v * y - Q * (v * t)) * (v * y - Q⁻¹ * (v * t))) =
      v ^ 4 * ((y - t⁻¹ * Q⁻¹) ^ 2 * (y - t * Q) * (y - t * Q⁻¹)) := by ring
  have hnum : ((v * y - v * t) ^ 2 * (v * y - Q * (v * Q⁻¹ * t⁻¹)) *
      (v * y - Q⁻¹ * (v * Q⁻¹ * t⁻¹))) =
      v ^ 4 * ((y - t) ^ 2 * (y - t⁻¹) * (y - t⁻¹ * Q⁻¹ * Q⁻¹)) := by
    linear_combination (-(v * y - v * t) ^ 2 * (v * t⁻¹) * (v * y - Q⁻¹ * (v * Q⁻¹ * t⁻¹))) *
      mul_inv_cancel₀ hq
  rw [hden, hnum, mul_div_mul_left _ _ (pow_ne_zero 4 hv0), div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero e3 e5)
      (mul_ne_zero (mul_ne_zero e1 e2) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 e5) e3) e4))]
  ring

/-- The product of the row factors along a move of one row by two. -/
theorem rowsProd_update (r q : ℂˣ) {v : ℂ} (hv : (r : ℂ) ^ 2 * v ^ 2 = (q : ℂ) ^ 2)
    (hp : phase θ (-2) = ((q : ℂ) ^ 2)⁻¹) (L : Fin k → ℝ) (i : Fin k) {x z : ℝ}
    (hx : x = L i ∧ z = x + 2 ∨ x = -L i ∧ z = -(x + 2)) {y : ℂ}
    (hy : ∀ e ∈ ({0, 2, -2} : Finset ℝ), y ≠ phase θ (x + e) ∧ y ≠ phase θ (-x + e)) :
    rowsProd θ (Function.update L i z) y =
      rowsProd θ L y * murphyFactor r q (v * phase θ x) (v * y) := by
  have h1 : rowFactor θ z y = rowFactor θ (L i) y * murphyFactor r q (v * phase θ x) (v * y) := by
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rowFactor_add_two r q hv hp _ hy
    · rw [rowFactor_neg, rowFactor_add_two r q hv hp _ hy, rowFactor_neg]
  rw [rowsProd, rowsProd, ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => rowFactor θ (L j) y) (mem_univ i), Function.update_self, h1,
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  ring

/-- The eigenvalue `v y` avoids the finitely many poles for all but finitely many `u`. -/
theorem eventually_div_ne (v : ℂ) (hv : v ≠ 0) (S : Finset ℂ) :
    ∀ᶠ u : ℂ in cofinite, ∀ c ∈ S, u / v ≠ c := by
  rw [eventually_cofinite]
  refine (S.image fun c => c * v).finite_toSet.subset fun u hu => ?_
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hu
  obtain ⟨c, hc, rfl⟩ := hu
  exact mem_coe.2 (mem_image.2 ⟨_, hc, div_mul_cancel₀ u hv⟩)

/-- The shift of the recursion in the variable `y = u / v`. -/
theorem murphyShift_mul (r q : ℂˣ) {v : ℂ} (hv : (r : ℂ) ^ 2 * v ^ 2 = (q : ℂ) ^ 2) (y : ℂ) :
    v * murphyShift r q (v * y) =
      (r : ℂ)⁻¹ / (((q : ℂ) - (q : ℂ)⁻¹) * y) - y / (y ^ 2 - ((q : ℂ) ^ 2)⁻¹) := by
  have hv0 : v ≠ 0 := fun h0 => pow_ne_zero 2 q.ne_zero (by rw [← hv, h0]; ring)
  have hr : ((r : ℂ) ^ 2)⁻¹ = v ^ 2 * ((q : ℂ) ^ 2)⁻¹ := by
    rw [← hv]
    field_simp
  rw [murphyShift, hr, show (v * y) ^ 2 - v ^ 2 * ((q : ℂ) ^ 2)⁻¹ =
    v * (v * (y ^ 2 - ((q : ℂ) ^ 2)⁻¹)) by ring, mul_div_mul_left _ _ hv0, mul_sub,
    ← mul_div_assoc, ← mul_div_assoc, mul_left_comm, mul_div_mul_left _ _ hv0,
    mul_div_mul_left _ _ hv0]

/-- Two equal fractions with opposite poles combine. -/
theorem half_add_half {y s p : ℂ} (hs : s ^ 2 = p) (h1 : y ≠ s) (h2 : y ≠ -s) :
    (-1 / 2) / (y - s) + (-1 / 2) / (y + s) = -(y / (y ^ 2 - p)) := by
  have h3 : y - s ≠ 0 := sub_ne_zero.2 h1
  have h4 : y + s ≠ 0 := fun e => h2 (eq_neg_of_add_eq_zero_left e)
  rw [← hs, sq_sub_sq, div_add_div _ _ h3 h4]
  field_simp
  ring

end Residues

end BMW
