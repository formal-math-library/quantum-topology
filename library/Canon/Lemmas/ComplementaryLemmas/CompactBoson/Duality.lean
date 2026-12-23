import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Covariance

/-!
# Duality of the free boson on a circle

The radii `R` and `2 / R` have the same correlators, with momentum and winding exchanged and signs:
the left momentum of each field stays as it is and the right one changes its sign.
-/

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.CompactBoson

variable {R : ℝ} {l : List (Label × ℂ)}

/-- The sign of a field under the duality. The antiholomorphic current changes its sign. -/
def dualSign (f : Label) : ℂ := f.elim (-1) fun n => (-1) ^ (n.1 * n.2)

theorem charge_swap (f : Label) : charge (f.map Prod.swap) = (charge f).swap := by
  cases f <;> rfl

/-- The left momentum of the dual field is the same and the right one changes its sign. -/
theorem momenta_swap (hR : R ≠ 0) (f : Label) :
    momenta (2 / R) (f.map Prod.swap) = ((momenta R f).1, -(momenta R f).2) := by
  rw [momenta, charge_swap, momenta]
  ext <;> simp only [FreeBoson.momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_swap,
    Prod.snd_swap] <;> field_simp <;> ring

theorem neg_one_zpow_mul_self (k : ℤ) : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]

/-- The factors of the vertex operators. -/
theorem pairFactor_swap (hR : R ≠ 0) (q r : Label × ℂ) :
    pairFactor (2 / R) (q.1.map Prod.swap, q.2) (r.1.map Prod.swap, r.2) = pairFactor R q r *
      ((-1) ^ ((charge q.1).1 * (charge r.1).2) * (-1) ^ ((charge r.1).1 * (charge q.1).2)) := by
  simp only [pairFactor, momenta_swap hR, charge_swap, Prod.fst_swap, Prod.snd_swap, neg_mul_neg]
  have h : ∀ a b c d : ℂ, a * (b * c) * (c * d) = a * (b * d) * (c * c) := fun a b c d => by ring
  rw [h, neg_one_zpow_mul_self, mul_one, mul_comm (charge r.1).1, add_comm ((charge q.1).2 * _)]

/-- The part of the currents. -/
theorem currentPart_swap {p p' : Label → ℝ} {ε : ℝ} (hε : ε ^ 2 = 1)
    (h : ∀ f : Label, p' (f.map Prod.swap) = ε * p f) :
    currentPart p' (l.map fun q => (q.1.map Prod.swap, q.2)) =
      (∏ _a ∈ marginalPoints l, (ε : ℂ)) * currentPart p l := by
  have h1 : marginalPoints (l.map fun q => (q.1.map Prod.swap, q.2)) = marginalPoints l := by
    ext z
    simp [mem_marginalPoints]
  have h2 : ∀ z, current p' (l.map fun q => (q.1.map Prod.swap, q.2)) z = ε * current p l z :=
    fun z => by
      rw [current, current, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
      simp [h, mul_div_assoc]
  rw [currentPart, h1, currentPart]
  have h3 := wick_of_eq_mul (G := propagator) (G' := propagator) (P := current p l)
    (P' := current p' (l.map fun q => (q.1.map Prod.swap, q.2))) (f := id) (c := fun _ => (ε : ℂ))
    (X := marginalPoints l) propagator_comm propagator_comm Function.injective_id.injOn
    (fun a _ => h2 a) fun a _ b _ _ => by
      rw [← sq, ← Complex.ofReal_pow, hε, Complex.ofReal_one, one_mul]
      rfl
  rwa [Finset.image_id] at h3

theorem prod_neg_one_zpow (k : ℤ) (l : List (Label × ℂ)) :
    (l.map fun q => (-1 : ℂ) ^ (k * (charge q.1).2)).prod =
      (-1) ^ (k * (l.map fun q => (charge q.1).2).sum) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, mul_add,
      zpow_add₀ (neg_ne_zero.2 one_ne_zero)]

/-- The product of the factors of the vertex operators. -/
theorem pairProd_swap (hR : R ≠ 0) (hs : (l.map fun q => charge q.1).sum = 0) :
    pairProd (pairFactor (2 / R)) (l.map fun q => (q.1.map Prod.swap, q.2)) =
      (l.map fun q => (-1 : ℂ) ^ ((charge q.1).1 * (charge q.1).2)).prod *
        pairProd (pairFactor R) l := by
  have h1 := pairProd_mul (pairFactor R)
    (fun q r : Label × ℂ => (-1 : ℂ) ^ ((charge q.1).1 * (charge r.1).2)) l
  have h2 : (l.map fun q => (l.map fun r =>
      (-1 : ℂ) ^ ((charge q.1).1 * (charge r.1).2)).prod).prod = 1 :=
    List.prod_eq_one fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      rw [prod_neg_one_zpow, show (l.map fun q => (charge q.1).2).sum = 0 from
        sum_map_charge (AddMonoidHom.snd ℤ ℤ) hs, mul_zero, zpow_zero]
  have h3 : (l.map fun q => (-1 : ℂ) ^ ((charge q.1).1 * (charge q.1).2)).prod *
      (l.map fun q => (-1 : ℂ) ^ ((charge q.1).1 * (charge q.1).2)).prod = 1 := by
    rw [← List.prod_map_mul]
    exact List.prod_eq_one fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact neg_one_zpow_mul_self _
  rw [h2, mul_one] at h1
  rw [pairProd_map, pairProd_congr fun q _ r _ => pairFactor_swap hR q r, ← h1, mul_left_comm, h3,
    mul_one]

/-- **Duality.** The correlators at the radius `2 / R` are those at `R` with momentum and winding
exchanged, up to signs of the fields. -/
theorem correlator_swap (hR : R ≠ 0) (hl : l.Pairwise fun q r => q.2 ≠ r.2) :
    correlator (2 / R) (l.map fun q => (q.1.map Prod.swap, q.2)) =
      (l.map fun q => dualSign q.1).prod * correlator R l := by
  have h1 : ((l.map fun q => (q.1.map Prod.swap, q.2)).map fun q => charge q.1).sum =
      (l.map fun q => charge q.1).sum.swap := by
    have h2 := map_list_sum (AddEquiv.prodComm (M := ℤ) (N := ℤ)) (l.map fun q => charge q.1)
    rw [List.map_map] at h2
    rw [List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun q _ => ?_)) h2.symm
    exact charge_swap q.1
  by_cases hs : (l.map fun q => charge q.1).sum = 0
  · have h2 := currentPart_swap (l := l) (p := fun f => (momenta R f).1)
      (p' := fun f => (momenta (2 / R) f).1) (ε := 1) (by norm_num)
      fun f => by rw [momenta_swap hR, one_mul]
    have h3 := currentPart_swap (l := l) (p := fun f => (momenta R f).2)
      (p' := fun f => (momenta (2 / R) f).2) (ε := -1) (by norm_num)
      fun f => by rw [momenta_swap hR, neg_one_mul]
    have h4 : (l.map fun q => dualSign q.1).prod = (∏ _a ∈ marginalPoints l, (-1)) *
        (l.map fun q => (-1 : ℂ) ^ ((charge q.1).1 * (charge q.1).2)).prod := by
      rw [← prod_marginalPoints hl, ← List.prod_map_mul]
      refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
      rcases q with ⟨_ | n, z⟩ <;> simp [dualSign, charge]
    rw [correlator, if_pos (by rw [h1, hs, Prod.swap_zero]), correlator, if_pos hs, h2, h3,
      pairProd_swap hR hs, h4]
    simp
    ring
  · rw [correlator, if_neg (fun h => hs (Prod.swap_injective (by rw [← h1, h, Prod.swap_zero]))),
      correlator, if_neg hs, mul_zero]

end ComplementaryLemmas.CompactBoson
