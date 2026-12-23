/-
The equivariant parameter in the integrals over the fixed maps of the torus-knot branes.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Degree
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.MarkedGraphs
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.FixedIntegral

/-!
# The equivariant parameter

If the weights of the circle and the restrictions of the classes are multiplied by a number `v ≠ 0`,
an integral over the fixed maps is multiplied by a power of `v`, one factor for each cotangent line
class in it.  So the value at the parameter `1` determines the others.

## Main results

* `FurtherNotions.TorusKnotBrane.discClass_eq_div`: a disc.
* `FurtherNotions.TorusKnotBrane.markedWeight_mul`: a graph.
* `FurtherNotions.TorusKnotBrane.fixedIntegral_mul`: the integral over the fixed maps.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane FurtherTheory.TorusKnotBrane

namespace FurtherNotions.TorusKnotBrane

variable {K : Type*} [Field K] [Algebra ℚ K] {v : K}

/-- The integral of three dual Hodge classes with all weights multiplied by `v`. -/
theorem hodgeIntegral_prod_dual_mul (v : K) (g : ℕ) (d : Multiset ℕ) (w : Fin 3 → K) :
    hodgeIntegral g d (∏ i, dualHodgePolynomial g (v * w i)) =
      v ^ ((d.sum : ℤ) + 3 - d.card) * hodgeIntegral g d (∏ i, dualHodgePolynomial g (w i)) := by
  simp only [dualHodgePolynomial, prod_univ_sum, hodgeIntegral_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [prod_mul_distrib, prod_mul_distrib, ← map_prod, ← map_prod, hodgeIntegral_C_mul,
    hodgeIntegral_C_mul]
  by_cases h : d.sum + ∑ i, p i + 3 = 3 * g + d.card
  · have hp' : ∀ i, p i ≤ g := fun i => by
      simpa [Nat.lt_succ_iff] using Fintype.mem_piFinset.1 hp i
    have h1 : ((d.sum : ℤ) + 3 - d.card) = ((∑ i, (g - p i) : ℕ) : ℤ) := by
      rw [Fin.sum_univ_three] at h ⊢
      have := hp' 0
      have := hp' 1
      have := hp' 2
      omega
    rw [h1, zpow_natCast, ← prod_pow_eq_pow_sum, ← mul_assoc, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => by rw [mul_pow]; ring
  · have h0 : hodgeIntegral g d (∏ i, MvPolynomial.X (p i) : MvPolynomial ℕ K) = 0 :=
      hodgeIntegral_eq_zero g d (.prod _ _ _ fun i _ =>
        MvPolynomial.isWeightedHomogeneous_X K (id : ℕ → ℕ) (p i)) h
    rw [h0, mul_zero, mul_zero, mul_zero]

omit [Algebra ℚ K] in
/-- The flags of a vertex with all weights multiplied by `v`. -/
theorem prod_mul_inv_pow (v : K) {m : ℕ} (z : Fin m → K) (k : Fin m → ℕ) (r : ℕ) :
    ∏ j, (v * z j)⁻¹ ^ (k j + r) = v ^ (-(∑ j, (k j : ℤ) + m * r)) * ∏ j, (z j)⁻¹ ^ (k j + r) := by
  have h : ∏ j, v⁻¹ ^ (k j + r) = v ^ (-(∑ j, (k j : ℤ) + m * r)) := by
    rw [prod_pow_eq_pow_sum, sum_add_distrib, inv_pow, ← zpow_natCast, ← zpow_neg]
    simp
  rw [← h, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [mul_inv, mul_pow]

/-- **A vertex** with all weights multiplied by `v`. -/
theorem markedVertexContribution_mul (hv : v ≠ 0) (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K)
    (a : Multiset ℕ) : markedVertexContribution g (fun i => v * w i) (fun j => v * z j) a =
      v ^ ((m : ℤ) + a.sum - a.card) * markedVertexContribution g w z a := by
  have hw : (∏ i, v * w i) ^ ((m : ℤ) - 1) = v ^ (3 * ((m : ℤ) - 1)) * (∏ i, w i) ^ ((m : ℤ) - 1) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_zpow, zpow_mul, zpow_ofNat]
  have hk {N : ℕ} (k : Fin m → Fin N) (r : ℕ) : (∏ j, (v * z j)⁻¹ ^ ((k j : ℕ) + r)) *
      hodgeIntegral g ((univ.val.map fun j => (k j : ℕ)) + a)
        (∏ i, dualHodgePolynomial g (v * w i)) = v ^ (a.sum + 3 - m * (r + 1) - a.card : ℤ) *
      ((∏ j, (z j)⁻¹ ^ ((k j : ℕ) + r)) * hodgeIntegral g ((univ.val.map fun j => (k j : ℕ)) + a)
        (∏ i, dualHodgePolynomial g (w i))) := by
    rw [prod_mul_inv_pow, hodgeIntegral_prod_dual_mul, mul_mul_mul_comm, ← zpow_add₀ hv]
    congr 2
    rw [Multiset.sum_add, Multiset.card_add, Multiset.card_map, card_val, card_univ,
      Fintype.card_fin, show (univ.val.map fun j => (k j : ℕ)).sum = ∑ j, (k j : ℕ) from rfl]
    push_cast
    ring
  unfold markedVertexContribution
  split_ifs with h0 h1
  · subst h0
    unfold vertexContribution
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      simp
    · obtain ⟨rfl, rfl⟩ := h2
      simp only [prod_mul_distrib, mul_pow, mul_inv, Nat.cast_one, one_div, ← mul_sum, prod_const,
        card_univ, Fintype.card_fin, Multiset.sum_zero, Multiset.card_zero, Nat.cast_zero, add_zero,
        sub_zero, zpow_natCast]
      field_simp
    · have h3 (u : K) (k : ℕ) : ((1 : ℕ) : K) ^ k / u ^ (k + 2) = u⁻¹ ^ (k + 2) := by simp
      simp only [h3, add_zero] at hk ⊢
      simp only [hk, ← mul_sum, hw]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← zpow_natCast,
        mul_mul_mul_comm (v ^ (3 * ((m : ℤ) - 1))), ← zpow_add₀ hv, mul_mul_mul_comm,
        ← zpow_add₀ hv]
      congr 2
      push_cast [Multiset.sum_zero, Multiset.card_zero]
      ring
  · obtain ⟨rfl, rfl, h⟩ := h1
    have h2 : ((1 : ℕ) : ℤ) + a.sum - a.card = a.sum := by omega
    rw [h2, zpow_natCast, Fin.prod_univ_one, Fin.prod_univ_one, ← mul_neg, mul_pow]
  · simp only [hk, ← mul_sum, hw]
    rw [mul_mul_mul_comm, ← zpow_add₀ hv]
    congr 2
    push_cast
    ring

omit [Algebra ℚ K] in
/-- **An edge** with all weights multiplied by `v`. -/
theorem edgeContribution_mul (hv : v ≠ 0) (t a₁ a₂ : K) {d : ℕ} (hd : 0 < d) :
    edgeContribution (v * t) (v * a₁) (v * a₂) (-1) (-1) d =
      v ^ (-2 : ℤ) * edgeContribution t a₁ a₂ (-1) (-1) d := by
  have h (a : K) : lineBundleFactor (v * t) (v * a) (-1) d =
      v ^ (d - 1) * lineBundleFactor t a (-1) d := by
    have h1 : ¬(0 : ℤ) ≤ -1 := by decide
    have h2 : (-(-1 : ℤ)).toNat * d - 1 = d - 1 := by simp
    rw [lineBundleFactor, lineBundleFactor, if_neg h1, if_neg h1, h2,
      show v ^ (d - 1) = ∏ _j ∈ Icc 1 (d - 1), v by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [edgeContribution, edgeContribution, h, h, mul_pow, Nat.add_sub_cancel]
  field_simp
  ring

variable {g d n a b e : ℕ}

/-- **A graph** with all weights multiplied by `v`. -/
theorem weight_mul (hv : v ≠ 0) (w : Fin 2 → Fin 3 → K) (z : Fin n → K) (Γ : FixedGraph g d n a b e)
    (c : Fin a ⊕ Fin b → Multiset ℕ) : Γ.weight (fun α i => v * w α i) (fun j => v * z j) c =
      v ^ ((n : ℤ) + ∑ u, ((c u).sum - (c u).card : ℤ)) * Γ.weight w z c := by
  have hf (α : Fin 2) (h : ℕ) {ι : Type} [Fintype ι] {x y : ι → K} (hy : ∀ i, y i = v * x i)
      (c : Multiset ℕ) : flagVertex (fun α i => v * w α i) α h y c =
        v ^ ((Fintype.card ι : ℤ) + c.sum - c.card) * flagVertex w α h x c := by
    obtain rfl : y = fun i => v * x i := funext hy
    exact markedVertexContribution_mul hv h (w α) _ c
  have hu (u : Fin a ⊕ Fin b) : vertexFactor (fun α i => v * w α i) (fun j => v * z j) Γ u (c u) =
      v ^ ((valence Γ u : ℤ) + ((c u).sum - (c u).card)) * vertexFactor w z Γ u (c u) := by
    rw [← add_sub_assoc]
    rcases u with u | u
    · refine (hf 0 _ (x := Sum.elim (fun j : {j // Γ.leg j = u} => z j)
        fun i : {i // (Γ.ends i).1 = u} => w 0 0 / (Γ.degree i : ℕ)) (fun i => ?_) _).trans ?_
      · rcases i with i | i
        exacts [rfl, mul_div_assoc _ _ _]
      · simp [valence, vertexFactor, Fintype.card_subtype]
    · refine (hf 1 _ (x := fun i : {i // (Γ.ends i).2 = u} => w 1 0 / (Γ.degree i : ℕ))
        (fun i => mul_div_assoc _ _ _) _).trans ?_
      simp [valence, vertexFactor, Fintype.card_subtype]
  have he : edgeProduct (fun α i => v * w α i) Γ = v ^ (-2 * (e : ℤ)) * edgeProduct w Γ := by
    simp only [edgeProduct, edgeContribution_mul hv _ _ _ (Γ.degree_pos _), prod_mul_distrib,
      prod_const, card_univ, Fintype.card_fin, zpow_mul, zpow_natCast]
  have hs : ∏ u, v ^ ((valence Γ u : ℤ) + ((c u).sum - (c u).card)) =
      v ^ ((n : ℤ) + 2 * e + ∑ u, ((c u).sum - (c u).card : ℤ)) := by
    have hz (f : Fin a ⊕ Fin b → ℤ) : ∏ u, v ^ f u = v ^ ∑ u, f u := by
      induction (univ : Finset (Fin a ⊕ Fin b)) using Finset.cons_induction with
      | empty => simp
      | cons u s hu ih => rw [prod_cons, sum_cons, ih, zpow_add₀ hv]
    rw [hz, sum_add_distrib, ← Nat.cast_sum, sum_valence]
    push_cast
    rfl
  rw [weight_eq, weight_eq, he, prod_congr rfl fun u _ => hu u, prod_mul_distrib, hs,
    mul_mul_mul_comm, ← zpow_add₀ hv]
  congr 2
  ring

/-- **A graph with marked points**, all weights and classes multiplied by `v`. -/
theorem markedWeight_mul (hv : v ≠ 0) (w : Fin 2 → Fin 3 → K) (z : Fin n → K)
    (γ : List (ℕ × (Fin 2 → K))) (Γ : FixedGraph g d n a b e) :
    Γ.markedWeight (fun α i => v * w α i) (fun j => v * z j)
        (γ.map fun x => (x.1, fun α => v * x.2 α)) =
      v ^ (n + (γ.map Prod.fst).sum) * Γ.markedWeight w z γ := by
  have key : ∀ {m k : ℕ} (h : m = k) (c : Fin k → ℕ × (Fin 2 → K)),
      ∑ p : Fin m → Fin a ⊕ Fin b, Γ.weight (fun α i => v * w α i) (fun j => v * z j)
        (fun u => ({i | p i = u} : Finset _).val.map fun i => (c (i.cast h)).1) *
          ∏ i, (c (i.cast h)).2 (vertexPlace (p i)) =
      ∑ p : Fin k → Fin a ⊕ Fin b, Γ.weight (fun α i => v * w α i) (fun j => v * z j)
        (fun u => ({i | p i = u} : Finset _).val.map fun i => (c i).1) *
          ∏ i, (c i).2 (vertexPlace (p i)) := by
    rintro m _ rfl c
    rfl
  have h := key (List.length_map fun x : ℕ × (Fin 2 → K) => (x.1, fun α => v * x.2 α))
    fun i => ((γ.get i).1, fun α => v * (γ.get i).2 α)
  refine Eq.trans ?_ (h.trans ?_)
  · simp [FixedGraph.markedWeight]
  · rw [FixedGraph.markedWeight, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have h1 : ∑ u, ((({i | p i = u} : Finset _).val.map fun i => (γ.get i).1).sum : ℤ) =
        (γ.map Prod.fst).sum := by
      rw [← Nat.cast_sum, ← Fin.sum_univ_fun_getElem]
      exact congrArg _ (sum_fiberwise univ p fun i => (γ.get i).1)
    have h2 : ∑ u, ((({i | p i = u} : Finset _).val.map fun i => (γ.get i).1).card : ℤ) =
        γ.length := by
      simp only [Multiset.card_map, card_val]
      rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun i _ => mem_coe.2 (mem_univ (p i)),
        card_univ, Fintype.card_fin]
    rw [weight_mul hv, sum_sub_distrib, h1, h2, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, ← zpow_natCast v γ.length, mul_mul_mul_comm, ← zpow_add₀ hv, add_assoc,
      sub_add_cancel]
    exact congrArg (· * _) (zpow_natCast v _)

/-- **The sum over the graphs**, the parameter, the weights of the discs and the classes multiplied
by `v`. -/
theorem closedGraphSum_mul (hv : v ≠ 0) (P Q : ℕ) (z : Fin n → K) (γ : List (ℕ × (Fin 2 → K))) :
    closedGraphSum P Q g d v (γ.map fun x => (x.1, fun α => v * x.2 α)) n (fun j => v * z j) =
      v ^ (n + (γ.map Prod.fst).sum) * closedGraphSum P Q g d 1 γ n z := by
  have h : (fun α i => tangentWeights P Q α i • v) =
      fun α i => v * (tangentWeights P Q α i • (1 : K)) := by
    ext α i
    rw [mul_smul_comm, mul_one]
  simp only [closedGraphSum, h, markedWeight_mul hv, sumFixedGraph_mul]

/-- **A disc** at the parameter `v`. -/
theorem discClass_eq_div {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (v : ℂ) :
    discClass P Q μ v = discClass P Q μ 1 / v := by
  rw [discClass, discClass, mul_div_assoc, mul_div_assoc, movingEuler_disc hP hQ hμ,
    movingEuler_disc hP hQ hμ]
  simp only [div_div_eq_mul_div]
  ring

/-- **The equivariant parameter**: with the classes multiplied by `v` the integral at `v` is that at
`1`, times a power of `v` for the cotangent line classes. -/
theorem fixedIntegral_mul {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {μ : Fin n → ℕ} (hμ : ∀ j, 0 < μ j)
    {v : ℂ} (hv : v ≠ 0) (γ : List (ℕ × (Fin 2 → ℂ))) :
    fixedIntegral P Q g d v μ (γ.map fun x => (x.1, fun α => v * x.2 α)) =
      v ^ (γ.map Prod.fst).sum * fixedIntegral P Q g d 1 μ γ := by
  have hPQ := Nat.add_pos_left hP Q
  have h : (fun j => v / μ j) = fun j => v * (1 / μ j) := by
    ext j
    rw [mul_one_div]
  rw [fixedIntegral_eq hPQ hv hμ, fixedIntegral_eq hPQ one_ne_zero hμ, h, closedGraphSum_mul hv,
    pow_add]
  have h1 : ∏ j, discClass P Q (μ j) v / μ j = (v ^ n)⁻¹ * ∏ j, discClass P Q (μ j) 1 / μ j := by
    rw [show (v ^ n)⁻¹ = ∏ _j : Fin n, v⁻¹ by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [discClass_eq_div hP hQ (hμ j)]
    ring
  rw [h1]
  field_simp

end FurtherNotions.TorusKnotBrane
