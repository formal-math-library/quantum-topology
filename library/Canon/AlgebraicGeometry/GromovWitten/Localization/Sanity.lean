import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.StringEquation
import Canon.Lemmas.AlgebraicGeometry.Moduli.GenusZero.Integrals
import Canon.Lemmas.FurtherNotions.VertexIntegral
import Canon.Lemmas.TopologicalVertex.Gluing.EdgeRatio
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Canon.AlgebraicGeometry.GromovWitten.Localization
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral.Sanity
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.Vertex
import Canon.Lemmas.Homfly.FangZong.DivisorEquation
import Canon.Lemmas.TopologicalVertex.OneLeg.ChernVanishing
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for the vertex and edge contributions
-/

noncomputable section

namespace GromovWitten.LocalizationSanity

open Finset

variable {K : Type*} [Field K] [Algebra ℚ K]

/-! ### The vertex: the integrand and the unstable values -/

omit [Algebra ℚ K] in
/-- **The factor of a node**, `1 / (u (u - ν ψ))`, has the coefficient `ν ^ k / u ^ (k + 2)` at
`ψ ^ k`. -/
theorem coeff_node {u : K} (hu : u ≠ 0) (ν k : ℕ) :
    PowerSeries.coeff k
      (PowerSeries.C u * (PowerSeries.C u - PowerSeries.C (ν : K) * PowerSeries.X))⁻¹ =
      (ν : K) ^ k / u ^ (k + 2) := by
  have h : (PowerSeries.C u * (PowerSeries.C u - PowerSeries.C (ν : K) * PowerSeries.X))⁻¹ =
      PowerSeries.mk fun k => (ν : K) ^ k / u ^ (k + 2) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simpa using hu)]
    ext n
    rw [mul_left_comm, PowerSeries.coeff_C_mul, mul_sub, map_sub, mul_comm _ (PowerSeries.C u),
      PowerSeries.coeff_C_mul, mul_left_comm, PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      simp
      field_simp
    | succ n =>
      rw [PowerSeries.coeff_succ_mul_X]
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg n.succ_ne_zero]
      field_simp
      ring
  rw [h, PowerSeries.coeff_mk]

/-- A point that is no component, at the end of one cover. -/
theorem vertex_end (w : Fin 3 → K) (u : K) (ν : ℕ) :
    vertexContribution 0 w ![(u, ν)] = ((ν : K) ^ 2)⁻¹ := by
  simp [vertexContribution]

/-- A point that is no component, where two covers meet. -/
theorem vertex_node (w : Fin 3 → K) {u u' : K} (hu : u ≠ 0) (hu' : u' ≠ 0) (ν ν' : ℕ) :
    vertexContribution 0 w ![(u, ν), (u', ν')] =
      w 0 * w 1 * w 2 / (u * u' * (u * ν' + u' * ν)) := by
  have h : (ν : K) / u + ν' / u' = (u * ν' + u' * ν) / (u * u') := by
    field_simp
    ring
  simp only [vertexContribution, Fin.prod_univ_three, Fin.prod_univ_two, Fin.sum_univ_two]
  simp [h]
  field_simp

/-- **The unstable values come from those of the integrals** of `1 / (1 - x ψ)` and
`1 / ((1 - x ψ₁) (1 - y ψ₂))` on lllz p.49, which are `1 / x ^ 2` and `1 / (x + y)`. -/
theorem vertex_unstable (w : Fin 3 → K) {u u' : K} (hu : u ≠ 0) {ν ν' : ℕ} (hν : ν ≠ 0) :
    vertexContribution 0 w ![(u, ν)] = 1 / u ^ 2 * (1 / (ν / u) ^ 2) ∧
      vertexContribution 0 w ![(u, ν), (u', ν')] =
        (∏ i, w i) * (1 / u ^ 2 * (1 / u' ^ 2)) * (1 / (ν / u + ν' / u')) := by
  have := algebraRat.charZero K
  have hν' : (ν : K) ≠ 0 := Nat.cast_ne_zero.2 hν
  constructor
  · rw [vertex_end]
    field_simp
  · rw [vertexContribution, if_neg (by simp), if_pos (by simp)]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The covers of degrees one and two of the first two axes at the weights `(2, 3, 5)` meet with
`5 / 7`. -/
theorem vertex_two_lines : vertexContribution 0 ![2, 3, 5] ![((2 : ℚ), 1), (3, 2)] = 5 / 7 := by
  rw [vertex_node _ two_ne_zero three_ne_zero]
  norm_num [show (![2, 3, 5] : Fin 3 → ℚ) 2 = 5 from rfl]

/-! ### The vertex and the flag parameters -/

/-- **The weights of the nodes and the degrees of the covers times the vertex** depend only on the
quotients of the weights by the degrees; they are the marked vertex without marked points. -/
theorem markedVertex_quotient (g : ℕ) (w : Fin 3 → K) {m : ℕ} {flag : Fin m → K × ℕ}
    (h : ∀ j, (flag j).1 ≠ 0 ∧ (flag j).2 ≠ 0) :
    (∏ j, (flag j).1 * ((flag j).2 : K)) * vertexContribution g w flag =
      markedVertexContribution g w (fun j => (flag j).1 / ((flag j).2 : K)) 0 :=
  prod_mul_vertexContribution g w h

/-- Genus zero in closed form, in the flag parameters. -/
theorem markedVertex_genus_zero (w : Fin 3 → K) {m : ℕ} (hm : 0 < m) (z : Fin m → K)
    (hz : ∀ j, z j ≠ 0) :
    markedVertexContribution 0 w z 0 = (∏ i, w i) ^ ((m : ℤ) - 1) * (∏ j, (z j)⁻¹) *
      (∑ j, (z j)⁻¹) ^ ((m : ℤ) - 3) := by
  obtain rfl | rfl | h3 : m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  · have := hz 0
    rw [vertex_zero_one]
    simp
    field_simp
  · have h0 := hz 0
    have h1 := hz 1
    rw [vertex_zero_two w hz, Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_three,
      inv_add_inv h0 h1]
    norm_num
    field_simp
  · rw [vertex_eq_polynomial 0 w z fun _ => ⟨by omega, by omega⟩, eval_vertexPolynomial]
    congr 1
    have h := sum_psiNumber_genusZero_mul_prod_pow (R := K) (ι := Fin m)
      (by simpa using h3) fun j => (z j)⁻¹
    rw [Fintype.card_fin] at h
    rw [show ((m : ℤ) - 3) = ((m - 3 : ℕ) : ℤ) by omega, zpow_natCast, ← h]
    refine (Finset.sum_bij_ne_zero
      (fun d hd _ j => (⟨d j, ?_⟩ : Fin (3 * 0 + m + 1))) ?_ ?_ ?_ ?_).symm
    · have hs : ∑ i, d i = m - 3 := (Finset.mem_piAntidiag.1 hd).1
      have : d j ≤ ∑ i, d i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    · intros
      exact Finset.mem_univ _
    · intro a _ _ b _ _ e
      funext j
      exact congrArg Fin.val (congrFun e j)
    · intro k _ hk
      have hd : (∑ j, (k j : ℕ)) = m - 3 := by
        by_contra hne
        refine hk ?_
        rw [hodgeIntegral_zero_prod_dual, psiNumber_eq_zero, map_zero, mul_zero]
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
          ← Finset.sum_eq_multiset_sum]
        omega
      refine ⟨fun j => (k j : ℕ), Finset.mem_piAntidiag.2 ⟨hd, by simp⟩, ?_, rfl⟩
      rwa [mul_comm, ← hodgeIntegral_zero_prod_dual _ univ w]
    · intro d _ _
      rw [mul_comm, ← hodgeIntegral_zero_prod_dual _ univ w]

/-- **Genus zero in closed form**, with any number of flags, as on lllz p.60: the two unstable
values are the cases `m = 1, 2` of the formula for the stable ones. -/
theorem vertex_genus_zero (w : Fin 3 → K) {m : ℕ} (hm : 0 < m) {flag : Fin m → K × ℕ}
    (h : ∀ j, (flag j).1 ≠ 0 ∧ (flag j).2 ≠ 0) :
    vertexContribution 0 w flag = (∏ i, w i) ^ ((m : ℤ) - 1) / (∏ j, (flag j).1 ^ 2) *
      (∑ j, ((flag j).2 : K) / (flag j).1) ^ ((m : ℤ) - 3) := by
  have := algebraRat.charZero K
  have h1 : ∏ j, (flag j).1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (h j).1
  have h2 : ∏ j, ((flag j).2 : K) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (h j).2
  have h3 : ∏ j, (flag j).1 * ((flag j).2 : K) ≠ 0 := by
    rw [Finset.prod_mul_distrib]
    exact mul_ne_zero h1 h2
  rw [← mul_right_inj' h3, markedVertex_quotient 0 w h, markedVertex_genus_zero w hm _ fun j =>
    div_ne_zero (h j).1 (Nat.cast_ne_zero.2 (h j).2)]
  simp only [inv_div, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  field_simp

/-- **Three covers meeting at a point**: the degrees do not matter. -/
theorem vertex_three (w : Fin 3 → K) (a b c : K × ℕ) :
    vertexContribution 0 w ![a, b, c] = ((w 0 * w 1 * w 2) / (a.1 * b.1 * c.1)) ^ 2 := by
  have hv : ∀ k : Fin 3 → Fin 4,
      psiNumber 0 (Finset.univ.val.map fun j => (k j : ℕ)) = if k = 0 then 1 else 0 := by
    decide +kernel
  have hint : ∀ k : Fin 3 → Fin 4, hodgeIntegral 0 (Finset.univ.val.map fun j => (k j : ℕ))
      (∏ i, dualHodgePolynomial 0 (w i)) = if k = 0 then 1 else 0 := fun k => by
    rw [hodgeIntegral_zero_prod_dual, hv, apply_ite (algebraMap ℚ K), map_one, map_zero]
  rw [vertexContribution, if_neg (by omega), if_neg (by omega)]
  simp only [hint]
  simp [Fin.prod_univ_three]
  ring

/-! ### The vertex in positive genus -/

/-- **An elliptic vertex on one line**, at any weights:
`(w₀ w₁ w₂ ν / u³ - (w₀ w₁ + w₁ w₂ + w₂ w₀) / u²) / 24`. -/
theorem vertex_genus_one (w : Fin 3 → K) (u : K) (ν : ℕ) :
    vertexContribution 1 w ![(u, ν)] =
      algebraMap ℚ K (1 / 24) * (w 0 * w 1 * w 2 * (ν / u ^ 3) -
        (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) / u ^ 2) := by
  have hψ : ∀ k : Fin 5, psiNumber 1 {(k : ℕ)} = if (k : ℕ) = 1 then 1 / 24 else 0 := by
    decide +kernel
  have hlam : ∀ k : Fin 5, hodgeCharNumber 1 {0} {(k : ℕ)} = if (k : ℕ) = 0 then 1 / 24 else 0 := by
    decide +kernel
  rw [vertexContribution, if_neg (by omega), if_neg (by omega)]
  simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
  change ∑ k : Fin 1 → Fin 5, _ = _
  rw [← (Equiv.funUnique (Fin 1) (Fin 5)).symm.sum_comp]
  simp [hodgeIntegral_one_prod_dual, hψ, hlam, Fin.sum_univ_five, apply_ite (algebraMap ℚ K)]
  ring

/-- **A component of genus one where two covers meet**, at any weights: the integrals of `ψ₁²`,
`ψ₁ ψ₂` and `λ₁ ψ₁` are `1 / 24`, and that of `λ₁²` vanishes. -/
theorem vertex_genus_one_node (w : Fin 3 → K) (u u' : K) (ν ν' : ℕ) :
    vertexContribution 1 w ![(u, ν), (u', ν')] =
      algebraMap ℚ K (1 / 24) * (w 0 * w 1 * w 2) / (u ^ 2 * u' ^ 2) *
        (w 0 * w 1 * w 2 * ((ν / u) ^ 2 + ν / u * (ν' / u') + (ν' / u') ^ 2) -
          (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) * (ν / u + ν' / u')) := by
  have hψ : ∀ k : Fin 2 → Fin 6, psiNumber 1 (Finset.univ.val.map fun j => (k j : ℕ)) =
      if (k 0 : ℕ) + k 1 = 2 then 1 / 24 else 0 := by decide +kernel
  have hlam : ∀ k : Fin 2 → Fin 6,
      hodgeCharNumber 1 {0} (Finset.univ.val.map fun j => (k j : ℕ)) =
        if (k 0 : ℕ) + k 1 = 1 then 1 / 24 else 0 := by decide +kernel
  rw [vertexContribution, if_neg (by omega), if_neg (by omega)]
  simp only [hodgeIntegral_one_prod_dual]
  simp only [Fin.prod_univ_two, Fin.prod_univ_three]
  change _ * ∑ k : Fin 2 → Fin 6, _ = _
  simp only [hψ, hlam]
  rw [← finTwoArrowEquiv (Fin 6) |>.symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_six, finTwoArrowEquiv, apply_ite (algebraMap ℚ K)]
  ring

/-- An elliptic component at the weights `(1, 1, -2)` on the end of a line along the first axis:
`1 / 24`. -/
theorem vertex_elliptic : vertexContribution 1 ![1, 1, -2] ![((1 : ℚ), 1)] = 1 / 24 := by
  rw [vertex_genus_one]
  norm_num [show (![1, 1, -2] : Fin 3 → ℚ) 2 = -2 from rfl]

/-- FP's genus-one coefficient of `F(t, k)`: at the weights `(1, -1, -k)` the vertex is
`(k + 1) / 24`. -/
theorem vertex_faber_pandharipande (k : K) :
    vertexContribution 1 ![1, -1, -k] ![((1 : K), 1)] = algebraMap ℚ K (1 / 24) * (k + 1) := by
  simp [vertex_genus_one]

/-- **The highest power of `ψ` in genus two** has the integral `1 / 1152`: it is all that the fourth
difference in the degree of the cover sees. -/
theorem vertex_genus_two_difference (w : Fin 3 → K) (u : K) :
    ∑ i ∈ range 5, (-1) ^ i * (Nat.choose 4 i : K) * vertexContribution 2 w ![(u, i)] =
      (w 0 * w 1 * w 2) ^ 2 / (48 * u ^ 6) := by
  have := algebraRat.charZero K
  have hψ : psiIntegral 2 {4} = 1 / 1152 := (psiIntegral_eq_psiNumber _ _).trans (by decide +kernel)
  have h4 : hodgeIntegral 2 {4} (∏ i, dualHodgePolynomial 2 (w i)) =
      (w 0 * w 1 * w 2) ^ 2 * algebraMap ℚ K (1 / 1152) :=
    hψ ▸ hodgeIntegral_prod_dualHodgePolynomial_eq_psiIntegral rfl w
  have hv : ∀ k : ℕ, 4 < k → hodgeIntegral 2 {k} (∏ i, dualHodgePolynomial 2 (w i)) = 0 :=
    fun k hk => hodgeIntegral_prod_dualHodgePolynomial_eq_zero 2 _ w (by simp; omega)
  have hvert (ν : ℕ) : vertexContribution 2 w ![(u, ν)] = ∑ k : Fin 8, (ν : K) ^ (k : ℕ) /
      u ^ ((k : ℕ) + 2) * hodgeIntegral 2 {(k : ℕ)} (∏ i, dualHodgePolynomial 2 (w i)) := by
    rw [vertexContribution, if_neg (by omega), if_neg (by omega)]
    change _ * ∑ k : Fin 1 → Fin 8, _ = _
    rw [← (Equiv.funUnique (Fin 1) (Fin 8)).symm.sum_comp]
    simp
  simp only [hvert, Fin.sum_univ_eight]
  simp [sum_range_succ, hv, h4, Nat.choose]
  field_simp
  ring

/-- The Hodge classes of a vertex of genus two in powers of `λ₁`: only the power that fills the
dimension counts.  That the integrals in genus two are the numbers of the recursions is proved in
`Canon.Lemmas.GromovWitten.Proofs.HodgeValues`. -/
theorem hodgeIntegral_genus_two (H : HasHodgeNumbers 2) (w : Fin 3 → K) (d : Multiset ℕ) (n : Fin 7)
    (h : d.sum + n = d.card + 3) :
    hodgeIntegral 2 d (∏ i, dualHodgePolynomial 2 (w i)) =
      ![(w 0 * w 1 * w 2) ^ 2, -(w 0 * w 1 * w 2) * (w 0 * w 1 + w 1 * w 2 + w 2 * w 0),
        (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) ^ 2 / 2,
        -((w 0 + w 1) * (w 1 + w 2) * (w 2 + w 0)) / 2,
        (w 0 + w 1 + w 2) ^ 2 / 4, -(w 0 + w 1 + w 2) / 4, 1 / 8] n *
        algebraMap ℚ K (hodgeCharNumber 2 (Multiset.replicate n 0) d) := by
  have := algebraRat.charZero K
  have h0 : chernClassPolynomial 0 = 1 := by rw [chernClassPolynomial]
  have h1 : chernClassPolynomial 1 = MvPolynomial.X 0 := by simp [chernClassPolynomial]
  have h2 : MvPolynomial.map (algebraMap ℚ K) (chernClassPolynomial 2) =
      (MvPolynomial.C (1 / 2) : MvPolynomial ℕ K) * MvPolynomial.X 0 ^ 2 := by
    rw [chernClassPolynomial]
    norm_num [h1, pow_two]
  set e : Fin 7 → K := ![(w 0 * w 1 * w 2) ^ 2,
    -(w 0 * w 1 * w 2) * (w 0 * w 1 + w 1 * w 2 + w 2 * w 0),
    (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) ^ 2 / 2,
    -((w 0 + w 1) * (w 1 + w 2) * (w 2 + w 0)) / 2,
    (w 0 + w 1 + w 2) ^ 2 / 4, -(w 0 + w 1 + w 2) / 4, 1 / 8] with he
  have hQ : MvPolynomial.eval₂ MvPolynomial.C
      (fun j => MvPolynomial.map (algebraMap ℚ K) (chernClassPolynomial j))
      (∏ i, dualHodgePolynomial 2 (w i)) =
      ∑ n : Fin 7, MvPolynomial.monomial (Finsupp.single 0 (n : ℕ)) (e n) := by
    simp only [← MvPolynomial.C_mul_X_pow_eq_monomial]
    refine MvPolynomial.funext fun x => ?_
    simp [Fin.prod_univ_three, dualHodgePolynomial, Finset.sum_range_succ, h0, Fin.sum_univ_succ,
      h1, h2, he]
    ring
  rw [H.hodgeIntegral_eq le_rfl, hodgeNumber_eq_evalMonomials, hQ, map_sum]
  simp only [evalMonomials_monomial, Finsupp.toMultiset_single, Multiset.nsmul_singleton]
  rw [Fintype.sum_eq_single n fun i hi => ?_]
  rw [hodgeCharNumber_eq_zero _ _ _ ?_, map_zero, mul_zero]
  simp
  omega

/-- **A vertex of genus two on one line**, at any weights: the integrals of `ψ⁴`, `λ₁ ψ³`, `λ₁² ψ²`
and `λ₁³ ψ` are `1 / 1152`, `1 / 480`, `7 / 2880` and `1 / 1440`. -/
theorem vertex_genus_two_line (H : HasHodgeNumbers 2) (w : Fin 3 → K) (u : K) (ν : ℕ) :
    vertexContribution 2 w ![(u, ν)] = algebraMap ℚ K (1 / 5760) *
      (5 * (w 0 * w 1 * w 2) ^ 2 * (ν ^ 4 / u ^ 6) -
        12 * (w 0 * w 1 * w 2) * (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) * (ν ^ 3 / u ^ 5) +
        7 * (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) ^ 2 * (ν ^ 2 / u ^ 4) -
        2 * ((w 0 + w 1) * (w 1 + w 2) * (w 2 + w 0)) * (ν / u ^ 3)) := by
  have := algebraRat.charZero K
  have hint : ∀ (k : ℕ) (n : Fin 7) (x : ℚ), n + k = 4 →
      hodgeCharNumber 2 (Multiset.replicate n 0) {k} = x →
      hodgeIntegral 2 {k} (∏ i, dualHodgePolynomial 2 (w i)) = _ * algebraMap ℚ K x :=
    fun k n x h hx => hx ▸ hodgeIntegral_genus_two H w {k} n (by simp; omega)
  have hlam : hodgeCharNumber 2 (Multiset.replicate 3 0) 0 = 1 / 2880 := by decide +kernel
  have v0 := hint 0 4 0 rfl ((hodgeCharNumber_zero_cons 2 _ 0).trans
    (by simp [loweredSum, stringDefect]))
  have v1 := hint 1 3 (1 / 1440) rfl ((hodgeCharNumber_one_cons 2 _ 0).trans (by
    rw [show ((3 : Fin 7) : ℕ) = 3 from rfl, hlam, dilatonDefect]
    norm_num))
  have v2 := hint 2 2 (7 / 2880) rfl (by decide +kernel)
  have v3 := hint 3 1 (1 / 480) rfl (by decide +kernel)
  have v4 := hint 4 0 (1 / 1152) rfl (by decide +kernel)
  have hv : ∀ k : ℕ, 4 < k → hodgeIntegral 2 {k} (∏ i, dualHodgePolynomial 2 (w i)) = 0 :=
    fun k hk => hodgeIntegral_prod_dualHodgePolynomial_eq_zero 2 _ w (by simp; omega)
  rw [vertexContribution, if_neg (by omega), if_neg (by omega)]
  simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
  change ∑ k : Fin 1 → Fin 8, _ = _
  rw [← (Equiv.funUnique (Fin 1) (Fin 8)).symm.sum_comp]
  simp [Fin.sum_univ_eight, v0, v1, v2, v3, v4, hv]
  ring

/-- **A constant map of genus two** to a fixed point whose tangent weights have the sum zero
contributes `1 / 5760`, half the integral of `λ₁³`. -/
theorem vertex_constant_genus_two (H : HasHodgeNumbers 2) {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0)
    (h : w 0 + w 1 + w 2 = 0) (flag : Fin 0 → K × ℕ) :
    vertexContribution 2 w flag = algebraMap ℚ K (1 / 2 * (1 / 2880)) := by
  have := algebraRat.charZero K
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have hlam : hodgeCharNumber 2 (Multiset.replicate 3 0) 0 = 1 / 2880 := by decide +kernel
  rw [vertexContribution, if_neg (by omega), if_neg (by omega)]
  simp only [univ_eq_empty, empty_val, Multiset.map_zero, prod_empty, one_mul]
  rw [hodgeIntegral_genus_two H w 0 3 rfl, ← hlam]
  have e : (w 0 + w 1) * (w 1 + w 2) * (w 2 + w 0) = -(w 0 * w 1 * w 2) := by
    linear_combination (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) * h
  simp [Fin.prod_univ_three, e]
  field_simp

/-! ### The vertex as an integral over the space of stable curves -/

open FurtherTheory in
/-- **The vertex is the integral** `∫ ∏ᵢ Λ^∨(wᵢ) wᵢ ^ (m - 1) / ∏ⱼ (u_j (u_j - ν_j ψ_j))` over the
space `M̄_{g,m}` of stable curves, with the Chern classes `c` of the Hodge bundle and the cotangent
line classes. -/
theorem vertex_eq_integral {g m : ℕ} (h : 2 < 2 * g + m)
    {c : ℕ → ComplexCohomology (StableNodalCurve.Moduli g m)}
    (hc : StableNodalCurve.IsHodgeClasses c) (w : Fin 3 → ℂ) (flag : Fin m → ℂ × ℕ) :
    vertexContribution g w flag = (∏ i, w i) ^ ((m : ℤ) - 1) * DeligneMumford.integral g m
      ((List.ofFn fun j => ∑ k ∈ range (3 * g + m + 1),
          (((flag j).2 : ℂ) ^ k / (flag j).1 ^ (k + 2)) • DeligneMumford.psi j ^ k).prod *
        (List.ofFn fun i => ∑ a ∈ range (g + 1), ((-1) ^ a * w i ^ (g - a)) • c a).prod) :=
  FurtherNotions.VertexIntegral.vertexContribution_eq_integral_of_stable h hc w flag

/-! ### The edge -/

/-- The degree-two cover of the curve of the conifold at the weights `(1, 1, -2)`. -/
theorem edge_two_value : edgeContribution (1 : ℚ) 1 (-2) (-1) (-1) 2 = -9 / 2 := by
  norm_num [edgeContribution, lineBundleFactor, Nat.factorial]

/-- A line in the plane of local `ℙ²` at the weights `(1, 2, -3)`. -/
theorem edge_plane_value : edgeContribution (1 : ℚ) 2 (-3) 1 (-3) 1 = -1 := by
  norm_num [edgeContribution, lineBundleFactor, Finset.prod_range_succ,
    show Int.toNat 3 - 1 = 2 from rfl, show Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]

/-- The double cover of a line in the plane of local `ℙ²` at the weights `(1, 3, -4)`: three
sections of the summand of degree one, five obstructions from the other. -/
theorem edge_plane_two_value : edgeContribution (1 : ℚ) 3 (-4) 1 (-3) 2 = -21 / 2 := by
  norm_num [edgeContribution, lineBundleFactor, Finset.prod_range_succ, Nat.factorial,
    show Int.toNat 3 * 2 - 1 = 5 from rfl, show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) from rfl]

omit [Algebra ℚ K] in
/-- The line of the conifold with degree one: `-1 / t²`. -/
theorem edge_conifold (t a : K) :
    edgeContribution t a (-t - a) (-1) (-1) 1 = -(t ^ 2)⁻¹ := by
  simp [edgeContribution, lineBundleFactor, neg_div]

/-- The line of the conifold with degree two. -/
theorem edge_conifold_two (t a : K) :
    edgeContribution t a (-t - a) (-1) (-1) 2 =
      2 / t ^ 4 * ((a + t / 2) * ((-t - a) + t / 2)) := by
  have := algebraRat.charZero K
  simp [edgeContribution, lineBundleFactor, show Nat.factorial 2 = 2 from rfl]
  field_simp

omit [Algebra ℚ K] in
/-- A line with normal degrees `0` and `-2`: `1 / t²`. -/
theorem edge_rigid_line (t a : K) (ha : a ≠ 0) :
    edgeContribution t a (-t - a) 0 (-2) 1 = (t ^ 2)⁻¹ := by
  simp [edgeContribution, lineBundleFactor]
  field_simp
  ring

omit [Algebra ℚ K] in
/-- A line in the plane of local `ℙ²`: `-1 / t²`. -/
theorem edge_plane (t a : K) (ha : a ≠ 0) (ha' : a - t ≠ 0) :
    edgeContribution t a (-t - a) 1 (-3) 1 = -(t ^ 2)⁻¹ := by
  simp [edgeContribution, lineBundleFactor, Finset.prod_range_succ,
    show Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]
  field_simp
  ring

/-- A double cover of a line with normal degrees `0` and `-2`: one section of the trivial summand
and three obstructions from the other, `-15/2` at the weights `(1, 2, -3)`. -/
theorem edge_rigid_line_two_value : edgeContribution (1 : ℚ) 2 (-3) 0 (-2) 2 = -15 / 2 := by
  norm_num [edgeContribution, lineBundleFactor, Finset.prod_range_succ, Nat.factorial,
    show Int.toNat 2 * 2 - 1 = 3 from rfl, show Icc 1 3 = ({1, 2, 3} : Finset ℕ) from rfl]

/-- The double cover of a line with normal degrees `2` and `-4`: five sections, seven
obstructions. -/
theorem edge_sections_two_value : edgeContribution (1 : ℚ) 4 (-5) 2 (-4) 2 = -27 / 2 := by
  norm_num [edgeContribution, lineBundleFactor, Finset.prod_range_succ, Nat.factorial,
    show Int.toNat 2 * 2 + 1 = 5 from rfl, show Int.toNat 4 * 2 - 1 = 7 from rfl,
    show Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) from rfl]

/-- The pull back of a line bundle has the same weights seen from the other end. -/
theorem lineBundleFactor_other_end (t a : K) (l : ℤ) (d : ℕ) (hd : 0 < d) :
    lineBundleFactor (-t) (a - l * t) l d = lineBundleFactor t a l d := by
  have := algebraRat.charZero K
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold lineBundleFactor
  split_ifs with hl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    simp only [Int.toNat_natCast, Int.cast_natCast]
    rw [← Finset.prod_range_reflect (fun j : ℕ => a - (j : K) * t / (d : K))]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≤ n * d := by simpa [Nat.lt_succ_iff] using hj
    rw [show n * d + 1 - 1 - j = n * d - j by omega, Nat.cast_sub hj']
    push_cast
    field_simp
    ring
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, -l = n := ⟨(-l).toNat, by omega⟩
    rw [hn, show (l : K) = -(n : K) by
      rw [show l = -(n : ℤ) by omega]
      push_cast
      ring, Int.toNat_natCast]
    refine Finset.prod_nbij' (fun j => n * d - j) (fun j => n * d - j) ?_ ?_ ?_ ?_ ?_ <;>
      intro j hj <;> simp only [Finset.mem_Icc] at hj ⊢ <;> try omega
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring

/-- **The edge seen from its other end**: the tangent weight changes sign, and a normal weight falls
by the tangent weight times the degree of its summand. -/
theorem edge_other_end (t a₁ a₂ : K) (l₁ l₂ : ℤ) (d : ℕ) (hd : 0 < d) :
    edgeContribution (-t) (a₁ - l₁ * t) (a₂ - l₂ * t) l₁ l₂ d =
      edgeContribution t a₁ a₂ l₁ l₂ d := by
  rw [edgeContribution, edgeContribution, lineBundleFactor_other_end _ _ _ _ hd,
    lineBundleFactor_other_end _ _ _ _ hd, (even_two_mul d).neg_pow]

/-- **The edge of lllz p.55**: a curve between two trivalent vertices, with weight `t`, next weight
`a` and integer `n`, so that its normal bundle has the degrees `n - 1` and `-n - 1`.  The edge
contribution is the page's edge factor, over the degree `d` for the automorphisms and over the
weights `t` and `-t` of the two nodes.  In the vertex contribution the weight of a node and the
degree of its cover stand in the denominator, so with this edge contribution it is to be taken times
these, as in `cover_conifold`. -/
theorem edge_relative {d : ℕ} (hd : 0 < d) {t a : K} (ht : t ≠ 0)
    (ha : ∀ j : ℤ, a + (j : K) * (t / d) ≠ 0) (n : ℤ) :
    edgeContribution t a (-t - a) (n - 1) (-n - 1) d =
      (-1) ^ (n * d) *
          ((∏ b ∈ Icc 1 (d - 1), (a * d + b * t)) / ((d - 1).factorial * t ^ (d - 1))) *
          ((∏ b ∈ Icc 1 (d - 1), ((n * t - a) * d + b * -t)) /
            ((d - 1).factorial * (-t) ^ (d - 1))) /
        d / (t * -t) := by
  have := algebraRat.charZero K
  have leg (x y : K) (hx : x ≠ 0) :
      (∏ b ∈ Icc 1 (d - 1), (y * d + b * x)) / ((d - 1).factorial * x ^ (d - 1)) =
        Homfly.TorusKnot.legFactor (y / x) d := by
    have hx' : x ^ (d - 1) = ∏ _b ∈ Icc 1 (d - 1), x := by simp
    rw [Homfly.TorusKnot.legFactor_eq_div, div_mul_eq_div_div_swap, hx', ← Finset.prod_div_distrib,
      show Icc 1 (d - 1) = Ico 1 d by ext; simp; omega]
    exact congrArg (· / _) (Finset.prod_congr rfl fun b _ => by field_simp)
  have h := TopologicalVertex.neg_edgeContribution_eq hd ht (by ring) ha n (b := -t - a)
  rw [leg t a ht, leg (-t) _ (neg_ne_zero.2 ht), ← neg_neg (edgeContribution _ _ _ _ _ _), h,
    mul_comm n]
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  field_simp

/-! ### Covers of the curve of the conifold -/

/-- **The multiple cover formula**: at the weights `(t, 0, -t)` the covers of degree `d` of the line
of the conifold, with their two ends, give `1 / d ^ 3`.  The edge contribution is already divided by
the weights of the two nodes. -/
theorem cover_conifold (t : K) (ht : t ≠ 0) (d : ℕ) (hd : 0 < d) :
    t * d * vertexContribution 0 ![t, 0, -t] ![(t, d)] * edgeContribution t 0 (-t) (-1) (-1) d *
        (-t * d * vertexContribution 0 ![-t, t, 0] ![(-t, d)]) = ((d : K) ^ 3)⁻¹ := by
  have := algebraRat.charZero K
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hdK : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ∏ j ∈ Icc 1 n, ((j : K) * t / ((n + 1 : ℕ) : K)) =
      (n.factorial : K) * (t / ((n + 1 : ℕ) : K)) ^ n := by
    simp_rw [mul_div_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← Finset.prod_Ico_id_eq_factorial n, Nat.cast_prod]
    rfl
  have h2 : ∏ j ∈ Icc 1 n, (-t + (j : K) * t / ((n + 1 : ℕ) : K)) =
      (-1) ^ n * ((n.factorial : K) * (t / ((n + 1 : ℕ) : K)) ^ n) := by
    have e : ∏ j ∈ Icc 1 n, (-t + (j : K) * t / ((n + 1 : ℕ) : K)) =
        ∏ j ∈ Icc 1 n, -((j : K) * t / ((n + 1 : ℕ) : K)) := by
      refine Finset.prod_nbij' (fun j => n + 1 - j) (fun j => n + 1 - j) ?_ ?_ ?_ ?_ ?_ <;>
        intro j hj <;> simp only [Finset.mem_Icc] at hj ⊢ <;> try omega
      rw [Nat.cast_sub (by omega)]
      field_simp
      ring
    rw [e, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel, h1]
  simp only [vertex_end, edgeContribution, lineBundleFactor]
  simp only [show ¬(0 : ℤ) ≤ -1 by decide, if_false, show (- -1 : ℤ).toNat = 1 from rfl,
    one_mul, Nat.add_sub_cancel, zero_add, h1, h2]
  rw [Nat.factorial_succ]
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  push_cast at hdK ⊢
  simp only [div_pow, mul_pow]
  field_simp
  ring_nf
  simp

/-- **The multiple cover formula in genus one**: the two graphs give `1 / (12 d)`. -/
theorem cover_conifold_genus_one (t : K) (ht : t ≠ 0) (d : ℕ) (hd : 0 < d) :
    t * d * vertexContribution 1 ![t, 0, -t] ![(t, d)] * edgeContribution t 0 (-t) (-1) (-1) d *
          (-t * d * vertexContribution 0 ![-t, t, 0] ![(-t, d)]) +
        t * d * vertexContribution 0 ![t, 0, -t] ![(t, d)] * edgeContribution t 0 (-t) (-1) (-1) d *
          (-t * d * vertexContribution 1 ![-t, t, 0] ![(-t, d)]) = (12 * (d : K))⁻¹ := by
  have := algebraRat.charZero K
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h0 := cover_conifold t ht d hd
  simp only [vertex_end] at h0 ⊢
  simp only [vertex_genus_one, map_div₀, map_one, map_ofNat]
  simp
  field_simp at h0 ⊢
  linear_combination (24 : K) * h0

/-- **The multiple cover formula in genus two**: the three graphs give `d / 240`. -/
theorem cover_conifold_genus_two (H : HasHodgeNumbers 2) (t : K) (ht : t ≠ 0) (d : ℕ)
    (hd : 0 < d) :
    ∑ h ∈ range 3, t * d * vertexContribution h ![t, 0, -t] ![(t, d)] *
        edgeContribution t 0 (-t) (-1) (-1) d *
        (-t * d * vertexContribution (2 - h) ![-t, t, 0] ![(-t, d)]) = (d : K) / 240 := by
  have := algebraRat.charZero K
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h0 := cover_conifold t ht d hd
  simp only [vertex_end] at h0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 from rfl, vertex_end, vertex_genus_one,
    vertex_genus_two_line H, map_div₀, map_one, map_ofNat]
  simp
  field_simp at h0 ⊢
  linear_combination (3317760 : K) * h0

/-! ### Invariants of degree two, at any weights -/

/-- **The curve of the conifold in degree two**, at any weights `a` and `b` of its normal bundle.
Either the line is covered with degree two, or two copies of it, which automorphisms exchange, meet
at one of its ends.  The sum is `1 / 8`.  A vertex stands with the weights of its nodes and the
degrees of the covers there. -/
theorem conifold_degree_two (t a b : K) (ht : t ≠ 0) :
    let w := ![t, a, b]
    let w' := ![-t, a + t, b + t]
    let V d := t * d * vertexContribution 0 w ![(t, d)]
    let V' d := -t * d * vertexContribution 0 w' ![(-t, d)]
    let N := t * t * vertexContribution 0 w ![(t, 1), (t, 1)]
    let N' := -t * -t * vertexContribution 0 w' ![(-t, 1), (-t, 1)]
    let E d := edgeContribution t a b (-1) (-1) d
    E 2 * V 2 * V' 2 + E 1 ^ 2 * (N * V' 1 ^ 2 + N' * V 1 ^ 2) / 2 = 1 / 8 := by
  have := algebraRat.charZero K
  intro w w' V V' N N' E
  have h1 : E 1 = -(t ^ 2)⁻¹ := by simp [E, edgeContribution, lineBundleFactor, neg_div]
  have h2 : E 2 = 2 / t ^ 4 * ((a + t / 2) * (b + t / 2)) := by
    simp [E, edgeContribution, lineBundleFactor, show Nat.factorial 2 = 2 from rfl]
    field_simp
  simp only [h1, h2, V, V', N, N', vertex_end, vertex_node _ ht ht,
    vertex_node _ (neg_ne_zero.2 ht) (neg_ne_zero.2 ht)]
  simp [w, w']
  field_simp
  ring

/-- The same in genus one, where the sum is `1 / 24`: the handle lies at one of the vertices, or the
two copies of the line meet at both ends. -/
theorem conifold_degree_two_genus_one (t a b : K) (ht : t ≠ 0) :
    let w := ![t, a, b]
    let w' := ![-t, a + t, b + t]
    let V g d := t * d * vertexContribution g w ![(t, d)]
    let V' g d := -t * d * vertexContribution g w' ![(-t, d)]
    let N g := t * t * vertexContribution g w ![(t, 1), (t, 1)]
    let N' g := -t * -t * vertexContribution g w' ![(-t, 1), (-t, 1)]
    let E d := edgeContribution t a b (-1) (-1) d
    E 2 * (V 1 2 * V' 0 2 + V 0 2 * V' 1 2) +
      E 1 ^ 2 * (N 1 * V' 0 1 ^ 2 + 2 * N 0 * V' 0 1 * V' 1 1 +
        N' 1 * V 0 1 ^ 2 + 2 * N' 0 * V 0 1 * V 1 1 + N 0 * N' 0) / 2 = 1 / 24 := by
  have := algebraRat.charZero K
  intro w w' V V' N N' E
  have h1 : E 1 = -(t ^ 2)⁻¹ := by simp [E, edgeContribution, lineBundleFactor, neg_div]
  have h2 : E 2 = 2 / t ^ 4 * ((a + t / 2) * (b + t / 2)) := by
    simp [E, edgeContribution, lineBundleFactor, show Nat.factorial 2 = 2 from rfl]
    field_simp
  simp only [h1, h2, V, V', N, N', vertex_end, vertex_node _ ht ht,
    vertex_node _ (neg_ne_zero.2 ht) (neg_ne_zero.2 ht), vertex_genus_one, vertex_genus_one_node]
  simp [w, w']
  field_simp
  ring

/-- The double cover of a line in the plane of local `ℙ²`. -/
theorem edge_plane_two (t a : K) (ha : a ≠ 0) (ha' : a - t ≠ 0) (h : 2 * a - t ≠ 0) :
    edgeContribution t a (-t - a) 1 (-3) 2 =
      -(2 * a + t) * (2 * a - 3 * t) / (2 * t ^ 4) := by
  have := algebraRat.charZero K
  have h' : a - t / 2 ≠ 0 := fun e => h (by linear_combination 2 * e)
  simp [edgeContribution, lineBundleFactor, Finset.prod_range_succ, Nat.factorial,
    show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) from rfl]
  field_simp
  ring

/-- **Local `ℙ²` in degree two**, genus zero: `-45 / 8`, at any weights `l` of the plane. -/
theorem plane_degree_two {l : Fin 3 → K}
    (h : ∀ i, l i ≠ l (i + 1) ∧ l i + l (i + 1) ≠ 2 * l (i + 2)) :
    let t i j := l i - l j
    let w i := ![t i (i + 1), t i (i + 2), -t i (i + 1) - t i (i + 2)]
    let V i j d := t i j * d * vertexContribution 0 (w i) ![(t i j, d)]
    let E i j d := edgeContribution (t i j) (t i (-i - j)) (-t i j - t i (-i - j)) 1 (-3) d
    (∑ i, ∑ j ∈ univ.erase i, (E i j 2 * V i j 2 * V j i 2 + ∑ k ∈ univ.erase i,
      t i j * t i k * vertexContribution 0 (w i) ![(t i j, 1), (t i k, 1)] *
        (E i j 1 * V j i 1) * (E i k 1 * V k i 1))) / 2 = -45 / 8 := by
  have := algebraRat.charZero K
  intro t w V E
  have hc : ∀ i j : Fin 3, i ≠ j →
      j = i + 1 ∧ -i - j = i + 2 ∨ i = j + 1 ∧ -i - j = j + 2 := by decide
  have hl : ∀ i j, i ≠ j → l i ≠ l j ∧ l i + l j ≠ 2 * l (-i - j) := by
    intro i j hij
    obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := hc i j hij <;> rw [e]
    · exact h i
    · exact ⟨(h j).1.symm, add_comm (l j) _ ▸ (h j).2⟩
  have ht : ∀ i j, i ≠ j → t i j ≠ 0 := fun i j hij => sub_ne_zero.2 (hl i j hij).1
  have hm : ∀ i j : Fin 3, i ≠ j → i ≠ -i - j ∧ j ≠ -i - j := by decide
  have hne : ∀ i j, i ≠ j → t i (-i - j) - t i j ≠ 0 := fun i j hij e =>
    (hl j _ (hm i j hij).2).1 (by linear_combination e)
  have hV : ∀ i j d, V i j d = t i j * d * ((d : K) ^ 2)⁻¹ := fun i j d => by
    simp only [V, vertex_end]
  have hE : ∀ i j, i ≠ j → E i j 1 * V j i 1 = (t i j)⁻¹ := by
    intro i j hij
    have h0 := ht i j hij
    simp only [hV, E]
    rw [edge_plane _ _ (ht i _ (hm i j hij).1) (hne i j hij), show t j i = -t i j by simp [t]]
    field_simp
    simp
  have hD : ∀ i j, i ≠ j → E i j 2 * V i j 2 * V j i 2 =
      (2 * t i (-i - j) + t i j) * (2 * t i (-i - j) - 3 * t i j) / (8 * t i j ^ 2) := by
    intro i j hij
    have h0 := ht i j hij
    simp only [hV, E]
    rw [edge_plane_two _ _ (ht i _ (hm i j hij).1) (hne i j hij) fun e =>
      (hl i j hij).2 (by linear_combination e), show t j i = -t i j by simp [t]]
    push_cast
    field_simp
    ring
  have hN : ∀ i j k, i ≠ j → i ≠ k →
      t i j * t i k * vertexContribution 0 (w i) ![(t i j, 1), (t i k, 1)] *
        (E i j 1 * V j i 1) * (E i k 1 * V k i 1) =
      -(t i (i + 1) * t i (i + 2) * (t i (i + 1) + t i (i + 2))) /
        (t i j * t i k * (t i j + t i k)) := fun i j k hij hik => by
    have h0 := ht i j hij
    have h1 := ht i k hik
    rw [vertex_node _ h0 h1, hE i j hij, hE i k hik]
    simp [w]
    field_simp
    ring
  have hsum : ∀ i, (∑ j ∈ univ.erase i, (E i j 2 * V i j 2 * V j i 2 + ∑ k ∈ univ.erase i,
      t i j * t i k * vertexContribution 0 (w i) ![(t i j, 1), (t i k, 1)] *
        (E i j 1 * V j i 1) * (E i k 1 * V k i 1))) =
      ∑ j ∈ univ.erase i, ((2 * t i (-i - j) + t i j) * (2 * t i (-i - j) - 3 * t i j) /
        (8 * t i j ^ 2) + ∑ k ∈ univ.erase i,
          -(t i (i + 1) * t i (i + 2) * (t i (i + 1) + t i (i + 2))) /
            (t i j * t i k * (t i j + t i k))) := fun i =>
    sum_congr rfl fun j hj => by
      rw [hD i j (ne_of_mem_erase hj).symm, sum_congr rfl fun k hk =>
        hN i j k (ne_of_mem_erase hj).symm (ne_of_mem_erase hk).symm]
  have s0 : t 0 1 + t 0 2 ≠ 0 := fun e =>
    (show l 1 + l 2 ≠ 2 * l 0 from (h 1).2) (by linear_combination -e)
  have s1 : t 0 2 - 2 * t 0 1 ≠ 0 := fun e =>
    (show l 2 + l 0 ≠ 2 * l 1 from (h 2).2) (by linear_combination -e)
  have s2 : t 0 1 - 2 * t 0 2 ≠ 0 := fun e =>
    (show l 0 + l 1 ≠ 2 * l 2 from (h 0).2) (by linear_combination -e)
  have ha := ht 0 1 (by decide)
  have hb := ht 0 2 (by decide)
  have hba := ht 1 2 (by decide)
  rw [show t 1 2 = t 0 2 - t 0 1 by simp [t]] at hba
  simp only [hsum, Fin.sum_univ_three, show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
    sum_pair (show (1 : Fin 3) ≠ 2 by decide), sum_pair (show (0 : Fin 3) ≠ 2 by decide),
    sum_pair (show (0 : Fin 3) ≠ 1 by decide), show (-0 - 1 : Fin 3) = 2 from rfl,
    show (-0 - 2 : Fin 3) = 1 from rfl, show (-1 - 0 : Fin 3) = 2 from rfl,
    show (-1 - 2 : Fin 3) = 0 from rfl, show (-2 - 0 : Fin 3) = 1 from rfl,
    show (-2 - 1 : Fin 3) = 0 from rfl, show (0 + 1 : Fin 3) = 1 from rfl,
    show (0 + 2 : Fin 3) = 2 from rfl, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl, show t 1 0 = -t 0 1 by simp [t],
    show t 2 0 = -t 0 2 by simp [t], show t 1 2 = t 0 2 - t 0 1 by simp [t],
    show t 2 1 = t 0 1 - t 0 2 by simp [t]]
  generalize t 0 1 = a at *
  generalize t 0 2 = b at *
  have hab : a - b ≠ 0 := fun e => hba (by linear_combination -e)
  have s0' : b + a ≠ 0 := fun e => s0 (by linear_combination e)
  have s1' : b - a + -a ≠ 0 := fun e => s1 (by linear_combination e)
  have s1'' : -a + (b - a) ≠ 0 := fun e => s1 (by linear_combination e)
  have s2' : -b + (a - b) ≠ 0 := fun e => s2 (by linear_combination e)
  have s2'' : a - b + -b ≠ 0 := fun e => s2 (by linear_combination e)
  field_simp
  ring

/-! ### Marked points -/

/-- Three lines at a point, in the flag parameters. -/
theorem markedVertex_three (w : Fin 3 → K) (a b c : K) :
    markedVertexContribution 0 w ![a, b, c] 0 = (w 0 * w 1 * w 2) ^ 2 / (a * b * c) := by
  rw [markedVertexContribution_unmarked, show (fun j : Fin 3 => (![a, b, c] j, 1)) =
    ![(a, 1), (b, 1), (c, 1)] by funext j; fin_cases j <;> rfl, vertex_three]
  by_cases h : a * b * c = 0
  · simp [Fin.prod_univ_three, h]
  · simp [Fin.prod_univ_three]
    field_simp

/-- An elliptic component on the end of a line of weight one, in the flag parameter. -/
theorem markedVertex_line_elliptic :
    markedVertexContribution 1 ![1, 1, -2] ![(1 : ℚ)] 0 = 1 / 24 := by
  rw [markedVertexContribution_unmarked, show (fun j : Fin 1 => (![(1 : ℚ)] j, 1)) = ![(1, 1)] by
    funext j; fin_cases j; rfl, vertex_elliptic]
  simp

/-- A marked point at the end of one line contributes `(-z) ^ a`; several marked points at one
point of a line in genus zero are a stable component. -/
theorem markedVertex_values (w : Fin 3 → K) (z : K) (a : ℕ) :
    markedVertexContribution 0 w ![z] {a} = (-z) ^ a ∧
      markedVertexContribution 0 w ![z] {0, 0} = z⁻¹ ∧
      markedVertexContribution 0 w ![z] {0, 0, 0, 0} = z⁻¹ ^ 3 ∧
      markedVertexContribution 0 w (fun j : Fin 0 => j.elim0) {0, 0, 0} = (∏ i, w i)⁻¹ := by
  have h2 : ∀ k : Fin 1 → Fin 3,
      psiNumber 0 ((Finset.univ.val.map fun j => (k j : ℕ)) + {0, 0}) =
        if k = fun _ => 0 then 1 else 0 := by decide +kernel
  have h4 : ∀ k : Fin 1 → Fin 5,
      psiNumber 0 ((Finset.univ.val.map fun j => (k j : ℕ)) + {0, 0, 0, 0}) =
        if k = fun _ => 2 then 1 else 0 := by decide +kernel
  have h3 : psiNumber 0 (0 ::ₘ 0 ::ₘ {0}) = 1 := psiNumber_zero_three _ rfl rfl
  refine ⟨by simp [markedVertexContribution], ?_, ?_, ?_⟩ <;>
    rw [markedVertexContribution, if_neg (by simp), if_neg (by simp)] <;>
    simp only [hodgeIntegral_zero_prod_dual]
  · change _ * ∑ k : Fin 1 → Fin 3, _ = _
    simp only [h2]
    simp [apply_ite (algebraMap ℚ K)]
  · change _ * ∑ k : Fin 1 → Fin 5, _ = _
    simp only [h4]
    simp [apply_ite (algebraMap ℚ K)]
  · simp [h3]

/-- A constant map of genus one with the insertion `τ₁` contributes `1 / 24`. -/
theorem markedVertex_elliptic {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0) :
    markedVertexContribution 1 w (fun j : Fin 0 => j.elim0) {1} = algebraMap ℚ K (1 / 24) := by
  have h : psiNumber 1 {1} = 1 / 24 ∧ hodgeCharNumber 1 {0} {1} = 0 := by decide +kernel
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  rw [markedVertexContribution, if_neg (by simp), if_neg (by simp)]
  simp only [hodgeIntegral_one_prod_dual]
  simp [h, Fin.prod_univ_three]
  field_simp

/-- A marked point at the end of one line. -/
theorem markedVertex_end (w : Fin 3 → K) (z : K) (a : ℕ) :
    markedVertexContribution 0 w ![z] {a} = (-z) ^ a :=
  (markedVertex_values w z a).1

/-- Four marked points at the end of a line: the integral of `ψ` on the five-pointed curves. -/
theorem markedVertex_four (w : Fin 3 → K) (z : K) :
    markedVertexContribution 0 w ![z] {0, 0, 0, 0} = z⁻¹ ^ 3 :=
  (markedVertex_values w z 0).2.2.1

/-- **The string equation**: each marked point without `ψ` multiplies a vertex by the sum of the
inverse flag parameters, the unstable vertices included. -/
theorem markedVertex_string {h m : ℕ} (w : Fin 3 → ℚ) (z : Fin m → ℚ) (hm : 0 < m)
    (hz : ∀ j, 0 < z j) (l : ℕ) :
    markedVertexContribution h w z (Multiset.replicate l 0) =
      (∑ j, (z j)⁻¹) ^ l * ((∏ j, z j) * vertexContribution h w fun j => (z j, 1)) := by
  rw [markedVertexContribution_replicate_zero hm hz l,
    markedVertexContribution_unmarked]

/-! ### Symmetry and homogeneity -/

/-- The product of the weights occurs symmetrically: the axes may be numbered in any order. -/
theorem vertex_perm_axes (g : ℕ) (w : Fin 3 → K) (σ : Equiv.Perm (Fin 3)) {m : ℕ}
    (flag : Fin m → K × ℕ) :
    vertexContribution g (w ∘ σ) flag = vertexContribution g w flag := by
  unfold vertexContribution
  simp only [Function.comp_apply, Equiv.prod_comp σ w,
    Equiv.prod_comp σ fun i => dualHodgePolynomial g (w i)]

/-- The flags may be numbered in any order. -/
theorem vertex_perm_flags (g : ℕ) (w : Fin 3 → K) {m : ℕ} (e : Equiv.Perm (Fin m))
    (flag : Fin m → K × ℕ) :
    vertexContribution g w (fun j => flag (e j)) = vertexContribution g w flag :=
  vertexContribution_comp_equiv g w e flag

/-- **Homogeneous of degree zero** in the tangent weights and the weights of the nodes together. -/
theorem vertex_degree (g : ℕ) (w : Fin 3 → K) {m : ℕ} {flag : Fin m → K × ℕ}
    (h : ∀ j, (flag j).1 ≠ 0 ∧ (flag j).2 ≠ 0) {c : K} (hc : c ≠ 0) :
    vertexContribution g (fun i => c * w i) (fun j => (c * (flag j).1, (flag j).2)) =
      vertexContribution g w flag := by
  have := algebraRat.charZero K
  have h1 : ∏ j, c * (flag j).1 * ((flag j).2 : K) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ =>
    mul_ne_zero (mul_ne_zero hc (h j).1) (Nat.cast_ne_zero.2 (h j).2)
  have h2 := markedVertex_quotient g (fun i => c * w i)
    (flag := fun j => (c * (flag j).1, (flag j).2)) fun j => ⟨mul_ne_zero hc (h j).1, (h j).2⟩
  simp only [mul_div_assoc] at h2
  rw [← mul_right_inj' h1, h2, vertex_smul g w _ hc, ← markedVertex_quotient g w h]
  simp only [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **The value is rational** in the weights, with rational coefficients: every map of fields
carries it along. -/
theorem vertex_map {L : Type*} [Field L] [Algebra ℚ L] (φ : K →+* L) (g : ℕ) (w : Fin 3 → K)
    {m : ℕ} (flag : Fin m → K × ℕ) :
    φ (vertexContribution g w flag) =
      vertexContribution g (fun i => φ (w i)) fun j => (φ (flag j).1, (flag j).2) :=
  map_vertexContribution φ g w flag

/-- **Mumford's relation**: the dual Hodge polynomials of opposite weights cancel. -/
theorem hodgeIntegral_opposite {g : ℕ} (H : HasHodgeNumbers g) (d : Multiset ℕ) (a : K)
    (P : MvPolynomial ℕ K) :
    hodgeIntegral g d (dualHodgePolynomial g a * dualHodgePolynomial g (-a) * P) =
      (-a ^ 2) ^ g * hodgeIntegral g d P := by
  let F : ℕ × ℕ → K := fun p => (-1) ^ p.1 * a ^ (2 * g - (p.1 + p.2)) *
    hodgeIntegral g d (MvPolynomial.X p.1 * MvPolynomial.X p.2 * P)
  have h1 : hodgeIntegral g d (dualHodgePolynomial g a * dualHodgePolynomial g (-a) * P) =
      (-1) ^ g * ∑ p ∈ range (g + 1) ×ˢ range (g + 1), F p := by
    rw [dualHodgePolynomial, dualHodgePolynomial, sum_mul_sum, ← sum_product', sum_mul,
      hodgeIntegral_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨i, j⟩ := p
    simp only [mem_product, mem_range] at hp
    rw [show MvPolynomial.C ((-1) ^ i * a ^ (g - i)) * MvPolynomial.X i *
        (MvPolynomial.C ((-1) ^ j * (-a) ^ (g - j)) * MvPolynomial.X j) * P =
      MvPolynomial.C ((-1) ^ i * a ^ (g - i)) * (MvPolynomial.C ((-1) ^ j * (-a) ^ (g - j)) *
        (MvPolynomial.X i * MvPolynomial.X j * P)) by ring, hodgeIntegral_C_mul,
      hodgeIntegral_C_mul]
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hp.1)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hp.2)
    simp only [F]
    rw [show g - i = s by omega, show g - j = t by omega, show 2 * g - (i + j) = s + t by omega,
      show (-1 : K) ^ g = (-1) ^ j * (-1) ^ t by rw [← pow_add, ← ht], neg_pow a t, pow_add]
    ring
  have h2 : ∑ p ∈ range (g + 1) ×ˢ range (g + 1), F p =
      ∑ k ∈ range (2 * g + 1), ∑ p ∈ antidiagonal k, F p := by
    rw [sum_subset (s₂ := (range (2 * g + 1) ×ˢ range (2 * g + 1)).filter
      fun p => p.1 + p.2 ∈ range (2 * g + 1)) (fun p hp => ?_) fun p _ hp => ?_,
      ← sum_fiberwise_of_maps_to fun p hp => (mem_filter.1 hp).2]
    · refine sum_congr rfl fun k hk => sum_congr (ext fun p => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal] at hk ⊢
      omega
    · simp only [mem_filter, mem_product, mem_range] at hp ⊢
      omega
    · simp only [F]
      rw [mem_product, not_and_or, mem_range, mem_range, not_lt, not_lt] at hp
      rcases hp with hp | hp
      · rw [mul_assoc (MvPolynomial.X p.1), hodgeIntegral_X_mul_eq_zero hp, mul_zero]
      · rw [mul_comm (MvPolynomial.X p.1), mul_assoc (MvPolynomial.X p.2),
          hodgeIntegral_X_mul_eq_zero hp, mul_zero]
  rw [h1, h2, sum_eq_single 0 (fun k _ hk => ?_) (by simp)]
  · simp only [F, Nat.antidiagonal_zero, sum_singleton, pow_zero, one_mul, Nat.add_zero,
      Nat.sub_zero, mul_assoc (MvPolynomial.X 0), hodgeIntegral_X_zero_mul]
    rw [neg_pow (a ^ 2), ← pow_mul, mul_assoc]
  · have h := hodgeNumber_sum_neg_one_pow_mul g d hk P
    rw [← H.hodgeIntegral_eq le_rfl, sum_mul, hodgeIntegral_sum] at h
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← mul_zero (a ^ (2 * g - k)), ← h, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i + (k - i) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))
    simp only [F, hi']
    rw [show (-1 : MvPolynomial ℕ K) ^ i = MvPolynomial.C ((-1) ^ i) by simp,
      mul_assoc (MvPolynomial.C _), hodgeIntegral_C_mul]
    ring

/-- **Opposite weights cancel**: of two tangent weights `a` and `-a` a vertex only keeps a power. -/
theorem vertex_opposite {g : ℕ} (H : HasHodgeNumbers g) {a : K} (ha : a ≠ 0) (b : K) {m : ℕ}
    (flag : Fin m → K × ℕ) :
    vertexContribution g ![a, -a, b] flag =
      (a ^ 2) ^ ((g : ℤ) + m - 1) * vertexContribution g ![1, -1, b] flag := by
  have h := fun (a : K) (d : Multiset ℕ) => hodgeIntegral_opposite H d a (dualHodgePolynomial g b)
  by_cases h1 : g = 0 ∧ m = 1
  · simp [vertexContribution, h1]
  by_cases h2 : g = 0 ∧ m = 2
  · rw [vertexContribution, vertexContribution, if_neg h1, if_neg h1, if_pos h2, if_pos h2]
    obtain ⟨rfl, rfl⟩ := h2
    simp [Fin.prod_univ_three]
    ring
  rw [vertexContribution, vertexContribution, if_neg h1, if_neg h1, if_neg h2, if_neg h2]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, h]
  simp only [mul_left_comm (∏ j, _), ← mul_sum]
  rw [show a * -a * b = a ^ 2 * (1 * -1 * b) by ring, mul_zpow, add_sub_assoc,
    zpow_add₀ (pow_ne_zero 2 ha), zpow_natCast, neg_pow (a ^ 2), one_pow]
  ring

/-- **Two vanishing weights** leave no vertex of positive genus: `λ_g ^ 2 = 0`. -/
theorem vertex_zero_zero {g : ℕ} (H : HasHodgeNumbers g) (hg : 0 < g) (b u : K) (ν : ℕ) :
    vertexContribution g ![0, 0, b] ![(u, ν)] = 0 := by
  have h := fun d : Multiset ℕ => hodgeIntegral_opposite H d (0 : K) (dualHodgePolynomial g b)
  rw [vertexContribution, if_neg (by omega), if_neg (by omega)]
  simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hg.ne',
    zero_mul] at h
  simp [Fin.prod_univ_three, h]

/-! ### The three-partition Hodge integral -/

/-- **The integral `I_(g,μ)(w)` of three partitions** on lllz p.60, for a stable curve: `a j` is the
axis and `d j` the part of the `j`-th point, and the product of the power series
`1 / (w_(a j) (w_(a j) - d j ψ_j))` is integrated term by term. -/
theorem vertex_three_partition {g : ℕ} {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0) {m : ℕ}
    (hs : 2 < 2 * g + m) (a : Fin m → Fin 3) (d : Fin m → ℕ) :
    vertexContribution g w (fun j => (w (a j), d j)) =
      (∏ i, w i ^ ((m : ℤ) - 1)) * ∑ k : Fin m → Fin (3 * g + m + 1),
        (∏ j, PowerSeries.coeff (k j) (PowerSeries.C (w (a j)) *
          (PowerSeries.C (w (a j)) - PowerSeries.C (d j : K) * PowerSeries.X))⁻¹) *
          hodgeIntegral g (Finset.univ.val.map fun j => (k j : ℕ))
            (∏ i, dualHodgePolynomial g (w i)) := by
  rw [vertexContribution, if_neg (by omega), if_neg (by omega), Finset.prod_zpow]
  simp only [coeff_node (hw _)]

/-- **The genus-zero integral** `I_(0,μ)(τ)` of lllz p.60, also with one and two parts: `a j` is the
axis and `d j` the part of the `j`-th point. -/
theorem vertex_three_partition_genus_zero {τ : K} (hτ : τ ≠ 0) (hτ' : -τ - 1 ≠ 0) {m : ℕ}
    (hm : 0 < m) (a : Fin m → Fin 3) (d : Fin m → ℕ) (hd : ∀ j, 0 < d j) :
    vertexContribution 0 ![1, τ, -τ - 1] (fun j => (![1, τ, -τ - 1] (a j), d j)) =
      (τ * (-τ - 1)) ^ ((m : ℤ) - 1) /
          (τ ^ (2 * #{j | a j = 1}) * (-τ - 1) ^ (2 * #{j | a j = 2})) *
        ((∑ j with a j = 0, (d j : K)) + (∑ j with a j = 1, (d j : K)) / τ +
          (∑ j with a j = 2, (d j : K)) / (-τ - 1)) ^ ((m : ℤ) - 3) := by
  have hw : ∀ i, (![1, τ, -τ - 1] : Fin 3 → K) i ≠ 0 := by
    simp [Fin.forall_fin_succ, hτ, hτ']
  rw [vertex_genus_zero _ hm fun j => ⟨hw (a j), (hd j).ne'⟩, ← Finset.prod_fiberwise univ a,
    ← Finset.sum_fiberwise univ a]
  have h1 : ∀ i, ∏ j with a j = i, (![1, τ, -τ - 1] : Fin 3 → K) (a j) ^ 2 =
      (![1, τ, -τ - 1] : Fin 3 → K) i ^ (2 * #{j | a j = i}) := fun i => by
    rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.prod_const,
      pow_mul]
  have h2 : ∀ i, ∑ j with a j = i, (d j : K) / (![1, τ, -τ - 1] : Fin 3 → K) (a j) =
      (∑ j with a j = i, (d j : K)) / (![1, τ, -τ - 1] : Fin 3 → K) i := fun i => by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  simp only [h1, h2, Fin.prod_univ_three, Fin.sum_univ_three]
  simp

/-- The whole **three-partition Hodge integral** `G_(g,μ)(w)` of lllz p.12, with `I` for the square
root of `-1`: the `j`-th point stands for the part `d j` of the partition on the axis `a j`, and the
automorphisms of the three partitions permute points with the same axis and part. -/
def threePartitionHodgeIntegral (I : K) (g : ℕ) (w : Fin 3 → K) {m : ℕ} (a : Fin m → Fin 3)
    (d : Fin m → ℕ) : K :=
  (-I) ^ m / (Nat.card {e : Equiv.Perm (Fin m) // a ∘ e = a ∧ d ∘ e = d} : K) *
    (∏ j, (∏ b ∈ Icc 1 (d j - 1), ((d j : K) * w (a j + 1) + (b : K) * w (a j))) /
      (((d j - 1).factorial : K) * w (a j) ^ (d j - 1))) *
    vertexContribution g w fun j => (w (a j), d j)

/-- **Cyclic symmetry** of the three-partition Hodge integral: the partitions and the weights may be
turned together. -/
theorem threePartitionHodgeIntegral_cyclic (I : K) (g : ℕ) (w : Fin 3 → K) {m : ℕ}
    (a : Fin m → Fin 3) (d : Fin m → ℕ) :
    threePartitionHodgeIntegral I g (fun i => w (i + 1)) (fun j => a j - 1) d =
      threePartitionHodgeIntegral I g w a d := by
  have h : ∀ e : Equiv.Perm (Fin m), (fun j => a j - 1) ∘ e = (fun j => a j - 1) ↔ a ∘ e = a :=
    fun e => by simp [funext_iff]
  have hv := vertex_perm_axes g w (Equiv.addRight 1) fun j => (w (a j), d j)
  simp only [Function.comp_def, Equiv.coe_addRight] at hv
  simp only [threePartitionHodgeIntegral, h, sub_add_cancel, hv]

/-- The three-partition Hodge integral is **homogeneous of degree zero** in the weights. -/
theorem threePartitionHodgeIntegral_smul (I : K) (g : ℕ) {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0)
    {m : ℕ} (a : Fin m → Fin 3) {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {c : K} (hc : c ≠ 0) :
    threePartitionHodgeIntegral I g (fun i => c * w i) a d =
      threePartitionHodgeIntegral I g w a d := by
  have h1 : ∀ j, ∏ b ∈ Icc 1 (d j - 1), ((d j : K) * (c * w (a j + 1)) + (b : K) * (c * w (a j))) =
      c ^ (d j - 1) * ∏ b ∈ Icc 1 (d j - 1), ((d j : K) * w (a j + 1) + (b : K) * w (a j)) :=
    fun j => by
      simp only [mul_left_comm _ c, ← mul_add, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Icc, Nat.add_sub_cancel]
  have h2 := vertex_degree g w (flag := fun j => (w (a j), d j))
    (fun j => ⟨hw (a j), (hd j).ne'⟩) hc
  simp only [threePartitionHodgeIntegral, h1, h2, mul_pow, mul_left_comm _ (c ^ _),
    mul_div_mul_left _ _ (pow_ne_zero _ hc)]

/-- In genus zero a single part `d` on the axis `i` gives
`-√-1 / d² * ∏ (d w_(i+1) + b w_i) / ((d - 1)! w_i ^ (d - 1))`, the product over `1 ≤ b < d`. -/
theorem threePartitionHodgeIntegral_one_part (I : K) (w : Fin 3 → K) (i : Fin 3) (hw : w i ≠ 0)
    {d : ℕ} (hd : 0 < d) :
    threePartitionHodgeIntegral I 0 w ![i] ![d] =
      -I / (d : K) ^ 2 * ((∏ b ∈ Icc 1 (d - 1), ((d : K) * w (i + 1) + (b : K) * w i)) /
        (((d - 1).factorial : K) * w i ^ (d - 1))) := by
  have := algebraRat.charZero K
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h1 : Nat.card {e : Equiv.Perm (Fin 1) // ![i] ∘ e = ![i] ∧ ![d] ∘ e = ![d]} = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨1, rfl, rfl⟩⟩
  have h2 : vertexContribution 0 w (fun j => (w (![i] j), ![d] j)) = ((d : K) ^ 2)⁻¹ := by
    simp [vertexContribution]
  rw [threePartitionHodgeIntegral, h1, h2, show (-I) ^ Nat.succ 0 = -I from pow_one _, Nat.cast_one]
  simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, Matrix.cons_val_zero]
  generalize ∏ b ∈ Icc 1 (d - 1), ((d : K) * w (i + 1) + (b : K) * w i) = P
  field_simp

end GromovWitten.LocalizationSanity

/-! ### The integral of three partitions at `τ = 1` -/

namespace Supplements.LocalizationSanity

open Finset GromovWitten GromovWitten.LocalizationSanity

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **Equal weights unite their partitions**: for `w₀ = w₁`, as at `τ = 1` on lllz p.61, the parts
on the first axis may be counted on the second. -/
theorem vertex_unite (g : ℕ) {w : Fin 3 → K} (hw : w 0 = w 1) {m : ℕ} (a : Fin m → Fin 3)
    (d : Fin m → ℕ) :
    vertexContribution g w (fun j => (w (a j), d j)) =
      vertexContribution g w fun j => (w (if a j = 0 then 1 else a j), d j) := by
  congr 1
  funext j
  split_ifs with h
  · rw [h, hw]
  · rfl

/-- The vertex of a component lies in every ring of functions in which the weights are units. -/
theorem vertex_mem (S : Subalgebra ℚ K) {g m : ℕ} (h : g = 0 → m ≠ 1 ∧ m ≠ 2) {w : Fin 3 → K}
    (hw : ∀ i, w i ∈ S ∧ (w i)⁻¹ ∈ S) {flag : Fin m → K × ℕ} (hf : ∀ j, (flag j).1⁻¹ ∈ S) :
    vertexContribution g w flag ∈ S := by
  rw [vertexContribution, if_neg (by tauto), if_neg (by tauto)]
  refine S.mul_mem ?_ (S.sum_mem fun k _ => S.mul_mem (S.prod_mem fun j _ => ?_) ?_)
  · cases m with
    | zero => simpa using S.prod_mem fun i _ => (hw i).2
    | succ m =>
      rw [Nat.cast_succ, add_sub_cancel_right, zpow_natCast]
      exact S.pow_mem (S.prod_mem fun i _ => (hw i).1) m
  · rw [div_eq_mul_inv, ← inv_pow]
    exact S.mul_mem (S.pow_mem (natCast_mem S _) _) (S.pow_mem (hf j) _)
  · have e := map_hodgeIntegral (S.val : S →+* K) g (univ.val.map fun j => (k j : ℕ))
      (∏ i, dualHodgePolynomial g (⟨w i, (hw i).1⟩ : S))
    simp only [map_prod, map_dualHodgePolynomial] at e
    exact e ▸ Subtype.property _

/-- **The pole at `τ = 1`** (lllz p.60): the integral `I_(g,μ)(τ)`, a rational function of `τ`, has
one just for `g = 0` and the triples `((e), ∅, (2e))` and `(∅, (e), (2e))`, that is for two parts of
which one lies on the third axis and is twice the other, on another axis. -/
theorem vertex_pole_iff (g : ℕ) {m : ℕ} (a : Fin m → Fin 3) {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) :
    (vertexContribution g ![1, RatFunc.X, -RatFunc.X - 1] fun j =>
        ((![1, RatFunc.X, -RatFunc.X - 1] : Fin 3 → RatFunc ℚ) (a j), d j)).denom.eval 1 = 0 ↔
      g = 0 ∧ m = 2 ∧ ∃ i j, a i ≠ 2 ∧ a j = 2 ∧ d j = 2 * d i := by
  let S : Subalgebra ℚ (RatFunc ℚ) :=
    { carrier := {x | x.denom.eval 1 ≠ 0}
      mul_mem' := fun {x y} hx hy h => mul_ne_zero hx hy <| by
        rw [← Polynomial.eval_mul]
        exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd x y) h
      add_mem' := fun {x y} hx hy h => mul_ne_zero hx hy <| by
        rw [← Polynomial.eval_mul]
        exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd x y) h
      algebraMap_mem' := fun r => by
        have e : algebraMap ℚ (RatFunc ℚ) r = RatFunc.C r := by
          rw [eq_ratCast, ← map_ratCast (RatFunc.C : ℚ →+* RatFunc ℚ), Rat.cast_id]
        rw [Set.mem_ofPred_eq, e, RatFunc.denom_C]
        simp }
  let p : Fin 3 → Polynomial ℚ := ![1, Polynomial.X, -Polynomial.X - 1]
  have hp : (![1, RatFunc.X, -RatFunc.X - 1] : Fin 3 → RatFunc ℚ) =
      fun i => algebraMap (Polynomial ℚ) (RatFunc ℚ) (p i) := by
    funext i
    fin_cases i <;> simp [p]
  have hp1 : ∀ i, (p i).eval 1 ≠ 0 := fun i => by
    fin_cases i
    all_goals simp [p]
    norm_num
  have hp0 : ∀ i, algebraMap (Polynomial ℚ) (RatFunc ℚ) (p i) ≠ 0 := fun i =>
    RatFunc.algebraMap_ne_zero fun h => hp1 i (by rw [h, Polynomial.eval_zero])
  have hS : ∀ i, algebraMap (Polynomial ℚ) (RatFunc ℚ) (p i) ∈ S ∧
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) (p i))⁻¹ ∈ S := fun i => by
    refine ⟨?_, fun h => hp1 i ?_⟩
    · change (RatFunc.denom _).eval 1 ≠ 0
      simp
    · have := RatFunc.denom_inv_dvd (hp0 i)
      rw [RatFunc.num_algebraMap] at this
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero this h
  by_cases h1 : g = 0 ∧ m = 1
  · refine ⟨fun h => ?_, fun h => by omega⟩
    rw [vertexContribution, if_pos h1] at h
    have e : ∏ j, ((d j : RatFunc ℚ) ^ 2)⁻¹ =
        algebraMap ℚ (RatFunc ℚ) (∏ j, ((d j : ℚ) ^ 2)⁻¹) := by
      simp
    exact ((e ▸ S.algebraMap_mem _ : ∏ j, ((d j : RatFunc ℚ) ^ 2)⁻¹ ∈ S) h).elim
  by_cases h2 : g = 0 ∧ m = 2
  · obtain ⟨rfl, rfl⟩ := h2
    let P : Polynomial ℚ := (d 0 : Polynomial ℚ) * p (a 1) + (d 1 : Polynomial ℚ) * p (a 0)
    have h0 := hd 0
    have h1 := hd 1
    have hP1 : P.eval 1 = 0 ↔ ∃ i j, a i ≠ 2 ∧ a j = 2 ∧ d j = 2 * d i := by
      simp only [P, Fin.exists_fin_two, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_natCast]
      generalize a 0 = x, a 1 = y, d 0 = e, d 1 = f at *
      have he : (0 : ℚ) < e := Nat.cast_pos.2 h0
      have hf : (0 : ℚ) < f := Nat.cast_pos.2 h1
      fin_cases x <;> fin_cases y <;> simp [p]
      all_goals first
        | rw [← Nat.cast_inj (R := ℚ)]
          push_cast
          constructor <;> intro h <;> linarith
        | intro h
          linarith
    have hP : P ≠ 0 := fun h => by
      have h2 : P.eval 2 = 0 := by rw [h, Polynomial.eval_zero]
      have h3 : P.eval 1 = 0 := by rw [h, Polynomial.eval_zero]
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast] at h2 h3
      generalize a 0 = x, a 1 = y, d 0 = e, d 1 = f at *
      have he : (0 : ℚ) < e := Nat.cast_pos.2 h0
      have hf : (0 : ℚ) < f := Nat.cast_pos.2 h1
      fin_cases x <;> fin_cases y <;> simp [p] at h2 h3 <;> linarith
    have hv : vertexContribution 0 (fun i => algebraMap (Polynomial ℚ) (RatFunc ℚ) (p i)) (fun j =>
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (p (a j)), d j)) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (p 1 * p 2) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (p (a 0) * p (a 1) * P) := by
      have e : (fun j => (algebraMap (Polynomial ℚ) (RatFunc ℚ) (p (a j)), d j)) =
          ![(algebraMap (Polynomial ℚ) (RatFunc ℚ) (p (a 0)), d 0),
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (p (a 1)), d 1)] := by
        funext j
        fin_cases j <;> rfl
      rw [e, vertex_node _ (hp0 _) (hp0 _)]
      simp only [P, map_mul, map_add, map_natCast]
      simp only [p, Matrix.cons_val_zero, map_one, one_mul]
      ring
    rw [hp, hv, ← hP1]
    have hp0' : ∀ i, p i ≠ 0 := fun i h => hp1 i (by rw [h, Polynomial.eval_zero])
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [hp1] using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
        (RatFunc.denom_div_dvd (p 1 * p 2) (p (a 0) * p (a 1) * P)) h
    · have := congrArg (Polynomial.eval 1) ((RatFunc.num_mul_eq_mul_denom_iff
        (mul_ne_zero (mul_ne_zero (hp0' _) (hp0' _)) hP)).2 rfl :
          RatFunc.num _ * (p (a 0) * p (a 1) * P) = p 1 * p 2 * RatFunc.denom _)
      simpa [hp1, h.2.2] using this
  · refine ⟨fun h => ?_, fun h => (h2 ⟨h.1, h.2.1⟩).elim⟩
    rw [hp] at h
    exact (vertex_mem S (by tauto) hS (fun j => (hS (a j)).2) h).elim

end Supplements.LocalizationSanity

end
