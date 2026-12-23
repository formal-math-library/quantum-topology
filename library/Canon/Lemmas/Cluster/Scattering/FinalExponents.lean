/-
Finitely many broken lines share a final exponent.
-/
import Canon.Lemmas.Cluster.Scattering.LineSum
import Canon.Lemmas.Cluster.Scattering.Rescale

/-!
# Broken lines with a given final exponent

Traced back from its end point, a broken line is determined by the walls at which it bends and the
multiples of their exponents that it takes up.  Only finitely many of these add up to a given final
exponent, so every coefficient of a theta function is a finite sum over broken lines: the infinite
sum of the source makes sense formally.

## Main results

* `Cluster.ScatteringDiagram.exists_quantumTheta_eq_sum`: the coefficients of quantum theta
  functions.
* `Cluster.ScatteringDiagram.exists_multiplierTheta_eq_sum`: the coefficients of theta functions for
  fixed data with multipliers.
-/

namespace Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

namespace ScatteringDiagram

section Quantum

variable {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k} {q : kˣ} {m₀ : ι → ℤ}

omit [DecidableEq ι] in
/-- A monomial of height zero on the normal of the walls does not bend. -/
theorem wallHeight_ne_zero_of_bendCoeff_ne_zero {x : ι → ℝ} {n : ex →₀ ℕ} {m : ι → ℤ} {j : ℕ}
    (hj : 0 < j) (h : 𝔇.bendCoeff q x n m j ≠ 0) : wallHeight n m ≠ 0 := by
  refine fun h0 => h ?_
  have h1 : (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)),
      wallFactor q W.series (wallHeight n m)) = 1 :=
    finprod_eq_one_of_forall_eq_one fun W => by
      classical
      rw [finprod_eq_if, h0]
      simp [wallFactor]
  rw [bendCoeff, h1, PowerSeries.coeff_one, if_neg hj.ne', mul_zero]

/-- Finitely many lines arrive at a point with a given exponent. -/
theorem finite_setOf_isLineTo (ν : ex →₀ ℕ) (y : ι → ℝ) :
    {l | IsLineTo 𝔇 q m₀ y l ∧ lastExponent m₀ l = m₀ + wallExponent B ν}.Finite := by
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν y with
  | _ N ih =>
    subst hN
    set r := m₀ + wallExponent B ν with hr
    let s (n : ex →₀ ℕ) : ℝ := -intPairing (wallNormal n) y / (wallHeight n r : ℝ)
    let F (p : (ex →₀ ℕ) × ℕ) (l : List (ℝ × k × (ι → ℤ))) : List (ℝ × k × (ι → ℤ)) :=
      shiftBends (-s p.1) l ++ [(-s p.1, lastCoeff l *
        𝔇.bendCoeff q (bendPoint y r p.1) p.1 (lastExponent m₀ l) p.2, r)]
    refine ((Set.finite_singleton []).union ((bendDegrees ν).finite_toSet.biUnion fun p hp =>
      (ih _ (degree_sub_lt_of_mem_bendDegrees hp) (ν - p.2 • p.1) (bendPoint y r p.1) rfl).image
        (F p))).subset ?_
    rintro l ⟨hl, hlast⟩
    obtain rfl | ⟨l', b, rfl⟩ := List.eq_nil_or_concat' l
    · exact Or.inl rfl
    have hb : b.2.2 = r := by simpa [lastExponent] using hlast
    obtain ⟨-, hline, -, n, hn, j, hj, he, hc, hc0⟩ := isLineTo_append_singleton.1 hl
    rw [hb] at hline hn he hc
    have hne := right_ne_zero_of_mul (hc ▸ hc0)
    obtain ⟨W, hW, hWx⟩ := 𝔇.exists_wall_of_bendCoeff_ne_zero hj hne
    have hnW := hn W hW hWx
    have hh : (wallHeight n r : ℝ) ≠ 0 := by
      rw [he, ← wallExponent_nsmul, wallHeight_add_nsmul W.skew]
      exact_mod_cast wallHeight_ne_zero_of_bendCoeff_ne_zero hj hne
    have hs : s n = -b.1 := by
      have hx := W.intPairing_eq_zero hWx
      rw [hnW, intPairing_add_right, intPairing_smul_right, intPairing_intCast,
        dotProduct_comm] at hx
      rw [div_eq_iff hh, wallHeight]
      linarith
    have hpt : bendPoint y r n = y + (-b.1) • fun i => (r i : ℝ) := by rw [← hs]; rfl
    obtain ⟨μ, hμ⟩ := hline.exists_lastExponent_eq
    rw [lastExponent_shiftBends] at hμ
    have hν : ν = μ + j • n := by
      rw [hμ, add_assoc, ← wallExponent_nsmul, ← wallExponent_add] at he
      exact Finsupp.ext fun i => Int.ofNat.inj (congrFun (W.injective (add_left_cancel he)) i)
    refine Or.inr (Set.mem_biUnion (x := (n, j)) (Finset.mem_coe.2 (mem_bendDegrees.2
      ⟨hj, hnW ▸ W.normal_primitive, hν ▸ le_add_self⟩)) ⟨shiftBends (-b.1) l', ⟨?_, ?_⟩, ?_⟩)
    · rwa [hpt]
    · rw [lastExponent_shiftBends, hμ, hν, add_tsub_cancel_right]
    · simp only [F, hs, neg_neg, shiftBends_shiftBends, neg_add_cancel, shiftBends_zero,
        lastCoeff_shiftBends, lastExponent_shiftBends, hpt]
      rw [← hc, ← hb]

variable {Q : ι → ℝ}

/-- Finitely many quantum broken lines share a final exponent. -/
theorem finite_setOf_quantumBrokenLine (a : ι → ℤ) :
    {γ : QuantumBrokenLine 𝔇 q m₀ Q | γ.finalExponent = a}.Finite := by
  by_cases ha : ∃ ν, a = m₀ + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    exact Set.Finite.of_finite_image ((finite_setOf_isLineTo ν Q).subset (Set.image_subset_iff.2
      fun γ hγ => ⟨⟨γ.times_increasing, γ.times_neg, γ.bend_rule⟩, hγ⟩)) bends_injective.injOn
  · refine Set.finite_empty.subset fun γ hγ => ha ?_
    obtain ⟨ν, hν⟩ := IsLineTo.exists_lastExponent_eq (𝔇 := 𝔇) (q := q)
      ⟨γ.times_increasing, γ.times_neg, γ.bend_rule⟩
    exact ⟨ν, hγ.symm.trans hν⟩

/-- **The coefficients of a quantum theta function are finite sums over broken lines.** -/
theorem exists_quantumTheta_eq_sum (hm : m₀ ≠ 0) (a : ι → ℤ) :
    ∃ s : Finset (QuantumBrokenLine 𝔇 q m₀ Q), (∀ γ, γ ∈ s ↔ γ.finalExponent = a) ∧
      𝔇.quantumTheta q Q m₀ a = ∑ γ ∈ s, γ.finalCoeff := by
  have h := finite_setOf_quantumBrokenLine (𝔇 := 𝔇) (q := q) (m₀ := m₀) (Q := Q) a
  refine ⟨h.toFinset, fun γ => h.mem_toFinset, ?_⟩
  rw [quantumTheta, if_neg hm, ← finsum_mem_coe_finset, h.coe_toFinset]
  exact finsum_congr fun γ => (finsum_eq_if ..).symm

end Quantum

/-- **The coefficients of a theta function are finite sums over broken lines**: finitely many lines
for `m₀` with end point `Q` have the final exponent `a`, and the coefficient of `z ^ a` is the sum
of their final coefficients. -/
theorem exists_multiplierTheta_eq_sum {k : Type*} [Field k] [CharZero k]
    {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {m₀ : ι → ℤ} {Q : ι → ℝ} (hm : m₀ ≠ 0) (a : ι → ℤ) :
    ∃ s : Finset (MultiplierBrokenLine 𝔇 d m₀ Q), (∀ γ, γ ∈ s ↔ γ.finalExponent = a) ∧
      𝔇.multiplierTheta d Q m₀ a = ∑ γ ∈ s, γ.finalCoeff := by
  have h : {γ : MultiplierBrokenLine 𝔇 d m₀ Q | γ.finalExponent = a}.Finite := by
    obtain h | ⟨⟨γ₀⟩⟩ := isEmpty_or_nonempty (MultiplierBrokenLine 𝔇 d m₀ Q)
    · exact Set.toFinite _
    · exact (finite_setOf_quantumBrokenLine a).preimage
        (rescaleLineEquiv (𝔇 := 𝔇) (Q := Q) γ₀.hasMultipliers γ₀.initial_mem).injective.injOn
  refine ⟨h.toFinset, fun γ => h.mem_toFinset, ?_⟩
  rw [multiplierTheta, if_neg hm, ← finsum_mem_coe_finset, h.coe_toFinset]
  exact finsum_congr fun γ => (finsum_eq_if ..).symm

end ScatteringDiagram

end Cluster
