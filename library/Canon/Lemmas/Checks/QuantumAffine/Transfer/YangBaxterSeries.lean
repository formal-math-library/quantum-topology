import Canon.Lemmas.GarsideBaxter.Transfer.RMatrixFamily

/-!
# The Yang–Baxter equation of the quasi-R-matrix

The components `Θ_β` in two of the factors of `U_q(𝔟) ⊗ U_q ⊗ U_q` are the coefficients of series
in variables `x_o` and `y_o`, which record the degrees in the first and the last factor.  Each of
the series exchanges sums of the elements `1 ⊗ 1 ⊗ e_o`, `1 ⊗ e_o ⊗ k_o^{±1}` and
`e_o ⊗ k_o^{±1} ⊗ k_o^{±1}`, so the two products of the Yang–Baxter equation exchange the same sums.
The difference is zero because no element of negative degree commutes with all `e_o`.

## Main definitions

* `Checks.QuantumAffine.TripleProduct`, with the maps `firstLeg`, `outerLeg` and `lastLeg`.
* `Checks.QuantumAffine.firstSeries`, `outerSeries`, `lastSeries`: the three series.

## Main statements

* `Checks.QuantumAffine.firstSeries_mul_outerSeries_mul_lastSeries`: the equation for the series.
* `Checks.QuantumAffine.sum_firstLeg_mul`: the equation for the components.
-/

open TensorProduct QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Transfer
open _root_.QuantumAffine

namespace Checks.QuantumAffine

section Series

open MvPowerSeries Finsupp

variable {σ R : Type*} [Ring R]

/-- A recursion for commutators of the coefficients of a series. -/
theorem semiconjBy_series {G : MvPowerSeries σ R} {o : σ} {E a b : R}
    (h0 : ∀ β : σ →₀ ℕ, β o = 0 → Commute (coeff β G) E)
    (h1 : ∀ β : σ →₀ ℕ, coeff (β + single o 1) G * E - E * coeff (β + single o 1) G =
      b * coeff β G - coeff β G * a) :
    SemiconjBy G (C E + X o * C a) (C E + X o * C b) := by
  refine MvPowerSeries.ext fun β => ?_
  rw [mul_add, add_mul, ← mul_assoc, ← X_mul, mul_assoc, mul_assoc, map_add, map_add,
    coeff_mul_C, coeff_C_mul, X_def, coeff_monomial_mul, coeff_monomial_mul]
  split_ifs with h
  · obtain ⟨γ, rfl⟩ := exists_add_of_le h
    rw [add_tsub_cancel_left, one_mul, one_mul, coeff_mul_C, coeff_C_mul, add_comm (single o 1)]
    exact (sub_eq_sub_iff_add_eq_add.1 (h1 γ)).trans (add_comm _ _)
  · rw [(h0 β (by simpa [Finsupp.single_le_iff] using h)).eq]

/-- Addition of a constant that commutes with the series. -/
theorem semiconjBy_series_add {G : MvPowerSeries σ R} {o : σ} {E a b c : R}
    (h0 : ∀ β : σ →₀ ℕ, β o = 0 → Commute (coeff β G) E)
    (h1 : ∀ β : σ →₀ ℕ, coeff (β + single o 1) G * E - E * coeff (β + single o 1) G =
      b * coeff β G - coeff β G * a)
    (hc : ∀ β, Commute (coeff β G) c) :
    SemiconjBy G (C E + X o * C (a + c)) (C E + X o * C (b + c)) :=
  semiconjBy_series h0 fun β => by
    rw [h1, add_mul, mul_add, (hc β).eq, add_sub_add_right_eq_sub]

/-- The same for a constant. -/
theorem semiconjBy_C {P E a b : R} (h : SemiconjBy P a b) (h' : Commute P E) (o : σ) :
    SemiconjBy (C P) (C E + X o * C a) (C E + X o * C b) :=
  SemiconjBy.add_right (h'.map C) (SemiconjBy.mul_right (commute_X _ o) (h.map C))

/-- A sum over the pairs `β + γ = n` with `β ≤ m`. -/
theorem sum_antidiagonal_ite {M : Type*} [AddCommMonoid M] [Fintype σ] [DecidableEq σ]
    (m n : σ → ℕ) (t : (σ → ℕ) → (σ → ℕ) → M) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (equivFunOnFinite.symm n),
      if p.1 ≤ equivFunOnFinite.symm m then t p.1 p.2 else 0) =
        ∑ β ∈ Finset.Iic (m ⊓ n), t β (n - β) := by
  have h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (equivFunOnFinite.symm n),
      ⇑p.1 ≤ n ∧ ⇑p.2 = n - ⇑p.1 := fun p hp => by
    have e : n = ⇑p.1 + ⇑p.2 := by
      rw [← Finsupp.coe_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]; rfl
    exact ⟨e ▸ le_self_add, funext fun i => by simp [e]⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun p => ⇑p.1)
    (fun β => (equivFunOnFinite.symm β, equivFunOnFinite.symm (n - β))) (fun p hp => ?_)
      (fun β hβ => ?_) (fun p hp => ?_) (fun _ _ => rfl) fun p hp => ?_
  · obtain ⟨hp, hm⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_Iic.2 (le_inf hm (h p hp).1)
  · obtain ⟨hm, hn⟩ := le_inf_iff.1 (Finset.mem_Iic.1 hβ)
    exact Finset.mem_filter.2 ⟨Finset.HasAntidiagonal.mem_antidiagonal.2
      (DFunLike.coe_injective (funext fun i => add_tsub_cancel_of_le (hn i))), hm⟩
  · exact Prod.ext (DFunLike.coe_injective rfl)
      (DFunLike.coe_injective (h p (Finset.mem_filter.1 hp).1).2.symm)
  · rw [(h p (Finset.mem_filter.1 hp).1).2]

/-- A series that satisfies a recursion for commutators is zero if no coefficient but zero commutes
with the elements `E_o`. -/
theorem eq_zero_of_semiconjBy {Z : MvPowerSeries σ R} {E a b : σ → R}
    (hZ : ∀ o, SemiconjBy Z (C (E o) + X o * C (a o)) (C (E o) + X o * C (b o)))
    (h0 : coeff 0 Z = 0)
    (h : ∀ β ≠ 0, (∀ o, Commute (coeff β Z) (E o)) → coeff β Z = 0) : Z = 0 := by
  refine MvPowerSeries.ext fun β => ?_
  rw [map_zero]
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    rcases eq_or_ne β 0 with rfl | hβ
    · exact h0
    refine h β hβ fun o => ?_
    have hc := congrArg (coeff β) (hZ o).eq
    rw [mul_add, add_mul, ← mul_assoc, ← X_mul, mul_assoc, mul_assoc, map_add, map_add,
      coeff_mul_C, coeff_C_mul, X_def, coeff_monomial_mul, coeff_monomial_mul] at hc
    split_ifs at hc with ho
    · obtain ⟨γ, rfl⟩ := exists_add_of_le ho
      have hγ := ih γ (lt_add_of_pos_left γ (pos_iff_ne_zero.2 (by simp)))
      simp only [add_tsub_cancel_left, coeff_mul_C, coeff_C_mul, hγ, zero_mul, mul_zero,
        add_zero] at hc
      exact hc
    · rwa [add_zero, add_zero] at hc

end Series

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The algebra `U_q(𝔟) ⊗ U_q ⊗ U_q`. -/
def TripleProduct : Type :=
  (borel C q ⊗[ℂ] QuantumLoop C q) ⊗[ℂ] QuantumLoop C q

noncomputable instance : Ring (TripleProduct C q) :=
  inferInstanceAs (Ring ((borel C q ⊗[ℂ] QuantumLoop C q) ⊗[ℂ] QuantumLoop C q))

noncomputable instance : Algebra ℂ (TripleProduct C q) :=
  inferInstanceAs (Algebra ℂ ((borel C q ⊗[ℂ] QuantumLoop C q) ⊗[ℂ] QuantumLoop C q))

/-- The map `x ↦ x₁₂` to the triple product. -/
noncomputable def firstLeg : borel C q ⊗[ℂ] QuantumLoop C q →ₐ[ℂ] TripleProduct C q :=
  Algebra.TensorProduct.includeLeft

/-- The map `x ↦ x₁₃` to the triple product. -/
noncomputable def outerLeg : borel C q ⊗[ℂ] QuantumLoop C q →ₐ[ℂ] TripleProduct C q :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id ℂ _)

/-- The map `x ↦ x₂₃` to the triple product. -/
noncomputable def lastLeg : borel C q ⊗[ℂ] QuantumLoop C q →ₐ[ℂ] TripleProduct C q :=
  Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight.comp (borel C q).val)
    (AlgHom.id ℂ _)

variable {C q}

/-- A tensor of three factors. -/
noncomputable def triple (a : borel C q) (b c : QuantumLoop C q) : TripleProduct C q :=
  (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c

/-- The product of tensors. -/
theorem triple_mul_triple (a a' : borel C q) (b b' c c' : QuantumLoop C q) :
    triple a b c * triple a' b' c' = triple (a * a') (b * b') (c * c') := by
  change ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) * ((a' ⊗ₜ[ℂ] b') ⊗ₜ[ℂ] c') = (_ ⊗ₜ[ℂ] _) ⊗ₜ[ℂ] _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The map `x ↦ x₁₂` on tensors. -/
theorem firstLeg_tmul (a : borel C q) (b : QuantumLoop C q) :
    firstLeg C q (a ⊗ₜ b) = triple a b 1 := rfl

/-- The map `x ↦ x₁₃` on tensors. -/
theorem outerLeg_tmul (a : borel C q) (c : QuantumLoop C q) :
    outerLeg C q (a ⊗ₜ c) = triple a 1 c := rfl

/-- The map `x ↦ x₂₃` on tensors. -/
theorem lastLeg_tmul (b : borel C q) (c : QuantumLoop C q) :
    lastLeg C q (b ⊗ₜ c) = triple 1 b c := rfl

/-- The missing factor commutes with a leg. -/
theorem commute_leg (x : borel C q ⊗[ℂ] QuantumLoop C q) (a : borel C q) (b c : QuantumLoop C q) :
    Commute (firstLeg C q x) (triple 1 1 c) ∧ Commute (outerLeg C q x) (triple 1 b 1) ∧
      Commute (lastLeg C q x) (triple a 1 1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Commute.zero_left, and_self]
  | tmul a b =>
    simp only [firstLeg_tmul, outerLeg_tmul, lastLeg_tmul, Commute, SemiconjBy, triple_mul_triple,
      mul_one, one_mul, and_self]
  | add x y hx hy =>
    simp only [map_add]
    exact ⟨hx.1.add_left hy.1, hx.2.1.add_left hy.2.1, hx.2.2.add_left hy.2.2⟩

section Elements

variable (e₀ : borel C q) (o : Option I)

/-- The element `x_o (e_o ⊗ k_o^s ⊗ k_o^t)`. -/
noncomputable def nodeFirst (s t : ℤˣ) : MvPowerSeries (Option I) (TripleProduct C q) :=
  .X o * .C (triple (nodeE C q e₀ o) (nodeK C q s o) (nodeK C q t o))

/-- The element `1 ⊗ e_o ⊗ k_o^t`. -/
noncomputable def nodeSecond (t : ℤˣ) : MvPowerSeries (Option I) (TripleProduct C q) :=
  .C (triple 1 (nodeE C q e₀ o) (nodeK C q t o))

/-- The element `1 ⊗ 1 ⊗ e_o`. -/
noncomputable def nodeThird : MvPowerSeries (Option I) (TripleProduct C q) :=
  .C (triple 1 1 (nodeE C q e₀ o))

end Elements

section Exchange

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

variable (Θ) in
/-- The series `∑ x ^ β Θ_β` in the first two factors. -/
noncomputable def firstSeries : MvPowerSeries (Option I) (TripleProduct C q) :=
  fun β => firstLeg C q (Θ β)

variable (Θ) in
/-- The series `∑ x ^ β y ^ β Θ_β k^{sβ}`, with `Θ_β` in the outer factors and `k` in the middle. -/
noncomputable def outerSeries (s : ℤˣ) :
    MvPowerSeries (Option I) (MvPowerSeries (Option I) (TripleProduct C q)) :=
  fun β => .monomial β
    (outerLeg C q (Θ β) * triple 1 (torus C q ((s : ℤ) • degreeRoot C β)) 1)

variable (Θ) in
/-- The series `∑ y ^ β Θ_β` in the last two factors. -/
noncomputable def lastSeries :
    MvPowerSeries (Option I) (MvPowerSeries (Option I) (TripleProduct C q)) :=
  fun β => .C (lastLeg C q (Θ β))

variable (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (o : Option I)
include hΘ

/-- The exchange relation in the first two factors. -/
theorem semiconjBy_firstSeries (t : ℤˣ) :
    SemiconjBy (firstSeries Θ) (nodeSecond e₀ o t + nodeFirst e₀ o (-1) t)
      (nodeSecond e₀ o t + nodeFirst e₀ o 1 t) := by
  have hk := fun x => (commute_leg (C := C) (q := q) x 1 1 (nodeK C q t o)).1
  have ht : ∀ (a : borel C q) (b : QuantumLoop C q), triple a b (nodeK C q t o : QuantumLoop C q) =
      firstLeg C q (a ⊗ₜ b) * triple 1 1 (nodeK C q t o) := fun a b => by
    rw [firstLeg_tmul, triple_mul_triple, mul_one, mul_one, one_mul]
  generalize triple (C := C) (q := q) 1 1 (nodeK C q t o) = k at hk ht
  refine semiconjBy_series (fun β hβ => ?_) fun β => ?_
  · rw [ht]
    exact ((commute_nodeE hΘ hβ).map (firstLeg C q)).mul_right (hk _)
  · change firstLeg C q (Θ ⇑(β + _)) * _ - _ * firstLeg C q (Θ ⇑(β + _)) =
      _ * firstLeg C q (Θ β) - firstLeg C q (Θ β) * _
    have h := congrArg (firstLeg C q) (commutator_nodeE hΘ β o)
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul] at h
    have e : ∀ x y, firstLeg C q x * k * firstLeg C q y = firstLeg C q x * firstLeg C q y * k :=
      fun x y => by rw [mul_assoc, ← (hk y).eq, mul_assoc]
    rw [ht, ht, ht, Finsupp.coe_add, Finsupp.single_eq_pi_single, e, e, ← mul_assoc, ← mul_assoc,
      ← sub_mul, ← sub_mul, h]

/-- The exchange relation in the last two factors. -/
theorem semiconjBy_lastSeries (s : ℤˣ) :
    SemiconjBy (lastSeries Θ)
      (.C (nodeThird e₀ o) + .X o * .C (nodeSecond e₀ o (-1) + nodeFirst e₀ o s s))
      (.C (nodeThird e₀ o) + .X o * .C (nodeSecond e₀ o 1 + nodeFirst e₀ o s s)) := by
  refine semiconjBy_series_add (fun β hβ => ?_) (fun β => ?_) fun β => ?_
  · exact ((commute_nodeE hΘ hβ).map (lastLeg C q)).map MvPowerSeries.C
  · change MvPowerSeries.C (lastLeg C q (Θ ⇑(β + _))) * _ -
        _ * MvPowerSeries.C (lastLeg C q (Θ ⇑(β + _))) =
      _ * MvPowerSeries.C (lastLeg C q (Θ β)) - MvPowerSeries.C (lastLeg C q (Θ β)) * _
    have h := congrArg (fun x => MvPowerSeries.C (σ := Option I) (lastLeg C q x))
      (commutator_nodeE hΘ β o)
    simp only [map_sub, map_mul] at h
    rw [Finsupp.coe_add, Finsupp.single_eq_pi_single]
    exact h
  · refine (MvPowerSeries.commute_X _ o).mul_right (Commute.map ?_ MvPowerSeries.C)
    have h := (commute_leg (Θ β) (nodeE C q e₀ o) 1 1).2.2.mul_right ((commute_torus_tmul_torus hΘ
      ((s : ℤ) • GarsideBaxter.Loop.affineRoot C o) β).map (lastLeg C q)).symm
    rwa [lastLeg_tmul, triple_mul_triple, mul_one, one_mul, ← nodeK_eq_torus] at h

/-- `k^{sβ}` in the middle and `Θ_β` in the outer factors commute with `1 ⊗ e_o ⊗ k_o⁻ˢ`. -/
theorem commute_outerLeg_mul (s : ℤˣ) (β : Option I → ℕ) :
    Commute (outerLeg C q (Θ β) * triple 1 (torus C q ((s : ℤ) • degreeRoot C β)) 1)
      (triple 1 (nodeE C q e₀ o) (nodeK C q (-s) o)) := by
  have h := mem_span_tmul hΘ β
  generalize Θ β = x at h ⊢
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, -, y, hy, rfl⟩ := ht
    have hp := rMatrix_nodePair hΘ
    have hc : pairQ C q ((s : ℤ) • degreeRoot C β) (GarsideBaxter.Loop.affineRoot C o) =
        pairQ C q (((-s : ℤˣ) : ℤ) • GarsideBaxter.Loop.affineRoot C o) (-degreeRoot C β) := by
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp [pairQ_neg_left, pairQ_neg_right, pairQ_comm (degreeRoot C β)]
    simp only [outerLeg_tmul, Commute, SemiconjBy, triple_mul_triple, mul_one, one_mul]
    rw [torus_mul_of_mem (nodeE_mem_adWeight hp o), nodeK_eq_torus,
      torus_mul_of_mem (mem_adWeight_of_mem_loweringSpan hp hy), hc]
    change (a ⊗ₜ[ℂ] (_ • _)) ⊗ₜ[ℂ] _ = (a ⊗ₜ[ℂ] _) ⊗ₜ[ℂ] (_ • _)
    rw [tmul_smul, smul_tmul]
  | zero => rw [map_zero, zero_mul]; exact Commute.zero_left _
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact hx.add_left hy
  | smul c x _ hx => rw [map_smul, smul_mul_assoc]; exact hx.smul_left c

/-- The exchange relation in the outer factors. -/
theorem semiconjBy_outerSeries (s : ℤˣ) :
    SemiconjBy (outerSeries Θ s)
      (.C (nodeThird e₀ o) + .X o * .C (nodeFirst e₀ o s (-1) + nodeSecond e₀ o (-s)))
      (.C (nodeThird e₀ o) + .X o * .C (nodeFirst e₀ o s 1 + nodeSecond e₀ o (-s))) := by
  have hC : ∀ a : TripleProduct C q,
      MvPowerSeries.C a = MvPowerSeries.monomial (0 : Option I →₀ ℕ) a := fun _ => rfl
  have hc : ∀ (β : Option I →₀ ℕ) {a b : TripleProduct C q}, Commute a b →
      Commute (MvPowerSeries.monomial β a) (MvPowerSeries.C b) := fun β a b h => by
    rw [hC, Commute, SemiconjBy, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, add_zero, zero_add, h.eq]
  refine semiconjBy_series_add (fun β hβ => ?_) (fun β => ?_) fun β => ?_
  · exact hc β (((commute_nodeE hΘ hβ).map (outerLeg C q)).mul_left
      (commute_leg (1 ⊗ₜ _) 1 _ 1).2.1.symm)
  · have hX : ∀ a : TripleProduct C q, MvPowerSeries.X o * MvPowerSeries.C a =
        MvPowerSeries.monomial (Finsupp.single o 1) a := fun a => by
      rw [hC, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, add_zero, one_mul]
    change MvPowerSeries.monomial (β + _) _ * MvPowerSeries.C _ -
        MvPowerSeries.C _ * MvPowerSeries.monomial (β + _) _ =
      MvPowerSeries.X o * MvPowerSeries.C _ * MvPowerSeries.monomial β _ -
        MvPowerSeries.monomial β _ * (MvPowerSeries.X o * MvPowerSeries.C _)
    rw [hX, hX, hC]
    simp only [MvPowerSeries.monomial_mul_monomial, add_zero, zero_add]
    rw [add_comm (Finsupp.single o 1) β, ← map_sub, ← map_sub]
    refine congrArg _ ?_
    have h := congrArg (outerLeg C q) (commutator_nodeE hΘ β o)
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul] at h
    -- the factors `k^{sβ}` and `k_o^s` in the middle
    have hk := fun x => (commute_leg (C := C) (q := q) x 1
      (torus C q ((s : ℤ) • degreeRoot C β)) 1).2.1
    have hk' := fun x => (commute_leg (C := C) (q := q) x 1 (nodeK C q s o) 1).2.1
    have ht : ∀ (a : borel C q) (c : QuantumLoop C q),
        triple a (nodeK C q s o : QuantumLoop C q) c =
          outerLeg C q (a ⊗ₜ c) * triple 1 (nodeK C q s o) 1 := fun a b => by
      rw [outerLeg_tmul, triple_mul_triple, mul_one, mul_one, one_mul]
    have hkk : triple (C := C) (q := q) 1
        (torus C q ((s : ℤ) • degreeRoot C (⇑β + Pi.single o 1))) 1 =
          triple 1 (torus C q ((s : ℤ) • degreeRoot C β)) 1 * triple 1 (nodeK C q s o) 1 := by
      rw [triple_mul_triple, one_mul, one_mul, ← Subalgebra.coe_mul, nodeK_eq_torus,
        torus_mul_torus, ← smul_add, degreeRoot_add, degreeRoot_single]
    have hkk' : Commute (triple (C := C) (q := q) 1 (torus C q ((s : ℤ) • degreeRoot C β)) 1)
        (triple 1 (nodeK C q s o) 1) := by
      rw [Commute, SemiconjBy, triple_mul_triple, triple_mul_triple, ← Subalgebra.coe_mul,
        ← Subalgebra.coe_mul, nodeK_eq_torus, (torus_comm _ _).eq]
    rw [Finsupp.coe_add, Finsupp.single_eq_pi_single, hkk]
    generalize triple (C := C) (q := q) 1 (torus C q ((s : ℤ) • degreeRoot C β)) 1 = k at *
    generalize triple (C := C) (q := q) 1 (nodeK C q s o) 1 = k' at *
    have e1 := ((hk (1 ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q))).mul_right (hk' _)).eq
    have e2 := (hk' (Θ β)).eq
    have e3 := (hk (nodeE C q e₀ o ⊗ₜ (nodeK C q (-1) o : QuantumLoop C q))).eq
    rw [ht, ht, ← outerLeg_tmul, mul_assoc, ← e1, ← mul_assoc, ← mul_assoc (outerLeg C q _),
      ← sub_mul, h, sub_mul]
    simp only [mul_assoc]
    rw [← mul_assoc k', ← e2, mul_assoc, ← hkk'.eq, ← mul_assoc k (outerLeg C q _), ← e3, mul_assoc]
  · exact hc β (commute_outerLeg_mul hΘ o s β)

end Exchange

section Graded

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

variable (C q) in
/-- The tensors of degree `-β` in the last factor. -/
noncomputable def gradedPart (f₀ : QuantumLoop C q) (β : Option I → ℕ) :
    Submodule ℂ (TripleProduct C q) :=
  Words.tensorSpan (borel C q ⊗[ℂ] QuantumLoop C q) (loweringSpan C q f₀ β)

variable (C q) in
/-- The series whose coefficients of `y ^ β` have degree `-β` in the last factor. -/
def IsGraded (f₀ : QuantumLoop C q)
    (Z : MvPowerSeries (Option I) (MvPowerSeries (Option I) (TripleProduct C q))) : Prop :=
  ∀ β γ : Option I →₀ ℕ, (Z.coeff β).coeff γ ∈ gradedPart C q f₀ β

/-- A tensor in the graded part. -/
theorem triple_mem_gradedPart (a : borel C q) (b : QuantumLoop C q) {β : Option I → ℕ}
    {y : QuantumLoop C q} (hy : y ∈ loweringSpan C q f₀ β) : triple a b y ∈ gradedPart C q f₀ β :=
  Words.tmul_mem_tensorSpan _ hy

/-- Products of graded series are graded. -/
theorem IsGraded.mul {x y : MvPowerSeries (Option I) (MvPowerSeries (Option I) (TripleProduct C q))}
    (hx : IsGraded C q f₀ x) (hy : IsGraded C q f₀ y) : IsGraded C q f₀ (x * y) := fun β γ => by
  rw [MvPowerSeries.coeff_mul, map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun r _ => ?_
  refine Words.mul_mem_tensorSpan (fun u hu u' hu' => ?_) (hx p.1 r.1) (hy p.2 r.2)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, Finsupp.coe_add]
  exact mul_mem_loweringSpan hu hu'

/-- The series in the first two factors has degree zero. -/
theorem isGraded_firstSeries : IsGraded C q f₀ (.C (firstSeries Θ)) := fun β γ => by
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h
    exact Words.tmul_mem_tensorSpan _ (Submodule.subset_span ⟨[], by simp, rfl⟩)
  · exact zero_mem _

variable (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
include hΘ

/-- The series in the outer factors is graded. -/
theorem isGraded_outerSeries (s : ℤˣ) : IsGraded C q f₀ (outerSeries Θ s) := fun β γ => by
  change (MvPowerSeries.monomial β _).coeff γ ∈ _
  rw [MvPowerSeries.coeff_monomial]
  split_ifs
  · have h := mem_span_tmul hΘ β
    generalize Θ β = x at h ⊢
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, -, y, hy, rfl⟩ := ht
      rw [outerLeg_tmul, triple_mul_triple, mul_one y]
      exact triple_mem_gradedPart _ _ hy
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  · exact zero_mem _

/-- The series in the last two factors is graded. -/
theorem isGraded_lastSeries : IsGraded C q f₀ (lastSeries Θ) := fun β γ => by
  change (MvPowerSeries.C _).coeff γ ∈ _
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · have h := mem_span_tmul hΘ β
    generalize Θ β = x at h ⊢
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, -, y, hy, rfl⟩ := ht
      exact triple_mem_gradedPart _ _ hy
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  · exact zero_mem _

/-- The exchange relation in the first two factors, with the last one added. -/
theorem semiconjBy_C_firstSeries (o : Option I) (t : ℤˣ) :
    SemiconjBy (MvPowerSeries.C (firstSeries Θ))
      (.C (nodeThird e₀ o) + .X o * .C (nodeSecond e₀ o t + nodeFirst e₀ o (-1) t))
      (.C (nodeThird e₀ o) + .X o * .C (nodeSecond e₀ o t + nodeFirst e₀ o 1 t)) := by
  refine semiconjBy_C (semiconjBy_firstSeries hΘ o t) ?_ o
  exact (MvPowerSeries.commute_monomial _).2 fun β => (commute_leg (Θ β) 1 1 _).1

/-- **The Yang–Baxter equation** of the quasi-R-matrix. -/
theorem firstSeries_mul_outerSeries_mul_lastSeries (hdet : DetectsLowering C q e₀ f₀) :
    MvPowerSeries.C (firstSeries Θ) * outerSeries Θ (-1) * lastSeries Θ =
      lastSeries Θ * outerSeries Θ 1 * MvPowerSeries.C (firstSeries Θ) := by
  refine sub_eq_zero.1 (eq_zero_of_semiconjBy (E := nodeThird e₀)
    (a := fun o => nodeSecond e₀ o (-1) + nodeFirst e₀ o (-1) (-1))
    (b := fun o => nodeSecond e₀ o 1 + nodeFirst e₀ o 1 1) (fun o => ?_) ?_ fun β hβ h => ?_)
  · have hF := fun s => semiconjBy_outerSeries hΘ o s
    simp only [add_comm (nodeFirst e₀ o _ _)] at hF
    have hF' := hF (-1)
    rw [neg_neg] at hF'
    exact (((semiconjBy_C_firstSeries hΘ o 1).mul_left hF').mul_left
      (semiconjBy_lastSeries hΘ o (-1))).sub_left
        (((semiconjBy_lastSeries hΘ o 1).mul_left (hF 1)).mul_left
          (semiconjBy_C_firstSeries hΘ o (-1)))
  · have hF : ∀ s, (outerSeries Θ s).constantCoeff = 1 := fun s => by
      change MvPowerSeries.monomial 0 (outerLeg C q (Θ 0) * triple 1
        (torus C q ((s : ℤ) • degreeRoot C (0 : Option I → ℕ))) 1) = 1
      rw [rMatrix_zero hΘ, map_one, one_mul, degreeRoot_zero, smul_zero, torus_zero]
      rfl
    have hG : (lastSeries Θ).constantCoeff = 1 := by
      change MvPowerSeries.C (lastLeg C q (Θ 0)) = 1
      rw [rMatrix_zero hΘ, map_one, map_one]
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, map_mul, map_mul, map_mul, hF,
      hF, hG, mul_one, mul_one, one_mul, one_mul, sub_self]
  · refine MvPowerSeries.ext fun γ => ?_
    refine Words.eq_zero_of_mem_tensorSpan_of_commute
      (ε := fun o => (nodeE C q e₀ o : QuantumLoop C q)) (hdet β (by simpa using hβ)) ?_ fun o => ?_
    · rw [map_sub, map_sub]
      exact sub_mem
        ((isGraded_firstSeries.mul (isGraded_outerSeries hΘ _)).mul (isGraded_lastSeries hΘ) β γ)
        (((isGraded_lastSeries hΘ).mul (isGraded_outerSeries hΘ _)).mul isGraded_firstSeries β γ)
    · exact ((MvPowerSeries.commute_monomial _).1 (h o) γ).eq.symm

/-- **The Yang–Baxter equation** of the quasi-R-matrix, by degrees. -/
theorem sum_firstLeg_mul (hdet : DetectsLowering C q e₀ f₀) (m n : Option I → ℕ) :
    ∑ β ∈ Finset.Iic (m ⊓ n), firstLeg C q (Θ (m - β)) *
        (outerLeg C q (Θ β) * triple 1 (torus C q (-degreeRoot C β)) 1) *
          lastLeg C q (Θ (n - β)) =
      ∑ β ∈ Finset.Iic (m ⊓ n), lastLeg C q (Θ (n - β)) *
        (outerLeg C q (Θ β) * triple 1 (torus C q (degreeRoot C β)) 1) *
          firstLeg C q (Θ (m - β)) := by
  have h := congrArg (fun x => (x.coeff (Finsupp.equivFunOnFinite.symm n)).coeff
    (Finsupp.equivFunOnFinite.symm m)) (firstSeries_mul_outerSeries_mul_lastSeries hΘ hdet)
  have hF : ∀ s β, (outerSeries Θ s).coeff β = .monomial β
    (outerLeg C q (Θ β) * triple 1 (torus C q ((s : ℤ) • degreeRoot C β)) 1) := fun _ _ => rfl
  have hG : ∀ β, (lastSeries Θ).coeff β = .C (lastLeg C q (Θ β)) := fun _ => rfl
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul_C,
    MvPowerSeries.coeff_mul (φ := lastSeries Θ), Finset.sum_mul, map_sum, map_sum] at h
  refine (sum_antidiagonal_ite m n fun β γ => firstLeg C q (Θ (m - β)) * (outerLeg C q (Θ β) *
    triple 1 (torus C q (-degreeRoot C β) : QuantumLoop C q) 1) *
      lastLeg C q (Θ γ)).symm.trans (Eq.trans ?_ (h.trans (Eq.trans ?_
        (sum_antidiagonal_ite m n fun β γ => lastLeg C q (Θ γ) * (outerLeg C q (Θ β) *
          triple 1 (torus C q (degreeRoot C β) : QuantumLoop C q) 1) * firstLeg C q (Θ (m - β))))))
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPowerSeries.coeff_C_mul, hF, hG, MvPowerSeries.coeff_mul_C,
      MvPowerSeries.coeff_mul_monomial, ite_mul, zero_mul, Units.val_neg, Units.val_one,
      neg_one_smul]
    rfl
  · refine Finset.sum_equiv (Equiv.prodComm _ _) (fun p => ?_) fun p _ => ?_
    · simp [add_comm]
    rw [hF, hG, mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_mul, mul_ite,
      mul_zero, Units.val_one, one_smul, ← mul_assoc]
    rfl

end Graded

end Checks.QuantumAffine
