import Canon.Associator.Hexagon
import Canon.Associator.Drinfeld.Sanity
import Canon.Lemmas.DrinfeldCategory.AssociatorEval

/-!
# Tests for the pentagon and hexagon equations

A Drinfeld associator with parameter `μ` satisfies the pentagon equation and, with `μ`, the two
hexagon equations; so do the Knizhnik–Zamolodchikov associator with `2 π i` and the series
`1 + (ε² / 24) [A, B]` with a parameter `ε` of cube zero.  The group-like series `exp A` fails
the pentagon equation, and the series `1` satisfies the hexagon equations only for `μ = 0`.
-/

namespace Associator.HexagonSanity

open PowerSeries ChordDiagram DrinfeldSanity

section General

variable {k : Type*} [CommRing k] [Algebra ℚ k] {S : Type*} [Ring S] [Algebra k S]
  {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- `exp(c (-x) T) = exp((-c) x T)`. -/
theorem expSeries_neg (c : k) (x : S) : expSeries c (-x) = expSeries (-c) x := by
  ext n
  rw [coeff_expSeries, coeff_expSeries, ← neg_one_smul k x, smul_pow, smul_smul,
    neg_pow c, mul_assoc, mul_comm (c ^ n)]

/-- A value whose exchanged value is its two-sided inverse has that as its ring inverse. -/
theorem inverse_eval (h : IsDrinfeldAssociator μ Φ) (a b : S) :
    Ring.inverse (eval Φ a b) = eval Φ b a :=
  Ring.inverse_unit ⟨eval Φ a b, eval Φ b a, h.eval_swap_mul b a, h.eval_swap_mul a b⟩

/-- The hexagon relation of a Drinfeld associator at three elements whose sum is central among
them: `Φ(b, c) exp(μ (a + c) / 2) Φ(a, b) = exp(μ c / 2) Φ(a, c) exp(μ a / 2)`. -/
theorem eval_hexagon_central (h : IsDrinfeldAssociator μ Φ) (a b c : S)
    (ha : Commute (a + b + c) a) (hb : Commute (a + b + c) b) (hc : Commute (a + b + c) c) :
    eval Φ b c * expSeries ((2⁻¹ : ℚ) • μ) (a + c) * eval Φ a b =
      expSeries ((2⁻¹ : ℚ) • μ) c * eval Φ a c * expSeries ((2⁻¹ : ℚ) • μ) a := by
  have H := congrArg (PowerSeries.map (FreeAlgebra.lift k ![a, c]).toRingHom) h.hexagon
  simp only [map_mul, Associator.map_eval, Associator.map_expSeries, map_one, map_sub, map_neg,
    FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at H
  have e : -a - c = b + -(a + b + c) := by abel
  rw [e, h.eval_add_left hb.symm.neg_right ha.symm.neg_right,
    h.eval_add_right hc.symm.neg_right hb.symm.neg_right, ← e,
    show -a - c = -(a + c) by abel] at H
  refine mul_eq_of_six_mul_eq_one H (expSeries_neg_mul_expSeries _ _) (h.eval_swap_mul b a) ?_
    (h.eval_swap_mul c b)
  have h2 := expSeries_neg_mul_expSeries ((2⁻¹ : ℚ) • μ) (-(a + c))
  rwa [← expSeries_neg, neg_neg] at h2

/-- A Drinfeld associator satisfies the pentagon equation. -/
theorem satisfiesPentagon_of_isDrinfeldAssociator (h : IsDrinfeldAssociator μ Φ) :
    SatisfiesPentagon Φ :=
  h.pentagon

omit [Algebra ℚ k] in
/-- The sum of the three chords on three strands commutes with each of them. -/
theorem commute_total (x : HorizontalAlgebra k 3)
    (hx : x = HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide) ∨
      x = HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide) ∨
      x = HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide)) :
    Commute (HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide) +
      HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide) +
      HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide)) x := by
  set p := HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide) with hp
  set q := HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide) with hq
  set r := HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide) with hr
  have r1 : Commute p (r + q) :=
    HorizontalAlgebra.chord_mul_add (k := k) (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  have r2 : Commute q (p + r) := by
    have h := HorizontalAlgebra.chord_mul_add (k := k) (1 : Fin 3) 2 0 (by decide) (by decide)
      (by decide)
    rwa [HorizontalAlgebra.chord_comm k (1 : Fin 3) 0, HorizontalAlgebra.chord_comm k (2 : Fin 3) 0]
      at h
  have r3 : Commute r (p + q) := by
    have h := HorizontalAlgebra.chord_mul_add (k := k) (0 : Fin 3) 2 1 (by decide) (by decide)
      (by decide)
    rwa [HorizontalAlgebra.chord_comm k (2 : Fin 3) 1] at h
  rcases hx with rfl | rfl | rfl
  · rw [show p + q + r = p + (r + q) by abel]
    exact (Commute.refl p).add_left r1.symm
  · rw [show p + q + r = q + (p + r) by abel]
    exact (Commute.refl q).add_left r2.symm
  · rw [show p + q + r = r + (p + q) by abel]
    exact (Commute.refl r).add_left r3.symm

/-- A Drinfeld associator with parameter `μ` satisfies both hexagon equations with `μ`. -/
theorem satisfiesHexagons_of_isDrinfeldAssociator (h : IsDrinfeldAssociator μ Φ) :
    SatisfiesHexagons μ Φ := by
  set p := HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide) with hp
  set q := HorizontalAlgebra.chord k (1 : Fin 3) 2 (by decide) with hq
  set r := HorizontalAlgebra.chord k (0 : Fin 3) 2 (by decide) with hr
  have cp : Commute (p + q + r) p := commute_total p (Or.inl rfl)
  have cq : Commute (p + q + r) q := commute_total q (Or.inr (Or.inl rfl))
  have cr : Commute (p + q + r) r := commute_total r (Or.inr (Or.inr rfl))
  have e1 : q + p + r = p + q + r := by abel
  have H1 := eval_hexagon_central h q p r (e1 ▸ cq) (e1 ▸ cp) (e1 ▸ cr)
  have H2 := eval_hexagon_central h p q r cp cq cr
  unfold SatisfiesHexagons
  rw [← hp, ← hq, ← hr, inverse_eval h, inverse_eval h, inverse_eval h]
  constructor
  · rw [add_comm r q]
    calc expSeries ((2⁻¹ : ℚ) • μ) (q + r)
        = eval Φ r p * (eval Φ p r * expSeries ((2⁻¹ : ℚ) • μ) (q + r) * eval Φ q p) *
            eval Φ p q := by
          simp only [mul_assoc]
          rw [h.eval_swap_mul p q, mul_one, ← mul_assoc, h.eval_swap_mul p r, one_mul]
      _ = _ := by rw [H1]; simp only [mul_assoc]
  · calc expSeries ((2⁻¹ : ℚ) • μ) (p + r)
        = eval Φ r q * (eval Φ q r * expSeries ((2⁻¹ : ℚ) • μ) (p + r) * eval Φ p q) *
            eval Φ q p := by
          simp only [mul_assoc]
          rw [h.eval_swap_mul q p, mul_one, ← mul_assoc, h.eval_swap_mul q r, one_mul]
      _ = _ := by rw [H2]; simp only [mul_assoc]

/-- For a parameter `ε` of cube zero the series `1 + (ε² / 24) [A, B]` satisfies the hexagon
equations with `ε`. -/
theorem satisfiesHexagons_one_add_smul_comm {ε : k} (hε : ε ^ 3 = 0) :
    SatisfiesHexagons ε
      (1 + ((24⁻¹ : ℚ) • ε ^ 2) • (gen k (0 : Fin 2) * gen k 1 - gen k 1 * gen k 0)) :=
  satisfiesHexagons_of_isDrinfeldAssociator (isDrinfeldAssociator_one_add_smul_comm hε)

/-- For a parameter `ε` of cube zero the series `1 + (ε² / 24) [A, B]` satisfies the pentagon
equation. -/
theorem satisfiesPentagon_one_add_smul_comm {ε : k} (hε : ε ^ 3 = 0) :
    SatisfiesPentagon
      (1 + ((24⁻¹ : ℚ) • ε ^ 2) • (gen k (0 : Fin 2) * gen k 1 - gen k 1 * gen k 0)) :=
  satisfiesPentagon_of_isDrinfeldAssociator (isDrinfeldAssociator_one_add_smul_comm hε)

omit [Algebra ℚ k] in
/-- The series `1` satisfies the pentagon equation. -/
theorem satisfiesPentagon_one :
    SatisfiesPentagon (1 : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) := by
  simp only [SatisfiesPentagon, eval_one, mul_one]

/-- With the parameter `0` the series `1` satisfies the hexagon equations. -/
theorem satisfiesHexagons_zero_one :
    SatisfiesHexagons (0 : k) (1 : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :=
  satisfiesHexagons_of_isDrinfeldAssociator isDrinfeldAssociator_zero_one

omit [Algebra ℚ k] in
/-- The value at `a`, `b` of the series `1 + c [A, B]` is `1 + c [a, b] T²`. -/
theorem eval_one_add_smul_bracket (c : k) (a b : S) :
    eval (1 + c • (gen k (0 : Fin 2) * gen k 1 - gen k 1 * gen k 0)) a b =
      1 + monomial 2 (c • (a * b - b * a)) := by
  rw [eval_add, DrinfeldSanity.eval_one, eval_smul, eval_sub, eval_mul, eval_mul, eval_gen_zero,
    eval_gen_one, monomial_mul_monomial, monomial_mul_monomial, ← map_sub]
  congr 1
  ext d
  simp only [PowerSeries.coeff_smul, coeff_monomial]
  split_ifs <;> simp

omit [Algebra ℚ k] in
/-- For `c` of square zero, `(1 + c u T²)(1 + c v T²) = 1 + c (u + v) T²`. -/
theorem one_add_monomial_two_mul {c : k} (hc : c * c = 0) (u v : S) :
    (1 + monomial 2 (c • u)) * (1 + monomial 2 (c • v)) = 1 + monomial 2 (c • (u + v)) := by
  simp only [add_mul, mul_add, one_mul, mul_one, monomial_mul_monomial, smul_mul_smul_comm,
    hc, zero_smul, map_zero, add_zero, smul_add, map_add]
  abel

omit [Algebra ℚ k] in
/-- For a scalar `c` of square zero the series `1 + c [A, B]` satisfies the pentagon equation:
in degree two the two sides differ by `[t₁₂, t₃₄] + [t₁₃, t₂₄]`, which is zero. -/
theorem satisfiesPentagon_one_add_smul_bracket {c : k} (hc : c * c = 0) :
    SatisfiesPentagon (1 + c • (gen k (0 : Fin 2) * gen k 1 - gen k 1 * gen k 0)) := by
  have h1 := HorizontalAlgebra.chord_mul_chord_of_disjoint (k := k)
    (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := HorizontalAlgebra.chord_mul_chord_of_disjoint (k := k)
    (0 : Fin 4) 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold SatisfiesPentagon
  simp only [eval_one_add_smul_bracket, one_add_monomial_two_mul hc]
  congr 3
  simp only [mul_add, add_mul, h1, h2]
  abel

/-- The second hexagon equation fails for the zero series, whose values have no inverse. -/
theorem not_satisfiesHexagons_zero [Nontrivial k] (μ : k) :
    ¬ SatisfiesHexagons μ (0 : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) := fun h => by
  have h0 := congrArg (coeff 0) h.2
  simp [eval, coeff_expSeries, Ring.inverse_zero] at h0
  have h1 := congrArg (HorizontalAlgebra.liftCommute (k := k) (n := 3) (fun _ => (0 : k))
    (fun _ _ => Commute.all _ _)) h0
  simp at h1

end General

/-- The Knizhnik–Zamolodchikov associator satisfies the pentagon equation. -/
theorem satisfiesPentagon_kz : SatisfiesPentagon KZ.phi :=
  satisfiesPentagon_of_isDrinfeldAssociator isDrinfeldAssociator_kz

/-- The Knizhnik–Zamolodchikov associator satisfies the hexagon equations with `2 π i`. -/
theorem satisfiesHexagons_kz : SatisfiesHexagons (2 * (Real.pi : ℂ) * Complex.I) KZ.phi :=
  satisfiesHexagons_of_isDrinfeldAssociator isDrinfeldAssociator_kz

/-- The opposite parameter also works for the Knizhnik–Zamolodchikov associator. -/
theorem satisfiesHexagons_kz_neg :
    SatisfiesHexagons (-(2 * (Real.pi : ℂ) * Complex.I)) KZ.phi :=
  satisfiesHexagons_of_isDrinfeldAssociator (isDrinfeldAssociator_neg isDrinfeldAssociator_kz)

/-- The group-like series `exp A` fails the pentagon equation: in degree one the two sides
differ by `t₁₂`. -/
theorem exists_isGroupLike_not_satisfiesPentagon :
    ∃ φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
      IsGroupLike φ ∧ ¬ SatisfiesPentagon φ := by
  classical
  refine ⟨expGen (k := ℂ) (0 : Fin 2), isGroupLike_expGen _, fun h => ?_⟩
  have key : ∀ {S : Type} [Ring S] [Algebra ℂ S] (a b : S),
      coeff 0 (eval (expGen (k := ℂ) (0 : Fin 2)) a b) = 1 ∧
        coeff 1 (eval (expGen (k := ℂ) (0 : Fin 2)) a b) = a := by
    intro S _ _ a b
    constructor <;> rw [DrinfeldSanity.coeff_eval, expGen, component_seriesGen] <;> simp
  have h1 := congrArg (coeff 1) h
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, key] at h1
  have h3 := congrArg (HorizontalAlgebra.liftCommute (k := ℂ) (n := 4)
    (fun c => if c = Chord.mk 0 1 (by decide) then (1 : ℂ) else 0)
    (fun _ _ => Commute.all _ _)) h1
  simp [HorizontalAlgebra.chord, Chord.mk_eq_mk_iff] at h3

/-- The series `1` satisfies the hexagon equations over the complex numbers exactly with the
parameter `0`. -/
theorem satisfiesHexagons_one_iff {μ : ℂ} :
    SatisfiesHexagons μ (1 : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) ↔ μ = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ satisfiesHexagons_zero_one⟩
  let a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let b : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have hc : -a - b + b + a = 0 := by abel
  let f := HorizontalAlgebra.liftFamily (k := ℂ) (threeStrandFamily (-a - b) b a)
    (threeStrandFamily_comm _ _ _)
    (threeStrandFamily_mul_add (by rw [hc]; exact Commute.zero_right _)
      (by rw [hc]; exact Commute.zero_right _))
    (fun i j l m hij hlm hil him hjl hjm =>
      (not_four_distinct_fin_three i j l m hij hlm hil him hjl hjm).elim)
  have h2 := congrArg (fun s => f (coeff 2 s)) h.1
  simp [eval_one, Ring.inverse_one, coeff_mul, coeff_expSeries, Finset.Nat.antidiagonal_succ,
    f, HorizontalAlgebra.liftFamily_chord, threeStrandFamily_zero_two, threeStrandFamily_one_two,
    pow_two, a, b, mul_add, add_mul, smul_smul] at h2
  exact h2.2

end Associator.HexagonSanity
