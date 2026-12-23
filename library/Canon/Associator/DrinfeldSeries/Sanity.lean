import Canon.Associator.DrinfeldSeries
import Canon.Associator.Drinfeld.Sanity
import Canon.Lemmas.KashiwaraVergne.AssExtend

/-!
# Tests for Drinfel'd series

The Knizhnik–Zamolodchikov associator with both letters divided by `2 π i` is a Drinfel'd
series, and among the series `ϕ_KZ(c A, c B)` only those with `c = ± 1 / (2 π i)` are. Every
Drinfel'd series is `1 + [A, B] / 24` up to terms of degree three, so the trivial series is
not one; it takes the value `1` on commuting elements; and being a Drinfel'd series is the
conjunction of the four conditions: group-like, inversion `ϕ(A, B) ϕ(B, A) = 1`, hexagon with
`exp(A / 2)`, and pentagon in the horizontal chord diagrams on four strands.  The inversion
relation follows from the pentagon relation; the pentagon relation does not follow from the others.
-/

namespace Associator.IsDrinfeldSeriesSanity

open PowerSeries KV

variable {K : Type*} [Field K] [CharZero K]

/-! ### The Knizhnik–Zamolodchikov associator -/

/-- The Knizhnik–Zamolodchikov associator with both letters divided by `2 π i` is a Drinfel'd
series over the complex numbers: there is a Drinfel'd series `ϕ` with
`ϕ(a, b) = ϕ_KZ(a / (2 π i), b / (2 π i))` for all elements `a`, `b` of all algebras. -/
theorem exists_isDrinfeldSeries_kz :
    ∃ ϕ : KV.Ass ℂ (Fin 2), IsDrinfeldSeries ϕ ∧
      ∀ {S : Type*} [Ring S] [Algebra ℂ S] (a b : S),
        eval ϕ a b = eval KZ.phi ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • a)
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • b) :=
  ⟨rescale _ (Fin 2) KZ.phi, isDrinfeldAssociator_one_rescale_phi,
    fun a b => eval_rescale _ _ a b⟩

/-- The normalisation is forced: if the series `ψ` with `ψ(a, b) = ϕ_KZ(c a, c b)` is a
Drinfel'd series, then `c = 1 / (2 π i)` or `c = -1 / (2 π i)`. In particular the
Knizhnik–Zamolodchikov associator itself, the case `c = 1`, is not a Drinfel'd series. -/
theorem eq_of_isDrinfeldSeries_kz {c : ℂ} {ψ : KV.Ass ℂ (Fin 2)}
    (hψ : ∀ a b : FreeAlgebra ℂ (Fin 2), eval ψ a b = eval KZ.phi (c • a) (c • b))
    (h : IsDrinfeldSeries ψ) :
    c = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ∨ c = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
  have hψ' : ψ = rescale c (Fin 2) KZ.phi := by
    apply Subtype.ext
    rw [← DrinfeldSanity.eval_ι ψ, hψ, ← eval_rescale, DrinfeldSanity.eval_ι]
  have h1 := DrinfeldSanity.component_two_of_isDrinfeldAssociator h
  have h2 := DrinfeldSanity.component_two_of_isDrinfeldAssociator
    (isDrinfeldAssociator_phi.rescale c)
  rw [← hψ', h1] at h2
  have hne := KZAssociator.ι_mul_ι_sub_ne_zero (X := Fin 2) (x := 0) (y := 1) (by decide)
  have h3 : ((24⁻¹ : ℚ) • (1 : ℂ) ^ 2) = (24⁻¹ : ℚ) • (c * (2 * (Real.pi : ℂ) * Complex.I)) ^ 2 := by
    by_contra hcon
    apply hne
    have := sub_eq_zero.2 h2
    rw [← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hcon)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h4 : (c * (2 * (Real.pi : ℂ) * Complex.I)) ^ 2 = 1 := by
    have := smul_right_injective ℂ (show (24⁻¹ : ℚ) ≠ 0 by norm_num) h3
    simpa using this.symm
  rw [sq, mul_self_eq_one_iff] at h4
  rcases h4 with h5 | h5
  · exact Or.inl (eq_inv_of_mul_eq_one_left h5)
  · refine Or.inr ?_
    rw [← neg_eq_iff_eq_neg]
    exact eq_inv_of_mul_eq_one_left (by rw [neg_mul, h5, neg_neg])

/-! ### The terms of low degree -/

omit [CharZero K] in
/-- The term of degree `e` of the product of two letters. -/
theorem component_gen_mul_gen (x y : Fin 2) (e : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) e
      (Ass.gen x * Ass.gen y : KV.Ass K (Fin 2)) =
        if e = 2 then FreeAlgebra.ι K x * FreeAlgebra.ι K y else 0 := by
  change PowerSeries.coeff e (PowerSeries.monomial 1 (FreeAlgebra.ι K x) *
    PowerSeries.monomial 1 (FreeAlgebra.ι K y)) = _
  rw [PowerSeries.monomial_mul_monomial, PowerSeries.coeff_monomial]

/-- A Drinfel'd series agrees with `1 + [A, B] / 24` on all words of length at most two. -/
theorem coeff_eq_of_length_le_two {ϕ : KV.Ass K (Fin 2)} (h : IsDrinfeldSeries ϕ)
    (w : List (Fin 2)) (hw : w.length ≤ 2) :
    Ass.coeff w ϕ = Ass.coeff w
      (1 + (24⁻¹ : K) • (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0) : KV.Ass K (Fin 2)) := by
  rw [Ass.coeff_eq_repr_component, Ass.coeff_eq_repr_component]
  congr 2
  rw [map_add, map_smul, map_sub, component_gen_mul_gen, component_gen_mul_gen,
    GradedCompletion.component_one]
  have h24 : ((24⁻¹ : ℚ) • (1 : K) ^ 2) = (24⁻¹ : K) := by
    rw [one_pow, Rat.smul_one_eq_cast]
    simp
  interval_cases hl : w.length
  · simpa using h.groupLike.component_zero
  · simpa using DrinfeldSanity.component_one_of_isDrinfeldAssociator h
  · simpa [h24] using DrinfeldSanity.component_two_of_isDrinfeldAssociator h

/-- The beginning of a Drinfel'd series is `1 + [A, B] / 24`: its constant term is `1`, it has
no term of degree one, and its term of degree two is `(A B - B A) / 24`. -/
theorem coeff_of_isDrinfeldSeries {ϕ : KV.Ass K (Fin 2)} (h : IsDrinfeldSeries ϕ) :
    Ass.coeff [] ϕ = 1 ∧ (∀ x, Ass.coeff [x] ϕ = 0) ∧
      Ass.coeff [0, 1] ϕ = 24⁻¹ ∧ Ass.coeff [1, 0] ϕ = -24⁻¹ ∧
      Ass.coeff [0, 0] ϕ = 0 ∧ Ass.coeff [1, 1] ϕ = 0 := by
  refine ⟨?_, fun x => ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [coeff_eq_of_length_le_two h _ (by simp)]
    simp [Ass.coeff_gen_mul, Ass.coeff_gen, Ass.coeff_one]

/-- The trivial series `1` is not a Drinfel'd series, over any field of characteristic zero:
it has no term `[A, B] / 24`. -/
theorem not_isDrinfeldSeries_one : ¬ IsDrinfeldSeries (1 : KV.Ass K (Fin 2)) := by
  intro h
  have h1 := (coeff_of_isDrinfeldSeries h).2.2.1
  rw [Ass.coeff_one] at h1
  simp at h1

/-! ### The four conditions -/

section Conditions

variable {S : Type*} [Ring S] [Algebra K S]

/-- A Drinfel'd series is group-like. -/
theorem isGroupLike_of_isDrinfeldSeries {ϕ : KV.Ass K (Fin 2)} (h : IsDrinfeldSeries ϕ) :
    IsGroupLike ϕ :=
  h.groupLike

/-- A Drinfel'd series has constant term `1`, so it is invertible in the algebra of series. -/
theorem isUnit_of_isDrinfeldSeries {ϕ : KV.Ass K (Fin 2)} (h : IsDrinfeldSeries ϕ) :
    IsUnit ϕ :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ h.groupLike.component_zero

/-- The inversion relation in the order `ϕ(a, b) ϕ(b, a) = 1`, for any two elements `a`, `b`
of any algebra. -/
theorem eval_mul_eval_swap {ϕ : KV.Ass K (Fin 2)} (h : IsDrinfeldSeries ϕ) (a b : S) :
    eval ϕ a b * eval ϕ b a = 1 :=
  DrinfeldSanity.eval_swap_mul_eval h b a

/-- The hexagon relation with the half twists `exp(a / 2)`, for any two elements `a`, `b` of
any algebra and `c = -a - b`: `exp(a / 2) ϕ(c, a) exp(c / 2) ϕ(b, c) exp(b / 2) ϕ(a, b) = 1`. -/
theorem hexagon_of_isDrinfeldSeries {ϕ : KV.Ass K (Fin 2)} (h : IsDrinfeldSeries ϕ) (a b : S) :
    expSeries (2⁻¹ : K) a * eval ϕ (-a - b) a * expSeries (2⁻¹ : K) (-a - b) *
      eval ϕ b (-a - b) * expSeries (2⁻¹ : K) b * eval ϕ a b = 1 := by
  have h2 : ((2⁻¹ : ℚ) • (1 : K)) = (2⁻¹ : K) := by
    rw [Rat.smul_one_eq_cast]
    simp
  rw [← h2]
  exact DrinfeldSanity.hexagon_eval h a b

/-- A Drinfel'd series takes the value `1` on commuting elements; in particular
`ϕ(a, 0) = ϕ(0, b) = 1`. -/
theorem eval_eq_one_of_commute {ϕ : KV.Ass K (Fin 2)} (h : IsDrinfeldSeries ϕ) {a b : S}
    (hab : Commute a b) : eval ϕ a b = 1 :=
  DrinfeldSanity.eval_eq_one_of_commute h hab

end Conditions

open ChordDiagram.HorizontalAlgebra in
/-- The definition in the form of the four conditions: a series `ϕ` is a Drinfel'd series
exactly when it is group-like, `ϕ(A, B) ϕ(B, A) = 1`,
`exp(A / 2) ϕ(C, A) exp(C / 2) ϕ(B, C) exp(B / 2) ϕ(A, B) = 1` with `C = -A - B`, and
`ϕ(t₁₂, t₂₃ + t₂₄) ϕ(t₁₃ + t₂₃, t₃₄) = ϕ(t₂₃, t₃₄) ϕ(t₁₂ + t₁₃, t₂₄ + t₃₄) ϕ(t₁₂, t₂₃)` in the
horizontal chord diagrams on four strands. -/
theorem isDrinfeldSeries_iff (ϕ : KV.Ass K (Fin 2)) :
    IsDrinfeldSeries ϕ ↔
      IsGroupLike ϕ ∧
      eval ϕ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) *
        eval ϕ (FreeAlgebra.ι K (1 : Fin 2)) (FreeAlgebra.ι K (0 : Fin 2)) = 1 ∧
      expSeries (2⁻¹ : K) (FreeAlgebra.ι K (0 : Fin 2)) *
        eval ϕ (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2))
          (FreeAlgebra.ι K (0 : Fin 2)) *
        expSeries (2⁻¹ : K) (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2)) *
        eval ϕ (FreeAlgebra.ι K (1 : Fin 2))
          (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2)) *
        expSeries (2⁻¹ : K) (FreeAlgebra.ι K (1 : Fin 2)) *
        eval ϕ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) = 1 ∧
      eval ϕ (chord K (0 : Fin 4) 1 (by decide))
          (chord K (1 : Fin 4) 2 (by decide) + chord K (1 : Fin 4) 3 (by decide)) *
        eval ϕ (chord K (0 : Fin 4) 2 (by decide) + chord K (1 : Fin 4) 2 (by decide))
          (chord K (2 : Fin 4) 3 (by decide)) =
      eval ϕ (chord K (1 : Fin 4) 2 (by decide)) (chord K (2 : Fin 4) 3 (by decide)) *
        eval ϕ (chord K (0 : Fin 4) 1 (by decide) + chord K (0 : Fin 4) 2 (by decide))
          (chord K (1 : Fin 4) 3 (by decide) + chord K (2 : Fin 4) 3 (by decide)) *
        eval ϕ (chord K (0 : Fin 4) 1 (by decide)) (chord K (1 : Fin 4) 2 (by decide)) := by
  have h2 : ((2⁻¹ : ℚ) • (1 : K)) = (2⁻¹ : K) := by
    rw [Rat.smul_one_eq_cast]
    simp
  refine ⟨fun h => ⟨h.groupLike, eval_mul_eval_swap h _ _, hexagon_of_isDrinfeldSeries h _ _,
    h.pentagon⟩, ?_⟩
  rintro ⟨hg, hinv, hhex, hpent⟩
  refine ⟨by rw [h2]; exact hhex, hpent, hg, ?_⟩
  have key := congrArg (PowerSeries.map (FreeAlgebra.lift K
    ![FreeAlgebra.ι K (1 : Fin 2), FreeAlgebra.ι K (0 : Fin 2)]).toRingHom) hinv
  simpa only [map_mul, map_one, map_eval, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using key

/-! ### The part of each condition -/

/-- The sign of the half twist does not matter: with `exp(-A / 2)`, `exp(-C / 2)` and
`exp(-B / 2)` in the hexagon relation the Drinfel'd series are the same. -/
theorem isDrinfeldSeries_iff_neg (ϕ : KV.Ass K (Fin 2)) :
    IsDrinfeldSeries ϕ ↔ IsDrinfeldAssociator (-1 : K) ϕ :=
  DrinfeldSanity.isDrinfeldAssociator_neg_iff.symm

/-- The value of the exponential series of a letter. -/
theorem eval_expGen {S : Type*} [Ring S] [Algebra K S] (x : Fin 2) (a b : S) :
    eval (DrinfeldSanity.expGen (k := K) x) a b = expSeries (1 : K) (![a, b] x) := by
  ext d
  rw [DrinfeldSanity.coeff_eval, DrinfeldSanity.expGen, DrinfeldSanity.component_seriesGen,
    DrinfeldSanity.coeff_expSeries, map_smul, map_pow, FreeAlgebra.lift_ι_apply, one_pow, mul_one]

/-- For a Drinfel'd series `ϕ(A, B)` there is the group-like series `exp(B) ϕ(A, B) exp(-A)`. -/
theorem exists_eval_eq_exp_mul_eval_mul_exp {ϕ : KV.Ass K (Fin 2)} (h : IsDrinfeldSeries ϕ) :
    ∃ ψ : KV.Ass K (Fin 2), IsGroupLike ψ ∧ ∀ {S : Type*} [Ring S] [Algebra K S] (a b : S),
      eval ψ a b = expSeries (1 : K) b * eval ϕ a b * expSeries (-1 : K) a := by
  obtain ⟨u, -, hu, hug⟩ := DrinfeldSanity.exists_isGroupLike_inv
    (DrinfeldSanity.isGroupLike_expGen (k := K) (0 : Fin 2))
  refine ⟨DrinfeldSanity.expGen 1 * ϕ * u,
    ((DrinfeldSanity.isGroupLike_expGen 1).mul h.groupLike).mul hug, fun {S} _ _ a b => ?_⟩
  have h1 : eval u a b = expSeries (-1 : K) a := by
    refine left_inv_eq_right_inv (a := expSeries (1 : K) a) ?_ ?_
    · rw [show expSeries (1 : K) a = eval (DrinfeldSanity.expGen (k := K) 0) a b from
        (eval_expGen 0 a b).symm, ← DrinfeldSanity.eval_mul, hu, DrinfeldSanity.eval_one]
    · rw [DrinfeldSanity.expSeries_mul_expSeries, add_neg_cancel, DrinfeldSanity.expSeries_zero]
  rw [DrinfeldSanity.eval_mul, DrinfeldSanity.eval_mul, h1, eval_expGen]
  rfl

/-- **The pentagon relation does not follow from the other conditions**: for a Drinfel'd series
`ϕ` the series `exp(B) ϕ(A, B) exp(-A)` is group-like and satisfies the inversion and the hexagon
relation, but it begins with `1 + B - A` and is not a Drinfel'd series. -/
theorem exists_hexagon_not_isDrinfeldSeries :
    ∃ ψ : KV.Ass ℂ (Fin 2), IsGroupLike ψ ∧
      eval ψ (FreeAlgebra.ι ℂ (0 : Fin 2)) (FreeAlgebra.ι ℂ (1 : Fin 2)) *
        eval ψ (FreeAlgebra.ι ℂ (1 : Fin 2)) (FreeAlgebra.ι ℂ (0 : Fin 2)) = 1 ∧
      expSeries (2⁻¹ : ℂ) (FreeAlgebra.ι ℂ (0 : Fin 2)) *
        eval ψ (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2))
          (FreeAlgebra.ι ℂ (0 : Fin 2)) *
        expSeries (2⁻¹ : ℂ) (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2)) *
        eval ψ (FreeAlgebra.ι ℂ (1 : Fin 2))
          (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2)) *
        expSeries (2⁻¹ : ℂ) (FreeAlgebra.ι ℂ (1 : Fin 2)) *
        eval ψ (FreeAlgebra.ι ℂ (0 : Fin 2)) (FreeAlgebra.ι ℂ (1 : Fin 2)) = 1 ∧
      ¬ IsDrinfeldSeries ψ := by
  obtain ⟨ϕ, h, -⟩ := exists_isDrinfeldSeries_kz.{0}
  obtain ⟨ψ, hψ, he⟩ := exists_eval_eq_exp_mul_eval_mul_exp.{0, 0} h
  have hm {S : Type} [Ring S] [Algebra ℂ S] (c c' : ℂ) (a : S) (x : PowerSeries S) :
      expSeries c a * (expSeries c' a * x) = expSeries (c + c') a * x := by
    rw [← mul_assoc, DrinfeldSanity.expSeries_mul_expSeries]
  have h1 {S : Type} [Ring S] [Algebra ℂ S] (a : S) :
      expSeries (1 : ℂ) a * expSeries (-1 : ℂ) a = 1 := by
    rw [DrinfeldSanity.expSeries_mul_expSeries, add_neg_cancel, DrinfeldSanity.expSeries_zero]
  refine ⟨ψ, hψ, ?_, ?_, fun hψ => ?_⟩
  · rw [← h1 (FreeAlgebra.ι ℂ (1 : Fin 2)), ← mul_one (expSeries (1 : ℂ) _),
      ← eval_mul_eval_swap h (FreeAlgebra.ι ℂ (0 : Fin 2)) (FreeAlgebra.ι ℂ (1 : Fin 2))]
    simp only [he, mul_assoc, hm, neg_add_cancel, DrinfeldSanity.expSeries_zero, one_mul]
  · rw [← h1 (FreeAlgebra.ι ℂ (0 : Fin 2)), ← mul_one (expSeries (1 : ℂ) _),
      ← hexagon_of_isDrinfeldSeries h (FreeAlgebra.ι ℂ (0 : Fin 2)) (FreeAlgebra.ι ℂ (1 : Fin 2))]
    simp only [he, mul_assoc, hm]
    norm_num
  · have h1 := eval_eq_one_of_commute hψ (Commute.all (0 : ℂ) 1)
    rw [he, eval_eq_one_of_commute h (Commute.all _ _), mul_one] at h1
    have h2 := congrArg (coeff 1) h1
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, DrinfeldSanity.coeff_expSeries, coeff_one] at h2

open ChordDiagram.HorizontalAlgebra in
/-- **The inversion relation follows from the pentagon relation**: if a series `ϕ` has constant
term `1` and satisfies the pentagon relation, then `ϕ(b, a) ϕ(a, b) = 1` for all `a`, `b`. -/
theorem eval_swap_mul_eval_of_pentagon {k : Type*} [CommRing k]
    {ϕ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h0 : GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 0 ϕ = 1)
    (h : eval ϕ (chord k (0 : Fin 4) 1 (by decide))
          (chord k (1 : Fin 4) 2 (by decide) + chord k (1 : Fin 4) 3 (by decide)) *
        eval ϕ (chord k (0 : Fin 4) 2 (by decide) + chord k (1 : Fin 4) 2 (by decide))
          (chord k (2 : Fin 4) 3 (by decide)) =
      eval ϕ (chord k (1 : Fin 4) 2 (by decide)) (chord k (2 : Fin 4) 3 (by decide)) *
        eval ϕ (chord k (0 : Fin 4) 1 (by decide) + chord k (0 : Fin 4) 2 (by decide))
          (chord k (1 : Fin 4) 3 (by decide) + chord k (2 : Fin 4) 3 (by decide)) *
        eval ϕ (chord k (0 : Fin 4) 1 (by decide)) (chord k (1 : Fin 4) 2 (by decide)))
    {S : Type*} [Ring S] [Algebra k S] (a b : S) : eval ϕ b a * eval ϕ a b = 1 := by
  have hu (x y : Polynomial k) : IsUnit (eval ϕ x y) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
      DrinfeldSanity.coeff_eval, h0, map_one]
    exact isUnit_one
  -- On commuting elements the series is trivial: put `t₁₂ = x`, `t₃₄ = y`, the other chords zero.
  have h1 (x y : Polynomial k) : eval ϕ x y = 1 := by
    have h2 : eval ϕ x 0 * eval ϕ 0 y = eval ϕ 0 y * eval ϕ x y * eval ϕ x 0 := by
      have h3 := congrArg (PowerSeries.map (liftFamily (k := k)
        ![![0, x, 0, 0], ![x, 0, 0, 0], ![0, 0, 0, y], ![0, 0, y, 0]]
        (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (fun _ _ _ _ _ _ => mul_comm _ _)
        (fun _ _ _ _ _ _ _ _ _ _ => mul_comm _ _)).toRingHom) h
      simp only [map_mul, DrinfeldSanity.map_eval, map_add, liftFamily_chord] at h3
      simpa using h3
    exact ((hu 0 y).mul (hu x 0)).mul_left_cancel (by linear_combination -h2)
  have h2 (c : S) (x y : Polynomial k) :
      eval ϕ (Polynomial.aeval c x) (Polynomial.aeval c y) = 1 := by
    rw [← DrinfeldSanity.map_eval, h1, map_one]
  -- Now put `t₁₂ = t₃₄ = a`, `t₂₃ = t₁₄ = b` and `t₁₃ = t₂₄ = -a - b`.
  have h3 : eval ϕ a (-a) * eval ϕ (-a) a = eval ϕ b a * eval ϕ (-b) (-b) * eval ϕ a b := by
    have h4 := congrArg (PowerSeries.map (liftFamily (k := k)
      ![![0, a, -a - b, b], ![a, 0, b, -a - b], ![-a - b, b, 0, a], ![b, -a - b, a, 0]]
      (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
      (by
        intro i j l hij hil hjl
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at hij hil hjl ⊢ <;> noncomm_ring)
      (by
        intro i j l m hij hlm hil him hjl hjm
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at hij hil hjl ⊢ <;> fin_cases m <;>
          simp at hlm him hjm ⊢)).toRingHom) h
    have h5 : a + (-a - b) = -b := by abel
    have h6 : -a - b + a = -b := by abel
    simp only [map_mul, DrinfeldSanity.map_eval, map_add, liftFamily_chord] at h4
    simpa [h5, h6] using h4
  have h4 := h2 a Polynomial.X (-Polynomial.X)
  have h5 := h2 a (-Polynomial.X) Polynomial.X
  have h6 := h2 (-b) Polynomial.X Polynomial.X
  rw [map_neg, Polynomial.aeval_X] at h4 h5
  rw [Polynomial.aeval_X] at h6
  rw [h4, h5, h6, one_mul, mul_one] at h3
  exact h3.symm

end Associator.IsDrinfeldSeriesSanity
