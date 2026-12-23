/-
The rank-one double affine Hecke algebra by Sahi's four generators.
-/
import Canon.Lemmas.DAHA.RankOne.HeckeBasis
import Canon.Lemmas.FurtherNotions.RankOneDAHA.Spherical

/-!
# The rank-one double affine Hecke algebra is the algebra of the operators `T₀` and `T₁`

Sahi's algebra has four generators `T₀`, `T₀ᵛ`, `T₁`, `T₁ᵛ` with one quadratic relation each and the
relation `T₁ᵛ T₁ T₀ T₀ᵛ = q`. The element `X = q⁻¹ T₀ T₀ᵛ` moves past `T₀` and `T₁`, so the algebra
is spanned by the powers of `X` times alternating words in `T₁`, `T₀`. In the q-difference operators
these products are linearly independent. So the algebra is the one that `X`, `X⁻¹` and the
Demazure–Lusztig operators generate there.

## Main results

* `DAHA.RankOne.exists_generators_dahaImage`: the image of the embedding is Sahi's algebra.
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

universe w

variable {R : Type*} [CommRing R]

section Relations

variable {A : Type*} [Ring A] [Algebra R A] {q : Rˣ} {t : Fin 4 → Rˣ} {S : Fin 4 → A}

/-- A quadratic relation says that the element is a unit. -/
private theorem quadratic_iff {a : A} {t : Rˣ} :
    (a - algebraMap R A t) * (a + algebraMap R A ↑t⁻¹) = 0 ↔
      a * a = ((t : R) - ↑t⁻¹) • a + 1 := by
  have h : algebraMap R A t * algebraMap R A ↑t⁻¹ = 1 := by rw [← map_mul, t.mul_inv, map_one]
  rw [sub_mul, mul_add, mul_add, h, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def,
    sub_smul, ← sub_eq_zero (a := a * a)]
  exact Eq.congr_left (by abel)

/-- An element with a quadratic relation, as a unit. -/
private def toUnit {a : A} {τ : R} (h : a * a = τ • a + 1) : Aˣ where
  val := a
  inv := a - algebraMap R A τ
  val_inv := by rw [mul_sub, h, ← Algebra.commutes, ← Algebra.smul_def, add_sub_cancel_left]
  inv_val := by rw [sub_mul, h, ← Algebra.smul_def, add_sub_cancel_left]

/-- If `D` and `c D⁻¹ y` both have quadratic relations, then `y` and `y⁻¹` move past `D`. -/
private theorem mul_eq {c : Rˣ} {τ κ : R} {d y : Aˣ} (hd : (d : A) = ↑d⁻¹ + algebraMap R A τ)
    (hw : (c : R) • (↑d⁻¹ * (y : A)) = (↑c⁻¹ : R) • (↑y⁻¹ * (d : A)) + algebraMap R A κ) :
    (d : A) * y = ((↑c⁻¹ : R) * ↑c⁻¹) • (↑y⁻¹ : A) * d +
        (τ • (y : A) + ((↑c⁻¹ : R) * κ) • 1) ∧
      (d : A) * ↑y⁻¹ = ((c : R) * c) • (y : A) * d -
        (((c : R) * c * τ) • (y : A) + ((c : R) * κ) • 1) := by
  rw [Algebra.algebraMap_eq_smul_one] at hd hw
  have h1 := congrArg ((↑c⁻¹ : R) • ·) hw
  simp only [smul_smul, c.inv_mul, one_smul, smul_add] at h1
  refine ⟨?_, ?_⟩
  · nth_rw 1 [hd]
    rw [add_mul, smul_mul_assoc, one_mul, h1, smul_mul_assoc]
    abel
  · have h2 := congrArg (fun z => (c : R) • ((y : A) * z * ↑y⁻¹)) hw
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_add, smul_smul,
      c.mul_inv, one_smul, Units.mul_inv_cancel_left, Units.mul_inv] at h2
    have h3 : (y : A) * (↑d⁻¹ * ↑y) * ↑y⁻¹ = y * d - τ • (y : A) := by
      rw [mul_assoc, mul_assoc, y.mul_inv, mul_one, eq_sub_of_add_eq hd.symm, mul_sub,
        mul_smul_comm, mul_one]
    rw [h3, smul_sub, smul_smul, ← sub_eq_iff_eq_add] at h2
    rw [← h2, smul_mul_assoc]
    abel

/-- With Sahi's relations the element `X = q⁻¹ T₀ T₀ᵛ` is a unit that moves past `T₁` and `T₀`, up
to the span of its powers. -/
private theorem exists_unit (h : ∀ i, S i * S i = ((t i : R) - ↑(t i)⁻¹) • S i + 1)
    (hS : S 3 * S 2 * S 0 * S 1 = algebraMap R A q) :
    ∃ x : Aˣ, S 0 * S 1 = (q : R) • (x : A) ∧ S 3 * S 2 = ↑x⁻¹ ∧
      ∀ D ∈ ({S 2, S 0} : Set A), ∀ y ∈ ({(x : A), ↑x⁻¹} : Set A),
        ∃ p ∈ Submodule.span R (Set.range fun m : ℤ => ((x ^ m : Aˣ) : A)),
        ∃ p' ∈ Submodule.span R (Set.range fun m : ℤ => ((x ^ m : Aˣ) : A)),
          D * y = p * D + p' := by
  let u := fun i => toUnit (h i)
  have hu : ∀ i, ((u i : Aˣ) : A) = ↑(u i)⁻¹ + algebraMap R A ((t i : R) - ↑(t i)⁻¹) := fun i =>
    (sub_add_cancel (S i) _).symm
  let c : Aˣ := Units.map (algebraMap R A).toMonoidHom q
  have hc : ∀ y : Aˣ, c * y = y * c := fun y => Units.ext (Algebra.commutes (q : R) (y : A))
  have hrel : u 3 * u 2 * (u 0 * u 1) = c := Units.ext ((mul_assoc _ _ _).symm.trans hS)
  let x : Aˣ := c⁻¹ * (u 0 * u 1)
  have hx : u 0 * u 1 = c * x := (mul_inv_cancel_left c _).symm
  have hxi : u 3 * u 2 = x⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (mul_left_cancel (a := c) ?_)
    rw [mul_one, hc, mul_assoc, ← hc, ← hx, hrel]
  set P := Submodule.span R (Set.range fun m : ℤ => ((x ^ m : Aˣ) : A))
  have h1 : (1 : A) ∈ P := Submodule.subset_span ⟨0, by simp⟩
  have h2 : (x : A) ∈ P := Submodule.subset_span ⟨1, by simp⟩
  have h3 : (↑x⁻¹ : A) ∈ P := Submodule.subset_span ⟨-1, by simp⟩
  have e0 : u 1 = c * ((u 0)⁻¹ * x) := by
    rw [← mul_assoc, hc, mul_assoc, ← hx, inv_mul_cancel_left]
  obtain ⟨e1, e2⟩ := mul_eq (c := q) (y := x) (hu 0) (κ := (t 1 : R) - ↑(t 1)⁻¹) (by
    have e0' : (u 1)⁻¹ = c⁻¹ * (x⁻¹ * u 0) := by
      rw [e0, mul_inv_rev, mul_inv_rev, inv_inv, (Commute.inv_left (hc _)).eq]
    rw [Algebra.smul_def, Algebra.smul_def]
    exact (congrArg Units.val e0).symm.trans ((hu 1).trans
      (congrArg (fun y : Aˣ => (y : A) + algebraMap R A ((t 1 : R) - ↑(t 1)⁻¹)) e0')))
  obtain ⟨e3, e4⟩ := mul_eq (c := 1) (y := x⁻¹) (hu 2) (κ := (t 3 : R) - ↑(t 3)⁻¹) (by
    have h := congrArg (fun z : A => (↑(u 2)⁻¹ : A) * z * ((u 2 : Aˣ) : A)) (hu 3)
    simp only [mul_add, add_mul, ← Algebra.commutes, Units.inv_mul_cancel_right] at h
    rw [inv_one, Units.val_one, one_smul, one_smul, ← hxi, mul_inv_rev, Units.val_mul,
      Units.val_mul, ← mul_assoc, h])
  rw [inv_inv] at e3 e4
  refine ⟨x, (congrArg Units.val hx).trans (Algebra.smul_def _ _).symm, congrArg Units.val hxi, ?_⟩
  rintro D (rfl | rfl) y (rfl | rfl)
  · exact ⟨_, P.smul_mem _ h3, _, neg_mem (add_mem (P.smul_mem _ h3) (P.smul_mem _ h1)),
      e4.trans (sub_eq_add_neg _ _)⟩
  · exact ⟨_, P.smul_mem _ h2, _, add_mem (P.smul_mem _ h3) (P.smul_mem _ h1), e3⟩
  · exact ⟨_, P.smul_mem _ h3, _, add_mem (P.smul_mem _ h2) (P.smul_mem _ h1), e1⟩
  · exact ⟨_, P.smul_mem _ h2, _, neg_mem (add_mem (P.smul_mem _ h2) (P.smul_mem _ h1)),
      e2.trans (sub_eq_add_neg _ _)⟩

end Relations

section Operators

variable [IsDomain R] (q t₁ t₂ t₃ t₄ : Rˣ)

/-- The Laurent polynomials in `X` as operators. -/
private abbrev poly : R[T;T⁻¹] →ₐ[R] DifferenceAlgebra R q :=
  (toDifferenceAlgebra q).comp (evalX q)

private theorem poly_T_one : poly q (T 1 : R[T;T⁻¹]) = toDifferenceAlgebra q (X q) :=
  congrArg (toDifferenceAlgebra q) (evalX_T q 1)

private theorem poly_T_neg_one : poly q (T (-1) : R[T;T⁻¹]) = toDifferenceAlgebra q (Xinv q) :=
  congrArg (toDifferenceAlgebra q) (evalX_T q (-1))

/-- A Demazure–Lusztig operator along the reflection `g` moves past a polynomial in `X`, up to a
polynomial. -/
private theorem mul_poly {g : DifferenceAlgebra R q} {t : R} {n d f f' k : R[T;T⁻¹]} (hd : d ≠ 0)
    (hg : g * poly q f = poly q f' * g) (hk : n * (f - f') = k * d) :
    (t • g + poly q n * overPolynomial q d hd * (1 - g)) * poly q f =
      poly q f' * (t • g + poly q n * overPolynomial q d hd * (1 - g)) + poly q k := by
  obtain ⟨h1, h2⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial q d hd
  set u := overPolynomial q d hd
  change u * poly q d = 1 at h1
  change poly q d * u = 1 at h2
  have hc : ∀ a, u * poly q a = poly q a * u := fun a => by
    rw [← mul_one (u * _), ← h2, ← mul_assoc, mul_assoc u, ← map_mul, mul_comm a, map_mul,
      ← mul_assoc u, h1, one_mul]
  have h3 : poly q n * u * (poly q f - poly q f') = poly q k := by
    rw [← map_sub, mul_assoc, hc, ← mul_assoc, ← map_mul, hk, map_mul, mul_assoc, h2, mul_one]
  have h4 : poly q f' * (poly q n * u) = poly q n * u * poly q f' := by
    rw [mul_assoc, hc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm f']
  rw [← h3, add_mul, mul_add, smul_mul_assoc, hg, mul_smul_comm, add_assoc, ← mul_assoc (poly q f'),
    h4, mul_assoc (_ * _) (1 - g), mul_assoc (_ * _) (poly q f'), ← mul_add, sub_mul, hg]
  congr 2
  rw [one_mul, mul_sub, mul_one]
  abel

/-- `X⁻¹` moves past `T₁`. -/
private theorem demazureLusztigOperator_mul :
    demazureLusztigOperator q t₃ t₄ * toDifferenceAlgebra q (Xinv q) =
      toDifferenceAlgebra q (X q) * demazureLusztigOperator q t₃ t₄ +
        (((t₃ : R) - ↑t₃⁻¹) • toDifferenceAlgebra q (Xinv q) + ((t₄ : R) - ↑t₄⁻¹) • 1) := by
  have h := mul_poly q (g := toDifferenceAlgebra q (s q)) (t := t₃)
    (n := ((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1) (f := T (-1)) (f' := T 1)
    (k := ((t₃ : R) - ↑t₃⁻¹) • T (-1) + ((t₄ : R) - ↑t₄⁻¹) • T 0) T_zero_sub_T_two_ne_zero
    (by
      have h1 := evalX_invert_mul q (Multiplicative.ofAdd 1) rfl (T (-1) : R[T;T⁻¹])
      rw [invert_T] at h1
      exact (map_mul _ _ _).symm.trans
        ((congrArg (toDifferenceAlgebra q) h1.symm).trans (map_mul _ _ _)))
    (by
      simp only [add_mul, mul_sub, smul_mul_assoc, ← T_add]
      norm_num)
  rw [← poly_T_one, ← poly_T_neg_one]
  refine h.trans (congrArg (HAdd.hAdd _) ?_)
  rw [map_add, map_smul, map_smul, T_zero, map_one]

/-- `X` moves past `T₀`. -/
private theorem affineHeckeOperator_mul :
    affineHeckeOperator q t₁ t₂ * toDifferenceAlgebra q (X q) =
      ((↑q⁻¹ : R) * ↑q⁻¹) • (toDifferenceAlgebra q (Xinv q) * affineHeckeOperator q t₁ t₂) +
        (((t₁ : R) - ↑t₁⁻¹) • toDifferenceAlgebra q (X q) +
          ((↑q⁻¹ : R) * ((t₂ : R) - ↑t₂⁻¹)) • 1) := by
  have h := mul_poly q (g := toDifferenceAlgebra q (s q * Y q)) (t := t₁)
    (n := -(((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 + ((t₂ : R) - ↑t₂⁻¹) • T 0)) (f := T 1)
    (f' := ((↑q⁻¹ : R) * ↑q⁻¹) • T (-1))
    (k := ((t₁ : R) - ↑t₁⁻¹) • T 1 + ((↑q⁻¹ : R) * ((t₂ : R) - ↑t₂⁻¹)) • T 0)
    (operatorDenominator_ne_zero q)
    (by
      have h1 := reflection_mul_evalX_T (R := R) q 1
      rw [show (q ^ (-2 * 1 : ℤ) : Rˣ) = q⁻¹ * q⁻¹ by group, Units.val_mul] at h1
      exact (map_mul _ _ _).symm.trans
        ((congrArg (toDifferenceAlgebra q) h1).trans (map_mul _ _ _)))
    (by
      have hq : C (q : R) * C (↑q⁻¹ : R) = 1 := by rw [← map_mul, q.mul_inv, map_one]
      simp only [operatorDenominator, smul_eq_C_mul, T_zero, map_mul]
      linear_combination (C ((t₁ : R) - ↑t₁⁻¹) * C (↑q⁻¹ : R) * T 1 * T (-1) +
        C ((t₂ : R) - ↑t₂⁻¹) * T 1) * hq)
  have e : affineHeckeOperator q t₁ t₂ = (t₁ : R) • toDifferenceAlgebra q (s q * Y q) +
      poly q (-(((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 + ((t₂ : R) - ↑t₂⁻¹) • T 0)) *
        overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q) *
        (1 - toDifferenceAlgebra q (s q * Y q)) := by
    refine sub_eq_iff_eq_add.2 ((left_eq_add.2 ?_).trans (add_assoc _ _ _).symm)
    refine (add_mul _ _ _).symm.trans (mul_eq_zero_of_left ?_ _)
    refine (add_mul _ _ _).symm.trans (mul_eq_zero_of_left ?_ _)
    exact (map_add (poly q) _ _).symm.trans ((congrArg _ (neg_add_cancel _)).trans (map_zero _))
  rw [← e, map_smul, smul_mul_assoc, poly_T_one, poly_T_neg_one] at h
  refine h.trans (congrArg (HAdd.hAdd _) ?_)
  rw [map_add, map_smul, map_smul, T_zero, map_one, poly_T_one]

/-- The operators `T₀`, `T₀ᵛ = q T₀⁻¹ X`, `T₁` and `T₁ᵛ = X⁻¹ T₁⁻¹` satisfy Sahi's relations. -/
private theorem exists_operators (t : Fin 4 → Rˣ) :
    ∃ T : Fin 4 → DifferenceAlgebra R q,
      (T 0 = affineHeckeOperator q (t 0) (t 1) ∧ T 2 = demazureLusztigOperator q (t 2) (t 3)) ∧
      T 0 * T 1 = (q : R) • toDifferenceAlgebra q (X q) ∧
      T 3 * T 2 = toDifferenceAlgebra q (Xinv q) ∧
      (∀ i, T i * T i = ((t i : R) - ↑(t i)⁻¹) • T i + 1) ∧
      ∀ i, T i ∈ dahaImage q (t 0) (t 1) (t 2) (t 3) := by
  obtain ⟨h0, -⟩ := affineHeckeOperator_mul_sub q (t 0) (t 1)
  obtain ⟨h2, h2'⟩ := FurtherNotions.RankOneDAHA.demazureLusztigOperator_mul_sub q (t 2) (t 3)
  have e0 := affineHeckeOperator_mul q (t 0) (t 1)
  have e2 := demazureLusztigOperator_mul q (t 2) (t 3)
  have hx : toDifferenceAlgebra q (Xinv q) * toDifferenceAlgebra q (X q) = 1 := by
    rw [← poly_T_one, ← poly_T_neg_one, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  set a := affineHeckeOperator q (t 0) (t 1)
  set b := demazureLusztigOperator q (t 2) (t 3)
  set x := toDifferenceAlgebra q (X q)
  set y := toDifferenceAlgebra q (Xinv q)
  obtain ⟨mx, my, m2, m0⟩ : x ∈ dahaImage q (t 0) (t 1) (t 2) (t 3) ∧ y ∈ dahaImage q _ _ _ _ ∧
      b ∈ dahaImage q _ _ _ _ ∧ a ∈ dahaImage q _ _ _ _ := by
    have h := Algebra.subset_adjoin (R := R) (s := {x, y, b, a})
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at h
    exact h
  refine ⟨![a, (q : R) • ((a - algebraMap R _ ((t 0 : R) - ↑(t 0)⁻¹)) * x), b,
    y * (b - algebraMap R _ ((t 2 : R) - ↑(t 2)⁻¹))], ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change a * ((q : R) • _) = _
    rw [mul_smul_comm, ← mul_assoc, h0, one_mul]
  · change y * _ * b = y
    rw [mul_assoc, h2', mul_one]
  · have hs : ∀ {c : DifferenceAlgebra R q} {τ : R}, c * (c - algebraMap R _ τ) = 1 →
        c * c = τ • c + 1 := fun {c τ} h => by
      rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def] at h
      exact sub_eq_iff_eq_add'.1 h
    have hv : (q : R) • ((a - algebraMap R _ ((t 0 : R) - ↑(t 0)⁻¹)) * x) =
        (↑q⁻¹ : R) • (y * a) + ((t 1 : R) - ↑(t 1)⁻¹) • 1 := by
      rw [sub_mul, e0, ← Algebra.smul_def, ← add_assoc, add_right_comm, add_sub_cancel_right,
        smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, q.mul_inv, one_mul, one_mul]
    have hw : (b - algebraMap R _ ((t 2 : R) - ↑(t 2)⁻¹)) * y =
        x * b + ((t 3 : R) - ↑(t 3)⁻¹) • 1 := by
      rw [sub_mul, e2, ← Algebra.smul_def, ← add_assoc, add_right_comm, add_sub_cancel_right]
    intro i
    fin_cases i
    · exact hs h0
    · change ((q : R) • _) * ((q : R) • _) = ((t 1 : R) - ↑(t 1)⁻¹) • ((q : R) • _) + 1
      nth_rw 1 [hv]
      rw [add_mul, smul_mul_smul_comm, mul_assoc, ← mul_assoc a, h0, one_mul, hx, q.inv_mul,
        one_smul, smul_mul_assoc, one_mul, add_comm]
    · exact hs h2
    · change y * _ * (y * _) = ((t 3 : R) - ↑(t 3)⁻¹) • (y * _) + 1
      rw [mul_assoc, ← mul_assoc _ y, hw, add_mul, mul_assoc, h2, mul_one, mul_add, hx,
        smul_mul_assoc, one_mul, mul_smul_comm, add_comm]
  · intro i
    fin_cases i
    · exact m0
    · exact Subalgebra.smul_mem _ (mul_mem (sub_mem m0 (Subalgebra.algebraMap_mem _ _)) mx) _
    · exact m2
    · exact mul_mem my (sub_mem m2 (Subalgebra.algebraMap_mem _ _))

/-- The image of the embedding `Θ` is Sahi's algebra: it has elements `T₀`, `T₀ᵛ`, `T₁`, `T₁ᵛ`, the
first and the third being the two operators and `X = q⁻¹ T₀ T₀ᵛ`, and four elements of an algebra
are their images under a homomorphism, which is then unique, exactly if they satisfy the quadratic
relations with `t₁`, `t₂`, `t₃`, `t₄` and `T₁ᵛ T₁ T₀ T₀ᵛ = q`. -/
theorem exists_generators_dahaImage (t : Fin 4 → Rˣ) :
    ∃ T : Fin 4 → dahaImage q (t 0) (t 1) (t 2) (t 3),
      (T 0 : DifferenceAlgebra R q) = affineHeckeOperator q (t 0) (t 1) ∧
      (T 2 : DifferenceAlgebra R q) = demazureLusztigOperator q (t 2) (t 3) ∧
      (T 0 : DifferenceAlgebra R q) * T 1 = (q : R) • toDifferenceAlgebra q (X q) ∧
      ∀ (B : Type w) [Ring B] [Algebra R B] (S : Fin 4 → B),
        (∃! f : dahaImage q (t 0) (t 1) (t 2) (t 3) →ₐ[R] B, ∀ i, f (T i) = S i) ↔
          (∀ i, (S i - algebraMap R B (t i)) * (S i + algebraMap R B ↑(t i)⁻¹) = 0) ∧
            S 3 * S 2 * S 0 * S 1 = algebraMap R B q := by
  obtain ⟨D, hD, hx, hxi, hq, hm⟩ := exists_operators q t
  have hprod : D 3 * D 2 * D 0 * D 1 = algebraMap R _ (q : R) := by
    rw [mul_assoc, hxi, hx, mul_smul_comm, ← poly_T_one, ← poly_T_neg_one, ← map_mul, ← T_add,
      neg_add_cancel, T_zero, map_one, Algebra.algebraMap_eq_smul_one]
  refine ⟨fun i => ⟨D i, hm i⟩, hD.1, hD.2, hx, fun B _ _ S => ⟨?_, fun ⟨hS, hS'⟩ => ?_⟩⟩
  · rintro ⟨f, hf, -⟩
    refine ⟨fun i => quadratic_iff.2 ?_, ?_⟩
    · rw [← hf i, ← map_mul, ← map_smul, ← map_one f, ← map_add]
      exact congrArg f (Subtype.ext (hq i))
    · rw [← hf, ← hf, ← hf, ← hf, ← map_mul, ← map_mul, ← map_mul, ← f.commutes]
      exact congrArg f (Subtype.ext hprod)
  · let U : Fin 4 → DifferenceAlgebra R q × B := fun i => (D i, S i)
    have hU : ∀ i, U i * U i = ((t i : R) - ↑(t i)⁻¹) • U i + 1 := fun i =>
      Prod.ext (hq i) (quadratic_iff.1 (hS i))
    obtain ⟨x, h1, h2, h3⟩ := exists_unit hU (Prod.ext hprod hS')
    have hspan := adjoin_toSubmodule_eq_span_heckeWord x (U 2) (U 0) (hU 2) (hU 0) h3
    set G := Algebra.adjoin R {(x : DifferenceAlgebra R q × B), ↑x⁻¹, U 2, U 0}
    have hx1 : (x : DifferenceAlgebra R q × B).1 = poly q (T 1) := by
      have h := congrArg (fun z => (↑q⁻¹ : R) • z.1) h1
      simp only [Prod.smul_fst, smul_smul, q.inv_mul, one_smul, Prod.fst_mul] at h
      rw [← h, poly_T_one, hx, smul_smul, q.inv_mul, one_smul]
    have hx2 : (↑x⁻¹ : DifferenceAlgebra R q × B).1 = poly q (T (-1)) := by
      rw [poly_T_neg_one, ← hxi, ← h2]
      rfl
    have hxm : ∀ m : ℤ, ((x ^ m : (DifferenceAlgebra R q × B)ˣ) : DifferenceAlgebra R q × B).1 =
        poly q (T m) := fun m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ i ih => rw [zpow_add_one, Units.val_mul, Prod.fst_mul, ih, hx1, T_add, map_mul]
      | pred i ih =>
        rw [zpow_sub_one, Units.val_mul, Prod.fst_mul, ih, hx2, sub_eq_add_neg, T_add, map_mul]
    have hW : ∀ k, (heckeWord (U 2) (U 0) k).1 = heckeWord (D 2) (D 0) k := fun k => by
      rw [heckeWord, ← MonoidHom.coe_fst, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => apply_ite Prod.fst _ _ _)
    have hinj : Function.Injective ((AlgHom.fst R (DifferenceAlgebra R q) B).comp G.val) := by
      refine (injective_iff_map_eq_zero _).2 fun z h0 => Subtype.ext ?_
      have hz : (z : DifferenceAlgebra R q × B) ∈ Subalgebra.toSubmodule G := z.2
      rw [hspan, ← Finsupp.range_linearCombination] at hz
      obtain ⟨c, hc⟩ := hz
      rw [← hc, linearIndependent_iff.1
        (linearIndependent_monomial_mul_heckeWord q (t 0) (t 1) (t 2) (t 3)) c ?_, map_zero]
      · rfl
      · refine Eq.trans (congrArg (Finsupp.linearCombination R · c) (funext fun p => ?_))
          ((Finsupp.apply_linearCombination R (LinearMap.fst R (DifferenceAlgebra R q) B) _
            c).symm.trans ((congrArg Prod.fst hc).trans h0))
        rw [← hD.1, ← hD.2, ← hW]
        exact congrArg (· * _) (hxm p.1).symm
    obtain ⟨gx, gy, g2, g0⟩ : ↑x ∈ G ∧ ↑x⁻¹ ∈ G ∧ U 2 ∈ G ∧ U 0 ∈ G := by
      have h := Algebra.subset_adjoin (R := R)
        (s := {(x : DifferenceAlgebra R q × B), ↑x⁻¹, U 2, U 0})
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at h
      exact h
    have hr : dahaImage q (t 0) (t 1) (t 2) (t 3) ≤
        ((AlgHom.fst R (DifferenceAlgebra R q) B).comp G.val).range := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl | rfl | rfl)
      exacts [⟨⟨_, gx⟩, hx1.trans (poly_T_one q)⟩, ⟨⟨_, gy⟩, hx2.trans (poly_T_neg_one q)⟩,
        ⟨⟨_, g2⟩, hD.2⟩, ⟨⟨_, g0⟩, hD.1⟩]
    let f : dahaImage q (t 0) (t 1) (t 2) (t 3) →ₐ[R] B :=
      ((AlgHom.snd R (DifferenceAlgebra R q) B).comp G.val).comp
        ((AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp (Subalgebra.inclusion hr))
    have hf : ∀ (z : G) (hz : (z : DifferenceAlgebra R q × B).1 ∈ dahaImage q _ _ _ _),
        f ⟨_, hz⟩ = (z : DifferenceAlgebra R q × B).2 := fun z hz =>
      congrArg (fun z : G => (z : DifferenceAlgebra R q × B).2)
        ((AlgEquiv.ofInjective _ hinj).symm_apply_apply z)
    have hi : ∀ i, U i ∈ G → (↑(toUnit (hU i))⁻¹ : DifferenceAlgebra R q × B) ∈ G := fun i h =>
      sub_mem h (algebraMap_mem G _)
    have hUG : ∀ i, U i ∈ G := by
      intro i
      fin_cases i
      · exact g0
      · exact (toUnit (hU 0)).inv_mul_cancel_left (U 1) ▸
          mul_mem (hi 0 g0) (h1.symm ▸ G.smul_mem gx (q : R) : U 0 * U 1 ∈ G)
      · exact g2
      · exact (toUnit (hU 2)).mul_inv_cancel_right (U 3) ▸
          mul_mem (h2.symm ▸ gy : U 3 * U 2 ∈ G) (hi 2 g2)
    refine ⟨f, fun i => hf ⟨U i, hUG i⟩ (hm i), fun g hg => AlgHom.adjoin_ext ?_⟩
    have hfg : ∀ i, g ⟨D i, hm i⟩ = f ⟨D i, hm i⟩ := fun i =>
      (hg i).trans (hf ⟨U i, hUG i⟩ (hm i)).symm
    have hmul : ∀ i j, g (⟨D i, hm i⟩ * ⟨D j, hm j⟩) = f (⟨D i, hm i⟩ * ⟨D j, hm j⟩) :=
      fun i j => by rw [map_mul, map_mul, hfg, hfg]
    have key : ∀ {z : DifferenceAlgebra R q} {w : dahaImage q (t 0) (t 1) (t 2) (t 3)}
        (h : z ∈ dahaImage q (t 0) (t 1) (t 2) (t 3)), (w : DifferenceAlgebra R q) = z →
        g w = f w → g ⟨z, h⟩ = f ⟨z, h⟩ := by
      rintro _ w h rfl e
      exact e
    rintro _ (rfl | rfl | rfl | rfl)
    · refine key _ (w := (↑q⁻¹ : R) • (⟨D 0, hm 0⟩ * ⟨D 1, hm 1⟩)) ?_ ?_
      · exact (congrArg ((↑q⁻¹ : R) • ·) hx).trans
          ((smul_smul _ _ _).trans (by rw [q.inv_mul, one_smul]))
      · rw [map_smul, map_smul, hmul]
    · exact key _ (w := ⟨D 3, hm 3⟩ * ⟨D 2, hm 2⟩) hxi (hmul 3 2)
    · exact key _ hD.2 (hfg 2)
    · exact key _ hD.1 (hfg 0)

end Operators

end DAHA.RankOne

end
