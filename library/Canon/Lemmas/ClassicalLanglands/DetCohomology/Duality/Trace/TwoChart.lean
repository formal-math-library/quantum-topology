import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.ExactForm
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve

/-!
# The residue duality of functions and differentials of a curve

For a curve cut into two charts by a finite map to the line, over an algebraically closed field of
characteristic zero, the residue of the trace of `a w` makes the differentials on the two charts
dual to the functions: each is the orthogonal of the other on its chart, and exact differentials
are orthogonal to `1`.

## Main statements

* `ClassicalLanglands.DetCohomology.Trace.exists_functionDuality`.
-/

open scoped LaurentPolynomial

universe u

namespace ClassicalLanglands.DetCohomology.Trace

open ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.Picard

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- The coordinate on the overlap as a unit. -/
noncomputable def coordUnit : C.Aˣ where
  val := C.i₀ C.t
  inv := C.i₁ C.s
  val_inv := C.mul_eq_one
  inv_val := by rw [mul_comm]; exact C.mul_eq_one

/-- The first chart of a two-chart curve is a coordinate chart. -/
theorem isCoordinateChart₀ : IsCoordinateChart C.i₀ C.t (coordUnit C) :=
  ⟨C.injective₀, C.exists_pow₀, rfl, C.finite₀, C.transcendental₀⟩

/-- The second chart of a two-chart curve is a coordinate chart for the inverse coordinate. -/
theorem isCoordinateChart₁ : IsCoordinateChart C.i₁ C.s (coordUnit C)⁻¹ :=
  ⟨C.injective₁, C.exists_pow₁, rfl, C.finite₁, C.transcendental₁⟩

/-- The residue of the trace makes the differentials of the two charts dual to their functions,
by a form depending on the product of a function and a differential only, in which exact
differentials are orthogonal to `1`. -/
theorem exists_functionDuality [IsAlgClosed k] [CharZero k] :
    ∃ P : ChartDuality (mulUnit k (coordUnit C)) C.i₀.toLinearMap C.i₁.toLinearMap
        (kaehlerMap C.i₀) (kaehlerMap C.i₁), (∀ a w, P.B a w = P.B 1 (a • w)) ∧
      ∀ a, P.B 1 (KaehlerDifferential.D k C.A a) = 0 := by
  set v := coordUnit C with hv
  obtain ⟨Ψ, hb, hs, hd, hp₀, hi₀⟩ := (isCoordinateChart₀ C).exists_forms
  obtain ⟨Ψ₁, -, hs₁, hd₁, hp₁, hi₁⟩ := (isCoordinateChart₁ C).exists_forms
  let G : Ω[C.A⁄k] →ₗ[k] laurentDual (mulUnit k v) :=
    (-1 : k) • (invertShift (mulUnit k v)).comp Ψ₁
  have hG : ∀ w b, (G w).1 b =
      -(LaurentPolynomial.T (-2) * LaurentPolynomial.invert ((Ψ₁ w).1 b)) := fun w b => by
    show (-1 : k) • (LaurentPolynomial.T (-2) * LaurentPolynomial.invert ((Ψ₁ w).1 b)) = _
    rw [neg_one_smul]
  have hDu : KaehlerDifferential.D k C.A (v : C.A) =
      (-((v : C.A) * v)) • KaehlerDifferential.D k C.A ((v⁻¹ : C.Aˣ) : C.A) := by
    have h := (KaehlerDifferential.D k C.A).leibniz (v : C.A) ((v⁻¹ : C.Aˣ) : C.A)
    rw [Units.mul_inv, Derivation.map_one_eq_zero] at h
    have h' := congrArg ((v : C.A) • ·) h
    simp only [smul_zero, smul_add, smul_smul, Units.mul_inv, one_smul] at h'
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
    exact h'.symm
  have hsq : (v : C.A) * v = LaurentPolynomial.eval₂ (algebraMap k C.A) v⁻¹
      (LaurentPolynomial.T (-2)) := by
    rw [LaurentPolynomial.eval₂_T, inv_zpow', neg_neg, zpow_two, Units.val_mul]
  have hΨG : Ψ = G := by
    refine (isCoordinateChart₀ C).forms_ext hs (fun a w b => by rw [hG, hG, hs₁]) ?_
    refine Subtype.ext (LinearMap.ext fun b => ?_)
    rw [hd, hG, hDu, hs₁, neg_mul, map_neg, hd₁, hsq, laurentDual_eval₂_mul, laurentTrace_inv]
    simp [← mul_assoc, LaurentPolynomial.involutive_invert _]
  refine ⟨{ B := (residueForm (mulUnit k v)).compl₂ Ψ
            bounded := fun w => isBounded_residueForm (Ψ w)
            nondegenerate := fun w hw => hb.1 (laurentDual_ext fun m => by simpa using hw m)
            exists_rep := fun f hf => ?_
            perp₀ := hp₀
            perp₁ := fun w => ?_
            injective₀ := hi₀
            injective₁ := hi₁ }, fun a w => ?_,
    fun a => (isCoordinateChart₀ C).coeff_forms_D hs hd a⟩
  · obtain ⟨ψ, hψ⟩ := exists_residueForm_eq hf
    obtain ⟨w, rfl⟩ := hb.2 ψ
    exact ⟨w, hψ⟩
  · refine Iff.trans (forall_congr' fun p => ?_) (hp₁ w)
    show ((Ψ w).1 (C.i₁ p)).coeff (-1) = 0 ↔ ((Ψ₁ w).1 (C.i₁ p)).coeff (-1) = 0
    rw [hΨG, hG, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_eq_zero, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_single_mul_apply, one_mul, LaurentPolynomial.invert_apply]
    norm_num
  · show ((Ψ w).1 a).coeff (-1) = ((Ψ (a • w)).1 1).coeff (-1)
    rw [hs, mul_one]

/-- The two charts have adapted frames. -/
theorem exists_frames :
    (∃ (n : ℕ) (F : LaurentFrame (mulUnit k (coordUnit C)) n), F.IsAdapted C.i₀.toLinearMap) ∧
      ∃ (n : ℕ) (F : LaurentFrame (mulUnit k (coordUnit C)).symm n),
        F.IsAdapted C.i₁.toLinearMap :=
  ⟨(isCoordinateChart₀ C).exists_frame,
    mulUnit_symm (k := k) (coordUnit C) ▸ (isCoordinateChart₁ C).exists_frame⟩

end ClassicalLanglands.DetCohomology.Trace
