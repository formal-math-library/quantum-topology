import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability
import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Slope.Sanity

universe u

open CategoryTheory Limits Polynomial

namespace AlgebraicGeometry.Scheme

variable {Z : Scheme.{u}}

set_option hygiene false in
/-- Coherence (finite presentation) of an `𝒪_Z`-module. -/
local notation "Coh" => SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf)

namespace HilbertPolynomialData

variable (H : Z.HilbertPolynomialData)

private lemma rank_of_linear' {E : Z.Modules} {a b : ℚ} (ha : a ≠ 0)
    (hE : H.hilbertPoly E = C a * X + C b) : H.rank E = a := by
  rw [rank, hE, leadingCoeff, natDegree_linear ha]
  norm_num [coeff_X, coeff_C, coeff_one]

private lemma slope_of_linear {E : Z.Modules} {a b : ℚ} (ha : a ≠ 0)
    (hE : H.hilbertPoly E = C a * X + C b) : H.slope E = b / a := by
  rw [slope, H.rank_of_linear' ha hE, secondCoeff, hE, natDegree_linear ha, if_neg one_ne_zero]
  norm_num [coeff_X, coeff_C, coeff_one]

private lemma eval_normalizedHilbertPoly_of_linear {E : Z.Modules} {a b : ℚ} (ha : a ≠ 0)
    (hE : H.hilbertPoly E = C a * X + C b) (x : ℚ) :
    (H.normalizedHilbertPoly E).eval x = x + b / a := by
  rw [normalizedHilbertPoly, H.rank_of_linear' ha hE, hE]
  simp only [eval_mul, eval_C, eval_add, eval_X]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, div_eq_inv_mul]

private lemma hilbertPoly_eq_zero_of_isZero {E : Z.Modules} (hE : IsZero E) (hc : Coh E) :
    H.hilbertPoly E = 0 := by
  have h := H.degree_hilbertPoly E hc
  rwa [Modules.dimension_eq_bot_of_isZero hE, WithBot.map_eq_bot_iff, degree_eq_bot] at h

/-- `𝒪(1) ⊂ 𝒪 ⊕ 𝒪(1)` on `ℙ¹` (`p = n + 2` inside `p = 2n + 3`) has `μ = 2 > 3/2`, so
`𝒪 ⊕ 𝒪(1)` is not μ-semistable. Catches the reversed inequality `μ(E) ≤ μ(E')` and a
comparison of `a(E')` with `a(E)` not divided by the ranks (`2 ≤ 3`).
Catalogue: rt-def-slope-semistability. -/
theorem not_isSlopeSemistable_of_sub_projectiveLine {E : Z.Modules} (F : Subobject E)
    (hF : Coh (F : Z.Modules)) (hF0 : ¬ IsZero (F : Z.Modules))
    (hpF : H.hilbertPoly F = C 1 * X + C 2) (hpE : H.hilbertPoly E = C 2 * X + C 3) :
    ¬ H.IsSlopeSemistable E := by
  rintro ⟨-, -, h⟩
  have := h F hF hF0
  rw [H.slope_of_linear one_ne_zero hpF, H.slope_of_linear two_ne_zero hpE] at this
  norm_num at this

/-- A line bundle on a curve (`p(E) = r n + b`, every nonzero subsheaf `p = r n + c`
with `c ≤ b`) is μ-stable. Catches the reversed inequality, and strictness demanded of
every subsheaf rather than those of smaller rank (`E ⊂ E` has equal slope).
Catalogue: rt-def-slope-semistability. -/
theorem isSlopeStable_of_lineBundle {E : Z.Modules} {r b : ℚ} (hr : 0 < r) (hc : Coh E)
    (hp : E.IsPure) (h0 : ¬ IsZero E) (hE : H.hilbertPoly E = C r * X + C b)
    (hsub : ∀ F : Subobject E, Coh (F : Z.Modules) → ¬ IsZero (F : Z.Modules) →
      ∃ c ≤ b, H.hilbertPoly F = C r * X + C c) : H.IsSlopeStable E := by
  refine ⟨⟨hc, hp, fun F hF hF0 => ?_⟩, h0, fun F hF hF0 hrk => ?_⟩
  · obtain ⟨c, hcb, hpF⟩ := hsub F hF hF0
    rw [H.slope_of_linear hr.ne' hpF, H.slope_of_linear hr.ne' hE]
    exact div_le_div_of_nonneg_right hcb hr.le
  · obtain ⟨c, -, hpF⟩ := hsub F hF hF0
    rw [H.rank_of_linear' hr.ne' hpF, H.rank_of_linear' hr.ne' hE] at hrk
    exact (lt_irrefl r hrk).elim

/-- Degenerate: the (coherent) zero sheaf is μ-semistable but not μ-stable. Catches a
μ-stability without the requirement `E ≠ 0`, and a μ-semistability demanding `E ≠ 0`.
Catalogue: rt-def-slope-semistability. -/
theorem isSlopeSemistable_and_not_isSlopeStable_of_isZero {E : Z.Modules} (h : IsZero E)
    (hc : Coh E) : H.IsSlopeSemistable E ∧ ¬ H.IsSlopeStable E :=
  ⟨⟨hc, Modules.isPure_of_isZero h, fun F _ hF => (hF (IsZero.of_mono F.arrow h)).elim⟩,
    fun hs => hs.2.1 h⟩

/-- Non-instance: a sheaf that is not pure (e.g. `𝒪 ⊕ k(x)` on a curve) is not μ-semistable.
Catches a definition that drops Simpson's purity hypothesis.
Catalogue: rt-def-slope-semistability. -/
theorem not_isSlopeSemistable_of_not_isPure {E : Z.Modules} (h : ¬ E.IsPure) :
    ¬ H.IsSlopeSemistable E :=
  fun hs => h hs.2.1

/-- A line bundle on an irreducible curve (`p(E) = r n + b`, every nonzero subsheaf
`p = r n + c`, `c < b` unless it is all of `E`) is p-stable. Catches strictness demanded
also of `E ⊂ E` itself (the properness hypothesis dropped), and a reversed inequality.
Catalogue: rt-def-gieseker-semistability. -/
theorem isGiesekerStable_of_lineBundle {E : Z.Modules} {r b : ℚ} (hr : 0 < r) (hc : Coh E)
    (hp : E.IsPure) (h0 : ¬ IsZero E) (hE : H.hilbertPoly E = C r * X + C b)
    (hsub : ∀ F : Subobject E, Coh (F : Z.Modules) → ¬ IsZero (F : Z.Modules) →
      ∃ c ≤ b, H.hilbertPoly F = C r * X + C c ∧ (F ≠ ⊤ → c < b)) :
    H.IsGiesekerStable E := by
  refine ⟨⟨hc, hp, fun F hF hF0 => ?_⟩, h0, fun F hF hF0 htop => ?_⟩
  · obtain ⟨c, hcb, hpF, -⟩ := hsub F hF hF0
    refine ⟨0, fun n _ => ?_⟩
    rw [H.eval_normalizedHilbertPoly_of_linear hr.ne' hpF,
      H.eval_normalizedHilbertPoly_of_linear hr.ne' hE]
    linarith [div_le_div_of_nonneg_right hcb hr.le]
  · obtain ⟨c, -, hpF, hlt⟩ := hsub F hF hF0
    refine ⟨0, fun n _ => ?_⟩
    rw [H.eval_normalizedHilbertPoly_of_linear hr.ne' hpF,
      H.eval_normalizedHilbertPoly_of_linear hr.ne' hE]
    linarith [div_lt_div_of_pos_right (hlt htop) hr]

/-- `𝒪(1) ⊂ 𝒪 ⊕ 𝒪(1)` on `ℙ¹` has reduced polynomial `n + 2 > n + 3/2`, so `𝒪 ⊕ 𝒪(1)`
is not p-semistable. Catches a comparison of unnormalized Hilbert polynomials
(`n + 2 ≤ 2n + 3`) and a reversed inequality.
Catalogue: rt-def-gieseker-semistability. -/
theorem not_isGiesekerSemistable_of_sub_projectiveLine {E : Z.Modules} (F : Subobject E)
    (hF : Coh (F : Z.Modules)) (hF0 : ¬ IsZero (F : Z.Modules))
    (hpF : H.hilbertPoly F = C 1 * X + C 2) (hpE : H.hilbertPoly E = C 2 * X + C 3) :
    ¬ H.IsGiesekerSemistable E := by
  rintro ⟨-, -, h⟩
  obtain ⟨N, hN⟩ := h F hF hF0
  have := hN N le_rfl
  rw [H.eval_normalizedHilbertPoly_of_linear one_ne_zero hpF,
    H.eval_normalizedHilbertPoly_of_linear two_ne_zero hpE] at this
  norm_num at this

/-- Degenerate: the (coherent) zero sheaf is p-semistable but not p-stable. Catches a
p-stability without the requirement `E ≠ 0`, and a p-semistability demanding `E ≠ 0`.
Catalogue: rt-def-gieseker-semistability. -/
theorem isGiesekerSemistable_and_not_isGiesekerStable_of_isZero {E : Z.Modules} (h : IsZero E)
    (hc : Coh E) : H.IsGiesekerSemistable E ∧ ¬ H.IsGiesekerStable E :=
  ⟨⟨hc, Modules.isPure_of_isZero h, fun F _ hF => (hF (IsZero.of_mono F.arrow h)).elim⟩,
    fun hs => hs.2.1 h⟩

/-- A p-stable sheaf is semisimple (its Jordan–Hölder filtration is trivial). Catches
a definition excluding stable sheaves (at least two summands, or strictly semistable).
Catalogue: rt-def-semisimple-object. -/
theorem isPolystable_of_isGiesekerStable {E : Z.Modules} (h : H.IsGiesekerStable E) :
    H.IsPolystable E :=
  ⟨h.1, 1, fun _ => E, fun _ => ⟨h, rfl⟩, ⟨(coproductUniqueIso fun _ : Fin 1 => E).symm⟩⟩

/-- A direct sum `F₀ ⊕ F₁` of p-stable sheaves with the reduced polynomial of `E` (e.g.
`𝒪(1) ⊕ 𝒪(1)`, reduced polynomial `n + 2`, Hilbert polynomial `2n + 4`) is semisimple.
Catches summands required to have the Hilbert polynomial of `E` instead of its reduced one.
Catalogue: rt-def-semisimple-object. -/
theorem isPolystable_of_iso_sum {E F₀ F₁ : Z.Modules} (hE : H.IsGiesekerSemistable E)
    (h₀ : H.IsGiesekerStable F₀) (h₁ : H.IsGiesekerStable F₁)
    (e₀ : H.normalizedHilbertPoly F₀ = H.normalizedHilbertPoly E)
    (e₁ : H.normalizedHilbertPoly F₁ = H.normalizedHilbertPoly E) (e : E ≅ ∐ ![F₀, F₁]) :
    H.IsPolystable E :=
  ⟨hE, 2, ![F₀, F₁], fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, h₀, h₁, e₀, e₁, and_self], ⟨e⟩⟩

/-- Test (non-instance): a nonzero sheaf with no p-stable subsheaf of its own reduced
polynomial (e.g. one whose only such subsheaves are strictly semistable) is not semisimple.
Catches summands only required to be p-semistable (every semistable `E` would qualify).
Catalogue: rt-def-semisimple-object. -/
theorem not_isPolystable_of_no_stable_sub {E : Z.Modules} (h0 : ¬ IsZero E)
    (hno : ∀ (S : Z.Modules) (i : S ⟶ E) [Mono i], H.IsGiesekerStable S →
      H.normalizedHilbertPoly S = H.normalizedHilbertPoly E → False) :
    ¬ H.IsPolystable E := by
  rintro ⟨-, k, F, hF, ⟨e⟩⟩
  cases k with
  | zero =>
    have hz : IsZero (∐ F) := (IsInitial.ofUniqueHom (fun _ => Sigma.desc fun i => Fin.elim0 i)
      fun _ _ => Sigma.hom_ext _ _ fun i => Fin.elim0 i).isZero
    exact h0 (hz.of_iso e)
  | succ k => exact hno (F 0) (Sigma.ι F 0 ≫ e.inv) (hF 0).1 (hF 0).2

/-- Degenerate: the (coherent) zero sheaf is semisimple, the empty direct sum (`k = 0`). Catches
a definition demanding at least one summand, or a nonzero `E`.
Catalogue: rt-def-semisimple-object. -/
theorem isPolystable_of_isZero {E : Z.Modules} (h : IsZero E) (hc : Coh E) :
    H.IsPolystable E :=
  ⟨(H.isGiesekerSemistable_and_not_isGiesekerStable_of_isZero h hc).1, 0, Fin.elim0,
    fun i => Fin.elim0 i, ⟨h.iso (IsInitial.ofUniqueHom (fun _ => Sigma.desc fun i => Fin.elim0 i)
      fun _ _ => Sigma.hom_ext _ _ fun i => Fin.elim0 i).isZero⟩⟩

end HilbertPolynomialData

end AlgebraicGeometry.Scheme
