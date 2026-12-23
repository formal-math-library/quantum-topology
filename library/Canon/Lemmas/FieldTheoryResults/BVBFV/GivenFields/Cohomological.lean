/-
Gluing states on cohomological residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Cohomological
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.OneStep
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedSeries
import Canon.Lemmas.FieldTheoryResults.BVBFV.IdentityPushforward

/-!
# The glued state on cohomological residual fields

For two pieces whose residual fields are cohomological nothing is integrated out before the states
are glued: they are paired along the seam, and then the redshirt fields are integrated out.

## Main results

* `FieldTheoryResults.BVBFV.isGluedState_ofBases_iff`: **gluing two states on cohomological residual fields.**
-/

open scoped Manifold ContDiff
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV ResidualSpace

section Piece

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {c : ResidualBases gf}
  {c' : ResidualBases gf'} {ι : Type} [Fintype ι]
  {R : Bool → (ofBases c').Res → (ofBases c).Res → ℝ}

/-- Between cohomological residual fields nothing is integrated out. -/
theorem componentSubspace_eq_bot_of_ofBases {K : Bool → Submodule ℝ ((ofBases c).Res → ℝ)}
    {Ψ Φ} (h : (ofBases c).IsPushforward (ofBases c') R (componentSubspace ι K) Ψ Φ) :
    componentSubspace ι K = ⊥ := by
  obtain ⟨-, -, -, m, de, e, f, σ, -, -, -, -, -, hL, -⟩ := h
  obtain rfl : m = 0 := by
    have h := Fintype.card_congr σ
    have hres : Fintype.card (ofBases c').Res = Fintype.card (ofBases c).Res :=
      Fintype.card_congr (resEquiv c c')
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hres] at h
    omega
  rw [← hL.1, Set.range_eq_empty, Submodule.span_empty]

/-- A change of bases in the coordinates of classes of `A`-fields. -/
theorem sum_repr_mul_reduction_true (hR : IsResidualReduction (ofBases c) (ofBases c') R)
    (Q : Fin (n + 2) → Prop) [DecidablePred Q] (v : ∀ p, Q p → P.cohomologyA p)
    (y : Σ p, Fin (c.rank p)) :
    ∑ r : Σ p, Fin (c'.rank p), (if h : Q r.1 then (c'.basisA r.1).repr (v r.1 h) r.2 else 0) *
      R true r y = if h : Q y.1 then (c.basisA y.1).repr (v y.1 h) y.2 else 0 := by
  obtain ⟨q, l⟩ := y
  rw [Fintype.sum_sigma, Finset.sum_eq_single q (fun p _ hp => Finset.sum_eq_zero fun j _ => by
    rw [hR.1 true ⟨p, j⟩ ⟨q, l⟩ fun e => hp (Fin.ext e.symm), mul_zero]) (by simp)]
  by_cases h : Q q
  · simp only [h, dif_pos]
    have h := congrArg (fun w => (c.basisA q).repr w l) ((c'.basisA q).sum_repr (v q h))
    rw [map_sum, Finsupp.finsetSum_apply] at h
    exact (Finset.sum_congr rfl fun j _ => by
      rw [GluedState.reduction_true_eq hR, map_smul, Finsupp.smul_apply, smul_eq_mul]).trans h
  · simp [h]

/-- A change of bases in the coordinates of classes of `B`-fields. -/
theorem sum_repr_mul_reduction_false (hR : IsResidualReduction (ofBases c) (ofBases c') R)
    (Q : Fin (n + 2) → Prop) [DecidablePred Q]
    (v : ∀ p : Fin (n + 2), Q p → P.cohomologyB (n + 1 - p)) (y : Σ p, Fin (c.rank p)) :
    ∑ r : Σ p, Fin (c'.rank p), (if h : Q r.1 then (c'.basisB r.1).repr (v r.1 h) r.2 else 0) *
      R false r y = if h : Q y.1 then (c.basisB y.1).repr (v y.1 h) y.2 else 0 := by
  obtain ⟨q, l⟩ := y
  rw [Fintype.sum_sigma, Finset.sum_eq_single q (fun p _ hp => Finset.sum_eq_zero fun j _ => by
    rw [hR.1 false ⟨p, j⟩ ⟨q, l⟩ fun e => hp (Fin.ext e.symm), mul_zero]) (by simp)]
  by_cases h : Q q
  · simp only [h, dif_pos]
    have h := congrArg (fun w => (c.basisB q).repr w l) ((c'.basisB q).sum_repr (v q h))
    rw [map_sum, Finsupp.finsetSum_apply] at h
    exact (Finset.sum_congr rfl fun j _ => by
      rw [GluedState.reduction_false_eq hR, map_smul, Finsupp.smul_apply, smul_eq_mul]).trans h
  · simp [h]

end Piece

section Matrices

/-- The product of two matrices given component by component. -/
theorem componentMatrix_mul {ι ρ ρ' ρ'' : Type} [Fintype ι] [Fintype ρ']
    (A : Bool → ρ'' → ρ' → ℝ) (B : Bool → ρ' → ρ → ℝ) :
    Matrix.of (componentMatrix ι A) * Matrix.of (componentMatrix ι B) =
      Matrix.of (componentMatrix ι fun b => Matrix.of (A b) * Matrix.of (B b)) := by
  ext x y
  refine (congrArg (fun u => ∑ z, u z * componentMatrix ι B z y) (componentMatrix_eq A x)).trans
    ((sum_componentVector_mul ..).trans ?_)
  by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
  · simp [componentMatrix, h, Matrix.mul_apply]
  · simp [componentMatrix, h]

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {gf₁ gf₁' : GaugeFixing M₁}
  {gf₂ gf₂' : GaugeFixing M₂} {gf : GaugeFixing M} {c₂ : ResidualBases gf₂}
  {c₂' : ResidualBases gf₂'} {c₁ : ResidualBases gf₁} {c₁' : ResidualBases gf₁'}
  {c : ResidualBases gf} {ι : Type} [Fintype ι]
  {R₂ : Bool → (ofBases c₂').Res → (ofBases c₂).Res → ℝ}
  {R₁ : Bool → (ofBases c₁').Res → (ofBases c₁).Res → ℝ}

/-- **The matrix of the reduced space after a change of bases.** -/
theorem reductionMatrix_mul_pairMatrix (h₂ : IsResidualReduction (ofBases c₂) (ofBases c₂') R₂)
    (h₁ : IsResidualReduction (ofBases c₁) (ofBases c₁') R₁)
    (Φ : ∀ g, ResidualFields M g →ₗ[ℝ] PairResidual M₂ M₁ g) :
    Matrix.of (componentMatrix ι (reductionMatrix c₂' c₁' c Φ)) * Matrix.of (pairMatrix ι R₂ R₁) =
      Matrix.of (componentMatrix ι (reductionMatrix c₂ c₁ c Φ)) := by
  refine (componentMatrix_mul _ _).trans (congrArg (fun A => Matrix.of (componentMatrix ι A))
    (funext fun b => Matrix.ext fun x y => ?_))
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  obtain ⟨p, j⟩ := x
  let α := Φ _ (residualA M p (c.basisA p j))
  let β := Φ _ (residualB M (n + 1 - p) (c.basisB p j))
  cases b <;> rcases y with y | y
  · exact (congrArg₂ (· + ·) (sum_repr_mul_reduction_false h₂ _ (fun p h => β.1.2 ⟨_, h⟩) y)
      (Finset.sum_eq_zero fun _ _ => mul_zero _)).trans (add_zero _)
  · exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => mul_zero _)
      (sum_repr_mul_reduction_false h₁ _ (fun p h => β.2.2 ⟨_, h⟩) y)).trans (zero_add _)
  · exact (congrArg₂ (· + ·) (sum_repr_mul_reduction_true h₂ _ (fun p h => α.1.1 ⟨p, h⟩) y)
      (Finset.sum_eq_zero fun _ _ => mul_zero _)).trans (add_zero _)
  · exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => mul_zero _)
      (sum_repr_mul_reduction_true h₁ _ (fun p h => α.2.1 ⟨p, h⟩) y)).trans (zero_add _)

end Matrices

section Redshirt

variable {n : ℕ} {ι ρ₂ ρ₁ ρ₂' ρ₁' ρ : Type} [Fintype ι] [Fintype ρ₂] [Fintype ρ₁] [Fintype ρ₂']
  [Fintype ρ₁'] {deg : ρ₂ ⊕ ρ₁ → ℕ} {deg' : ρ₂' ⊕ ρ₁' → ℕ}

/-- Redshirt fields have `A` zero on the second piece and `B` on the first. -/
theorem apply_eq_zero_of_mem_redshirtFields {R : Bool × ι × ρ → Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ}
    {v : Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ} (hv : v ∈ Supplements.redshirtFields n deg R) :
    (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact ⟨hv.1, hv.2.1⟩
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | add v w _ _ hv hw =>
    exact ⟨fun i r => by rw [Pi.add_apply, hv.1, hw.1, add_zero],
      fun i r => by rw [Pi.add_apply, hv.2, hw.2, add_zero]⟩
  | smul a v _ hv =>
    exact ⟨fun i r => by rw [Pi.smul_apply, hv.1, smul_zero],
      fun i r => by rw [Pi.smul_apply, hv.2, smul_zero]⟩

omit [Fintype ρ₂] [Fintype ρ₁] in
/-- An embedding of smaller residual fields of both pieces keeps such fields. -/
theorem vecMul_pairMatrix_eq_zero (R₂ : Bool → ρ₂' → ρ₂ → ℝ) (R₁ : Bool → ρ₁' → ρ₁ → ℝ)
    {v : Bool × ι × (ρ₂' ⊕ ρ₁') → ℝ}
    (hv : (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0) :
    (∀ i r, Matrix.vecMul v (Matrix.of (pairMatrix ι R₂ R₁)) (true, i, Sum.inr r) = 0) ∧
      ∀ i r, Matrix.vecMul v (Matrix.of (pairMatrix ι R₂ R₁)) (false, i, Sum.inl r) = 0 := by
  refine ⟨fun i r => Finset.sum_eq_zero ?_, fun i r => Finset.sum_eq_zero ?_⟩ <;>
    rintro ⟨b, j, t | t⟩ - <;> by_cases h : b = true <;> simp_all [pairMatrix, componentMatrix] <;>
    exact fun _ => Or.inr rfl

end Redshirt

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
  {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} {gf : GaugeFixing M}
  {c₂ : ResidualBases gf₂} {c₁ : ResidualBases gf₁} {c : ResidualBases gf} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)} {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)}

omit [Fintype ι] [DecidableEq ι] in
/-- Over the zero subspace of every component nothing is integrated out. -/
theorem componentSubspace_eq_bot (ρ : Type) :
    componentSubspace ι (fun _ => (⊥ : Submodule ℝ (ρ → ℝ))) = ⊥ := by
  ext v
  simp only [componentSubspace, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_bot]
  exact ⟨fun h => funext fun x => congrFun (h x.1 x.2.1) x.2.2, fun h b i => by rw [h, map_zero]⟩

/-- A state is its own pushforward along the identity. -/
theorem ResidualSpace.IsState.exists_isPushforward_refl {P : PolarisedManifold n}
    {W : ResidualSpace P} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    {Ψ : List (W.fields ι).Point → StateRing} (h : W.IsState V Ψ) :
    ∃ R, W.IsPushforward W R (componentSubspace ι fun _ => ⊥) Ψ Ψ := by
  classical
  have hΨ : Ψ ∈ formalFunctions (W.fields ι) StateRing := by
    obtain ⟨z, e, -, rfl⟩ := isState_iff.1 h
    exact Submodule.smul_mem _ _ (state_mem_formalFunctionals V.toInteraction W)
  refine ⟨_, isPushforward_iff.2 ⟨isResidualReduction_refl W, hΨ, Ψ, 1, 0, ?_, ?_⟩⟩
  · rw [componentSubspace_eq_bot, HahnSeries.single_zero_one]
    exact isFibreIntegral_refl hΨ
  · rw [show hbarMonomial 1 0 = 1 by simp [hbarMonomial], map_one, one_smul]

/-- **The glued state on cohomological residual fields.**  In dimension two and more `φ` is the
glued state of two pieces exactly when their states are paired along the seam, the redshirt fields
are integrated out, and the vertex variable is set to one. -/
theorem isGluedState_ofBases_iff (hn : n ≠ 0)
    {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c V₂ V₁ (ofBases c₂) (ofBases c₁) φ ↔
      ∃ Ψ₂ Ψ₁ Ψ, (ofBases c₂).IsState V₂ Ψ₂ ∧ (ofBases c₁).IsState V₁ Ψ₁ ∧
        IsGluedSeries G c₂ c₁ c Ψ₂ Ψ₁ Ψ ∧ IsValueAtOne Ψ φ := by
  constructor
  · intro h
    obtain ⟨gf₂', gf₁', c₂', c₁', R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, Φ, ⟨E₂, e₂⟩, ⟨E₁, e₁⟩, hE, h₂, h₁,
      hF, h, hφ⟩ := (isGluedState_iff hn).1 h
    refine ⟨Ψ₂, Ψ₁, Φ, h₂, h₁, ⟨E, F, hE, hF, ?_⟩, hφ⟩
    rw [componentSubspace_eq_bot_of_ofBases e₂, componentSubspace_eq_bot_of_ofBases e₁,
      Submodule.map_bot, Submodule.map_bot, bot_sup_eq, bot_sup_eq,
      reductionMatrix_mul_pairMatrix e₂.1 e₁.1] at h
    obtain ⟨-, -, m, de, e, f, -, -, -, -, -, -, hL, -⟩ := id h
    intro deg R
    rw [show Supplements.redshirtFields n deg R = _ from
      Supplements.redshirtFields_eq hL ?_]
    · exact h
    · rintro _ ⟨v, hv, rfl⟩
      exact vecMul_pairMatrix_eq_zero R₂ R₁ (apply_eq_zero_of_mem_redshirtFields hv)
  · rintro ⟨Ψ₂, Ψ₁, Ψ, h₂, h₁, h, hφ⟩
    obtain ⟨R₂, p₂⟩ := h₂.exists_isPushforward_refl
    obtain ⟨R₁, p₁⟩ := h₁.exists_isPushforward_refl
    exact ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, _, _, Ψ₂, Ψ₁, Ψ₂, Ψ₁, Ψ, h₂, p₂, h₁, p₁, h, hφ⟩

end FieldTheoryResults.BVBFV
