/-
Division of a BV pushforward by the first of two stages.
-/
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.Unique
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.ExponentForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.ReducedFrame

/-!
# Division of BV pushforwards in stages

A series is pushed forward over a Lagrangian subspace, and over a larger one that is the sum of it
and of the image of a subspace of the smaller residual fields.  Then the second pushforward is a
pushforward of the first one.

## Main results

* `FieldTheoryResults.BVBFV.IsSeriesPushforward.of_composite`: the second stage.
-/

open scoped Manifold ContDiff Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

section Form

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ} {x : Fin m → V}

/-- The matrix of a form on a family, applied to coefficients. -/
theorem form_mulVec (B : LinearMap.BilinForm ℝ V) (x : Fin m → V) (c : Fin m → ℝ) (r : Fin m) :
    ((Matrix.of fun r s => B (x r) (x s)) *ᵥ c) r = B (x r) (∑ s, c s • x s) := by
  show ∑ s, B (x r) (x s) * c s = _
  simp [mul_comm]

/-- A form is nondegenerate on a subspace if its determinant there is not zero. -/
theorem eq_zero_of_det_form_ne_zero {B : LinearMap.BilinForm ℝ V}
    (hdet : (Matrix.of fun r s => B (x r) (x s)).det ≠ 0) {v : V}
    (hv : v ∈ Submodule.span ℝ (Set.range x))
    (h : ∀ w ∈ Submodule.span ℝ (Set.range x), B w v = 0) : v = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  have hc : (Matrix.of fun r s => B (x r) (x s)) *ᵥ c = 0 := funext fun r =>
    (form_mulVec B x c r).trans (h _ (Submodule.subset_span ⟨r, rfl⟩))
  simp [Matrix.eq_zero_of_mulVec_eq_zero hdet hc]

/-- The determinant of a form is not zero on a subspace where it is nondegenerate. -/
theorem det_form_ne_zero_of_linearIndependent {B : LinearMap.BilinForm ℝ V}
    (hx : LinearIndependent ℝ x) (h : ∀ v ∈ Submodule.span ℝ (Set.range x),
      (∀ w ∈ Submodule.span ℝ (Set.range x), B w v = 0) → v = 0) :
    (Matrix.of fun r s => B (x r) (x s)).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hc (funext (Fintype.linearIndependent_iff.1 hx c (h _ (Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)) fun w hw => ?_)))
  refine Submodule.span_le (p := LinearMap.ker (B.flip (∑ s, c s • x s))).2 ?_ hw
  rintro _ ⟨r, rfl⟩
  exact (form_mulVec B x c r).symm.trans (congrFun hc0 r)

variable {X Y : Type} [Fintype X] [Fintype Y] {A A₁ : X → Y → ℝ} {L : Submodule ℝ (Y → ℝ)}
  {L' : Submodule ℝ (X → ℝ)} {B : LinearMap.BilinForm ℝ (Y → ℝ)} {m₂ : ℕ} {e' : Fin m → X → ℝ}
  {e₂ : Fin m₂ → Y → ℝ}

omit [Fintype Y] in
/-- **The form on the second subspace is nondegenerate** if that on the sum is. -/
theorem det_form_ne_zero (hA₁ : LinearIndependent ℝ A₁) (hsub : ∀ x, A₁ x - A x ∈ L)
    (horth : ∀ v ∈ L, ∀ x, B v (A₁ x) = 0) (he' : LinearIndependent ℝ e')
    (hL' : Submodule.span ℝ (Set.range e') = L')
    (hL : Submodule.span ℝ (Set.range e₂) = L ⊔ L'.map (Fintype.linearCombination ℝ A))
    (hdet : (Matrix.of fun r s => B (e₂ r) (e₂ s)).det ≠ 0) :
    (Matrix.of fun r s => B (Fintype.linearCombination ℝ A₁ (e' r))
      (Fintype.linearCombination ℝ A₁ (e' s))).det ≠ 0 := by
  have hsub' : ∀ v, Fintype.linearCombination ℝ A₁ v - Fintype.linearCombination ℝ A v ∈ L :=
    fun v => by
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
        ← Finset.sum_sub_distrib]
      exact L.sum_mem fun x _ => by rw [← smul_sub]; exact L.smul_mem _ (hsub x)
  refine det_form_ne_zero_of_linearIndependent (B := B.compl₁₂ (Fintype.linearCombination ℝ A₁)
    (Fintype.linearCombination ℝ A₁)) he' fun v hv h1 => ?_
  rw [hL'] at hv h1
  set u := Fintype.linearCombination ℝ A₁ v with hu
  have h2 : ∀ w ∈ L, B w u = 0 := fun w hw => by
    rw [hu, Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_eq_zero fun x _ => by rw [map_smul, horth w hw, smul_zero]
  refine funext (Fintype.linearIndependent_iff.1 hA₁ v
    (eq_zero_of_det_form_ne_zero hdet (v := u) ?_ fun w hw => ?_))
  · rw [hL, ← sub_add_cancel u (Fintype.linearCombination ℝ A v)]
    exact Submodule.add_mem_sup (hsub' v) ⟨v, hv, rfl⟩
  · rw [hL] at hw
    obtain ⟨l, hl, _, ⟨w, hw', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    have h3 : B (Fintype.linearCombination ℝ A₁ w) u = 0 := h1 w hw'
    rw [← sub_sub_cancel (Fintype.linearCombination ℝ A₁ w) (Fintype.linearCombination ℝ A w),
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h3, h2 l hl, h2 _ (hsub' w),
      sub_zero, add_zero]

end Form

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' ρ'' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  [Fintype ρ''] {deg : ρ → ℕ} {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ}
  {A : Matrix (Bool × ι × ρ') (Bool × ι × ρ) ℝ} {A' : Matrix (Bool × ι × ρ'') (Bool × ι × ρ') ℝ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)} {L' : Submodule ℝ (Bool × ι × ρ' → ℝ)}
  {E F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {F₁ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
  {Φ : List (compositeSpace n N ι ρ'' aPart deg'').Point → StateRing}

/-- A pushforward of a multiple. -/
theorem IsSeriesPushforward.smul {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ) (b : LaurentPolynomial ℂ) :
    IsSeriesPushforward n aPart deg deg' M L ((PowerSeries.C b : StateRing) • F)
      ((PowerSeries.C b : StateRing) • Φ) := by
  obtain ⟨hF, hM, Ψ, z, d, hI, rfl⟩ := isSeriesPushforward_iff.1 h
  exact isSeriesPushforward_iff.2 ⟨Submodule.smul_mem _ _ hF, hM, _, z, d, hI.smul b,
    smul_comm _ _ _⟩

/-- **The second stage of a pushforward.** -/
theorem IsSeriesPushforward.of_composite (hF : HasExponent IsResidual E F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) (h₁ : IsSeriesPushforward n aPart deg deg' A L F F₁)
    (h : IsSeriesPushforward n aPart deg deg'' (A' * A) (L ⊔ L'.map A.vecMulLinear) F Φ) :
    IsSeriesPushforward n aPart deg' deg'' A' L' F₁ Φ := by
  have e₁ : A.vecMulLinear = Fintype.linearCombination ℝ A := LinearMap.ext fun v =>
    (Matrix.vecMul_eq_sum ..).trans (Fintype.linearCombination_apply ..).symm
  have e₂ : A' * A = fun x => Fintype.linearCombination ℝ A (A' x) := funext fun x =>
    (Matrix.mul_apply_eq_vecMul ..).trans (LinearMap.congr_fun e₁ (A' x))
  obtain ⟨hFm, hA, Ψ₁, z, d, hI, rfl⟩ := isSeriesPushforward_iff.1 h₁
  obtain ⟨m, de, e, f, σ, q, hg, -, hev, -⟩ := (isFibreIntegral_iff_average hFm).1 hI
  obtain ⟨-, hA₂, Ψ₂, z₂, d₂, hI₂, rfl⟩ := isSeriesPushforward_iff.1 h
  rw [e₁, e₂] at hI₂
  rw [e₂] at hA₂
  obtain ⟨m₂, de₂, e₂, f₂, σ₂, q₂, hg₂, -, hev₂, -⟩ := (isFibreIntegral_iff_average hFm).1 hI₂
  -- the exponent of the first stage
  obtain ⟨B, hB⟩ := hF.exists_form
  obtain ⟨A₁, hA₁, hsub, horth, hΨ₁, E₁, hE₁, hB₁⟩ := hg.exists_exponent hFm hA hF h0 σ hB
  -- the frame of the second stage
  have hA' := hA.of_comp hA₂
  obtain ⟨m', de', e', f', hL'⟩ := hg.frame.exists_of_comp hA hA₂ hg₂.frame
  have hev' : Even (Fintype.card {r // Even (de' r)}) := by
    rw [← (isLagrangianFrame_joinedFrame hA hg.frame hL').card_even_eq hA₂ hg₂.frame,
      card_part_sum finSumFinEquiv fun z => Even z] at hev₂
    simp only [QuantisationTheory.BVBFV.compositeDegree, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr] at hev₂
    exact (Nat.even_add.1 hev₂).1 hev
  -- the second stage exists, and pushforwards in stages are unique
  have hq₂ : (Matrix.of fun r s => B (e₂ r) (e₂ s)) = q₂ := Matrix.ext (hg₂.form_lines hF h0 hB)
  have hdet := det_form_ne_zero (A := A) (B := B) hA₁.linearIndependent hsub horth
    (hL'.linearIndependent hA') hL'.1 hg₂.frame.1 (hq₂ ▸ hg₂.det_ne_zero)
  have hq : ∀ r s, comap (fibreMap n aPart deg' deg'' de' e' A') E₁
      [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩] = actionCoeff (B (Fintype.linearCombination ℝ A₁
        (e' r)) (Fintype.linearCombination ℝ A₁ (e' s))) := fun r s =>
    (hB₁.apply_lines hE₁.mem (fun r y => (hL'.2.1 r y).1) r s 1 1).trans (by
      rw [one_smul, one_smul]; rfl)
  obtain ⟨Φ', hΦ'⟩ := hE₁.exists_isSeriesPushforward (mem_of_isSeriesExpectation
    (frameFactor_mem hFm fun r s => (hg.symm r s).1) hg.average) (hΨ₁ ▸ h0) hA' hL' hq hdet hev'
  have h₂ := hΦ'.smul (hbarMonomial z d)
  rwa [Supplements.SeriesPushforward.eq_of_isSeriesPushforward h0 (h₁.trans hF h0 h₂) h] at h₂

end FieldTheoryResults.BVBFV
