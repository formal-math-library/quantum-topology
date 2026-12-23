/-
Line bundles on the stack of bundles along a projective line.
-/
import Canon.Lemmas.Supplements.BasicLineBundle.SectionExponent

/-!
# Line bundles along a projective line of bundles

Let a line bundle on the stack of bundles on a curve be trivial on an open part of the stack.  If
this part contains a family of bundles over a projective line in the direction of a root, then the
exponent of the line bundle at the root is zero: a generator has constant values at both ends of the
line, and they differ by the power given by the exponent.

## Main results

* `ComplementaryLemmas.SemistableLine.exists_carries_unit_eq`: the units between the two ends of a line.
* `ComplementaryLemmas.SemistableLine.exponent_eq_zero`: **the exponent is zero.**
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra.CellDatum
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open scoped Polynomial

namespace ComplementaryLemmas.SemistableLine

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y}

/-- The bundles at the two ends of a projective line are isomorphic where they meet, and a cocycle
compares them by powers of the coordinate. -/
theorem exists_carries_unit_eq {C : TwoChartCurve ℂ} {τ : D.WordCocycle C} {E : C.Disc} {i : ι}
    {n : ℤ} (hτ : τ.HasExponent E i n) {p z : C.A}
    (hpz : IsDualPair (fun _ : Unit => E.exp) () p z) (v : List (ι × C.A)) {t : ℂ} (ht : t ≠ 0) :
    ∃ δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁),
      C.Carries 1 δ (D.word (paramWord (1 : ℂ) (v ++ [(D.opp i, z)] ++ [(i, (t⁻¹ - 1) • p)])))
        (D.word (paramWord 1 (v ++ [(i, (1 - t) • p)]))) ∧
      (τ.unit (paramWord (1 : ℂ) (v ++ [(D.opp i, z)] ++ [(i, (t⁻¹ - 1) • p)]))
        (paramWord 1 (v ++ [(i, (1 - t) • p)])) 1 δ : ℂ) = t ^ n := by
  have h1 : 1 + (t - 1) * 1 ≠ 0 := by rwa [mul_one, add_sub_cancel]
  obtain ⟨δ, hδ⟩ := WordCocycle.exists_carries_nil E (D := D)
    (w := paramWord (1 : ℂ) (D.poleWord i p z (t - 1) 1)) fun s => by
      rw [WordCocycle.expand_word_paramWord]
      exact isRegularWord_poleWord hpz i h1 s
  -- the words of the second end and of the first end followed by a word without poles
  have h2 (r : ℂ[X]) : D.word (paramWord r (v ++ [(D.opp i, z)] ++ [(i, (t⁻¹ - 1) • p)])) =
      D.word (paramWord r (v ++ [(i, (1 - t) • p)] ++ D.poleWord i p z (t - 1) 1)) := by
    have h4 : -((t - 1) / (1 + (t - 1))) = t⁻¹ - 1 := by
      rw [add_sub_cancel, sub_div, div_self ht, one_div, neg_sub]
    have h5 : D.word (paramWord r ([(i, (1 - t) • p)] ++ D.poleWord i p z (t - 1) 1)) =
        D.word (paramWord r ([(D.opp i, z)] ++ [(i, (t⁻¹ - 1) • p)])) := by
      simp only [word, paramWord, poleWord, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, Prod.map_fst, Prod.map_snd, mul_one, one_smul]
      rw [h4, ← mul_assoc, ← D.x_add, ← TensorProduct.tmul_add, ← add_smul, sub_add_sub_cancel,
        sub_self, zero_smul, TensorProduct.tmul_zero, D.x_zero, one_mul]
    rw [List.append_assoc, List.append_assoc, paramWord_append, word_append, ← h5, ← word_append,
      ← paramWord_append]
  have h3 : C.Carries 1 δ
      (D.word (paramWord (1 : ℂ) (v ++ [(i, (1 - t) • p)] ++ D.poleWord i p z (t - 1) 1)))
      (D.word (paramWord 1 (v ++ [(i, (1 - t) • p)]))) := by
    rw [TwoChartCurve.Carries, map_one, one_mul] at hδ ⊢
    rw [paramWord_append, word_append, mul_assoc, hδ]
    exact mul_one _
  have h4 : D.word (paramWord (1 : ℂ) (v ++ [(D.opp i, z)] ++ [(i, (t⁻¹ - 1) • p)])) =
      D.word (paramWord 1 (v ++ [(i, (1 - t) • p)] ++ D.poleWord i p z (t - 1) 1)) := by
    have h := congrArg (paramMap H C.A (Polynomial.aeval (1 : ℂ))) (h2 1)
    rw [paramMap, map_word, map_word] at h
    change D.word (mapWord _ _ _) = D.word (mapWord _ _ _) at h
    rwa [mapWord_paramWord, mapWord_paramWord, map_one] at h
  refine ⟨δ, h4 ▸ h3, ?_⟩
  have h5 := τ.unit_mul_unit (TwoChartCurve.carries_one h4) h3
  rw [Supplements.unit_paramWord_eq_one τ (h2 _), one_mul, one_mul, one_mul,
    τ.unit_append _ _ hδ, paramWord_poleWord] at h5
  rw [paramWord_poleWord] at hδ
  rw [← h5, hτ hpz _ _ h1 δ hδ, Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_one, add_sub_cancel]

/-- An open part of the affine line that contains all complex points is everything. -/
theorem eq_univ_of_forall_eval {U : Set (PrimeSpectrum ℂ[X])} (hU : IsOpen U)
    (h : ∀ c : ℂ, PrimeSpectrum.comap (Polynomial.aeval c : ℂ[X] →ₐ[ℂ] ℂ).toRingHom ⊥ ∈ U) :
    U = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨m, hm, hxm⟩ := x.asIdeal.exists_le_maximal x.isPrime.ne_top
  let _ := Ideal.Quotient.field m
  have : Module.Finite ℂ (ℂ[X] ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ[X] ⧸ m)).2
    (Ideal.Quotient.mk m Polynomial.X)
  have hm' (q : ℂ[X]) : q ∈ m ↔ Polynomial.aeval c q = 0 := by
    have h1 : Ideal.Quotient.mk m q = algebraMap ℂ (ℂ[X] ⧸ m) (Polynomial.aeval c q) := by
      refine (DFunLike.congr_fun (Polynomial.algHom_ext (f := Ideal.Quotient.mkₐ ℂ m)
        (g := (Algebra.ofId ℂ (ℂ[X] ⧸ m)).comp (Polynomial.aeval c)) ?_) q)
      rw [AlgHom.comp_apply, Polynomial.aeval_X]
      exact hc.symm
    rw [← Ideal.Quotient.eq_zero_iff_mem, h1, map_eq_zero]
  refine hU.stableUnderGeneralization ((PrimeSpectrum.le_iff_specializes _ _).1 fun q hq => ?_) (h c)
  exact (hm' q).1 (hxm hq)

variable [Algebra.FinitePresentation ℂ H] {Z : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {P : ObjectProperty (Bun Z ((Spec (.of H)).asOver (Spec (.of ℂ))))}

/-- A family of bundles over a line has an open property if its members have it. -/
theorem of_forall_eval
    (hP : ∀ y, ∃ U : (Bun.toBase.obj y).left.Opens, ∀ {z} (f : z ⟶ y),
      P z ↔ (Bun.toBase.map f).left ⁻¹ᵁ U = ⊤)
    {g : Points ℂ H (ℂ[X] ⊗[ℂ] C.toTwoChartCurve.A)}
    (h : ∀ c : ℂ, P (gluedBundle C (paramMap H _ (Polynomial.aeval c) g))) :
    P (gluedBundle C g) := by
  obtain ⟨U, hU⟩ := hP (gluedBundle C g)
  have h1 : (show TopologicalSpace.Opens (PrimeSpectrum ℂ[X]) from U) = ⊤ :=
    TopologicalSpace.Opens.ext <| eq_univ_of_forall_eval (TopologicalSpace.Opens.isOpen _) fun c =>
      ((hU (gluedMap C (Polynomial.aeval c) (TwoChartCurve.carries_one rfl))).1 (h c)).ge
        (Set.mem_univ (⊥ : PrimeSpectrum ℂ))
  exact (hU (𝟙 _)).2 (h1 ▸ rfl)

/-- **A line bundle that is trivial on an open part** of the stack of bundles has the exponent zero
at a root, if this part contains a projective line in the direction of the root. -/
theorem exponent_eq_zero
    (hP : ∀ y, ∃ U : (Bun.toBase.obj y).left.Opens, ∀ {z} (f : z ⟶ y),
      P z ↔ (Bun.toBase.map f).left ⁻¹ᵁ U = ⊤)
    {M : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}
    {τ : D.WordCocycle C.toTwoChartCurve}
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤)} (h : τ.IsFrame M e)
    (φ : M.pullback P.ι ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of ℂ))))
    {E : C.toTwoChartCurve.Disc} {i : ι} {n : ℤ} (hτ : τ.HasExponent E i n)
    {p z : C.toTwoChartCurve.A} (hpz : IsDualPair (fun _ : Unit => E.exp) () p z)
    {v : List (ι × C.toTwoChartCurve.A)}
    (h₀ : ∀ c : ℂ, P (gluedBundle C (D.word (paramWord (1 : ℂ) (v ++ [(i, c • p)])))))
    (h₁ : ∀ c : ℂ,
      P (gluedBundle C (D.word (paramWord (1 : ℂ) (v ++ [(D.opp i, z)] ++ [(i, c • p)]))))) :
    n = 0 := by
  obtain ⟨σ, hσ, hσ₀⟩ := StackModule.exists_isGenerator_of_iso φ
  have hσ' {y' y} (hy' : P y') (hy : P y) (f : y' ⟶ y) :
      restrictSection M f (σ ⟨y, hy⟩) = σ ⟨y', hy'⟩ :=
    hσ₀ (y' := ⟨y', hy'⟩) (y := ⟨y, hy⟩) (ObjectProperty.homMk f)
  -- a generator is constant along each end of the line
  have key (v : List (ι × C.toTwoChartCurve.A))
      (hv : ∀ c : ℂ, P (gluedBundle C (D.word (paramWord (1 : ℂ) (v ++ [(i, c • p)]))))) :
      ∃ a : ℂ, a ≠ 0 ∧
        ∀ c : ℂ, paramSmul a (e (paramWord (1 : ℂ) (v ++ [(i, c • p)]))) = σ ⟨_, hv c⟩ := by
    let W : List (ι × ℂ[X] ⊗[ℂ] C.toTwoChartCurve.A) :=
      paramWord 1 v ++ paramWord Polynomial.X [(i, p)]
    have hW (c : ℂ) : mapWord C.toTwoChartCurve.A (Polynomial.aeval c) W =
        paramWord (1 : ℂ) (v ++ [(i, c • p)]) := by
      rw [mapWord_append, mapWord_paramWord, map_one, mapWord_paramWord, Polynomial.aeval_X,
        paramWord_append]
      simp [paramWord, TensorProduct.smul_tmul']
    have hW' (c : ℂ) : paramMap H C.toTwoChartCurve.A (Polynomial.aeval c) (D.word W) =
        D.word (paramWord (1 : ℂ) (v ++ [(i, c • p)])) := by
      rw [paramMap, map_word]
      exact congrArg D.word (hW c)
    have hWP : P (gluedBundle C (D.word W)) := of_forall_eval hP fun c => (hW' c).symm ▸ hv c
    obtain ⟨F, hF⟩ := exists_paramSmul_eq (h.isGenerator W) (hσ ⟨_, hWP⟩)
    obtain ⟨a, ha, ha'⟩ := Polynomial.isUnit_iff.1 F.isUnit
    refine ⟨a, ha.ne_zero, fun c => ?_⟩
    have h3 := hσ' (hv c) hWP
      (gluedMap C (Polynomial.aeval c) (TwoChartCurve.carries_one (hW' c)))
    rw [← hF, restrictSection_paramSmul] at h3
    have h4 := h.restrict_eq (Polynomial.aeval c) (TwoChartCurve.carries_one (hW' c))
    rw [hW, Supplements.unit_paramWord_eq_one τ rfl] at h4
    rw [h4.trans one_paramSmul, ← ha', Polynomial.aeval_C] at h3
    exact h3
  obtain ⟨a, ha, ha'⟩ := key _ h₀
  obtain ⟨b, hb, hb'⟩ := key _ h₁
  have hn (t : ℂ) (ht : t ≠ 0) : b * t ^ n = a := by
    obtain ⟨δ, hδ, hu⟩ := exists_carries_unit_eq hτ hpz v ht
    have h3 : C.toTwoChartCurve.Carries 1 δ (paramMap H C.toTwoChartCurve.A (AlgHom.id ℂ ℂ)
        (D.word (paramWord (1 : ℂ) (v ++ [(D.opp i, z)] ++ [(i, (t⁻¹ - 1) • p)]))))
        (D.word (paramWord 1 (v ++ [(i, (1 - t) • p)]))) := by
      rwa [paramMap_id]
    have h4 := hσ' (h₀ (1 - t)) (h₁ (t⁻¹ - 1)) (gluedMap C (AlgHom.id ℂ ℂ) h3)
    have h5 : restrictSection M (gluedMap C (AlgHom.id ℂ ℂ) h3) (e _) = paramSmul (t ^ n) (e _) := by
      refine (h.restrict_eq (AlgHom.id ℂ ℂ) h3).trans ?_
      rw [mapWord_paramWord, map_one, hu]
      rfl
    rw [← hb', ← ha', restrictSection_paramSmul, h5, ← mul_paramSmul] at h4
    exact paramSmul_injective (h.isGenerator _) h4
  have h2 := (hn 1 one_ne_zero).trans (hn 2 two_ne_zero).symm
  have h3 : (2 : ℂ) ^ n = 1 := by
    rw [one_zpow] at h2
    exact (mul_left_cancel₀ hb h2).symm
  have h4 : (2 : ℝ) ^ n = 1 := Complex.ofReal_injective (by push_cast; exact h3)
  exact (zpow_eq_one_iff_right₀ zero_le_two (by norm_num)).1 h4

end ComplementaryLemmas.SemistableLine
