/-
The first of two stages of a BV pushforward.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Division
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.LagrangianSpan

/-!
# The first stage of a BV pushforward

A series is pushed forward over a Lagrangian subspace.  If the exponent is nondegenerate on a
smaller isotropic subspace, the series can be pushed forward over this first, to the reduced space,
and then over the image of the Lagrangian subspace there.

## Main results

* `FieldTheoryResults.BVBFV.IsSeriesPushforward.of_sub_mem`: embeddings that are equal modulo the subspace.
* `FieldTheoryResults.BVBFV.IsSeriesPushforward.exists_stages`: the two stages.
-/

open scoped Manifold ContDiff Matrix

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' ρ'' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  [Fintype ρ''] {deg : ρ → ℕ} {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ}
  {L T : Submodule ℝ (Bool × ι × ρ → ℝ)}
  {E F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}

/-- **A pushforward depends on the embedding only modulo the Lagrangian subspace.** -/
theorem IsSeriesPushforward.of_sub_mem {M M₁ : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    {Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
    (hE : HasExponent IsResidual E F) (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ)
    (hM₁ : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M₁ x y = 0)
    (hL : ∀ x, M₁ x - M x ∈ L) : IsSeriesPushforward n aPart deg deg' M₁ L F Φ := by
  obtain ⟨hF, hM, Ψ, z, d, hI, rfl⟩ := isSeriesPushforward_iff.1 h
  obtain ⟨m, de, e, f, σ, q, hg, -⟩ := (isFibreIntegral_iff_average hF).1 hI
  exact isSeriesPushforward_iff.2 ⟨hF, isSymplecticEmbedding_of_sub_mem hM hg.frame hM₁ hL, Ψ, z, d,
    hI.of_sub_mem hF hM hE h0 hM₁ hL, rfl⟩

/-- An exponent couples opposite degrees. -/
theorem IsExponentForm.eq_zero_of_degree {B : LinearMap.BilinForm ℝ (Bool × ι × ρ → ℝ)}
    (hB : IsExponentForm E B) (hE : HasDegree 0 E) {v w : Bool × ι × ρ → ℝ} {a b : ℤ}
    (hv : ∀ y, coordinateDegree deg y ≠ a → v y = 0)
    (hw : ∀ y, coordinateDegree deg y ≠ b → w y = 0) (hab : a + b ≠ 0) : B v w = 0 := by
  refine actionCoeff_injective ?_
  rw [← hB, residualDerivative_residualDerivative, map_zero]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : coordinateDegree deg y = b
  · rw [Finset.sum_eq_zero fun x _ => ?_, smul_zero]
    by_cases hx : coordinateDegree deg x = a
    · rw [hE _ (by
        rw [GradedSpace.listDegree, List.map_cons, List.map_singleton, List.sum_pair]
        exact fun h => hab (hx ▸ hy ▸ h)), smul_zero]
    · rw [hv x hx, zero_smul]
  · rw [hw y hy, zero_smul]

/-- The exponent is nondegenerate where the series is integrated. -/
theorem IsSeriesPushforward.eq_zero_of_form_eq_zero {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    {Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
    {B : LinearMap.BilinForm ℝ (Bool × ι × ρ → ℝ)} (hE : HasExponent IsResidual E F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) (hB : IsExponentForm E B)
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ) {v : Bool × ι × ρ → ℝ} (hv : v ∈ L)
    (hv' : ∀ w ∈ L, B w v = 0) : v = 0 := by
  obtain ⟨hF, -, Ψ, z, d, hI, -⟩ := isSeriesPushforward_iff.1 h
  obtain ⟨m, de, e, f, σ, q, hg, -⟩ := (isFibreIntegral_iff_average hF).1 hI
  have hq : (Matrix.of fun r s => B (e r) (e s)) = q := Matrix.ext (hg.form_lines hE h0 hB)
  rw [← hg.frame.1] at hv hv'
  exact eq_zero_of_det_form_ne_zero (hq ▸ hg.det_ne_zero) hv hv'

/-- **A pushforward in two stages.**  If the exponent is nondegenerate on an isotropic subspace `T`
of `L` with the reduced space `Q`, the pushforward over `L` is one over `T`, for some embedding of
the reduced space, followed by one over the image of `L` there. -/
theorem IsSeriesPushforward.exists_stages {R : Matrix (Bool × ι × ρ'') (Bool × ι × ρ) ℝ}
    {Q : Matrix (Bool × ι × ρ') (Bool × ι × ρ) ℝ}
    {Φ : List (compositeSpace n N ι ρ'' aPart deg'').Point → StateRing}
    {B : LinearMap.BilinForm ℝ (Bool × ι × ρ → ℝ)} {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × ρ → ℝ}
    (hE : HasExponent IsResidual E F) (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (hB : IsExponentForm E B) (h : IsSeriesPushforward n aPart deg deg'' R L F Φ)
    (hQ : IsSymplecticEmbedding n deg deg' Q) (hT : IsLagrangianFrame n deg Q T de e f)
    (hTL : T ≤ L) (hdet : (Matrix.of fun r s => B (e r) (e s)).det ≠ 0)
    (heven : Even (Fintype.card {r // Even (de r)})) :
    ∃ (Q' : Matrix (Bool × ι × ρ') (Bool × ι × ρ) ℝ)
      (R' : Matrix (Bool × ι × ρ'') (Bool × ι × ρ') ℝ) (L' : _) (F₁ : _),
      IsSeriesPushforward n aPart deg deg' Q' T F F₁ ∧
      IsSeriesPushforward n aPart deg' deg'' R' L' F₁ Φ ∧ R' * Q' = R ∧
      T ⊔ L'.map Q'.vecMulLinear = L := by
  have hR := h.2.1
  have hq : ∀ r s, comap (fibreMap n aPart deg deg' de e Q) E
      [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩] = actionCoeff (B (e r) (e s)) := fun r s =>
    (hB.apply_lines hE.mem (fun r y => (hT.2.1 r y).1) r s 1 1).trans (by rw [one_smul, one_smul])
  obtain ⟨F₁, h₁⟩ := hE.exists_isSeriesPushforward h.1 h0 hQ hT hq hdet heven
  have hlin : ∀ v, Q.vecMulLinear v = ∑ x, v x • Q x := fun v => Matrix.vecMul_eq_sum v Q
  -- vectors orthogonal to the first subspace are in its sum with the image
  have hsub : ∀ v, (∀ r, coordinatePairing n deg v (e r) = 0) →
      v - Q.vecMulLinear (projectionCoordinate n deg deg' Q v) ∈ T := fun v hv => by
    rw [← hT.1, mem_lagrangian_iff (fun r x => hT.2.2.1 r x) hT.2.2.2.2 hT.2.2.2.1, hlin]
    refine ⟨fun x => coordinatePairing_sub_image hQ v x, fun r => ?_⟩
    have h1 : ∀ x, pairingForm deg n (Q x) (e r) = 0 := fun x =>
      (coordinatePairing_symm deg _ _).trans (hT.2.2.1 r x).1
    have h2 : pairingForm deg n v (e r) = 0 := hv r
    show pairingForm deg n _ _ = 0
    simp [h1, h2]
  obtain ⟨m₂, de₂, e₂, f₂, -, -, -, -, -, -, hK, -⟩ := h.2.2
  have hK' := mem_lagrangian_iff (fun r x => hK.2.2.1 r x) hK.2.2.2.2 hK.2.2.2.1
  rw [hK.1] at hK'
  have he : ∀ r, e r ∈ L := fun r => hTL (hT.1 ▸ Submodule.subset_span ⟨r, rfl⟩)
  have hle : L ≤ ⨅ r, LinearMap.ker ((pairingForm deg n).flip (e r)) := by
    rw [← hK.1, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact (Submodule.mem_iInf _).2 fun r =>
      (coordinatePairing_symm deg _ _).trans (((hK' _).1 (he r)).2 s)
  -- the embedding of the second stage, and the rows of `R` up to the first subspace
  let R' : Matrix (Bool × ι × ρ'') (Bool × ι × ρ') ℝ :=
    Matrix.of fun x => projectionCoordinate n deg deg' Q (R x)
  have hR' : ∀ x, R x - Q.vecMulLinear (R' x) ∈ T := fun x =>
    hsub (R x) fun r => (coordinatePairing_symm deg _ _).trans (((hK' _).1 (he r)).1 x)
  have hR'Q : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg'' x → (R' * Q) x y = 0 :=
    fun x y hy => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : coordinateDegree deg' z = coordinateDegree deg'' x
      · rw [hQ.1 z y (hz ▸ hy), mul_zero]
      · exact mul_eq_zero_of_left (projectionCoordinate_eq_zero hQ (hR.1 x) z hz) _
  have hsub' : ∀ x, R x - (R' * Q) x ∈ T := fun x => by
    rw [Matrix.mul_apply_eq_vecMul]
    exact hR' x
  have hsymp : IsSymplecticEmbedding n deg' deg'' R' := by
    refine hQ.of_comp ?_
    have h := isSymplecticEmbedding_of_sub_mem hR hK (M₁ := R' * Q) hR'Q fun x => by
      rw [← neg_sub]
      exact L.neg_mem (hTL (hsub' x))
    exact (funext fun x => (Matrix.mul_apply_eq_vecMul ..).trans ((hlin _).trans
      (Fintype.linearCombination_apply ..).symm) : R' * Q = _) ▸ h
  -- the rows of the first embedding are changed by vectors of the first subspace
  let P : Matrix (Bool × ι × ρ') (Bool × ι × ρ'') ℝ :=
    Matrix.of fun z => projectionCoordinate n deg' deg'' R' fun y => if z = y then 1 else 0
  have hP : R' * P = 1 := funext fun x => by
    have h := projectionCoordinate_sum hsymp (Pi.single x 1)
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_smul])
      fun hx => (hx (Finset.mem_univ x)).elim, Pi.single_eq_same, one_smul,
      LinearMap.pi_apply_eq_sum_univ] at h
    rw [Matrix.mul_apply_eq_vecMul, Matrix.vecMul_eq_sum]
    exact h.trans (funext fun y => Matrix.one_eq_pi_single.symm)
  let Q' : Matrix (Bool × ι × ρ') (Bool × ι × ρ) ℝ := Q + P * (R - R' * Q)
  have hQ' : R' * Q' = R := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hP, Matrix.one_mul, add_sub_cancel]
  have hQT : ∀ z, Q' z - Q z ∈ T := fun z => by
    have h : Q' z - Q z = ∑ x, P z x • (R x - (R' * Q) x) :=
      (add_sub_cancel_left (Q z) _).trans ((Matrix.mul_apply_eq_vecMul ..).trans
        (Matrix.vecMul_eq_sum ..))
    exact h ▸ T.sum_mem fun x _ => T.smul_mem _ (hsub' x)
  have h₂ := h₁.of_sub_mem (M₁ := Q') hE h0 (fun z y hy => ?_) hQT
  · have hL' : T ⊔ (L.comap Q'.vecMulLinear).map Q'.vecMulLinear = L := by
      refine le_antisymm (sup_le hTL (Submodule.map_comap_le _ _)) fun v hv => ?_
      set w := projectionCoordinate n deg deg' Q v with hw
      have h : v - Q'.vecMulLinear w ∈ T := by
        rw [← sub_sub_sub_cancel_right v _ (Q.vecMulLinear w)]
        refine T.sub_mem (hsub v fun r => (Submodule.mem_iInf _).1 (hle hv) r) ?_
        rw [hlin, show Q'.vecMulLinear w = ∑ x, w x • Q' x from Matrix.vecMul_eq_sum w Q',
          ← Finset.sum_sub_distrib]
        exact T.sum_mem fun x _ => by rw [← smul_sub]; exact T.smul_mem _ (hQT x)
      rw [← sub_add_cancel v (Q'.vecMulLinear w)]
      refine Submodule.add_mem_sup h ⟨w, ?_, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ← sub_sub_cancel v (Q'.vecMulLinear w)]
      exact L.sub_mem hv (hTL h)
    exact ⟨Q', R', L.comap Q'.vecMulLinear, F₁, h₂, .of_composite hE h0 h₂ (by rwa [hQ', hL']), hQ',
      hL'⟩
  · show Q z y + (P * (R - R' * Q)) z y = 0
    rw [hQ.1 z y hy, zero_add, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : coordinateDegree deg'' x = coordinateDegree deg' z
    · rw [Matrix.sub_apply, hR.1 x y (hx ▸ hy), hR'Q x y (hx ▸ hy), sub_zero, mul_zero]
    · exact mul_eq_zero_of_left (projectionCoordinate_eq_zero hsymp
        (fun y hy => if_neg fun h => hy (h ▸ rfl)) x hx) _

end FieldTheoryResults.BVBFV
