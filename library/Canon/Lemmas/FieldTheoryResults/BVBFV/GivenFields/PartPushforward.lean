/-
BV pushforwards of a state of a part from those next to spectators.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.PartFrame
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Pushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.FramePairing

/-!
# BV pushforwards of a part

Residual fields of a part are integrated out next to spectators, in a functional that is a multiple
of a state on two of them at order zero.  Then the free action is nondegenerate on the Lagrangian
subspace, and the state of the part can be pushed forward as well.

## Main results

* `FieldTheoryResults.BVBFV.exists_isPushforward_of_extendMatrix`: the pushforward of the state of the part.
-/

open scoped Manifold ContDiff
open Module QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- The coefficient of an action determines the action. -/
theorem coeff_zero_actionCoeff_injective :
    Function.Injective fun t : ℝ => PowerSeries.coeff 0 (actionCoeff t) := fun s t h => by
  refine actionCoeff_injective ?_
  rw [actionCoeff_apply, actionCoeff_apply]
  refine congrArg PowerSeries.C ?_
  simpa [actionCoeff_apply, constantCoefficient] using h

/-- The product with the exponential of a quadratic function on two variables, at order zero. -/
theorem coeff_zero_mul_exp_pair {G : GradedSpace.{0}} {D g : List G.Point → StateRing}
    (hD : ∀ b, twist b D = D) (hD₂ : ∀ l, l.length ≠ 2 → D l = 0) {x y : G.Point}
    (hg : PowerSeries.coeff 0 (g [x, y]) = 0) :
    PowerSeries.coeff 0 (mul (exp D) g [x, y]) =
      PowerSeries.coeff 0 (D [x, y]) * PowerSeries.coeff 0 (g []) := by
  have hexp1 : ∀ x, exp D [x] = 0 := fun x => by
    rw [exp_cons hD, mul_nil, exp_nil, mul_one]
    exact hD₂ [x] (by simp)
  have hexp2 : ∀ x y, exp D [x, y] = D [x, y] := fun x y => by
    rw [exp_cons hD, mul_cons, mul_nil, mul_nil, exp_nil, mul_one,
      show insertion y (exp D) [] = exp D [y] from rfl, hexp1, mul_zero, add_zero]
    rfl
  simp only [mul, splits, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append, hexp1,
    hexp2, exp_nil, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, map_add,
    GradedSpace.listDegree, koszulSign_zero_right, hg]
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {R : Bool → W'.Res → W.Res → ℝ}
  {ι : Type} [Fintype ι]

section State

variable [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {Ψ : List (W.fields ι).Point → StateRing}

/-- **A state on residual variables at order zero**: its constant term does not vanish, and on two
residual variables it is the free action times the constant term. -/
theorem ResidualSpace.IsState.coeff_zero_pair (hΨ : W.IsState V Ψ) :
    PowerSeries.coeff 0 (Ψ []) ≠ 0 ∧ ∀ (y z : Bool × ι × W.Res) (t u : ℝ),
      PowerSeries.coeff 0 (Ψ [⟨Sum.inl y, t⟩, ⟨Sum.inl z, u⟩]) = PowerSeries.coeff 0 (Ψ []) *
        PowerSeries.coeff 0 (actionCoeff (t * u * W.actionCoefficient y z)) := by
  obtain ⟨a, d, ha, rfl⟩ := isState_iff.1 hΨ
  have hf := coeff_zero_feynmanState_residual (W := W) V.toInteraction
  have h0 : PowerSeries.coeff 0 (W.state V.toInteraction []) = 1 := by
    rw [ResidualSpace.state, mul_nil, exp_nil, one_mul]
    exact (hf [] (by simp)).trans (if_pos rfl)
  have h1 : ∀ l, PowerSeries.coeff 0 (((PowerSeries.C (hbarMonomial a d) : StateRing) •
      W.state V.toInteraction) l) = hbarMonomial a d *
        PowerSeries.coeff 0 (W.state V.toInteraction l) := fun l =>
    PowerSeries.coeff_C_mul _ _ _
  refine ⟨?_, fun y z t u => ?_⟩
  · rw [h1, h0, mul_one]
    intro h
    refine Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor ha ?_
    have := congrArg (fun p : LaurentPolynomial ℂ => p.coeff d) h
    simpa [coeff_hbarMonomial_apply] using this
  · rw [h1, h1, h0, mul_one]
    refine congrArg (hbarMonomial a d * ·) ?_
    have h2 := coeff_zero_mul_exp_pair (twist_residualAction W) (residualAction_eq_zero W)
      ((hf [⟨Sum.inl y, t⟩, ⟨Sum.inl z, u⟩] (by simp [CompositeIndex.block?])).trans
        (if_neg (by simp)))
    rw [hf [] (by simp), if_pos rfl, mul_one, residualAction_pair] at h2
    exact h2

end State

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ρ ρ' τ : Type} [Fintype ρ] [Fintype τ]
  {κ : W.Res ⊕ τ ≃ ρ} {κ' : W'.Res ⊕ τ ≃ ρ'} {deg : ρ → ℕ} {deg' : ρ' → ℕ}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}

/-- The restriction of a functional to two lines of the part. -/
theorem comap_unitLines_eq_sum (hF : F ∈ formalFunctions _ StateRing) {m : ℕ} {de : Fin m → ℤ}
    {e : Fin m → Bool × ι × W.Res → ℝ} (A : Bool × ι × ρ' → Bool × ι × ρ → ℝ)
    (he : ∀ r y, coordinateDegree deg y ≠ de r → extendVector κ (e r) y = 0) (r s : Fin m) :
    comap (fibreMap n aPart deg deg' de (fun r => extendVector κ (e r)) A) F
        [unitLine de _ r, unitLine de _ s] =
      ∑ y, ∑ z, F [⟨Sum.inl (splitCoordinates κ ι (Sum.inl y)), (e r y : ℝ)⟩,
        ⟨Sum.inl (splitCoordinates κ ι (Sum.inl z)), (e s z : ℝ)⟩] := by
  have hsum : ∀ (f : (compositeSpace n N ι ρ aPart deg).Point → StateRing) (r : Fin m),
      (∀ y, f ⟨Sum.inl y, (0 : ℝ)⟩ = 0) →
      (((fibreMap n aPart deg deg' de (fun r => extendVector κ (e r)) A).apply
        (unitLine de _ r)).map f).sum =
        ∑ y, f ⟨Sum.inl (splitCoordinates κ ι (Sum.inl y)), (e r y : ℝ)⟩ := by
    intro f r hf
    have h1 : (((fibreMap n aPart deg deg' de (fun r => extendVector κ (e r)) A).apply
        (unitLine de _ r)).map f).sum =
          ∑ y ∈ Finset.univ.filter (fun y => coordinateDegree deg y = de r),
            f ⟨Sum.inl y, (extendVector κ (e r) y * 1 : ℝ)⟩ := by
      simp only [GradedMap.apply, fibreMap, List.map_map]
      exact Finset.sum_map_toList _ _
    rw [h1, Finset.sum_filter_of_ne fun y _ hy => by_contra fun h => hy (by
      rw [he r y h, zero_mul]; exact hf y), ← (splitCoordinates κ ι).sum_comp,
      Fintype.sum_sum_type]
    simp only [extendVector_inl, extendVector_inr, mul_one, hf, Finset.sum_const_zero, add_zero]
  have hzero : ∀ (x : (compositeSpace n N ι ρ aPart deg).Point) y,
      F [x, ⟨Sum.inl y, (0 : ℝ)⟩] = 0 := fun x y =>
    BVBFV.eq_zero_of_zero (insertion_mem hF x) (Sum.inl y) []
  rw [comap_pair, hsum _ r fun y => ?_]
  · exact Finset.sum_congr rfl fun y _ => hsum _ s fun z => hzero _ z
  · exact List.sum_eq_zero fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact BVBFV.eq_zero_of_zero hF (Sum.inl y) [b]

variable [Fintype ρ'] [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {Ψ : List (W.fields ι).Point → StateRing} {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}

/-- **The state of a part can be pushed forward** over a Lagrangian subspace if a functional can,
next to spectators, which at order zero is a multiple of the state on at most two residual variables
of the part. -/
theorem exists_isPushforward_of_extendMatrix (hΨ : W.IsState V Ψ) (hR : IsResidualReduction W W' R)
    (hdeg : ∀ r, deg (κ (Sum.inl r)) = W.deg r) {a : LaurentPolynomial ℂ} (ha : a ≠ 0)
    (hF₀ : PowerSeries.coeff 0 (F []) = a * PowerSeries.coeff 0 (Ψ []))
    (hF₂ : ∀ (y z : Bool × ι × W.Res) (t u : ℝ), PowerSeries.coeff 0
      (F [⟨Sum.inl (splitCoordinates κ ι (Sum.inl y)), t⟩,
        ⟨Sum.inl (splitCoordinates κ ι (Sum.inl z)), u⟩]) =
          a * PowerSeries.coeff 0 (Ψ [⟨Sum.inl y, t⟩, ⟨Sum.inl z, u⟩]))
    {F' : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
    (h : IsSeriesPushforward n aPart deg deg' (extendMatrix κ κ' (componentMatrix ι R))
      (L.map (extendVector κ)) F F') : ∃ Φ, W.IsPushforward W' R L Ψ Φ := by
  obtain ⟨hF, hM, m, de, e', f', σ, q, g, z, d, Ψ', hL', hpar, hq, hg, hg2, hFg, hc, -, rfl⟩ := h
  have heven : Even (Fintype.card {r // Even (de r)}) :=
    ((gaussianIntegral_mul_eq_iff (p := 0) hq q.det_ne_zero
      (frameBerezinian_pos hM.1 hL'.2.1 hL'.2.2.2.2 hpar)).1 fun ħ hħ => by
        simpa using hc ħ hħ).1.2 Even.zero
  have hdeg' := fun r y => (hL'.2.1 r y).1
  obtain ⟨e, f, rfl, rfl, hL⟩ := exists_isLagrangianFrame_of_extendMatrix hL'
  rw [show (fun r => deg (κ (Sum.inl r))) = W.deg from funext hdeg] at hL
  rw [comap_frameMap _ _ _ hF, exponential_quadraticExponent] at hFg
  refine hΨ.exists_isPushforward hR hL heven ?_
  have hT := hΨ.coeff_zero_pair
  rw [show (Matrix.of fun r s => actionValue W (e r) (e s)) = q from Matrix.ext fun r s => ?_]
  · exact q.det_ne_zero
  have hD := fun r s => (hq r s).2
  have h0 : PowerSeries.coeff 0 (g []) = a * PowerSeries.coeff 0 (Ψ []) := by
    rw [← hF₀, ← one_mul (g []), ← exp_nil (seriesQuadratic de q _), ← mul_nil, ← hFg, comap_nil]
  have h1 := coeff_zero_mul_exp_pair (twist_seriesQuadratic de _ q hD)
    (seriesQuadratic_eq_zero de _ q) (hg2 r s)
  rw [← hFg, h0] at h1
  have h2 := (congrArg (PowerSeries.coeff 0) (comap_unitLines_eq_sum hF
    (extendMatrix κ κ' (componentMatrix ι R)) hdeg' r s)).symm.trans h1
  have h3 : seriesQuadratic de q _ [unitLine de (compositeSpace n N ι ρ' aPart deg') r,
      unitLine de _ s] = actionCoeff (1 * 1 * q r s) := (actionCoeff_apply _).symm
  rw [h3, one_mul, one_mul] at h2
  simp only [map_sum, hF₂, hT.2] at h2
  refine coeff_zero_actionCoeff_injective (mul_left_cancel₀ (mul_ne_zero ha hT.1) ?_)
  show a * PowerSeries.coeff 0 (Ψ []) * PowerSeries.coeff 0 (actionCoeff
    (∑ y, ∑ z, e r y * e s z * W.actionCoefficient y z)) =
      a * PowerSeries.coeff 0 (Ψ []) * PowerSeries.coeff 0 (actionCoeff (q r s))
  rw [mul_comm _ (PowerSeries.coeff 0 (actionCoeff (q r s))), ← h2]
  simp only [map_sum, Finset.mul_sum, mul_assoc]

end FieldTheoryResults.BVBFV
