/-
The BV pushforward along the identity.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalFibre
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualFrame

/-!
# The pushforward along the identity

Along the identity of a space of residual fields, without lines to integrate over, every functional
is its own fibre integral, and every state its own pushforward.

## Main results

* `FieldTheoryResults.BVBFV.isFibreIntegral_refl`
* `FieldTheoryResults.BVBFV.IsNormalisedState.isPushforwardState`
-/

open scoped Manifold ContDiff Classical
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Series

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ : Type} [Fintype ι] [Fintype ρ] {deg : ρ → ℕ}

omit [Fintype ι] [Fintype ρ] in
/-- The identity embeds every component with the unit vectors. -/
theorem componentMatrix_one :
    componentMatrix ι (fun _ t r : _ => if t = r then (1 : ℝ) else 0) =
      fun x : Bool × ι × ρ => Pi.single x 1 := by
  funext ⟨b, i, r⟩ ⟨b', i', r'⟩
  by_cases h : (b, i, r) = (b', i', r')
  · rw [← h, Pi.single_eq_same]
    simp [componentMatrix]
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    simp only [componentMatrix, Prod.mk.injEq] at h ⊢
    split_ifs with h₁ h₂
    · exact absurd ⟨h₁.1, h₁.2, h₂⟩ h
    · rfl
    · rfl

/-- **Along the identity** every functional is its own fibre integral, with the factor one. -/
theorem isFibreIntegral_refl {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) :
    IsFibreIntegral n aPart deg deg
      (componentMatrix ι fun _ t r => if t = r then (1 : ℝ) else 0) ⊥ F F 1 := by
  rw [componentMatrix_one]
  let de : Fin 0 → ℤ := fun r => r.elim0
  let e : Fin 0 → Bool × ι × ρ → ℝ := fun r => r.elim0
  let M : Bool × ι × ρ → Bool × ι × ρ → ℝ := fun x => Pi.single x 1
  let σ := Equiv.sumEmpty (Bool × ι × ρ) (Fin 0 ⊕ Fin 0)
  have hc : (fun l : List (compositeSpace n N ι ρ aPart deg).Point =>
      comap (fibreMap n aPart deg deg de e M) F (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) = F :=
    funext fun l => by
      rw [← comap_frameMap M de e hF]
      exact (comap_frameMap_single (κ := Sum.elim id fun r : Fin 0 => r.elim0) (fun x => rfl)
        (fun r => r.elim0) (fun x => rfl) (fun r => r.elim0) hF _).trans (congrArg F
          (List.map_map.trans ((List.map_congr_left fun x _ => by
            rcases x with ⟨x | x, v⟩ <;> rfl).trans l.map_id)))
  have hB : frameBerezinian deg de σ M e e = 1 := by
    have key : ∀ p : (Bool × ι × ρ) ⊕ Fin 0 ⊕ Fin 0 → Prop,
        (Matrix.of fun x y : {x // p x} => Sum.elim M (Sum.elim e e) x.1 (σ y.1)) = 1 := fun p => by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      rcases x with x | r | r
      · rcases y with y | r | r
        · simp [M, σ, Matrix.one_apply, Pi.single_apply, eq_comm]
        · exact r.elim0
        · exact r.elim0
      · exact r.elim0
      · exact r.elim0
    unfold frameBerezinian
    rw [key, key]
    simp
  refine ⟨0, de, e, e, σ, 1, comap (fibreMap n aPart deg deg de e M) F, ?_, fun r => r.elim0,
    fun r => r.elim0, fun r => r.elim0, ?_, fun x => ?_, by simp [Fintype.card_eq_zero],
    fun r => r.elim0, by simp, comap_mem _ hF, fun r => r.elim0, ?_, ?_, ?_⟩
  · simp
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × ι × ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span (Or.inl (Or.inl ⟨y, (Pi.basisFun_apply _ _ _).symm⟩))
  · rcases x with x | r | r
    · rfl
    · exact r.elim0
    · exact r.elim0
  · rw [IntervalWitness.seriesQuadratic_noLines, IntervalWitness.exp_zero, one_mul']
  · have h := FreeModel.isSeriesExpectation_noLines de 1 _ (comap (fibreMap n aPart deg deg de e M) F)
    rwa [hc] at h
  · rw [hB]
    simp [gaussianFactor, gaussianNormalisation, Matrix.signature, Matrix.posInertia,
      Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty, HahnSeries.single_zero_one]

end Series

section Spaces

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}

/-- Every space of residual fields is a smaller space of itself. -/
theorem isResidualReduction_refl (W : ResidualSpace P) :
    IsResidualReduction W W fun _ t r => if t = r then 1 else 0 := by
  refine ⟨fun b t r h => if_neg fun e => h (by rw [e]), fun t t' => ?_, fun t s => ?_,
    fun u s => ?_, fun q a β' β _ h => ?_, fun q a β' β _ h => ?_⟩
  · simp
  · simp [ite_mul, mul_ite]
  · simp [ite_mul, mul_ite]
  all_goals
    refine congrArg _ (Subtype.ext (Subtype.ext (funext fun x =>
      ContinuousAlternatingMap.ext fun w => ?_)))
    rw [(h x w).1, (h x w).2]
    simp [mul_ite, Finset.sum_ite_eq']

/-- **Along the identity** a state is its own pushforward, also to data with another propagator. -/
theorem IsNormalisedState.isPushforwardState [DecidableEq ι] {V : Interaction n P.M ι}
    {W : ResidualSpace P} {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point →
      LaurentSeries ℂ} (h : IsNormalisedState V W ψ) :
    IsPushforwardState V W W (fun _ t r => if t = r then 1 else 0) ψ := by
  obtain ⟨κ, f, hκ, hf, rfl⟩ := h
  exact ⟨κ, 1, W.state V, f, isResidualReduction_refl W, hκ,
    ⟨⊥, isFibreIntegral_refl (QuantisationTheory.BVBFV.state_mem_formalFunctionals V W)⟩, hf,
    by rw [mul_one]⟩

end Spaces

end FieldTheoryResults.BVBFV
