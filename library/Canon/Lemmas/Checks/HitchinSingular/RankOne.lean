/-
Hitchin's connection of the projectivised Verlinde bundle for the group SU(1).
-/
import Canon.Lemmas.Checks.HitchinSingular.Formula
import Canon.Lemmas.FurtherNotions.OperatorForm.ComplexField
import Canon.Lemmas.QuantumRep.SUnRankOne

/-!
# Hitchin's connection for `n = 1`

For `n = 1` the moduli space is a point and the smooth sections of a power of the line bundle are
the multiples of one.  So an operator that keeps them is a number, and every one-form on Teichmüller
space with values in these operators gives the connection of the projectivised Verlinde bundle.

## Main results

* `HitchinSingular.exists_eq_smul_of_rankOne`
* `HitchinSingular.isProjectiveHitchinConnection_iff_of_rankOne`
* `HitchinSingular.isProjectiveHitchinConnection_iff_hasFormula_of_rankOne`
* `HitchinSingular.isHitchinOperator_iff_hasFormula_of_rankOne`
-/

open Bundle FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

variable {g : ℕ} {d : ZMod 1} {Q : QuantumModuli g 1 d} {k : ℕ+}

/-- For `n = 1` an operator that keeps smooth sections is a number on them. -/
theorem exists_eq_smul_of_rankOne {L : (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}
    (hL : ∀ s ∈ Q.smoothSections k, L s ∈ Q.smoothSections k) :
    ∃ a : ℂ, ∀ s ∈ Q.smoothSections k, L s = a • s := by
  by_cases h : ∃ s ∈ Q.smoothSections k, s ≠ 0
  · obtain ⟨s₀, hs₀, h0⟩ := h
    have key : ∀ s ∈ Q.smoothSections k, ∃ b : ℂ, s = b • s₀ := fun s hs => by
      by_cases hs0 : s = 0
      · exact ⟨0, by rw [hs0, zero_smul]⟩
      · obtain ⟨b, -, hb⟩ := RankOne.exists_eq_smul Q hs₀ hs h0 hs0
        exact ⟨b, hb⟩
    obtain ⟨a, ha⟩ := key _ (hL s₀ hs₀)
    refine ⟨a, fun s hs => ?_⟩
    obtain ⟨b, rfl⟩ := key s hs
    rw [map_smul, ha, smul_comm]
  · push Not at h
    exact ⟨0, fun s hs => by rw [h s hs, map_zero, smul_zero]⟩

variable {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

/-- **Hitchin's connection for `n = 1`.**  Every one-form on Teichmüller space with values in the
operators on the sections gives the connection of the projectivised Verlinde bundle. -/
theorem isProjectiveHitchinConnection_iff_of_rankOne :
    Q.IsProjectiveHitchinConnection k u ↔ Q.IsOperatorForm k u := by
  refine ⟨fun hu => hu.toIsOperatorForm, fun hu => ?_⟩
  have hnot := RankOne.not_hasSmoothModuli g d
  choose a ha using fun (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c)
    (t : ℝ) => exists_eq_smul_of_rankOne (hu.mem_smoothSections c hc t)
  have hcov : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.smoothSections k, ∀ p,
      (∀ v, Q.cov k s p v = 0) → ∀ v, Q.cov k (u (c t) (markingVelocity c t) s) p v = 0 :=
    fun c hc t s hs p h0 v => by
      rw [ha c hc t s hs]
      exact (Q.cov_smul k hs.1 _ p v).trans (by rw [h0, mul_zero])
  exact {
    toIsOperatorForm := hu
    dbar_eq := fun c hc t s hs p w w' w'' _ _ => by
      have h0 := RankOne.cov_eq_zero Q (hs.2.1 p)
      rw [h0, hcov c hc t s hs.1 p h0, hcov c hc t s hs.1 p h0]
      ring
    continuous_extension := fun c hc t s hs => by
      obtain ⟨F, hF, h⟩ := hs.2.2
      refine ⟨fun x => a c hc t * F x, continuous_const.mul hF, fun p => ?_⟩
      rw [ha c hc t s hs.1]
      exact congrArg (a c hc t * ·) (h p)
    covDeriv_eq := fun h => (hnot h).elim
    formula := fun h => (hnot h).elim
    solvesLocally := fun _ c hc t s hs U _ hhol p hp w w' w'' _ _ => by
      have h0 := RankOne.cov_eq_zero Q (hhol p hp)
      rw [h0, hcov c hc t s hs p h0, hcov c hc t s hs p h0]
      ring
    hasSymbol := fun h c hc t => ⟨hu.order_le_two c hc t, fun s hs f hf p X h0 hX => by
      have hf2 : Q.IsSmoothFunction fun m => f m ^ 2 := by
        simpa only [pow_two] using isSmoothFunction_mul hf hf
      refine Eq.trans ?_ (((RankOne.isProjectiveHitchinConnection_zero Q k).hasSymbol h c hc t).2 s
        hs f hf p X h0 hX)
      beta_reduce
      rw [ha c hc t _ (ofReal_mul_mem_smoothSections hf2 hs)]
      simp [RankOne.zeroOperator, h0]⟩
    isTwistInvariant := fun _ c hc t χ Ψ s hs => by
      beta_reduce
      rw [ha c hc t s hs, ha c hc t _ (comp_restrict_mem_smoothSections Ψ hs)]
      rfl }

section Metric

variable {D : ℕ} [Subsingleton (EuclideanSpace ℝ (Fin D))] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin D)) M] [IsManifold (𝓡 D) ∞ M]

/-- A manifold of dimension zero has a Riemannian metric. -/
theorem nonempty_metric_of_subsingleton : Nonempty (ContMDiffRiemannianMetric (𝓡 D) ∞
    (EuclideanSpace ℝ (Fin D)) fun x : M => TangentSpace (𝓡 D) x) :=
  have (x : M) : Subsingleton (TangentSpace (𝓡 D) x) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin D)))
  ⟨{  inner := fun _ => 0
      symm := fun _ _ _ => rfl
      pos := fun _ _ hv => (hv (Subsingleton.elim _ _)).elim
      isVonNBounded := fun _ => (Set.subsingleton_of_subsingleton.finite).isVonNBounded
      contMDiff := contMDiff_zeroSection ℝ _ }⟩

end Metric

/-- For `n = 1` the operators zero are given by Hitchin's formula. -/
theorem hasFormula_zero_of_rankOne (Q : QuantumModuli g 1 d) (k : ℕ+) : HasFormula Q k 0 := by
  let := Q.charted
  have := Q.isManifold
  have := RankOne.subsingleton_tangent g
  have h0 : moduliDim g 1 = 0 := by simp [moduliDim]
  have : IsEmpty (Fin (moduliDim g 1)) := by rw [h0]; infer_instance
  obtain ⟨γ⟩ := nonempty_metric_of_subsingleton (D := moduliDim g 1) (irreducibleModuli g 1 d)
  have hη : ∀ m X Y, Q.hitchinForm m X Y = 0 := fun m X Y => by
    have h1 : Q.form m X Y = 0 := by
      rw [Subsingleton.elim Y 0]
      exact map_zero _
    rw [FurtherNotions.ExplicitFormula.hitchinForm_eq, h1, mul_zero, mul_zero, neg_zero]
  have hc : ∀ m X Y, Q.curvatureForm m X Y = 0 := fun m X Y => by
    have h1 : Q.symplecticForm m X Y = 0 := by
      rw [Subsingleton.elim Y 0]
      exact map_zero _
    exact (congrArg (2 * Real.pi * ·) h1).trans (mul_zero _)
  refine ⟨fun _ => γ, fun _ => 0, 0, fun m X Y => by rw [hη, hc]; simp,
    fun h hh => ⟨contMDiff_const, fun x (X Y : EuclideanSpace ℝ (Fin (moduliDim g 1))) =>
      ⟨(hη x X Y).trans ?_, ?_⟩⟩, fun c hc t => ⟨0, fun r => r.elim0, 0, fun r => r.elim0,
        fun m Z => Subsingleton.elim _ _, ⟨c, hc, rfl, fun m => ⟨fun X => Subsingleton.elim _ _,
          0, 0, hasDerivAt_const _ _, hasDerivAt_const _ _, by simp⟩⟩, fun s hs p => ?_⟩⟩
  · rw [Subsingleton.elim X 0]
    exact ((congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g 1)) →L[ℝ] ℝ => L (Q.J h hh x Y))
      (map_zero (γ.inner x))).trans rfl).symm
  · have h1 : ∀ L : EuclideanSpace ℝ (Fin (moduliDim g 1)) [⋀^Fin 2]→L[ℝ] ℝ, L ![X, Y] = 0 :=
      fun L => L.map_coord_zero 0 (Subsingleton.elim _ _)
    have h2 : ∀ v w, Riemannian.ricciTensor γ x v w = 0 := fun v w => by
      simp [Riemannian.ricciTensor, Riemannian.ricci]
    rw [hη, mul_zero, zero_add]
    exact (h2 _ _).trans (h1 _).symm
  · simp [hitchinOperatorValue]

/-- **Hitchin's connection for `n = 1`** is given by Hitchin's formula, up to numbers. -/
theorem isProjectiveHitchinConnection_iff_hasFormula_of_rankOne :
    Q.IsProjectiveHitchinConnection k u ↔ Q.IsOperatorForm k u ∧ Q.CommutesWithTwists k u ∧
      ∃ uG, HasFormula Q k uG ∧ ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        ∃ (a : ℂ) (Z : Q.ComplexField),
          (∀ m, Z.im m = Q.complexStructure (c t) (hc.1 t) m (Z.re m)) ∧
            ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
              uG (c t) (markingVelocity c t) s p + a * s p + Q.covField k Z s p := by
  refine ⟨fun hu => ⟨hu.toIsOperatorForm, hu.isTwistInvariant (RankOne.not_hasSmoothModuli g d),
    0, hasFormula_zero_of_rankOne Q k, fun c hc t => ?_⟩,
      fun hu => isProjectiveHitchinConnection_iff_of_rankOne.2 hu.1⟩
  have := RankOne.subsingleton_tangent g
  obtain ⟨a, ha⟩ := exists_eq_smul_of_rankOne (hu.mem_smoothSections c hc t)
  let := Q.charted
  have := Q.isManifold
  refine ⟨a, ⟨0, 0, contMDiff_zeroSection ℝ _, contMDiff_zeroSection ℝ _⟩,
    fun m => Subsingleton.elim _ _, fun s hs p => ?_⟩
  obtain ⟨α, hα⟩ := FurtherNotions.OperatorForm.exists_covAlong_eq hs p
  rw [ha s hs, QuantumModuli.covField, hα]
  simp

/-- **Hitchin's connection in the Verlinde bundle for `n = 1`** is given by Hitchin's formula, up to
numbers. -/
theorem isHitchinOperator_iff_hasFormula_of_rankOne :
    Q.IsHitchinOperator k u ↔ Q.IsOperatorForm k u ∧ ∃ uG, HasFormula Q k uG ∧
      ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        u (c t) (markingVelocity c t) s - uG (c t) (markingVelocity c t) s ∈
          Q.verlindeFibre k (c t) (hc.1 t) := by
  refine ⟨fun hu => ⟨hu.toIsOperatorForm, 0, hasFormula_zero_of_rankOne Q k, fun c hc t s hs => ?_⟩,
    fun hu => (isProjectiveHitchinConnection_iff_of_rankOne.2 hu.1).toIsHitchinOperator⟩
  obtain ⟨a, ha⟩ := exists_eq_smul_of_rankOne (hu.mem_smoothSections c hc t)
  rw [ha s hs.1]
  simpa using Submodule.smul_mem _ a hs

end HitchinSingular

end
