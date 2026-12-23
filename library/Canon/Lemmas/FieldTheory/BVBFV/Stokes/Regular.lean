/-
The residual fields of a gauge fixing are closed.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Differential

/-!
# The residual fields of a gauge fixing

The forms carried by the variables on the residual fields are multiples of the chosen
representatives, so they are smooth and closed.

* `BVBFV.extDeriv_residualFieldForm_gaugeData`: the residual fields are closed.
-/

open Set Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {gf : GaugeFixing P} {c : ResidualBases gf} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (c.gaugeData.variables ι).Point}

/-- The residual field carried by a variable is a multiple of a chosen representative. -/
theorem exists_residualFieldForm_eq (a : Fin l.length) :
    ∃ η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x
        [⋀^Fin (variableFormDegree c.gaugeData (l.get a).1)]→L[ℝ] ℝ,
      residualFieldForm (G := c.gaugeData) a = η ∧ IsSmoothForm (𝓡∂ (n + 1)) η ∧
        Manifold.extDeriv (𝓡∂ (n + 1)) η = 0 := by
  refine ⟨_, rfl, ?_⟩
  unfold residualFieldForm
  by_cases hb : CompositeIndex.block? (l.get a).1 = none
  · simp only [dif_pos hb]
    suffices key : ∀ (q : ℕ) (f : P.M → HomForm (EuclideanSpace ℝ (Fin (n + 1))))
        (hf : ∀ x, (f x).1 = q), (f = fun x => residualForm (G := c.gaugeData) a x) →
        IsSmoothForm (𝓡∂ (n + 1)) (fun x => show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ
            from castDegree (hf x) (f x).2) ∧
          Manifold.extDeriv (𝓡∂ (n + 1)) (fun x => show EuclideanSpace ℝ (Fin (n + 1))
            [⋀^Fin q]→L[ℝ] ℝ from castDegree (hf x) (f x).2) = 0 from
      key _ _ (fun x => residualForm_degree hb x) rfl
    intro q f hf he
    by_cases hM : Nonempty P.M
    · rcases hl : l.get a with ⟨(⟨_ | _, i, r⟩ | z), v⟩
      · have hf0 : f = fun x => (⟨n + 1 - c.gaugeData.deg r, (show ℝ from v) •
            (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - c.gaugeData.deg r)]→L[ℝ] ℝ from
              c.gaugeData.chiDual r x)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [he]; funext x; unfold residualForm; rw [hl]
        subst hf0
        obtain rfl : n + 1 - c.gaugeData.deg r = q := hf hM.some
        have hs : IsSmoothForm (𝓡∂ (n + 1)) (c.gaugeData.chiDual r) :=
          (gf.repB _ (c.basisB r.1 r.2)).1.2.1
        have hd : Manifold.extDeriv (𝓡∂ (n + 1)) (c.gaugeData.chiDual r) = 0 :=
          LinearMap.mem_ker.mp (gf.repB _ (c.basisB r.1 r.2)).2
        exact ⟨hs.const_smul (show ℝ from v), (Manifold.extDeriv_smul (show ℝ from v) _).trans (by
          rw [hd, smul_zero])⟩
      · have hf0 : f = fun x => (⟨c.gaugeData.deg r, (show ℝ from v) •
            (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (c.gaugeData.deg r)]→L[ℝ] ℝ from
              c.gaugeData.chi r x)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [he]; funext x; unfold residualForm; rw [hl]
        subst hf0
        obtain rfl : c.gaugeData.deg r = q := hf hM.some
        have hs : IsSmoothForm (𝓡∂ (n + 1)) (c.gaugeData.chi r) :=
          (gf.repA _ (c.basisA r.1 r.2)).1.2.1
        have hd : Manifold.extDeriv (𝓡∂ (n + 1)) (c.gaugeData.chi r) = 0 :=
          LinearMap.mem_ker.mp (gf.repA _ (c.basisA r.1 r.2)).2
        exact ⟨hs.const_smul (show ℝ from v), (Manifold.extDeriv_smul (show ℝ from v) _).trans (by
          rw [hd, smul_zero])⟩
      · rw [hl] at hb; simp [CompositeIndex.block?] at hb
    · exact ⟨fun x => absurd ⟨x⟩ hM, funext fun x => absurd ⟨x⟩ hM⟩
  · simp only [dif_neg hb]
    refine ⟨isSmoothForm_zero, ?_⟩
    exact map_zero (extDerivLinear (𝓡∂ (n + 1)) P.M _)

/-- **The residual fields are closed.** -/
theorem extDeriv_residualFieldForm_gaugeData (a : Fin l.length) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := c.gaugeData) a) = 0 := by
  obtain ⟨η, e, -, hd⟩ := exists_residualFieldForm_eq (c := c) (l := l) a
  exact e ▸ hd

end BVBFV
