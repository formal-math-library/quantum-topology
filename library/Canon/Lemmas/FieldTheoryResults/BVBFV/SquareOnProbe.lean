/-
The square of the boundary operator on states with test coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ProbeDifferential
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualAnticommute
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# `Ω` squares to zero on the states with test coordinates

The state `ψ` with test coordinates satisfies `(Ω + E) ψ = 0` for the operator
`E = ħ² Δ + (-1)^d i ħ D` in the residual fields, `D` the differential on the test coordinates.
As `E` squares to zero on `ψ` and anticommutes with `Ω`, also `Ω Ω ψ = 0`.

## Main results

* `FieldTheoryResults.BVBFV.coeff_boundaryOperator_boundaryOperator_probeData`
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ} {ι : Type}

/-- The differential on the test coordinates is a field between residual coordinates. -/
theorem isResidualField_probeDifferential :
    IsResidualField (probeDifferential c inA hp β (ι := ι)) := by
  intro i e he
  rcases i with ⟨b, j, r | ⟨t, _ | _⟩⟩ | i
  · exact absurd he List.not_mem_nil
  · simp only [probeDifferential] at he
    split at he
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨rfl, rfl⟩
    · exact absurd he List.not_mem_nil
  · exact absurd he List.not_mem_nil
  · exact absurd he List.not_mem_nil

/-- The differential on the test coordinates squares to zero. -/
theorem probeDifferential_comp :
    ∀ i, ∀ e ∈ (probeDifferential c inA hp β (ι := ι)).components i,
      ∀ e' ∈ (probeDifferential c inA hp β (ι := ι)).components e.1, e'.2 ∘ₗ e.2 = 0 := by
  intro i e he e' he'
  rcases i with ⟨b, j, r | ⟨t, _ | _⟩⟩ | i
  · exact absurd he List.not_mem_nil
  · simp only [probeDifferential] at he
    split at he
    · obtain rfl := List.mem_singleton.1 he
      exact absurd he' List.not_mem_nil
    · exact absurd he List.not_mem_nil
  · exact absurd he List.not_mem_nil
  · exact absurd he List.not_mem_nil

/-- The differential on the residual coordinate `(t, false)` only acts on its live side. -/
theorem exists_of_mem_apply_probeDifferential {b : Bool} {j : ι}
    {r : (probeData c inA hp β).Res} {v : ℝ} {y : ((probeData c inA hp β).variables ι).Point}
    (hy : y ∈ (probeDifferential c inA hp β).apply ⟨Sum.inl (b, j, r), v⟩) :
    ∃ t, r = Sum.inr (t, false) ∧ b = !inA t := by
  rcases r with r | ⟨t, _ | _⟩
  · exact absurd hy List.not_mem_nil
  · refine ⟨t, rfl, by_contra fun hb => ?_⟩
    simp [GradedMap.apply, probeDifferential, if_neg hb] at hy
  · exact absurd hy List.not_mem_nil

variable [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}

/-- **`Ω` squares to zero on the state with test coordinates**, to every order. -/
theorem coeff_boundaryOperator_boundaryOperator_probeData (hn : n ≠ 0)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V c.gaugeData)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
    (j : ℕ) (l : List ((probeData c inA hp β).variables ι).Point) :
    PowerSeries.coeff j (boundaryOperator V (probeData c inA hp β) P.boundaryOrientation
      (boundaryOperator V (probeData c inA hp β) P.boundaryOrientation
        (feynmanState V (probeData c inA hp β) P.orientation P.boundaryOrientation)) l) = 0 := by
  have hG := isStokesGaugeData_probeData c (inA := inA) (hp := hp) hβ
  revert l
  set G := probeData c inA hp β
  set oN := P.boundaryOrientation
  have hA : IsClopen G.aPart := hG.isClopen_aPart
  set ψ := feynmanState V G P.orientation oN
  have hψ : ψ ∈ formalFunctionals (G.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  set a := constantCoefficient 1 2
  set b := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := probeDifferential c inA hp β (ι := ι)
  set Ω := truncatedOperator G V hA oN j
  have hΩ : ∀ f m, AgreeUpTo j (boundaryOperator V G oN f m) (Ω f m) :=
    agreeUpTo_boundaryOperator G hA V hn oN j
  intro l
  -- `E ψ` is minus `Ω ψ` to the order
  have hmaster : ∀ m, AgreeUpTo j (boundaryOperator V G oN ψ m)
      (((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) m) := fun m i _ => by
    have h := coeff_masterOperator_add_probeDifferential_eq_zero c (hp := hp) hβ hβ0 hcme hV
      hhidden i m
    simp only [masterOperator, Pi.add_apply, map_add] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, map_add, map_neg]
    linear_combination h
  have h₁ : AgreeUpTo j (boundaryOperator V G oN (boundaryOperator V G oN ψ) l)
      ((-a) * Ω (residualLaplacian G ψ) l + (-b) * Ω (derivation D ψ) l) := fun i hi => by
    rw [hΩ _ l i hi, agreeUpTo_truncatedOperator G V hA oN j hmaster l i hi,
      truncatedOperator_smul_add]
    rfl
  have hE₁ : AgreeUpTo j (residualLaplacian G (Ω ψ) l)
      (residualLaplacian G ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l) :=
    agreeUpTo_residualLaplacian (fun m i hi => ((hΩ ψ m i hi).symm.trans (hmaster m i hi))) l
  have hE₂ : AgreeUpTo j (derivation D (Ω ψ) l)
      (derivation D ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l) :=
    AgreeUpTo.derivation D (fun m i hi => ((hΩ ψ m i hi).symm.trans (hmaster m i hi))) l
  have hpair :
      residualLaplacian G (derivation D ψ) l + derivation D (residualLaplacian G ψ) l = 0 := by
    refine residualLaplacian_derivation D (fun i r m => ⟨fun y hy => ?_, fun y hy => ?_⟩) l <;>
      obtain ⟨t, rfl, hb⟩ := exists_of_mem_apply_probeDifferential c hy
    · refine feynmanState_probeData_dead c V _ _ (i := i) (te := (t, false))
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [show inA t = true by simpa using hb]
      rfl
    · refine feynmanState_probeData_dead c V _ _ (i := i) (te := (t, false))
        ⟨_, List.mem_cons_self, ?_⟩
      rw [show inA t = false by simpa using hb]
      rfl
  have hLap : Ω (residualLaplacian G ψ) l = -residualLaplacian G (Ω ψ) l :=
    eq_neg_of_add_eq_zero_left (truncatedOperator_residualLaplacian V hA oN j hn hψ l)
  have hDer : Ω (derivation D ψ) l = -derivation D (Ω ψ) l :=
    eq_neg_of_add_eq_zero_left (truncatedOperator_derivation V hA oN j hn hψ D
      (isResidualField_probeDifferential c) (probeDifferential_comp c) l)
  have hflat : a * residualLaplacian G ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l +
      b * derivation D ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l = 0 := by
    simp only [residualLaplacian_add, residualLaplacian_smul, derivation_add, derivation_smul,
      residualLaplacian_residualLaplacian hψ,
      derivation_derivation odd_neg_one D (probeDifferential_comp c) hψ, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination (-(a * b)) * hpair
  rw [h₁ j le_rfl, hLap, hDer, neg_mul_neg, neg_mul_neg, map_add, hE₁.mul_left a j le_rfl,
    hE₂.mul_left b j le_rfl, ← map_add, hflat, map_zero]

end FieldTheoryResults.BVBFV
