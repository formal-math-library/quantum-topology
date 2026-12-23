/-
Topological quantum theories whose observables are not locally constant.
-/
import Canon.Lemmas.FieldTheory.InnerTranslations.PrintedText
import Canon.Lemmas.FieldTheory.LocalConstancy.ClassicalReduction
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Quantisation
import Canon.Lemmas.FieldTheory.WeightedAlgebra.QuantumHomotopy
import Canon.Lemmas.StatementNotions.QuantumObservables.Existence

/-!
# Topological quantum theories whose observables are not locally constant

The theories of `exists_weightedAlgebra`, with two more letters, have quantisations without loops.
The translations of the quantum observables are trivialised up to homotopy too, and the quantum
observables are no more locally constant than the classical ones.

## Main results

* `BVTheory.exists_quantisation_not_isLocallyConstantOnBalls`: the quantisations.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples FurtherNotions.ClassicalObservables TopologicalSpace

noncomputable section

namespace BVTheory

/-- **BV quantisations whose quantum observables are not locally constant**, on `ℝⁿ` for every
`n ≥ 2`: on the algebra of quantum observables the translations act smoothly and are trivialised up
to homotopy, by derivations that are invariant under translations, but there are balls whose
inclusion is no quasi-isomorphism. -/
theorem exists_quantisation_not_isLocallyConstantOnBalls {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : ClassicalTheory n (Rn n)) (G : GaugeFixing T) (I : Quantisation G)
      (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (Rn n))
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
      (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
      (d : QuantumSeries G → QuantumSeries G) (_ : I.IsObservablesAlgebra F e mul d)
      (τ : F.TranslationAction fun U p =>
        {φ | ∃ ψ ∈ I.observablesDual (U : Set (Rn n)) p, φ = fun a => ψ (e U p a)})
      (H : τ.TrivialisingHomotopy),
      (∀ i x U V (h : PrefactorizationAlgebra.translateOpens x U = V) p q (hp : p + -1 = q) a,
        (H.η i).app V hp ((τ.translate h).f p a) = (τ.translate h).f q ((H.η i).app U hp a)) ∧
      ¬F.IsLocallyConstantOnBalls := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨A, G, K, h, ⟨c⟩⟩ := exists_weightedAlgebra n
  obtain ⟨I, hI⟩ := WeightedAlgebra.exists_quantisation K.double G.adjoin K.genMatrix_last_anticomm
  obtain ⟨F, e, -, hF, -⟩ := StatementNotions.QuantumObservables.exists_quantumObservablesAlgebra I
  obtain ⟨F', e', hF', -⟩ := A.double.theory.observables_convenientFactorization.2.1
  obtain ⟨τ, H, hH⟩ := WeightedAlgebra.TranslationGhosts.exists_quantum_translationAction h.double
    K.double.isFlat_gaugeFixing (fun r hr j hj => by
      obtain ⟨J, hJ, -⟩ := hI r hr
      rw [hJ, Pi.single_eq_of_ne hj]) (fun x k => by
      obtain ⟨J, hJ, -, hJx⟩ := hI 1 one_pos
      rw [hJ, Pi.single_eq_same, hJx]) hF
  refine ⟨_, K.double.gaugeFixing, I, F, e, _, _, hF, τ, H, hH, fun hl =>
    c.double.not_isLocallyConstantOnBalls hF' ((I.isLocallyConstantOnBalls_iff hF hF'
      fun U p O hO => ?_).1 hl)⟩
  rw [← observableDifferential_toClassicalTheory hO]
  exact (toClassicalTheory A.double.theory).isObservableDifferential_observableDifferential O

end BVTheory
