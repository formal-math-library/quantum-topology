/-
A fixed border followed by one that varies transports with the sign one.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying

/-!
# Borders with a varying second part

A fixed border is followed by a second one, whose right-hand sides, forms and matrix vary
continuously along a path of realised Fredholm maps.  If both together are a framing all along the
path, then they transport with the sign one.

## Main result

* `FloerAnalysis.Orientation.Realisation.transportSign_append`.
-/

open Set SingularInstanton
open ContinuousLinearMap (IsFredholm)

namespace FloerAnalysis.Orientation.Realisation

/-- **A varying second border.**  If a fixed border and one that varies continuously are together a
framing all along a path, then they transport with the sign one. -/
theorem transportSign_append {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (R : Realisation U0 T0 Q0 W E) {D : ℝ → U → T}
    {L : ℝ → W →L[ℝ] E} (hR : ∀ t, R.Realises (D t) (L t)) (hL : ∀ t, IsFredholm (L t))
    (hLc : Continuous L) {g : Border U T} (hg : ∀ j, g.ψ j ∈ T0)
    (hgQ : ∀ i, (fun w => g.Q w i) ∈ Q0) {m n : ℕ} {ψ : ℝ → Fin m → T} {Q : ℝ → U → Fin n → ℝ}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} (hψ : ∀ t j, ψ t j ∈ T0)
    (hψc : ∀ j, Continuous fun t => R.tgt ⟨ψ t j, hψ t j⟩) {ℓ : ℝ → Fin n → W →L[ℝ] ℝ}
    (hℓ : ∀ t i (w : U0), Q t w i = ℓ t i (R.emb w)) (hℓc : ∀ i, Continuous fun t => ℓ t i)
    (hM : ∀ i j, Continuous fun t => M t i j)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, (g.append ⟨m, n, ψ t, Q t, M t⟩).IsFraming (D t) U0 T0 Q0) :
    TransportSign D (U0 : Set U) T0 Q0 (g.append ⟨m, n, ψ 0, Q 0, M 0⟩)
      (g.append ⟨m, n, ψ 1, Q 1, M 1⟩) 1 := by
  obtain ⟨ℓ', hℓ'⟩ := R.exists_borderForms hgQ
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  change Fin n' → W →L[ℝ] ℝ at ℓ'
  have h1 (t) (j : Fin (m' + m)) (h : Fin.append ψ' (ψ t) j ∈ T0) :
      (Fin.append (fun j => R.tgt ⟨ψ' j, hg j⟩) (fun j => R.tgt ⟨ψ t j, hψ t j⟩) j : E) =
        R.tgt ⟨Fin.append ψ' (ψ t) j, h⟩ := by
    revert h
    refine Fin.addCases (fun j h => ?_) (fun j h => ?_) j
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  have h2 : Continuous fun t => (Fin.append (fun j => R.tgt ⟨ψ' j, hg j⟩) fun j =>
      R.tgt ⟨ψ t j, hψ t j⟩ : Fin (m' + m) → E) := by
    refine continuous_pi <| Fin.addCases (fun j => ?_) fun j => ?_
    · simpa only [Fin.append_left] using continuous_const
    · simpa only [Fin.append_right] using hψc j
  have h3 (t) (i : Fin (n' + n)) (w : U0) :
      Fin.append (Q' w) (Q t w) i = (Fin.append ℓ' (ℓ t) i : W →L[ℝ] ℝ) (R.emb w) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact hℓ' i w
    · rw [Fin.append_right, Fin.append_right]
      exact hℓ t i w
  have h4 : Continuous fun t => (Fin.append ℓ' (ℓ t) : Fin (n' + n) → W →L[ℝ] ℝ) := by
    refine continuous_pi <| Fin.addCases (fun i => ?_) fun i => ?_
    · simpa only [Fin.append_left] using continuous_const
    · simpa only [Fin.append_right] using hℓc i
  have h5 : Continuous fun t => (Matrix.of fun (i : Fin (n' + n)) (j : Fin (m' + m)) =>
      (Fin.addCases (fun i => Fin.addCases (M' i) 0 j)
        (fun i => Fin.addCases 0 (M t i) j) i : ℝ)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Matrix.of_apply, Fin.addCases_left] using continuous_const
    · simpa only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] using continuous_const
    · simpa only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] using continuous_const
    · simpa only [Matrix.of_apply, Fin.addCases_right] using hM i j
  exact R.transportSign_of_varying (m := m' + m) (n := n' + n) (fun t _ => hR t) (fun t _ => hL t)
    hLc.continuousOn hfr (fun t _ => h1 t) h2.continuousOn (fun t _ => h3 t) h4.continuousOn
    h5.continuousOn

end FloerAnalysis.Orientation.Realisation
