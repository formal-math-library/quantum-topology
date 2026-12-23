/-
The flattening equation of an essential peripheral curve.
-/
import Canon.Lemmas.ComparisonTheorems.PeripheralEquation.Equation
import Canon.Lemmas.Checks.PeripheralHolonomy
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.LoopFlux
import Canon.Lemmas.SpineCalculus.CuspTorus

/-!
# An essential peripheral curve has one flattening equation

A curve on the cusp tori gives a condition on combinatorial flattenings through any loop that
represents it.  Such loops have simple curves of one class, which is not zero when the curve is not
null-homotopic on the tori, so the condition belongs to the curve.

## Main result

* `ComparisonTheorems.PeripheralEquation.isCombinatorialFlattening_iff_of_represents`: loops that
  represent one essential curve have the same flattenings.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop

namespace ComparisonTheorems.PeripheralEquation

universe u

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {L L' : T.CuspLoop}
  {μ : C(Circle, M)}

/-- A loop that represents a curve which is not null-homotopic on the cusp tori has a class. -/
theorem loopClass_ne_zero_of_represents (hT : T.IsTorusCusped) (hL : L.Represents μ)
    (hμ : ∀ b, ¬μ.HomotopicWith (.const Circle b) fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h) :
    SpineCalculus.loopClass L ≠ 0 := by
  obtain ⟨x, γ, c, hγ, hc, h⟩ := hL
  have hcirc (θ : Circle) :
      ∃ s : unitInterval, (s : ℝ) < 1 ∧ Circle.exp (2 * Real.pi * s) = θ := by
    obtain ⟨r, rfl⟩ := Circle.exp_surjective θ
    refine ⟨⟨Int.fract (r / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Int.fract_lt_one _, Circle.exp_eq_exp.2 ⟨-⌊r / (2 * Real.pi)⌋, ?_⟩⟩
    simp only [Int.fract]
    push_cast
    field_simp
    ring
  have hinj : Function.Injective c := fun θ θ' e => by
    obtain ⟨s, hs, rfl⟩ := hcirc θ
    obtain ⟨s', hs', rfl⟩ := hcirc θ'
    rw [hc, hc] at e
    rw [hγ.1 hs hs' e]
  have hmem (θ : Circle) : c θ ∈ T.cuspTorus (T.cuspAt (L.step 0).1 ((L.step 0).2 0)) := by
    obtain ⟨s, -, rfl⟩ := hcirc θ
    obtain ⟨i, u, rfl⟩ := L.exists_time_eq s
    obtain ⟨-, a, b, hab⟩ := hγ
    exact ⟨_, _, _, L.ideal_step i, T.cuspAt_step L i, by simp [chordPoint],
      (hab i u).symm.trans ((Path.extend_apply γ (time i u).2).trans (hc _).symm)⟩
  obtain ⟨φ, hφ⟩ := SpineCalculus.Peripheral.exists_dual_loopClass (ι := Unit) hT _
    (Function.injective_of_subsingleton _) (fun _ => L) (fun _ => c) (fun _ => hinj) (fun _ => hmem)
    (fun _ ⟨b, ⟨H⟩⟩ => hμ b (h.symm.trans ⟨{ H with prop' := fun t θ => ⟨_, H.prop' t θ⟩ }⟩))
    (fun _ => SpineCalculus.represents_of_isSimpleRealization hγ hc) ()
  intro h0
  simpa [h0] using hφ ()

/-- **An essential curve has one flattening equation**: loops that represent it have the same
combinatorial flattenings. -/
theorem isCombinatorialFlattening_iff_of_represents (hT : T.IsTorusCusped) (hL : L.Represents μ)
    (hL' : L'.Represents μ)
    (hμ : ∀ b, ¬μ.HomotopicWith (.const Circle b) fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h)
    (f : T.Tet → Fin 3 → ℤ) :
    T.IsCombinatorialFlattening L f ↔ T.IsCombinatorialFlattening L' f := by
  have h := Checks.PeripheralHolonomy.loopClass_eq_of_represents hT hL hL'
  have h0 := loopClass_ne_zero_of_represents hT hL hμ
  obtain ⟨_, _, _, hγ, -⟩ := hL
  obtain ⟨_, _, _, hγ', -⟩ := hL'
  exact isCombinatorialFlattening_iff hT hγ hγ' h h0 f

end ComparisonTheorems.PeripheralEquation

end
