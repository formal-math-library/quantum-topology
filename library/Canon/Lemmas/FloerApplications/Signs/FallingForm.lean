/-
The opposite form at a disc has the opposite sign.
-/
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FloerApplications.Signs.KernelSign

/-!
# The opposite form at a disc

Where a neck is glued at an incoming vertex the disc is moved later in time as the neck grows, so
the evaluation used along the neck has to fall along the disc.  Such a form completes the
linearised equation at a rigid disc too, and its border has minus the sign of the disc.

## Main results

* `FarFloer.Signs.familySign_neg_of_bijective`: the opposite form.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r S : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b}

omit [T2Space X] in
/-- **The opposite form at a disc.**  Where a form at a point completes the linearised equation at
the section of a disc so does the opposite form, with the opposite sign. -/
theorem familySign_neg_of_bijective (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hL : IsStraightJoining Tα Tβ (fun _ => J) S)
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R)
    (hu : IsWhitneyDisk Tα Tβ (a : X) b u) (hφ : Quot.mk _ ⟨u, hu⟩ = φ)
    {ξ : StripSections d p} (hξ : IsDecayingSection ρ (CR.rep ξ))
    (hsec : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξ q)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ w, ℓ (CR.rep w p₀))) :
    (Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ w, (-ℓ) (CR.rep w p₀))) ∧
      Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
          (evalBorder p₀ (-ℓ)) =
        -Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
          (evalBorder p₀ ℓ) := by
  obtain ⟨k, hk⟩ := hb.2 (0, 1)
  obtain ⟨hk0, hk1⟩ := Prod.mk.inj hk
  obtain ⟨hks, hDk⟩ := kernel_mem_stripSections hp hp' hF hL hc hu hξ hsec hk0
  have hb' : Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ w, (-ℓ) (CR.rep w p₀)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.neg ℝ)).bijective.comp hb
  exact ⟨hb', familySign_evalBorder_neg (o := o) hI hF hL.toIsTamedJoining
    (hφ ▸ hL.isOver hc hξ hu hsec) (hL.isFraming_memberRep_eval hp hp' hF hc hu hξ hsec hp₀ hb)
    hks hDk rfl (hL.isFraming_memberRep_eval hp hp' hF hc hu hξ hsec hp₀ hb')
    (by rw [hk1]; exact one_ne_zero)⟩

end FarFloer.Signs

end
