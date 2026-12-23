/-
Isotopic based diffeomorphisms carry a Spin^c structure to the same one.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.HeegaardFloer.SpinClassIsotopy

/-!
# The images of `Spin^c` structures under isotopic diffeomorphisms

An isotopy of based diffeomorphisms is a smooth family of diffeomorphisms, so isotopic
diffeomorphisms carry each `Spin^c` structure to the same one.

## Main results

* `FloerAnalysis.BasedDiffeomorphism.AreIsotopic.pushesForward`: the invariance.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BasedDiffeomorphism

variable {X X' : BasedThreeManifold} {d d' : BasedDiffeomorphism X X'}

/-- **Isotopic diffeomorphisms carry a structure to the same one.** -/
theorem AreIsotopic.pushesForward (h : d.AreIsotopic d') {s : X.SpinClass} {s' : X'.SpinClass}
    (hs : d.PushesForward s s') : d'.PushesForward s s' := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h
  have e0 : Ψ 0 = d := ext h0
  have e1 : Ψ 1 = d' := ext h1
  rw [← e1]
  rw [← e0] at hs
  exact isCarriedBy_of_family (Ψ := fun t => (Ψ t).toDiffeomorph) hΨ hs

end FloerAnalysis.BasedDiffeomorphism

end
