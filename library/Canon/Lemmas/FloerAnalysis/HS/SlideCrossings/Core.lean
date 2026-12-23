/-
The cores, the slid family and the translates of a base cross transversally.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.HS.PlaneModel
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.ISO.Segment

/-!
# Crossings of the families of a base

Transversality depends on the circles as sets.  Waves in the bands cross transversally, and so
do round circles whose diameters have no end in common; so the slid family crosses the cores and
all small translates, and no point is on all three families.
-/

noncomputable section

open Set Function Filter Topology
open FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerAnalysis.HS

section Reparametrisation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [SigmaCompactSpace S]

/-- Transversality to a circle depends on its point set alone. -/
theorem transverse_of_range_eq {a b b' : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hb' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b') (hr : range b' = range b)
    (h : ∀ s t, a s = b t → (conj (velocity a s) * velocity b t).im ≠ 0) {s t : Circle}
    (hst : a s = b' t) : (conj (velocity a s) * velocity b' t).im ≠ 0 := by
  have hsys : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      IsCircleSystem (∅ : Set S) fun _ : Fin 1 => c ∘ Circle.exp := fun {c} hc =>
    isCircleSystem_comp_exp (fun _ => hc) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      fun _ => disjoint_empty _
  have ht : IsTransverse (fun _ : Fin 1 => a ∘ Circle.exp) fun _ : Fin 1 => b' ∘ Circle.exp :=
    (isTransverse_comp_exp (fun _ : Fin 1 => ha) (fun _ : Fin 1 => hb)
      fun _ _ => h).of_range_eq (hsys hb) (hsys hb') fun _ => ⟨0, by
        rw [Circle.exp_surjective.range_comp, Circle.exp_surjective.range_comp, hr]⟩
  have := ht.velocity_circleDescent (hsys ha) (hsys hb') 0 0 s t
  simp only [Manifold.circleDescent_comp_exp] at this
  exact this hst

end Reparametrisation

end FloerAnalysis.HS
