/-
Periodic classes with any jumps at the generators of two waves.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.LevelPassage
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# Free jumps of two waves

At a common point of the tori of two different small waves in bands, the classes of discs of index
zero between the waves take all jumps across either and vanish off the bands.  So discs and levels
pass along the triangles through such a point.

## Main results

* `FarFloer.Signs.hasFreeJumps_bandCurve`: the classes.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FarFloer.Signs

/-- **The common points of the tori of two waves have free jumps**, when the bands avoid both kinds
of points. -/
theorem hasFreeJumps_bandCurve {D : PointedDiagram} {z : Finset D.Surface} {K : Set D.Surface}
    (hK : range D.w ∪ (z : Set D.Surface) ⊆ K) {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily K G) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hne : v ≠ v') {θ : SymmetricProductSpace D.Surface D.d}
    (hθ : θ ∈ torus (range ∘ bandCurve G v)) (hθ' : θ ∈ torus (range ∘ bandCurve G v')) :
    HasFreeJumps D z (bandCurve G v) (bandCurve G v') θ := fun n => by
  have key := hG.exists_periodicClass hv hv' hne hθ hθ'
  have hout : ∀ f : D.Surface → ℤ, (∀ p, (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → f p = 0) →
      ∀ p ∈ range D.w ∪ (z : Set D.Surface), f p = 0 := fun f hf p hp =>
    hf p fun i q hq he => hG.notMem i q hq (he ▸ hK hp)
  obtain ⟨φ, f, hf, hμ, hz, hj, -⟩ := key n
  obtain ⟨φ', f', hf', hμ', hz', -, hj'⟩ := key fun k => -n k
  exact ⟨⟨φ, f, hf, hμ, hout f hz, hj⟩, φ', f', hf', hμ', hout f' hz', fun k t ht => by
    simpa only [neg_neg] using hj' k t ht⟩

end FarFloer.Signs

end
