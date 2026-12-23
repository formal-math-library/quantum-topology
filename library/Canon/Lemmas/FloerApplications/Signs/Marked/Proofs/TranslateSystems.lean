/-
Lemmas only: systems for the triangles of the quadruple of a band model.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Crossings
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TriangleSystems
import Canon.Lemmas.FloerApplications.Signs.Triangle.BandPairs

/-!
# Systems for the triangles of a translate

In the quadruple of a band model the triple of the lower circles and two of the waves is the triple
of a translate: the waves are homotopic and their common points are joined.  So systems of the
pairs with the lower circles and of the waves carry one for triangles, as soon as some systems for
all tamed paths do.  The two families of a small finger are graphs of two waves too.

## Main results

* `FarFloer.Signs.exists_triangleSystem_of_waves`: the systems for two waves.
* `FarFloer.Signs.exists_triangleSystem_bandModel`: those of a band model.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy
  FloerAnalysis.Orientation FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {v : Fin 3 → ℝ × ℝ}

theorem exists_triangleSystem_of_waves {a X Y : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hX : IsDiagramFamily D X) (hY : IsDiagramFamily D Y)
    (haX : CurveFamily.Crosses a X) (hXY : CurveFamily.Crosses X Y)
    (haY : CurveFamily.Crosses a Y) {K : Set D.Surface} {v v' : ℝ × ℝ} (hG : IsBandFamily K G)
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hXr : ∀ k, range (X k) = range (bandCurve G v k))
    (hYr : ∀ k, range (Y k) = range (bandCurve G v' k))
    (Aab : AnalyticData (withCircles ha hX haX)) (Abc : AnalyticData (withCircles hX hY hXY))
    (Aac : AnalyticData (withCircles ha hY haY))
    {Oab : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ X)) J}
      (torus (range ∘ a)) (torus (range ∘ X))}
    {Obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ X)) (torus (range ∘ Y)) J}
      (torus (range ∘ X)) (torus (range ∘ Y))}
    {Oac : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ Y)) J}
      (torus (range ∘ a)) (torus (range ∘ Y))}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G' : Set ↥(torus (range ∘ a) ∩ torus (range ∘ X))}
    (O : TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G')
    (oab : CoherentOrientation {K | Aab.IsPath K} (torus (range ∘ a)) (torus (range ∘ X)))
    (obc : CoherentOrientation {K | Abc.IsPath K} (torus (range ∘ X)) (torus (range ∘ Y))) :
    ∃ (oab' : CoherentOrientation {K | Aab.IsPath K} (torus (range ∘ a)) (torus (range ∘ X)))
      (obc' : CoherentOrientation {K | Abc.IsPath K} (torus (range ∘ X)) (torus (range ∘ Y)))
      (oac : CoherentOrientation {K | Aac.IsPath K} (torus (range ∘ a)) (torus (range ∘ Y))),
      (∀ (z : Finset D.Surface) J, blockedDifferential (D := withCircles ha hX haX) z oab' J =
        blockedDifferential (D := withCircles ha hX haX) z oab J) ∧
      (∀ (z : Finset D.Surface) J, blockedDifferential (D := withCircles hX hY hXY) z obc' J =
        blockedDifferential (D := withCircles hX hY hXY) z obc J) ∧
      Nonempty (TriangleOrientation oab' obc' oac Jab Jbc Jac 𝒦 G') := by
  have hXt : torus (range ∘ X) = torus (range ∘ bandCurve G v) := congrArg torus (funext hXr)
  have hYt : torus (range ∘ Y) = torus (range ∘ bandCurve G v') := congrArg torus (funext hYr)
  refine exists_triangleSystem_of_move ha hX hY haX hXY haY
    (exists_sum_degree_of_range_eq hG hv hv' (fun k => (hX.isSmoothEmbedding k).isEmbedding) _
      hXr hYr) ?_ Aab Abc Aac O oab obc
  rw [hXt, hYt]
  exact fun y y' => nonempty_whitneyClass_bandCurve hG hv hv' y.2.1 y.2.2 y'.2.1 y'.2.2

/-- **Systems for the triangles of a translate.** -/
theorem exists_triangleSystem_bandModel (h : IsBandModel D z Q G v)
    (Aab : AnalyticData ((bandQuadruple h).pair 0 1 (by decide)))
    (Abc : AnalyticData ((bandQuadruple h).pair 1 3 (by decide)))
    (Aac : AnalyticData ((bandQuadruple h).pair 0 3 (by decide)))
    {Oab : CoherentOrientation {J | IsTamedPath (torus (range ∘ (bandQuadruple h).curve 0))
      (torus (range ∘ (bandQuadruple h).curve 1)) J}
      (torus (range ∘ (bandQuadruple h).curve 0)) (torus (range ∘ (bandQuadruple h).curve 1))}
    {Obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ (bandQuadruple h).curve 1))
      (torus (range ∘ (bandQuadruple h).curve 3)) J}
      (torus (range ∘ (bandQuadruple h).curve 1)) (torus (range ∘ (bandQuadruple h).curve 3))}
    {Oac : CoherentOrientation {J | IsTamedPath (torus (range ∘ (bandQuadruple h).curve 0))
      (torus (range ∘ (bandQuadruple h).curve 3)) J}
      (torus (range ∘ (bandQuadruple h).curve 0)) (torus (range ∘ (bandQuadruple h).curve 3))}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G' : Set ((bandQuadruple h).Generator 0 1)}
    (O : TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G')
    (oab : CoherentOrientation {K | Aab.IsPath K} (torus (range ∘ (bandQuadruple h).curve 0))
      (torus (range ∘ (bandQuadruple h).curve 1)))
    (obc : CoherentOrientation {K | Abc.IsPath K} (torus (range ∘ (bandQuadruple h).curve 1))
      (torus (range ∘ (bandQuadruple h).curve 3))) :
    ∃ (oab' : CoherentOrientation {K | Aab.IsPath K}
        (torus (range ∘ (bandQuadruple h).curve 0)) (torus (range ∘ (bandQuadruple h).curve 1)))
      (obc' : CoherentOrientation {K | Abc.IsPath K}
        (torus (range ∘ (bandQuadruple h).curve 1)) (torus (range ∘ (bandQuadruple h).curve 3)))
      (oac : CoherentOrientation {K | Aac.IsPath K}
        (torus (range ∘ (bandQuadruple h).curve 0)) (torus (range ∘ (bandQuadruple h).curve 3))),
      (∀ (z : Finset D.Surface) J,
        blockedDifferential (D := (bandQuadruple h).pair 0 1 (by decide)) z oab' J =
          blockedDifferential (D := (bandQuadruple h).pair 0 1 (by decide)) z oab J) ∧
      (∀ (z : Finset D.Surface) J,
        blockedDifferential (D := (bandQuadruple h).pair 1 3 (by decide)) z obc' J =
          blockedDifferential (D := (bandQuadruple h).pair 1 3 (by decide)) z obc J) ∧
      Nonempty (TriangleOrientation oab' obc' oac Jab Jbc Jac 𝒦 G') := by
  have hfam : ∀ i, IsDiagramFamily D ((bandQuadruple h).curve i) := fun i =>
    ⟨(bandQuadruple h).curve_isSmoothEmbedding i, (bandQuadruple h).curve_disjoint i,
      fun m => (bandQuadruple h).w_notMem m i, (bandQuadruple h).component i⟩
  exact exists_triangleSystem_of_waves (hfam 0) (hfam 1) (hfam 3)
    ((bandQuadruple h).transverse 0 1 (by decide)) ((bandQuadruple h).transverse 1 3 (by decide))
    ((bandQuadruple h).transverse 0 3 (by decide)) h.bands (h.small 0) (h.small 2)
    (fun _ => rfl) (fun _ => rfl) Aab Abc Aac O oab obc

end FarFloer.Signs

end
