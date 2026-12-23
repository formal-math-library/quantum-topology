/-
A knot whose group at the genus is infinite cyclic is fibred.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceModTwo
import Canon.Lemmas.Knot.Fibred
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertExistence

/-!
# Knots with an infinite cyclic group at the genus

If the hat grid homology over the integers at the genus of a knot is infinite cyclic, its analogue
modulo two has rank one, so every Seifert surface of least genus is a fibre surface; as one exists
the knot is fibred.

## Main results

* `KnotFloer.isFibreSurface_of_top`
* `KnotFloer.isFibred_of_top`
-/

open scoped Manifold DirectSum

namespace KnotFloer

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}
  {G : Grid.Diagram n}

/-- If the group at the genus is infinite cyclic, the Seifert surfaces of least genus are fibre
surfaces. -/
theorem isFibreSurface_of_top (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n)
    (h : Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ))
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : Knot.IsSeifertSurface K F)
    (hg : Surface.IsOfType F (Knot.genus K) 1 0) : Knot.IsFibreSurface K F := by
  obtain ⟨e⟩ := h
  obtain ⟨hone, huniq⟩ := G.zmod_two_of_addEquiv_int S {i} _ e
  exact FarFloer.FibredDetection.isFibreSurface_of_top_modTwo G hG i hone huniq hF hg

/-- If the group at the genus is infinite cyclic, the knot is fibred. -/
theorem isFibred_of_top (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n)
    (h : Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ)) :
    Knot.IsFibred K := by
  obtain ⟨F₀, hF₀⟩ := Knot.exists_isSeifertSurface_sphere K
  obtain ⟨F, hF, hg⟩ := Knot.exists_isSeifertSurface_genus hF₀
  exact (isFibreSurface_of_top hG S i h hF hg).isFibred

end KnotFloer
