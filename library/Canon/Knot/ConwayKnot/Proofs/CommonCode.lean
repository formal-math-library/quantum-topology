/-
A knot whose polygon can be moved to a drawing of a code of the mirrored partner.
-/
import Canon.Knot.ConwayKnot.Proofs.MirrorPartner
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.PolygonChain.RunDiagram

/-!
# One code at the ends of two runs

* `Knot.exists_isDiagramOfSphere_of_run`: if checked steps in a finer unit move a polygon to a
  drawing of a code, the code is a diagram of the knots rounding the polygon.
* `Knot.rasmussenInvariant_ne_zero_of_common_code`: if checked steps move a polygon and the
  mirrored drawing of Piccirillo's knot to drawings of one code, the knots rounding the polygon
  have nonzero invariant, granted the nonvanishing for Piccirillo's knot.
-/

open scoped Manifold
open Kirby.DualHandles Knot.PolygonChain

namespace Knot

/-- **A diagram from a run**: if checked steps in a unit that is `c` times finer move the polygon
`l` to one that draws the code `D`, then `D` is a diagram of the knots rounding `l`. -/
theorem exists_isDiagramOfSphere_of_run {D : Diagram.PD} {m c : ℕ}
    {u : Fin (m + 1) → PolygonChain.Point} {A B : Fin D.numCrossings → Fin (m + 1)}
    {ε : Fin D.numCrossings → ℤˣ} (hD : Diagram.IntPolygon.Draws D u A B ε) (hc : 0 < c)
    {steps : List Step} {l e : List IntPoint} (h₀ : (realLink (stateLists 1 [l])).Embedded)
    (hrun : run steps (scaleState c [l]) = some [e]) (hu : e.IsRotated (List.ofFn u))
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsRoundedBy (realLink (stateLists 1 [l])) K) :
    ∃ o, D.IsDiagramOfSphere o K.toSphere :=
  exists_isDiagramOfSphere_of_run_polygons (fun _ hs => hD.isDiagramOfPolygons hs) hc h₀ hrun hu hK

/-- **Nonzero invariant from a common code**, granted the nonvanishing for Piccirillo's knot: the
polygon `l` and the mirrored drawing `M` are moved by checked steps to drawings of the code `D`. -/
theorem rasmussenInvariant_ne_zero_of_common_code
    (hP : ∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsPiccirilloKnot K → rasmussenInvariant K ≠ 0)
    {D : Diagram.PD} {m m' c c' : ℕ}
    {u : Fin (m + 1) → PolygonChain.Point} {A B : Fin D.numCrossings → Fin (m + 1)}
    {ε : Fin D.numCrossings → ℤˣ} (hD : Diagram.IntPolygon.Draws D u A B ε)
    {u' : Fin (m' + 1) → PolygonChain.Point} {A' B' : Fin D.numCrossings → Fin (m' + 1)}
    {ε' : Fin D.numCrossings → ℤˣ} (hD' : Diagram.IntPolygon.Draws D u' A' B' ε')
    (hc : 0 < c) {steps : List Step} {l e : List IntPoint}
    (h₀ : (realLink (stateLists 1 [l])).Embedded)
    (hrun : run steps (scaleState c [l]) = some [e]) (hu : e.IsRotated (List.ofFn u))
    (hc' : 0 < c') {steps' : List Step} {M e' : List IntPoint}
    (hM : M = List.ofFn PiccirilloPolygon.mirrorVertex) (hM₀ : IsValid [M])
    (hrun' : run steps' (scaleState c' [M]) = some [e']) (hu' : e'.IsRotated (List.ofFn u'))
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsRoundedBy (realLink (stateLists 1 [l])) K) :
    rasmussenInvariant K.toSphere ≠ 0 := by
  have hM₁ := embedded_of_isValid (n := 1) rfl hM₀
  obtain ⟨P, hP'⟩ := exists_isRoundedBy hM₁
  obtain ⟨o, hKD⟩ := exists_isDiagramOfSphere_of_run hD hc h₀ hrun hu hK
  obtain ⟨o', hPD⟩ := exists_isDiagramOfSphere_of_run hD' hc' hM₁ hrun' hu' hP'
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink
  rw [he] at hM₁ hP'
  have hne := rasmussenInvariant_ne_zero_of_mirror_polygon hP hs hM₁ (i := 0)
    (by rw [← hM]; exact List.IsRotated.refl M) hP'
  have hcomp : P.toSphere.component 0 = P.toSphere := Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  rw [hcomp] at hne
  rcases hKD.isotopicB_or_reverse hPD with h | h
  · rwa [h.concordant.rasmussenInvariant_eq]
  · rwa [h.concordant.rasmussenInvariant_eq, rasmussenInvariant_reverse]

end Knot
