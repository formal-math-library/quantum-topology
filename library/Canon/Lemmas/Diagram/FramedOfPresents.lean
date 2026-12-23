/-
Diagrams of links in the 3-sphere become diagrams of framed links once integers are written on
their components.
-/
import Canon.Diagram.FramedDiagram
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Isotopy

/-!
# From diagrams of links to diagrams of framed links

* `Diagram.PD.IsDiagramOfSphere.exists_isFramedDiagramOfSphere`: a diagram of the link of a framed
  link in the 3-sphere is a diagram of the framed link, for suitable integers on its components.
* `Diagram.PD.IsDiagramOfSphere.isFramedDiagramOfSphere_knot`: a diagram of a knot, with the
  integer `p` on its only component, is a diagram of the knot with framing `p`.
* `Diagram.PD.IsDiagramOfSphere.card_component`: a diagram of a link with `k` components has `k`
  components, as a statement on the type `Diagram.PD.Component`.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-- A code that is a diagram of the link of a framed link in the 3-sphere is a diagram of the
framed link, once the framing of each component of the link is written on the component of the
code that draws it. -/
theorem IsDiagramOfSphere.exists_isFramedDiagramOfSphere
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o L.toLink) :
    ∃ f : P.Component → ℤ, P.IsFramedDiagramOfSphere o f L := by
  obtain ⟨K, hK, D, ⟨comp, par, hm⟩, K', hK', hproj⟩ := h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨fun s => L.framing (e s), K', D, comp, par, e, hK.trans hK'.toSphere, hproj, hm, he,
    fun _ => rfl⟩

/-- A code that is a diagram of a knot in the 3-sphere, with the integer `p` written on its
component, is a diagram of the knot with framing `p`. -/
theorem IsDiagramOfSphere.isFramedDiagramOfSphere_knot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) (p : ℤ) :
    P.IsFramedDiagramOfSphere o (fun _ => p) ⟨K, fun _ => p⟩ := by
  obtain ⟨f, hf⟩ := IsDiagramOfSphere.exists_isFramedDiagramOfSphere
    (L := (⟨K, fun _ => p⟩ : Knot.IntFramedLink (𝓡 3) _ 1)) h
  obtain ⟨K', D, comp, par, e, h1, h2, h3, h4, h5⟩ := hf
  exact ⟨K', D, comp, par, e, h1, h2, h3, h4, fun _ => rfl⟩

/-- A code that is a diagram of a link with `k` components in the 3-sphere has `k` components. -/
theorem IsDiagramOfSphere.card_component
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) : Fintype.card P.Component = k := by
  obtain ⟨L, -, D, ⟨comp, par, hm⟩, -⟩ := h
  obtain ⟨e, -⟩ := hm.exists_componentEquiv
  simpa using Fintype.card_congr e

end PD

end Diagram
