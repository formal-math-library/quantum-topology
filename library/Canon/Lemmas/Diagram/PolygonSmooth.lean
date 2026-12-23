/-
The link diagram of a polygonal link is a diagram of the smooth links that round its corners.
-/
import Canon.Lemmas.Diagram.PolygonMarking
import Canon.Lemmas.Diagram.PolygonRounding
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Diagram.Unknotted

/-!
# Polygonal links and smooth links have the same diagrams

The library has two ways to say that a code is a link diagram of a link: for a polygonal link,
given by the vertices of its polygons (`Diagram.PD.IsDiagramOfPolygons`), and for a smooth
parametrized link, through the plane diagrams of smooth curves (`Diagram.PD.IsDiagramOf`).  This
file links the two.  The corners of a polygonal link with a regular projection can be rounded, by a
mollification with small support, without changing the crossings of the shadow
(`Diagram.exists_isRounding`), and the code of the polygonal link is a code of the plane diagram
of the rounded link (`Diagram.PD.IsDiagramOfPolygons.exists_isDiagramOf_of_isRounding`).

## Main results

* `Diagram.PD.IsDiagramOfPolygons.exists_isDiagramOf`: the link diagram of a polygonal link is,
  suitably directed, a diagram of a smooth link as near to the polygons as wanted.
* `Diagram.PD.IsDiagramOfPolygons.exists_isDiagramOf_nearIso`: the smooth links near the polygons
  form one isotopy class, and the link diagram of the polygonal link is a diagram of this class.
* `Diagram.PD.IsDiagramOfPolygons.isPlanar`: the link diagram of a polygonal link is planar.
* `Diagram.PD.IsUnknotted.isPlanar`: an unknotted diagram is planar.
-/

open Set

open scoped Manifold ContDiff

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {D : PD}

namespace PD

/-- The vertical projection of a polygonal link with a diagram is regular: the shadows of two
points of the link coincide only inside two edges with crossing shadows. -/
theorem IsDiagramOfPolygons.shadow_regular (h : D.IsDiagramOfPolygons v) :
    ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0 := by
  obtain ⟨-, a, b, ε, -, hpass, hdouble, -, -⟩ := h
  intro p hp q hq hne hsh
  obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hdouble p hp q hq hne hsh
  · exact ⟨(hpass c).1.1, (hpass c).2.2.2.1⟩
  · refine ⟨(hpass c).2.1.1, ?_⟩
    rw [polygonTurn_swap]
    exact neg_ne_zero.2 (hpass c).2.2.2.1

/-- **The diagram of a polygonal link is a diagram of its roundings.**  Let `D` be the link
diagram of the polygonal link with vertex lists `v` (`Diagram.PD.IsDiagramOfPolygons`).  Then, as
near to the paths around the polygons as wanted, there is a smooth link `L`, a rounding of the
polygons, such that `D`, suitably directed, is a diagram of `L` in the sense of the plane diagrams
of smooth links (`Diagram.PD.IsDiagramOf`). -/
theorem IsDiagramOfPolygons.exists_isDiagramOf (h : D.IsDiagramOfPolygons v) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (o : D.Orientation)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      D.IsDiagramOf o L ∧ Knot.IsNear (fun j => polygonLoop (v j)) ρ ε L := by
  have hreg := h.shadow_regular
  obtain ⟨hv, a, b, ε', hinj, hc, hsh, hedge, hloops⟩ := h
  obtain ⟨r₀, hr₀, H⟩ := exists_pos_forall_mem_Ioo (fun c => (hc c).1) (fun c => (hc c).2.1)
  obtain ⟨r, -, hle, L, hL, hnear⟩ := exists_isRounding hv hreg hr₀ hρ hε
  obtain ⟨o, ho⟩ := hL.exists_isDiagramOf hinj hc hsh hedge hloops (H r hle)
  exact ⟨o, L, ho, hnear⟩

/-- The smooth links near the paths around the polygons of a polygonal link, at a small enough
scale and distance, are all isotopic to each other. -/
theorem exists_forall_isotopic_of_isNear_polygonLoop
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧
      ∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        Knot.IsNear (fun j => polygonLoop (v j)) ρ ε L →
        Knot.IsNear (fun j => polygonLoop (v j)) ρ ε L' → L.IsotopicB L' := by
  obtain ⟨δ', hδ', hloc⟩ := exists_locDir_polygonLoop hv
  obtain ⟨c, hc0, hfar⟩ := Knot.exists_farSep (K := Unit) (fun _ => fun j => polygonLoop (v j))
    (fun i => (continuous_polygonLoop (v i)).comp continuous_snd)
    (fun _ i => polygonLoop_periodic (v i)) (fun _ => polygonLoop_injective hv) (half_pos hδ')
  refine ⟨δ' / 4, by positivity, c / 3, by positivity, fun L L' hL hL' => ?_⟩
  exact Knot.Link.isotopic_of_isNear (half_pos hδ') (by linarith) (hfar ()) hloc (by linarith)
    L L' hL hL'

/-- **The diagram of a polygonal link is a diagram of its smooth isotopy class.**  The smooth
links near the paths around the polygons of a polygonal link are all isotopic to one link `L`
(`Knot.NearIso`), and the link diagram `D` of the polygonal link, suitably directed, is a diagram
of `L`. -/
theorem IsDiagramOfPolygons.exists_isDiagramOf_nearIso (h : D.IsDiagramOfPolygons v) :
    ∃ (o : D.Orientation)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      D.IsDiagramOf o L ∧ Knot.NearIso (fun j => polygonLoop (v j)) L := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := exists_forall_isotopic_of_isNear_polygonLoop h.1
  obtain ⟨o, L, ho, hnear⟩ := h.exists_isDiagramOf hρ hε
  exact ⟨o, L, ho, ρ, hρ, ε, hε, fun L' hL' => H L' L hL' hnear⟩

/-- **The link diagram of a polygonal link is planar.** -/
theorem IsDiagramOfPolygons.isPlanar (h : D.IsDiagramOfPolygons v) : D.IsPlanar := by
  obtain ⟨o, L, ho, -⟩ := h.exists_isDiagramOf one_pos one_pos
  exact ho.isPlanar

/-- An unknotted diagram is planar. -/
theorem IsUnknotted.isPlanar (h : D.IsUnknotted) : D.IsPlanar := by
  obtain ⟨k, m, v, -, -, -, -, hD, -⟩ := h
  exact hD.isPlanar

end PD

end Diagram
