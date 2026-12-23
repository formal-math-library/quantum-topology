/-
Link diagrams with a marked point on a chosen component: general facts and an example.
-/
import Canon.Diagram.Pointed
import Canon.Lemmas.Diagram.PointedData
import Canon.Lemmas.Diagram.PointedExists

/-!
# Link diagrams with a marked point on a chosen component

General facts about `Diagram.PD.IsPointedDiagramOfSphere`, the relation that an oriented code
with a marked arc is a diagram of a link in the 3-sphere with the marked point on a given
component, and its values on a diagram of a split link with distinguishable components.

## Main results

* `Diagram.PD.isPointedDiagramOfSphere_iff_exists_point`: the marked arc carries a generic point of
  the projection of the component.
* `Diagram.PD.IsPointedDiagramOfSphere.isDiagramOfSphere`: forgetting the marked arc.
* `Diagram.PD.IsDiagramOfSphere.isPointedDiagramOfSphere_of_knot`: every arc of a diagram of a
  knot lies on the knot.
* `Diagram.PD.IsPointedDiagramOfSphere.of_componentOf_eq`: the arcs on one component of the code
  lie on the same component of the link.
* `Diagram.PD.IsPointedDiagramOfSphere.component_isotopic_unknot`: a component of the link that
  carries a component of the code without crossings is unknotted.
* `Diagram.PD.isPointedDiagramOfSphere_trefoilWithCircle_iff`: in the diagram of the left trefoil
  with a far round circle, the arcs between crossings lie on the trefoil and not on the circle,
  and the loop lies on the circle and not on the trefoil.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {i : Fin k}

/-- A diagram of a link with a marked arc is a diagram of the link. -/
theorem IsPointedDiagramOfSphere.isDiagramOfSphere {p : P.Edge}
    (h : P.IsPointedDiagramOfSphere o p K i) : P.IsDiagramOfSphere o K := by
  obtain ⟨L, D, comp, par, hK, hproj, hm, -, -⟩ := h
  exact ⟨L, hK, D, ⟨comp, par, hm⟩, hproj.isDiagramOf⟩

/-- **Marked points.**  An arc lies on the component `i` exactly when it carries a generic point of
the projection of this component, that is a point which is no crossing: back from this point to the
last crossing the curve runs along the arc; or the curve has no crossing, and the arc is a component
of the code without crossings. -/
theorem isPointedDiagramOfSphere_iff_exists_point {p : P.Edge} :
    P.IsPointedDiagramOfSphere o p K i ↔
      ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ) (t : ℝ),
        K.IsotopicB L.toSphere ∧ D.IsProjectionOf L ∧ P.IsMarking o D comp par ∧
          D i t ∉ D.crossings ∧
          ((∃ d, p = P.edgeOf d ∧ o.out d = true ∧ ∃ δ > 0, SameParam i (comp d) t (par d + δ) ∧
              ∀ θ ∈ Set.Ioc 0 δ, D (comp d) (par d + θ) ∉ D.crossings) ∨
            ∃ l, p = Sum.inr l ∧ ∀ s, D i s ∉ D.crossings) := by
  constructor
  · rintro ⟨L, D, comp, par, hK, hproj, hm, h₁, h₂⟩
    rcases p with q | l
    · induction q using Quotient.ind with | _ d
      obtain ⟨d, hd, hout⟩ : ∃ d', P.edgeOf d' = P.edgeOf d ∧ o.out d' = true := by
        by_cases h : o.out d = true
        · exact ⟨d, rfl, h⟩
        · exact ⟨P.edge d, congrArg Sum.inl (Quotient.sound (.inr (P.edge_edge d).symm)),
            by simpa [o.out_edge] using h⟩
      obtain ⟨δ, hδ, -, hfree⟩ := hm.2.2.2.2.2.1 d hout
      obtain rfl := h₁ d hd
      exact ⟨L, D, comp, par, par d + δ / 2, hK, hproj, hm, hfree _ ⟨half_pos hδ, half_lt_self hδ⟩,
        .inl ⟨d, hd.symm, hout, δ / 2, half_pos hδ, ⟨rfl, 0, by simp⟩,
          fun θ hθ ↦ hfree θ ⟨hθ.1, hθ.2.trans_lt (half_lt_self hδ)⟩⟩⟩
    · exact ⟨L, D, comp, par, 0, hK, hproj, hm, h₂ l rfl 0, .inr ⟨l, rfl, h₂ l rfl⟩⟩
  · rintro ⟨L, D, comp, par, t, hK, hproj, hm, -, ⟨d, rfl, -, δ, -, h, -⟩ | ⟨l, rfl, h⟩⟩
    · exact ⟨L, D, comp, par, hK, hproj, hm,
        fun d' hd' ↦ (hm.comp_eq_of_edgeOf_eq hd').trans h.1.symm,
        fun l hl ↦ absurd hl Sum.inl_ne_inr⟩
    · exact ⟨L, D, comp, par, hK, hproj, hm, fun d hd ↦ absurd hd Sum.inl_ne_inr, fun _ _ ↦ h⟩

/-- A diagram with a marked arc on the component `i` of a link is one of every isotopic link,
with the marked arc on the component of the same label. -/
theorem IsPointedDiagramOfSphere.of_isotopic {p : P.Edge}
    (h : P.IsPointedDiagramOfSphere o p K i) (hK : K.IsotopicB K') :
    P.IsPointedDiagramOfSphere o p K' i := by
  obtain ⟨L, D, comp, par, h1, h2⟩ := h
  exact ⟨L, D, comp, par, hK.symm.trans h1, h2⟩

/-- Every arc of a diagram of a knot lies on the knot. -/
theorem IsDiagramOfSphere.isPointedDiagramOfSphere_of_knot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) (p : P.Edge) : P.IsPointedDiagramOfSphere o p K 0 := by
  obtain ⟨L, hK, D, ⟨comp, par, hm⟩, L', hL, hproj⟩ := h
  refine ⟨L', D, comp, par, hK.trans hL.toSphere, hproj, hm, fun d _ => Subsingleton.elim _ _,
    fun l _ => ?_⟩
  have hpos : 0 < Nat.card {i : Fin 1 // ∀ t, D i t ∉ D.crossings} := by
    rw [← hm.loops_eq]
    exact l.pos
  obtain ⟨⟨j, hj⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  rwa [Subsingleton.elim 0 j]

/-- The arcs that end at darts of one component of the code lie on the same component of the
link. -/
theorem IsPointedDiagramOfSphere.of_componentOf_eq {d d' : P.Dart}
    (h : P.IsPointedDiagramOfSphere o (P.edgeOf d) K i)
    (hd : P.componentOf d = P.componentOf d') :
    P.IsPointedDiagramOfSphere o (P.edgeOf d') K i := by
  obtain ⟨L, D, comp, par, hK, hproj, hm, h1, -⟩ := h
  have hrel : P.componentSetoid d d' := Quotient.exact (Sum.inl_injective hd)
  have hc : comp d' = i := (hm.comp_eq_of_rel hrel).symm.trans (h1 d rfl)
  exact ⟨L, D, comp, par, hK, hproj, hm,
    fun d'' hd'' => (hm.comp_eq_of_edgeOf_eq hd'').trans hc, fun l hl => absurd hl Sum.inl_ne_inr⟩

/-- A component of a link that carries a component without crossings of one of its diagrams is
unknotted. -/
theorem IsPointedDiagramOfSphere.component_isotopic_unknot {l : Fin P.loops}
    (h : P.IsPointedDiagramOfSphere o (Sum.inr l) K i) :
    (K.component i).IsotopicB Knot.unknot.toSphere := by
  obtain ⟨L, D, comp, par, hK, hproj, hm, -, h2⟩ := h
  exact component_isotopic_unknot_of_notMem_crossings hK hproj (h2 l rfl)

/-- The components of a code without crossings are interchangeable: if one of them lies on the
component `i` of a link, so does every other one. -/
theorem IsPointedDiagramOfSphere.inr_of_inr {l l' : Fin P.loops}
    (h : P.IsPointedDiagramOfSphere o (Sum.inr l) K i) :
    P.IsPointedDiagramOfSphere o (Sum.inr l') K i := by
  obtain ⟨L, D, comp, par, hK, hproj, hm, -, h2⟩ := h
  exact ⟨L, D, comp, par, hK, hproj, hm, fun d hd => absurd hd Sum.inl_ne_inr,
    fun _ _ => h2 l rfl⟩

/-- If an arc between two crossings lies on the component `i` of a link, and all darts of the
code lie on one component of the code, then every other component of the link is unknotted. -/
theorem IsPointedDiagramOfSphere.component_isotopic_unknot_of_ne {d : P.Dart}
    (h : P.IsPointedDiagramOfSphere o (P.edgeOf d) K i)
    (hP : ∀ d' : P.Dart, P.componentOf d = P.componentOf d') {j : Fin k} (hj : j ≠ i) :
    (K.component j).IsotopicB Knot.unknot.toSphere := by
  obtain ⟨L, D, comp, par, hK, hproj, hm, h1, -⟩ := h
  refine component_isotopic_unknot_of_notMem_crossings hK hproj fun t ht => ?_
  obtain ⟨d', hd'⟩ := hm.exists_comp_eq ht
  have hrel : P.componentSetoid d d' := Quotient.exact (Sum.inl_injective (hP d'))
  exact hj (hd'.symm.trans ((hm.comp_eq_of_rel hrel).symm.trans (h1 d rfl)))

/-- **Marked arcs of the trefoil with a far circle.**  In a diagram of the left trefoil with a
far round circle, given by the standard code of the trefoil with one more loop, an arc lies on
the component `i` of the link exactly when it joins two crossings and `i` is the trefoil, or it
is the loop and `i` is the circle. -/
theorem isPointedDiagramOfSphere_trefoilWithCircle_iff
    {o' : (Example.trefoilCode true).addLoop.Orientation}
    (ho : (Example.trefoilCode true).addLoop.IsDiagramOfSphere o'
      Knot.trefoilWithCircle.toSphere)
    (p : (Example.trefoilCode true).addLoop.Edge) (i : Fin 2) :
    (Example.trefoilCode true).addLoop.IsPointedDiagramOfSphere o' p
        Knot.trefoilWithCircle.toSphere i ↔
      ((∃ d, p = (Example.trefoilCode true).addLoop.edgeOf d) ∧ i = 0) ∨
        ((∃ l, p = Sum.inr l) ∧ i = 1) := by
  have hcomp := fun d d' => isDiagramOf_trefoilCode_leftTrefoil.componentOf_addLoop_eq d d'
  have hN1 : ∀ l, ¬ (Example.trefoilCode true).addLoop.IsPointedDiagramOfSphere o' (Sum.inr l)
      Knot.trefoilWithCircle.toSphere 0 := fun l h =>
    Knot.not_isotopic_trefoilWithCircle_component_zero h.component_isotopic_unknot
  have hN2 : ∀ d, ¬ (Example.trefoilCode true).addLoop.IsPointedDiagramOfSphere o'
      ((Example.trefoilCode true).addLoop.edgeOf d) Knot.trefoilWithCircle.toSphere 1 :=
    fun d h => Knot.not_isotopic_trefoilWithCircle_component_zero
      (h.component_isotopic_unknot_of_ne (hcomp d) (by decide))
  constructor
  · intro h
    rcases p with q | l
    · induction q using Quotient.ind with
      | _ d =>
        fin_cases i
        · exact Or.inl ⟨⟨d, rfl⟩, rfl⟩
        · exact absurd h (hN2 d)
    · fin_cases i
      · exact absurd h (hN1 l)
      · exact Or.inr ⟨⟨l, rfl⟩, rfl⟩
  · rintro (⟨⟨d, rfl⟩, rfl⟩ | ⟨⟨l, rfl⟩, rfl⟩)
    · obtain ⟨p', hp'⟩ := ho.exists_isPointedDiagramOfSphere 0
      rcases p' with q | l
      · induction q using Quotient.ind with
        | _ d' => exact IsPointedDiagramOfSphere.of_componentOf_eq hp' (hcomp d' d)
      · exact absurd hp' (hN1 l)
    · obtain ⟨p', hp'⟩ := ho.exists_isPointedDiagramOfSphere 1
      rcases p' with q | l'
      · induction q using Quotient.ind with
        | _ d' => exact absurd hp' (hN2 d')
      · have hl : l' = l := Fin.ext (by
          have h1 := l.2
          have h2 := l'.2
          simp only [addLoop, Example.trefoilCode] at h1 h2
          omega)
        rw [← hl]
        exact hp'

end PD

end Diagram
