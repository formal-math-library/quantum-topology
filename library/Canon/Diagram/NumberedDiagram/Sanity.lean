/-
Tests of diagrams that carry the numbering of the components of their link.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Diagram.Linking
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Diagram.NumberedChain
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Knot.HopfWithCircleLinking
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Tests of numbered diagrams

Every link has numbered diagrams and every diagram of a link can be numbered; the linking numbers
of the numbered components are those of the link, which pins the numbering down where they
differ; for knots the notion is that of a diagram.
-/

namespace Diagram

open scoped Manifold

namespace PD

namespace NumberedDiagramSanity

variable {k : ℕ} {P : PD} {o : P.Orientation}
  {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
  {e : P.Component ≃ Fin k}

/-- A numbered diagram is a diagram. -/
theorem isDiagramOfSphere_of_isNumberedDiagramOfSphere
    (h : P.IsNumberedDiagramOfSphere o K e) : P.IsDiagramOfSphere o K := by
  obtain ⟨L, D, comp, par, hK, hD, hm, -⟩ := h
  exact ⟨L, hK, D, ⟨comp, par, hm⟩, hD⟩

/-- Every diagram of a link can be numbered. -/
theorem isDiagramOfSphere_iff_exists_numbering :
    P.IsDiagramOfSphere o K ↔ ∃ e, P.IsNumberedDiagramOfSphere o K e := by
  refine ⟨?_, fun ⟨_, h⟩ => isDiagramOfSphere_of_isNumberedDiagramOfSphere h⟩
  rintro ⟨L, hK, D, ⟨comp, par, hm⟩, hD⟩
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨e, L, D, comp, par, hK, hD, hm, he⟩

/-- Every link has a numbered diagram. -/
theorem exists_isNumberedDiagramOfSphere
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin k),
      P.IsNumberedDiagramOfSphere o K e := by
  obtain ⟨P, o, e, L, D, comp, par, hK, hD, hm, he⟩ := exists_numbered_marking K
  exact ⟨P, o, e, L, D, comp, par, hK, hD, hm, he⟩

/-- A numbered diagram of a link is one of every isotopic link. -/
theorem isNumberedDiagramOfSphere_congr (hK : K.IsotopicB K') :
    P.IsNumberedDiagramOfSphere o K e ↔ P.IsNumberedDiagramOfSphere o K' e :=
  ⟨fun ⟨L, D, comp, par, h, hD, hm, he⟩ => ⟨L, D, comp, par, hK.symm.trans h, hD, hm, he⟩,
    fun ⟨L, D, comp, par, h, hD, hm, he⟩ => ⟨L, D, comp, par, hK.trans h, hD, hm, he⟩⟩

/-- The linking number of two components of a numbered diagram is that of the components of the
link with their numbers. -/
theorem linking_eq_of_isNumberedDiagramOfSphere (h : P.IsNumberedDiagramOfSphere o K e)
    {a b : P.Component} (hab : a ≠ b) :
    P.linking o a b = K.sphereLinkingNumber (e a) (e b) := by
  classical
  obtain ⟨L, D, comp, par, hK, ⟨L', hL', hp⟩, hm, he⟩ := h
  rw [hK.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_toSphere, hL'.linkingNumber_eq,
    ← hm.sum_sign_over_eq hp (e.injective.ne hab), linking]
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  rw [← he, ← he, e.apply_eq_iff_eq, e.apply_eq_iff_eq, overComponent, underComponent]

/-- The numbering matters: exchanging the numbers of the second circle of the Hopf link and of
the distant circle in a numbered diagram of the Hopf link with a distant circle does not give
one. -/
theorem not_isNumberedDiagramOfSphere_swap {P : PD} {o : P.Orientation}
    {e : P.Component ≃ Fin 3}
    (h : P.IsNumberedDiagramOfSphere o Knot.hopfWithCircle.toSphere e) :
    ¬ P.IsNumberedDiagramOfSphere o Knot.hopfWithCircle.toSphere
      (e.trans (Equiv.swap 1 2)) := by
  intro h'
  have hab : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  have h₁ := linking_eq_of_isNumberedDiagramOfSphere h hab
  have h₂ := linking_eq_of_isNumberedDiagramOfSphere h' hab
  rw [h₁, Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.sphereLinkingNumber_toSphere] at h₂
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h₂
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left,
    Knot.linkingNumber_hopfWithCircle_zero_one, Knot.linkingNumber_hopfWithCircle_zero_two] at h₂
  exact absurd h₂ (by norm_num)

/-- The standard code of the Hopf link can be numbered for the directions in which it is a
diagram of the Hopf link and for no others. -/
theorem exists_numbering_hopfLink :
    (∃ e, Example.hopf.IsNumberedDiagramOfSphere Example.hopfOrientationNeg
        Knot.hopfLink.toSphere e) ∧
      ∀ e, ¬ Example.hopf.IsNumberedDiagramOfSphere Example.hopfOrientation
        Knot.hopfLink.toSphere e :=
  ⟨isDiagramOfSphere_iff_exists_numbering.1 PresentsSanity.isDiagramOfSphere_hopfLink.1,
    fun _ h => PresentsSanity.isDiagramOfSphere_hopfLink.2
      (isDiagramOfSphere_of_isNumberedDiagramOfSphere h)⟩

/-- For a knot the numbering says nothing. -/
theorem isNumberedDiagramOfSphere_knot_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (e : P.Component ≃ Fin 1) : P.IsNumberedDiagramOfSphere o K e ↔ P.IsDiagramOfSphere o K := by
  refine ⟨isDiagramOfSphere_of_isNumberedDiagramOfSphere, fun h => ?_⟩
  obtain ⟨e', L, D, comp, par, hK, hD, hm, he⟩ := isDiagramOfSphere_iff_exists_numbering.1 h
  exact ⟨L, D, comp, par, hK, hD, hm, fun d => (Subsingleton.elim _ _).trans (he d)⟩

end NumberedDiagramSanity

end PD

end Diagram
