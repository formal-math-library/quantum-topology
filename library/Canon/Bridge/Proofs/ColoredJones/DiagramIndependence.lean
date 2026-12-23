/-
The bracket of a diagram with a Chebyshev polynomial on every component depends only on the link,
up to a sign and a power of the variable.
-/
import Canon.Bridge.Proofs.WRT.ColouredBracket
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The decorated bracket of two diagrams of one link

Two diagrams of one link in `ℝ³` are drawn on isotopic links.  With the blackboard framing of the
second carried to the first, the coloured brackets differ by the twists of the colour to the
changes of the framing numbers, which are signs times powers of the variable.

* `LinkPoly.exists_multiBracket_chebyshevS_eq_unit_mul`: the brackets with `S_N` on every
  component of two diagrams of one link differ by `± A ^ k`.
-/

open scoped Manifold
open LaurentPolynomial

namespace LinkPoly

open Diagram Canon Canon.LinkDiagram Canon.SpatialFramedLink

/-- An oriented code that is a diagram of a link has a translation drawn on a link isotopic to
it, and the bracket of the code with `S_N` on every component is the coloured bracket of the
translation. -/
theorem exists_drawing_coloredBracket_eq {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {P : PD} {o : P.Orientation} (h : P.IsDiagramOf o L) :
    ∃ M : Canon.Link, L.toPeriodOne.IsIsotopic M ∧
      Nonempty ((P.toLinkDiagram o).Drawing M) ∧
      ∀ N : ℕ, multiBracket P (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
        (P.toLinkDiagram o).coloredBracket fun _ => (N : ℤ) := by
  obtain ⟨M, hM, hproj⟩ := PD.isDiagramOf_iff_represents.1 h
  refine ⟨M, hM, hproj.nonempty_drawing, fun N => ?_⟩
  rw [multiBracket, (cableBracketsAgree_toLinkDiagram P o).multiBracketAt_chebyshev _
    fun _ => (N : ℤ), eval₂_T_one_eq_self]

/-- **The decorated bracket of two diagrams of one link.**  If two oriented codes are diagrams of
one link of `ℝ³`, then for every `N` their brackets with the Chebyshev polynomial `S_N` on every
component differ by a sign and a power of `A`. -/
theorem exists_multiBracket_chebyshevS_eq_unit_mul {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : D.IsDiagramOf o L) (h' : D'.IsDiagramOf o' L) (N : ℕ) :
    ∃ (ε : ℤˣ) (j : ℤ),
      multiBracket D' (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
        C (ε : ℤ) * T j * multiBracket D (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) := by
  obtain ⟨M, hM, ⟨W⟩, hb⟩ := exists_drawing_coloredBracket_eq h
  obtain ⟨M', hM', ⟨W'⟩, hb'⟩ := exists_drawing_coloredBracket_eq h'
  -- the blackboard framing numbers of the second diagram on the first link
  obtain ⟨e, ψ, r, hr⟩ := hM.symm.trans hM'
  obtain ⟨g, hg, hn⟩ := exists_framingNumber_eq_apply M
    fun i => (M'.blackboard W'.generic.immersed).framingNumber (e i)
  have hvia : (⟨M, g, hg⟩ : SpatialFramedLink).IsIsotopicVia
      (M'.blackboard W'.generic.immersed) e :=
    isIsotopicVia_of_framingNumber_eq (F := ⟨M, g, hg⟩)
      (G := M'.blackboard W'.generic.immersed) e ψ r hr fun i => (hn i).symm
  have hrep : (D'.toLinkDiagram o').RepresentsFramed (⟨M, g, hg⟩ : SpatialFramedLink) :=
    ⟨M', W'.toVisits.isProjectionOf, SpatialFramedLink.IsIsotopic.symm ⟨e, hvia⟩⟩
  obtain ⟨σ, hσ⟩ := W.exists_coloredBracket_eq hrep
  have key := hσ fun _ => (N : ℤ)
  rw [← Units.coe_prod] at key
  have key' : multiBracket D' (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      _ * multiBracket D (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) :=
    ((hb' N).trans key).trans (congrArg (_ * ·) (hb N).symm)
  obtain ⟨j, hj | hj⟩ := int_isUnit_iff.1 (Units.isUnit _) <;> rw [hj] at key'
  · exact ⟨1, j, by simpa using key'⟩
  · exact ⟨-1, j, by simpa using key'⟩

end LinkPoly
