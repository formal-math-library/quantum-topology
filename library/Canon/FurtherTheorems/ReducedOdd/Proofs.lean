/-
Reduced odd Khovanov homology is a link invariant: proof.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Khovanov.Odd.DifferentialSquare
import Canon.Lemmas.Khovanov.Odd.LinkInvariance
import Canon.Lemmas.Khovanov.Odd.TypeAssignments
import Canon.Lemmas.FurtherTheorems.ReducedOdd.EulerCharacteristic
import Canon.Lemmas.FurtherTheorems.ReducedOdd.Reduced
import Canon.FurtherTheorems.ReducedOdd.Statements

/-!
# Proof of the properties of reduced odd Khovanov homology

The contraction with the sum of the circles and the product with the circle through a point split
the odd Khovanov complex into two copies of the reduced one.  The rest follows from the properties
of odd Khovanov homology, since finitely generated abelian groups can be cancelled.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

namespace FurtherTheorems.ReducedOdd

open OddKhovanov

/-- The odd Khovanov groups of a diagram with a point are the sums of two reduced groups. -/
theorem nonempty_homology_addEquiv_prod {D : Diagram.PD} (o : D.Orientation) (a : Arrows D)
    (ε : Edge D → ℤˣ) (p : D.Dart ⊕ Fin D.loops) (i j : ℤ) :
    Nonempty (homology ℤ D o a ε i j ≃+
      reducedHomology ℤ D o a ε i (j - 1) × reducedHomology ℤ D o a ε i (j + 1)) := by
  obtain ⟨e⟩ := nonempty_homology_equiv_prod (R := ℤ) p o a ε i (j := j) rfl
  obtain ⟨e₁⟩ := nonempty_reducedHomology_equiv o a ε p i (j - 1)
  obtain ⟨e₂⟩ := nonempty_reducedHomology_equiv o a ε p i (j + 1)
  rw [sub_add_cancel] at e₁
  rw [add_assoc, one_add_one_eq_two] at e₂
  exact ⟨(e.trans (e₁.symm.prodCongr e₂.symm)).toAddEquiv⟩

/-- **Reduced odd Khovanov homology**, proved.

Route: sign assignments of both types exist, the source's lemma on edge assignments
(`OddKhovanov.exists_isTypeXAssignment`, `OddKhovanov.exists_isTypeYAssignment`).  The wedge product
with the circle through a point identifies the reduced complex with the multiples of this circle, as
in the source (`FurtherTheorems.ReducedOdd.nonempty_pointedHomology_equiv`).  Departure: the source
splits the complex by comparing two placements of the point on the disjoint union with a circle;
here the product with the circle through a point and the contraction with the sum of the circles
split it on the diagram itself (`FurtherTheorems.ReducedOdd.nonempty_homology_equiv_prod`).  Departure:
the source leaves the invariance of the reduced groups to the proof for the full ones; here it
follows from the invariance of the full ones
(`KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere`) and the splitting, because finitely
generated abelian groups can be cancelled (`FurtherTheorems.ReducedOdd.nonempty_reduced_addEquiv`).
The Euler characteristic of the full homology is the unnormalised Jones polynomial
(`KhovanovOdd.gradedEulerChar_homology`), and by the splitting it is `q + q⁻¹` times the reduced one
(`FurtherTheorems.ReducedOdd.gradedEulerChar_eq_mul`). -/
theorem nonempty_reducedHomology_addEquiv_of_isDiagramOfSphere_proved (n : ℕ) (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L → ∀ a : Arrows D,
      ((∃ ε, IsTypeXAssignment a ε) ∧ ∃ ε, IsTypeYAssignment a ε) ∧
      ∀ ε : Edge D → ℤˣ, IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε →
        ((∀ i j : ℤ, Module.Finite ℤ (reducedHomology ℤ D o a ε i j)) ∧
          {b : ℤ × ℤ | Nontrivial (reducedHomology ℤ D o a ε b.1 b.2)}.Finite) ∧
        (∀ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
          L.IsotopicB L' → ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' L' →
            ∀ (a' : Arrows D') (ε' : Edge D' → ℤˣ),
              IsTypeXAssignment a' ε' ∨ IsTypeYAssignment a' ε' → ∀ i j : ℤ,
                Nonempty (reducedHomology ℤ D o a ε i j ≃+ reducedHomology ℤ D' o' a' ε' i j)) ∧
        (∀ (p : D.Edge) (i j : ℤ),
          Nonempty (pointedHomology ℤ D o a ε p i j ≃+ reducedHomology ℤ D o a ε i j)) ∧
        (∀ i j : ℤ, Nonempty (homology ℤ D o a ε i j ≃+
          reducedHomology ℤ D o a ε i (j - 1) × reducedHomology ℤ D o a ε i (j + 1))) ∧
        ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' L → ∀ J : ℤ[T;T⁻¹],
          (T 1 + T (-1)) * J = LinkPoly.unnormalizedJones D' o' ↔
            J = Module.gradedEulerChar ℤ fun i j => reducedHomology ℤ D o a ε i j := by
  refine ⟨Diagram.PD.exists_isDiagramOfSphere_link L, fun D o hD a =>
    ⟨⟨exists_isTypeXAssignment a, exists_isTypeYAssignment a⟩, fun ε hε => ?_⟩⟩
  have hanti := isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε
  obtain ⟨p⟩ := nonempty_point hn.ne' hD
  have hsplit := nonempty_homology_addEquiv_prod o a ε p
  have hfin : ∀ i j : ℤ, Module.Finite ℤ (reducedHomology ℤ D o a ε i j) := by
    intro i j
    obtain ⟨e⟩ := nonempty_reducedHomology_equiv o a ε p i j
    exact Module.Finite.equiv e.symm
  have hsupp : {b : ℤ × ℤ | Nontrivial (reducedHomology ℤ D o a ε b.1 b.2)}.Finite := by
    refine ((KhovanovOdd.finite_setOf_nontrivial_homology (R := ℤ) o a ε).image
      fun b => (b.1, b.2 - 1)).subset fun b hb => ⟨(b.1, b.2 + 1), ?_, by simp⟩
    obtain ⟨e⟩ := hsplit b.1 (b.2 + 1)
    rw [add_sub_cancel_right] at e
    have hb' : Nontrivial (reducedHomology ℤ D o a ε b.1 b.2) := hb
    exact e.toEquiv.nontrivial
  refine ⟨⟨hfin, hsupp⟩, ?_, ?_, hsplit, ?_⟩
  · intro L' h D' o' hD' a' ε' hε' i j
    obtain ⟨p'⟩ := nonempty_point hn.ne' hD'
    obtain ⟨e⟩ := nonempty_reduced_addEquiv p p' (fun i j =>
      (KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere ℤ h hD hD' hanti
        (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε') i j).map
        LinearEquiv.toAddEquiv) i (j + 1)
    obtain ⟨e₁⟩ := nonempty_reducedHomology_equiv o a ε p i j
    obtain ⟨e₂⟩ := nonempty_reducedHomology_equiv o' a' ε' p' i j
    exact ⟨e₁.toAddEquiv.trans (e.trans e₂.symm.toAddEquiv)⟩
  · intro q i j
    obtain ⟨e₁⟩ := nonempty_pointedHomology_equiv o a ε q i j
    obtain ⟨e₂⟩ := nonempty_reducedHomology_equiv o a ε p i j
    exact ⟨(e₁.trans e₂.symm).toAddEquiv⟩
  · intro D' o' hD' J
    have key := gradedEulerChar_eq_mul hsupp hsplit
    rw [KhovanovOdd.gradedEulerChar_homology o a ε
        (KhovanovOdd.differential_comp_differential hanti),
      KhovanovOdd.unnormalizedJones_eq_of_isDiagramOfSphere hD hD'] at key
    have hne : (T 1 + T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h0 => by
      simpa using congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h0
    rw [key]
    exact mul_right_inj' hne

end FurtherTheorems.ReducedOdd
