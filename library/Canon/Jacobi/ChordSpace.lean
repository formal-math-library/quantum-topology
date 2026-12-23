/-
Chord diagrams and open diagrams in the completed space of closed Jacobi diagrams.
-/
import Canon.Jacobi.Primitive
import Canon.Jacobi.SymmetrizationAt
import Canon.Jacobi.Algebra
import Canon.ChordDiagram.CompletedSpace
import Canon.RingTheory.GradedCompletion
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.ChordDiagram.Degree

/-!
# From chord diagrams to closed Jacobi diagrams, and completions

A chord diagram on a circle is a closed Jacobi diagram without trivalent vertices. On the spaces
this gives the linear map `λ` from chord diagrams modulo the four-term relations to closed
diagrams, and, term by term, a map of the graded completions, through which a series of chord
diagrams such as the framed Kontsevich integral of a knot is read as a series of closed Jacobi
diagrams. The symmetrization map from open to closed diagrams extends to the graded completions
in the same way.

## Main definitions

* `Jacobi.ofChordSpace k`: the linear map `λ` from the space of chord diagrams on a circle to the
  space of closed diagrams.
* `Jacobi.ofCompletedChordSpace k`: the map that `λ` induces on the graded completions.
* `Jacobi.completedSymmetrization k`: the map that the symmetrization `χ` induces on the graded
  completions.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

/-- The linear map `λ` from the space of chord diagrams on a circle, modulo the four-term
relations, to the space of closed Jacobi diagrams over `k`: the class of a chord diagram goes to
the class of the same diagram regarded as a closed diagram without trivalent vertices. It is the
map induced on the quotient by the linear map that sends a chord diagram `D` to the class of the
closed diagram `Jacobi.ofChordDiagram D`; this map sends the four-term relations to zero because
they follow from the STU relations.

See more: cdm-vassiliev-book p.135 -/
def ofChordSpace (k : Type*) [CommRing k] : ChordDiagram.Space k 1 →ₗ[k] ClosedSpace k :=
  (fourTerm k 1).liftQ
    (Finsupp.lift (ClosedSpace k) k (OnCircles 1) fun D => TangleSpace.of k _ (ofChordDiagram D))
    (fourTerm_le_ker_lift_ofChordDiagram k)

/-- The map `λ` respects the degree. -/
theorem ofChordSpace_mem_degreePart (k : Type*) [CommRing k] (d : ℕ) (x : ChordDiagram.Space k 1)
    (hx : x ∈ ChordDiagram.Space.degree k 1 d) :
    ofChordSpace k x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d := by
  have key : ∀ D : OnCircles 1, D.order = d →
      ofChordSpace k (ChordDiagram.Space.of k D)
        ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d := by
    intro D hD
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    change Finsupp.lift (ClosedSpace k) k (OnCircles 1)
      (fun D => TangleSpace.of k _ (ofChordDiagram D)) (Finsupp.single (OnCircles.mk w hw) 1) ∈ _
    rw [Finsupp.lift_apply,
      Finsupp.sum_single_index
        (zero_smul k (TangleSpace.of k _ (ofChordDiagram (OnCircles.mk w hw)))), one_smul,
      ofChordDiagram_eq_of_chordTangle, ← hD, OnCircles.order_mk, Fin.sum_univ_one]
    exact Submodule.subset_span ⟨_, by
      change (Fintype.card (Fin 0) + Fintype.card (Fin (w 0).length)) / 2 = _
      rw [Fintype.card_fin, Fintype.card_fin, Nat.zero_add], rfl⟩
  unfold ChordDiagram.Space.degree at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    exact key D hD
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- The map that `λ` induces from the graded completion of the space of chord diagrams on a
circle to the graded completion of the space of closed Jacobi diagrams: the map `λ` is applied to
every term of a formal sum of chord diagrams, and the result is the formal sum of closed diagrams
with these terms.

See more: cdm-vassiliev-book p.135
See more: cdm-vassiliev-book p.478 -/
def ofCompletedChordSpace (k : Type*) [CommRing k] [Invertible (2 : k)] :
    ChordDiagram.Space.Completed k 1 →ₗ[k]
      GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) where
  toFun x := ⟨PowerSeries.mk fun d => ofChordSpace k (x d : ChordDiagram.Space k 1), fun d => by
    rw [PowerSeries.coeff_mk]
    exact ofChordSpace_mem_degreePart k d _ (x d).2⟩
  map_add' x y := Subtype.ext <| PowerSeries.ext fun d => by
    rw [Subalgebra.coe_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    exact map_add (ofChordSpace k) (x d : ChordDiagram.Space k 1) (y d : ChordDiagram.Space k 1)
  map_smul' r x := Subtype.ext <| PowerSeries.ext fun d => by
    rw [Subalgebra.coe_smul, PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact map_smul (ofChordSpace k) r (x d : ChordDiagram.Space k 1)

/-- The symmetrization map `χ` on the graded completions, from the completed algebra of open
Jacobi diagrams to the completed algebra of closed Jacobi diagrams over a field `k` of
characteristic zero: the symmetrization map, which sends an open diagram to the average of the
closed diagrams obtained by placing its legs on the circle in all possible orders, is applied to
every term of a formal sum.

See more: cdm-vassiliev-book p.145
See more: cdm-vassiliev-book p.337
See more: cdm-vassiliev-book p.478
Convention: the map `χ : B → C` of the book is extended to the graded completions by applying it to every term of a series, as the book needs it for `χ⁻¹` of the Kontsevich integral; the legs lie on an oriented circle, where Bar-Natan, Lê and Thurston take an oriented interval. -/
def completedSymmetrization (k : Type*) [Field k] [CharZero k] :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) :=
  GradedCompletion.mapL
    (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht))
    (fun d x hx => symmetrizationAt_mem_degreePart_of_mem _ _ d x hx)

end Jacobi

end
