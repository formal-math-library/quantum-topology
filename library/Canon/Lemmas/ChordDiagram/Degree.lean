/-
The classes of chord diagrams and the homogeneous parts of the spaces of chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.ChordDiagram.Order

/-!
# Classes of diagrams in the graded pieces

The class of a chord diagram lies in the homogeneous part of its order; the homogeneous parts are
spanned by the classes of the finitely many diagrams of `ChordDiagram.OnCircles.ofOrder`; and a
diagram with an isolated chord has class zero in the space of unframed chord diagrams.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The class of a chord diagram lies in the part of the degree given by its order. -/
theorem Space.of_mem_degree (D : OnCircles k) : Space.of R D ∈ Space.degree R k D.order :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- The class of a chord diagram lies in the part of the degree given by its order. -/
theorem ReducedSpace.of_mem_degree (D : OnCircles k) :
    ReducedSpace.of R D ∈ ReducedSpace.degree R k D.order :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- The part of degree `n` of the space of chord diagrams is spanned by the classes of the finitely
many diagrams of order `n`. -/
theorem Space.degree_eq_span_ofOrder (n : ℕ) :
    Space.degree R k n = Submodule.span R (Space.of R '' ↑(OnCircles.ofOrder k n)) := by
  unfold Space.degree
  congr 2
  ext D
  simp [OnCircles.mem_ofOrder]

/-- The part of degree `n` of the space of unframed chord diagrams is spanned by the classes of
the finitely many diagrams of order `n`. -/
theorem ReducedSpace.degree_eq_span_ofOrder (n : ℕ) :
    ReducedSpace.degree R k n
      = Submodule.span R (ReducedSpace.of R '' ↑(OnCircles.ofOrder k n)) := by
  unfold ReducedSpace.degree
  congr 2
  ext D
  simp [OnCircles.mem_ofOrder]

/-- A chord diagram with an isolated chord has class zero in the space of unframed chord
diagrams. -/
theorem ReducedSpace.of_eq_zero_of_hasIsolatedChord {D : OnCircles k} (h : D.HasIsolatedChord) :
    ReducedSpace.of R D = 0 :=
  (Submodule.Quotient.mk_eq_zero (fourTerm R k ⊔ oneTerm R k)).mpr
    (Submodule.mem_sup_right (Submodule.subset_span ⟨D, h, rfl⟩))

end ChordDiagram

end
