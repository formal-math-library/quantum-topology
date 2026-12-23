import Canon.Jacobi.LineSpace
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Tests of the space of linear Jacobi diagrams

The classes of the linear diagrams span `𝒜ˡ`, and a linear map out of it is fixed by its values
on them. Identified linear diagrams have the same class, AS, IHX and STU hold, and the linear
diagram with one chord is not zero. Two nested chords and two chords side by side are different
linear diagrams; where `2` is invertible they are equal in `𝒜ˡ`, as are any two linear diagrams
that differ by moving the first legs to the end of the line, while two crossing chords give
another class. Putting linear diagrams one after the other is a commutative product, and over a
field of characteristic zero closing the line is a bijection from `𝒜ˡ` to the space of closed
diagrams (Bar-Natan's Lemma 3.1).
-/

namespace Jacobi

namespace LineSpaceSanity

open TangleDiagram TangleSpace SmallDiagram

section ring

variable (k : Type*) [CommRing k]

/-- Every element of `𝒜ˡ` is the class of a formal combination of linear diagrams. -/
theorem mk_surjective : Function.Surjective (LineSpace.mk k) :=
  TangleSpace.mk_surjective

/-- The classes of the linear diagrams span `𝒜ˡ`. -/
theorem span_range_mk_single :
    Submodule.span k (Set.range fun D : TangleDiagram Unit => LineSpace.mk k (Finsupp.single D 1))
      = ⊤ :=
  span_range_of

/-- A linear map out of `𝒜ˡ` is fixed by its values on the linear diagrams. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module k M] (f g : LineSpace k →ₗ[k] M)
    (h : ∀ D : TangleDiagram Unit,
      f (LineSpace.mk k (Finsupp.single D 1)) = g (LineSpace.mk k (Finsupp.single D 1))) :
    f = g :=
  TangleSpace.hom_ext h

/-- The linear diagram with one chord is not zero in `𝒜ˡ`. -/
theorem mk_single_strut_ne_zero [Nontrivial k] : LineSpace.mk k (Finsupp.single strut 1) ≠ 0 :=
  of_ne_zero_of_card_eq_zero k _ strut rfl

/-- Linear diagrams that are identified, by a renaming of vertices and legs that keeps the order
of the legs on the line, have the same class. -/
theorem mk_single_eq_of_iso {D E : TangleDiagram Unit}
    (h : Iso (fun _ : Unit => SiteKind.interval) D E) :
    LineSpace.mk k (Finsupp.single E 1) = LineSpace.mk k (Finsupp.single D 1) :=
  of_iso h

/-- STU: for two legs `p`, `q` that follow each other on the line, the diagram in which they are
merged into a trivalent vertex is the diagram minus the diagram with `p` and `q` exchanged. -/
theorem mk_single_fuse (D : TangleDiagram Unit) {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    LineSpace.mk k (Finsupp.single (D.fuse p q hpq) 1)
      = LineSpace.mk k (Finsupp.single D 1)
        - LineSpace.mk k (Finsupp.single (D.permLegs (Equiv.swap p q)) 1) :=
  of_stu D hpq (Or.inl rfl) hl

/-- AS: reversing the cyclic order at a trivalent vertex changes the sign. -/
theorem mk_single_swapSlots (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    LineSpace.mk k (Finsupp.single (D.swapSlots v i j) 1)
      = -LineSpace.mk k (Finsupp.single D 1) :=
  of_swapSlots D v hij

/-- IHX at an edge joining two trivalent vertices. -/
theorem mk_single_ihx (D : TangleDiagram Unit) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    LineSpace.mk k (Finsupp.single D 1)
      = LineSpace.mk k (Finsupp.single (D.ihxSwap v w 1 hD (by decide)) 1)
        + LineSpace.mk k (Finsupp.single (D.ihxSwap v w 2 hD (by decide)) 1) :=
  of_ihx D hD hvw

/-- Two crossing chords and two chords side by side have different classes in `𝒜ˡ`. -/
theorem mk_single_crossedChords_ne [CharZero k] :
    LineSpace.mk k (Finsupp.single crossedChords 1)
      ≠ LineSpace.mk k (Finsupp.single parallelChords 1) :=
  of_line_crossedChords_ne k

/-- Closing the line takes the class of a linear diagram to the class of the same diagram on the
circle. -/
theorem lineClosure_mk_single (D : TangleDiagram Unit) :
    lineClosure k (LineSpace.mk k (Finsupp.single D 1)) = ClosedSpace.mk k (Finsupp.single D 1) :=
  lineClosure_of k D

/-- The product of the classes of two linear diagrams is the class of the diagram in which the
legs of the first are followed on the line by the legs of the second. -/
theorem mk_single_mul_mk_single (D E : TangleDiagram Unit) :
    LineSpace.mk k (Finsupp.single D 1) * LineSpace.mk k (Finsupp.single E 1)
      = LineSpace.mk k (Finsupp.single (D.stack E) 1) :=
  stack_of_of k _ _ D E

end ring

section two

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- In `𝒜ˡ` the class of a linear diagram does not change when its first `n` legs are moved to
the end of the line. -/
theorem mk_single_setLegs_rotate (F : TangleDiagram Unit) (n : ℕ) :
    LineSpace.mk k (Finsupp.single (F.setLegs () ((F.legs ()).rotate n)) 1)
      = LineSpace.mk k (Finsupp.single F 1) :=
  (of_setLegs_rotate_line k F (List.Perm.refl _) n).trans
    (congrArg (of k (fun _ : Unit => SiteKind.interval)) (setLegs_self F ()))

/-- Two chords side by side and two nested chords are not identified as linear diagrams, yet they
have the same class in `𝒜ˡ`. -/
theorem mk_single_nestedChords :
    ¬ Iso (fun _ : Unit => SiteKind.interval) parallelChords nestedChords ∧
      LineSpace.mk k (Finsupp.single nestedChords 1)
        = LineSpace.mk k (Finsupp.single parallelChords 1) :=
  ⟨not_iso_line_parallelChords_nestedChords, of_line_nestedChords k⟩

/-- Putting linear diagrams one after the other is commutative in `𝒜ˡ`. -/
theorem mul_comm (x y : LineSpace k) : x * y = y * x :=
  line_mul_comm k x y

end two

/-- Over a field of characteristic zero, the setting of the source, closing the line is a
bijection from `𝒜ˡ` to the space of closed diagrams (Bar-Natan's Lemma 3.1). -/
theorem lineClosure_bijective (k : Type*) [Field k] [CharZero k] :
    Function.Bijective (lineClosure k : LineSpace k → ClosedSpace k) :=
  haveI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  _root_.Jacobi.lineClosure_bijective k

end LineSpaceSanity

end Jacobi
