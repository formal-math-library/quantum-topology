import Canon.Jacobi.SupportConnSum
import Canon.Lemmas.Jacobi.SupportConnSumLaws
import Canon.Lemmas.Jacobi.SupportDiagrams
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Tests for the connected sum of chord diagrams along distinguished components

In the connected sum of two chord diagrams the dashed graph is made of the two dashed graphs; the
univalent vertices of the first diagram on `C` are met along the new component, in their order,
and all other components keep their vertices. The bilinear map takes the classes of two diagrams
to the class of this diagram and is the only one that does; the class is the same when `C` is cut
open at another place and inserted at another place of `C'`. Two chords on circles give the two
chords side by side, on a circle and on an interval, where they are also the two nested chords. A
chord between two circles, joined to an interval, has one end on the remaining circle and one on
the interval; the empty diagram on a circle, joined to a chord between two components, gives
the chord back. The result depends on the distinguished component of the second support. The empty
diagram on a circle is a unit, the connected sum of diagrams on one circle is commutative,
degrees add up, and for diagrams on a skeleton the map is the connected sum of a closed Jacobi
diagram with a Jacobi diagram on a skeleton.
-/

namespace Jacobi

namespace SupportConnSumTest

open SupportSpace ListedDiagram SmallDiagram

/-! ### The connected sum of two chord diagrams -/

section diagram

variable {X X' : Type} [DecidableEq X'] (D : ListedDiagram X) (c : X) (D' : ListedDiagram X')
  (c' : X')

/-- Along the new component the univalent vertices that `D` has on `c` are met first, in their
order, and then those that `D'` has on `c'`. -/
theorem legs_connSumAlong_new :
    (D.connSumAlong c D' c').legs (Sum.inr c')
      = (D.legs c).map Sum.inl ++ (D'.legs c').map Sum.inr :=
  connSumAlong_legs_self D c D' c'

/-- The other components of the two supports keep their univalent vertices. -/
theorem legs_connSumAlong_other :
    (∀ (x : X) (hx : x ≠ c),
        (D.connSumAlong c D' c').legs (Sum.inl ⟨x, hx⟩) = (D.legs x).map Sum.inl) ∧
      ∀ y : X', y ≠ c' →
        (D.connSumAlong c D' c').legs (Sum.inr y) = (D'.legs y).map Sum.inr :=
  ⟨fun x hx => connSumAlong_legs_inl D c D' c' ⟨x, hx⟩,
    fun y hy => by rw [connSumAlong_legs_inr, if_neg hy, List.nil_append]⟩

/-- The edges of the connected sum are the edges of `D` and the edges of `D'`. -/
theorem pair_connSumAlong (x : HalfEdge D.V D.L) (y : HalfEdge D'.V D'.L) :
    (D.connSumAlong c D' c').graph.pair (Diagram.sumEquiv D.V D'.V D.L D'.L (Sum.inl x))
        = Diagram.sumEquiv D.V D'.V D.L D'.L (Sum.inl (D.graph.pair x)) ∧
      (D.connSumAlong c D' c').graph.pair (Diagram.sumEquiv D.V D'.V D.L D'.L (Sum.inr y))
        = Diagram.sumEquiv D.V D'.V D.L D'.L (Sum.inr (D'.graph.pair y)) :=
  ⟨connSumAlong_pair_inl D c D' c' x, connSumAlong_pair_inr D c D' c' y⟩

/-- The numbers of trivalent and of univalent vertices add up, and so do the degrees. -/
theorem card_connSumAlong :
    Fintype.card (D.connSumAlong c D' c').V = Fintype.card D.V + Fintype.card D'.V ∧
      Fintype.card (D.connSumAlong c D' c').L = Fintype.card D.L + Fintype.card D'.L ∧
      (D.connSumAlong c D' c').degree = D.degree + D'.degree :=
  ⟨Fintype.card_sum, Fintype.card_sum, degree_connSumAlong D c D' c'⟩

/-- With `c` cut open at another place, listed as `r`, and inserted between the univalent
vertices `l₁` and `l₂` of `c'`, the new component carries `l₁`, then `r`, then `l₂`. -/
theorem legs_setSite_connSumAlong [DecidableEq ({x : X // x ≠ c} ⊕ X')] {l₁ l₂ : List D'.L}
    (h : D'.legs c' = l₁ ++ l₂) {r : List D.L} (hr : (D.legs c).IsRotated r) :
    ((D.connSumAlong c D' c').setSite (Sum.inr c')
        (l₁.map Sum.inr ++ (r.map Sum.inl ++ l₂.map Sum.inr))).legs (Sum.inr c')
      = l₁.map Sum.inr ++ (r.map Sum.inl ++ l₂.map Sum.inr) := by
  refine setSite_legs_self _ ?_
  rw [connSumAlong_legs_self, h, List.map_append, ← List.append_assoc, ← List.append_assoc]
  refine List.Perm.append_right _ ?_
  exact List.perm_append_comm.trans (List.Perm.append_right _ (hr.perm.map _).symm)

end diagram

/-! ### The bilinear map -/

section laws

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {X X' : Type} [DecidableEq X']
  (closed' : X' → Bool) (c : X) (c' : X')

/-- The connected sum of the classes of two chord diagrams is the class of their connected
sum. -/
theorem connSumAlong_of_of_eq (D : ListedDiagram X) (D' : ListedDiagram X') :
    connSumAlong k closed' c c' (of k _ D) (of k closed' D')
      = of k _ (D.connSumAlong c D' c') :=
  connSumAlong_of_of k closed' c c' D D'

/-- The connected sum is the only bilinear map that takes the classes of two chord diagrams to
the class of their connected sum. -/
theorem connSumAlong_unique
    (f : SupportSpace k (fun _ : X => true) →ₗ[k] SupportSpace k closed' →ₗ[k]
      SupportSpace k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed'))
    (hf : ∀ (D : ListedDiagram X) (D' : ListedDiagram X'),
      f (of k _ D) (of k closed' D') = of k _ (D.connSumAlong c D' c')) :
    f = connSumAlong k closed' c c' :=
  hom_ext fun D => hom_ext fun D' => (hf D D').trans (connSumAlong_of_of k closed' c c' D D').symm

/-- The connected sum does not depend on the places of the two removed arcs: the component `c`
may be cut open at any place and inserted at any place of `c'`. -/
theorem connSumAlong_of_of_eq_insert [DecidableEq ({x : X // x ≠ c} ⊕ X')]
    (D : ListedDiagram X) (D' : ListedDiagram X') {l₁ l₂ : List D'.L}
    (h : D'.legs c' = l₁ ++ l₂) {r : List D.L} (hr : (D.legs c).IsRotated r) :
    connSumAlong k closed' c c' (of k _ D) (of k closed' D')
      = of k _ ((D.connSumAlong c D' c').setSite (Sum.inr c')
          (l₁.map Sum.inr ++ (r.map Sum.inl ++ l₂.map Sum.inr))) := by
  rw [connSumAlong_of_of]
  exact (of_connSumAlong_insert closed' c c' D D' h hr).symm

/-- The connected sum of two chord diagrams without trivalent vertices is not zero. -/
theorem connSumAlong_of_of_ne_zero_of_isEmpty [Nontrivial k] (D : ListedDiagram X)
    (D' : ListedDiagram X') (hD : IsEmpty D.V) (hD' : IsEmpty D'.V) :
    connSumAlong k closed' c c' (of k _ D) (of k closed' D') ≠ 0 :=
  connSumAlong_of_of_ne_zero k closed' c c' D D' hD hD'

/-- Degrees add under the connected sum. -/
theorem connSumAlong_mem_degreePart_add {i j : ℕ} {a : SupportSpace k (fun _ : X => true)}
    {b : SupportSpace k closed'} (ha : a ∈ degreePart k (fun _ : X => true) i)
    (hb : b ∈ degreePart k closed' j) :
    connSumAlong k closed' c c' a b ∈ degreePart k _ (i + j) :=
  connSumAlong_mem_degreePart k closed' c c' ha hb

/-- The empty diagram on a circle is a unit: the connected sum with it changes nothing. -/
theorem connSumAlong_empty_eq (b : SupportSpace k closed') :
    forgetUnit k closed' (connSumAlong k closed' () c' (of k _ (ListedDiagram.empty Unit)) b)
      = b :=
  forgetUnit_connSumAlong_empty k closed' c' b

/-- The connected sum of chord diagrams on one circle is commutative. -/
theorem connSumAlong_comm_eq (a b : SupportSpace k (fun _ : Unit => true)) :
    connSumAlong k (fun _ : Unit => true) () () a b
      = connSumAlong k (fun _ : Unit => true) () () b a :=
  connSumAlong_comm k a b

/-- For a closed Jacobi diagram and a Jacobi diagram on a skeleton, in which every component of
the graph has a univalent vertex, the connected sum along distinguished components is the
connected sum of Jacobi diagrams along the component `c'`. -/
theorem connSumAlong_ofTangle_eq
    (hs : skeletonKinds closed' c' = SiteKind.interval ∨
      skeletonKinds closed' c' = SiteKind.circle)
    (a : ClosedSpace k) (b : TangleSpace k (skeletonKinds closed')) :
    forgetUnit k closed' (connSumAlong k closed' () c' (ofClosedSpace k a) (ofTangle b))
      = ofTangle (TangleSpace.connSum k (skeletonKinds closed') c' hs a b) :=
  forgetUnit_connSumAlong_ofTangle k closed' c' hs a b

end laws

/-! ### Two chords -/

/-- The connected sum of two chords, as a diagram, is the diagram with two chords side by
side. -/
theorem iso_connSumAlong_strut_strut (closed' : Unit → Bool) :
    ListedDiagram.Iso closed' parallelChords.toSupport
      ((strut.toSupport.connSumAlong () strut.toSupport ()).comap
        (@Equiv.emptySum {x : Unit // x ≠ ()} Unit ⟨fun x => x.2 rfl⟩).symm) := by
  refine ⟨(Equiv.sumEmpty Empty Empty).symm, (finSumFinEquiv (m := 2) (n := 2)).symm, ?_,
    fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l | l
    · exact v.elim
    · exact v.elim
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
  · have h : ((strut.toSupport.connSumAlong () strut.toSupport ()).comap
          (@Equiv.emptySum {x : Unit // x ≠ ()} Unit ⟨fun x => x.2 rfl⟩).symm).legs s
        = (parallelChords.toSupport.legs s).map (finSumFinEquiv (m := 2) (n := 2)).symm := rfl
    rw [h]
    split_ifs
    · exact List.IsRotated.refl _
    · rfl

/-- The connected sum of two chords is the diagram with two chords side by side, on a circle
and also when a chord of the circle is inserted into an interval. -/
theorem connSumAlong_strut_strut (closed' : Unit → Bool) :
    forgetUnit ℚ closed' (connSumAlong ℚ closed' () () (of ℚ _ strut.toSupport)
        (of ℚ closed' strut.toSupport))
      = of ℚ closed' parallelChords.toSupport := by
  rw [connSumAlong_of_of, forgetUnit_of]
  exact of_iso (iso_connSumAlong_strut_strut closed')

/-- The chord of the circle, inserted between the two ends of the chord of the second diagram:
the diagram with two nested chords. -/
theorem iso_setSite_connSumAlong_strut_strut (closed' : Unit → Bool) :
    ListedDiagram.Iso closed' nestedChords.toSupport
      (((strut.toSupport.connSumAlong () strut.toSupport ()).setSite (Sum.inr ())
          ([(0 : Fin 2)].map Sum.inr
            ++ ([(0 : Fin 2), 1].map Sum.inl ++ [(1 : Fin 2)].map Sum.inr))).comap
        (@Equiv.emptySum {x : Unit // x ≠ ()} Unit ⟨fun x => x.2 rfl⟩).symm) := by
  have hlegs := legs_setSite_connSumAlong strut.toSupport () strut.toSupport ()
    (l₁ := [(0 : Fin 2)]) (l₂ := [(1 : Fin 2)]) rfl (List.IsRotated.refl _)
  refine ⟨(Equiv.sumEmpty Empty Empty).symm,
    ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap (1 : Fin 4) 2)).trans
      (finSumFinEquiv (m := 2) (n := 2)).symm, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l | l
    · exact v.elim
    · exact v.elim
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
  · cases s
    have h : (((strut.toSupport.connSumAlong () strut.toSupport ()).setSite (Sum.inr ())
          ([(0 : Fin 2)].map Sum.inr
            ++ ([(0 : Fin 2), 1].map Sum.inl ++ [(1 : Fin 2)].map Sum.inr))).comap
          (@Equiv.emptySum {x : Unit // x ≠ ()} Unit ⟨fun x => x.2 rfl⟩).symm).legs ()
        = (nestedChords.toSupport.legs ()).map
          (((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap (1 : Fin 4) 2)).trans
            (finSumFinEquiv (m := 2) (n := 2)).symm) := hlegs.trans rfl
    rw [h]
    split_ifs
    · exact List.IsRotated.refl _
    · rfl

/-- The removed arc of the second component may be anywhere: on an interval the diagram with two
nested chords, where the chord of the circle is inserted between the ends of the other chord,
has the class of the two chords side by side, though the two diagrams are not identified. -/
theorem of_nestedChords_eq_of_parallelChords (closed' : Unit → Bool) :
    of ℚ closed' nestedChords.toSupport = of ℚ closed' parallelChords.toSupport := by
  have h := connSumAlong_of_of_eq_insert ℚ closed' () () strut.toSupport strut.toSupport
    (l₁ := [(0 : Fin 2)]) (l₂ := [(1 : Fin 2)]) rfl (List.IsRotated.refl _)
  have h1 := congrArg (forgetUnit ℚ closed') h
  rw [connSumAlong_strut_strut, forgetUnit_of] at h1
  rw [h1]
  exact (of_iso (iso_setSite_connSumAlong_strut_strut closed')).symm

/-! ### Several components -/

/-- A chord between two circles, joined along one of them to an interval or a circle without
chords: the chord has one end on the remaining circle and one end on the new component, and
the class is counted with the sign `+1`. -/
theorem legCountIndicator_connSumAlong_chordBetween (closed' : Unit → Bool) (i : Fin 2) :
    legCountIndicator (Sum.elim (fun _ : {x : Bool // x ≠ false} => true) closed') (fun _ => 1)
      (connSumAlong ℚ closed' false () (of ℚ (fun _ : Bool => true) (chordBetween i))
        (of ℚ closed' (ListedDiagram.empty Unit))) = 1 := by
  rw [connSumAlong_of_of, legCountIndicator_of, if_pos]
  refine ⟨inferInstanceAs (IsEmpty (Empty ⊕ Empty)), ?_⟩
  rintro (⟨x, hx⟩ | y)
  · cases x
    · exact absurd rfl hx
    · rfl
  · rfl

/-- The empty diagram on a circle, joined to a chord between two components along either of
them, gives the chord back, with the sign `+1`. -/
theorem connSumAlong_empty_chordBetween (closed' : Bool → Bool) (c' : Bool) (i : Fin 2) :
    forgetUnit ℚ closed' (connSumAlong ℚ closed' () c' (of ℚ _ (ListedDiagram.empty Unit))
        (of ℚ closed' (chordBetween i)))
      = of ℚ closed' (chordBetween i) :=
  forgetUnit_connSumAlong_empty ℚ closed' c' _

/-- A chord on a circle, joined to a diagram on two components that has one chord on the second
component: along the first component the result has two univalent vertices on each component,
along the second it has none on the first component. -/
theorem legCountIndicator_connSumAlong_chordOn (closed' : Bool → Bool) :
    legCountIndicator (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) closed') (fun _ => 2)
        (connSumAlong ℚ closed' () false (of ℚ _ (manyChords 1))
          (of ℚ closed' (chordOn true))) = 1 ∧
      legCountIndicator (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) closed') (fun _ => 2)
        (connSumAlong ℚ closed' () true (of ℚ _ (manyChords 1))
          (of ℚ closed' (chordOn true))) = 0 := by
  constructor
  · rw [connSumAlong_of_of, legCountIndicator_of, if_pos]
    refine ⟨inferInstanceAs (IsEmpty (Empty ⊕ Empty)), ?_⟩
    rintro (⟨x, hx⟩ | y)
    · exact absurd rfl hx
    · cases y <;> rfl
  · rw [connSumAlong_of_of, legCountIndicator_of, if_neg]
    intro h
    exact absurd (h.2 (Sum.inr false)) (by decide)

/-- The connected sum depends on the distinguished component of the second support. -/
theorem connSumAlong_false_ne_true (closed' : Bool → Bool) :
    connSumAlong ℚ closed' () false ≠ connSumAlong ℚ closed' () true := by
  intro h
  have h1 := (legCountIndicator_connSumAlong_chordOn closed').1
  rw [h, (legCountIndicator_connSumAlong_chordOn closed').2] at h1
  exact zero_ne_one h1

end SupportConnSumTest

end Jacobi
