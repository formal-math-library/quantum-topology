import Canon.Jacobi.MixedSpace
import Canon.Jacobi.LinkRelation.Sanity
import Canon.Lemmas.Jacobi.MixedSites

/-!
# Tests for the spaces of mixed Jacobi diagrams

* The relations of the space: antisymmetry and IHX at the trivalent vertices, STU for two
  neighbouring legs on a component of the skeleton, the link relations of every label. The legs
  on a circle may be rotated, the legs of one label reordered at will.
* Without labels the space is the space of closed diagrams on the skeleton,
  `C(x_1, …, x_n | ∅) = C(X)`: the passage from the diagrams on the skeleton is a bijection; on
  one circle the circle with one chord is not zero.
* A component with boundary is not a circle: on three intervals two chords stacked in the two
  orders have different classes, on three circles they have one class.
* Without skeleton and with one label the space is the space of open diagrams, `C(∅ | y) = B`:
  the link relations of the label already hold there. Two struts give one class whatever the
  order of their four legs, while on a circle the two chord diagrams differ.
* Without skeleton and with two labels, the wheel with two spokes and one leg of each label is
  zero by a link relation, while it is not zero among the diagrams with two plain colours.
* Diagrams with legs on the skeleton and labelled legs: the chord that joins an interval to a
  labelled leg is not zero; the tripod with one leg on the interval and two legs of one label is
  zero, by antisymmetry, the two labelled legs being interchangeable.
-/

noncomputable section

namespace Jacobi

namespace MixedSpaceSanity

open TangleSpace TangleDiagram

section general

variable {k : Type*} [CommRing k] {X : Type} (closed : X → Bool) (Y : Type)

/-- The space is spanned by the classes of the mixed diagrams. -/
theorem span_range_of :
    Submodule.span k (Set.range (of k (mixedKinds closed Y))) =
      (⊤ : Submodule k (MixedSpace k closed Y)) := by
  refine eq_top_iff.mpr fun x hx => ?_
  clear hx
  induction x using induction_on with
  | h0 => exact Submodule.zero_mem _
  | hof D => exact Submodule.subset_span ⟨D, rfl⟩
  | hadd x y hx hy => exact Submodule.add_mem _ hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ r hx

/-- Antisymmetry: exchanging two half-edges at a trivalent vertex changes the sign. -/
theorem of_swapSlots_mixed (D : TangleDiagram (X ⊕ Y)) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    @Eq (MixedSpace k closed Y) (of k _ (D.swapSlots v i j)) (- of k _ D) :=
  of_swapSlots D v hij

/-- IHX, for an edge that joins the first half-edges of two trivalent vertices. -/
theorem of_ihx_mixed (D : TangleDiagram (X ⊕ Y)) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    @Eq (MixedSpace k closed Y) (of k _ D)
      (of k _ (D.ihxSwap v w 1 hD (by decide)) + of k _ (D.ihxSwap v w 2 hD (by decide))) :=
  of_ihx D hD hvw

/-- STU, for two legs that follow each other on a component of the skeleton, an interval or a
circle: the diagram in which they are merged at a new trivalent vertex is the difference of the
diagram and the diagram with the two legs exchanged. -/
theorem of_fuse_mixed (D : TangleDiagram (X ⊕ Y)) (x : X) {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs (Sum.inl x) = l₁ ++ p :: q :: l₂) :
    @Eq (MixedSpace k closed Y) (of k _ (D.fuse p q hpq))
      (of k _ D - of k _ (D.permLegs (Equiv.swap p q))) := by
  refine of_stu D hpq ?_ hl
  change cond (closed x) SiteKind.circle SiteKind.interval = SiteKind.interval ∨
    cond (closed x) SiteKind.circle SiteKind.interval = SiteKind.circle
  cases closed x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The link relations of every label hold in the space. -/
theorem mk_linkRelation_mixed (D : TangleDiagram (X ⊕ Y)) (y : Y)
    (ℓ : {l : D.L // l ∈ D.legs (Sum.inr y)}) :
    @Eq (MixedSpace k closed Y)
      (Finsupp.linearCombination k
        (Quot.lift (of k _) fun _ _ h => by
          obtain ⟨f, g, r, hp, hl⟩ := h
          exact (of_eq_of_turnMap f g r hp hl).symm)
        (D.linkRelation k closed y ℓ)) 0 :=
  LinkRelationSanity.mk_linkRelation _ _ _ D rfl ℓ

/-- On a circle of the skeleton only the cyclic order of the legs matters. -/
theorem of_setLegs_isRotated_mixed [DecidableEq X] [DecidableEq Y] (D : TangleDiagram (X ⊕ Y))
    {x : X} (hx : closed x = true) {l : List D.L} (hl : l.Perm (D.legs (Sum.inl x)))
    (hr : l.IsRotated (D.legs (Sum.inl x))) :
    @Eq (MixedSpace k closed Y) (of k _ (D.setLegs (Sum.inl x) l)) (of k _ D) := by
  have hkind : mixedKinds closed Y (Sum.inl x) = SiteKind.circle := by
    change cond (closed x) SiteKind.circle SiteKind.interval = SiteKind.circle
    rw [hx]
    rfl
  exact of_iso (Iso.setLegs_of_isRotated D hkind hl hr)

end general

section examples

open SmallDiagram

/-- Without labels the space is the space of closed diagrams: for a skeleton of one circle, the
passage from the diagrams on the circle to the mixed diagrams is a bijection. -/
theorem embedSites_closed_bijective (k : Type*) [CommRing k] :
    @Function.Bijective (ClosedSpace k) (MixedSpace k (fun _ : Unit => true) Empty)
      (embedSites k (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
        fun _ => rfl) :=
  embedSites_bijective k _ _ _ _ fun s => by
    rcases s with x | y
    · exact ⟨x, rfl⟩
    · exact y.elim

/-- `C(x_1, …, x_n | ∅) = C(X)`: without labels the space is the space of closed diagrams on
the skeleton, whatever its components. The passage from the diagrams on the skeleton, with the
legs ordered on the intervals and cyclically ordered on the circles, to the mixed diagrams is a
bijection. -/
theorem embedSites_skeleton_bijective (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) :
    @Function.Bijective
      (TangleSpace k fun x => cond (closed x) SiteKind.circle SiteKind.interval)
      (MixedSpace k closed Empty)
      (embedSites k (fun x => cond (closed x) SiteKind.circle SiteKind.interval)
        (mixedKinds closed Empty) (isPartialInv_inl X Empty) fun _ => rfl) :=
  embedSites_bijective k _ _ _ _ fun s => by
    rcases s with x | y
    · exact ⟨x, rfl⟩
    · exact y.elim

/-- The legs on a component with boundary are ordered: on three intervals, the chord
`x₀ — x₁` followed by the chord `x₁ — x₂` and the same two chords in the other order have
different classes, whatever the labels. -/
theorem of_stack_chord_ne_of_interval (k : Type) [CommRing k] [Nontrivial k] (Y : Type) :
    @Ne (MixedSpace k (fun _ : Fin 3 => false) Y)
      (of k _ (((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)).embedSites
        (isPartialInv_inl (Fin 3) Y)))
      (of k _ (((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)).embedSites
        (isPartialInv_inl (Fin 3) Y))) := by
  intro h
  rw [← embedSites_of k (fun _ : Fin 3 => SiteKind.interval) _ (isPartialInv_inl (Fin 3) Y)
      (fun _ => rfl),
    ← embedSites_of k (fun _ : Fin 3 => SiteKind.interval) _ (isPartialInv_inl (Fin 3) Y)
      (fun _ => rfl)] at h
  exact of_stack_chord01_chord12_ne k (embedSites_injective k _ _ _ _ h)

/-- On closed components only the cyclic order of the legs counts: on three circles the same
two diagrams have one class. -/
theorem of_stack_chord_eq_of_circle (k : Type) [CommRing k] (Y : Type) :
    @Eq (MixedSpace k (fun _ : Fin 3 => true) Y)
      (of k _ (((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)).embedSites
        (isPartialInv_inl (Fin 3) Y)))
      (of k _ (((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)).embedSites
        (isPartialInv_inl (Fin 3) Y))) :=
  (of_iso (iso_stack_chord_circle.embedSites (isPartialInv_inl (Fin 3) Y) fun _ => rfl)).symm

/-- The circle with one chord is not zero among the mixed diagrams on one circle. -/
theorem of_strut_ne_zero :
    @Ne (MixedSpace ℚ (fun _ : Unit => true) Empty)
      (of ℚ _ (strut.embedSites (isPartialInv_inl Unit Empty))) 0 :=
  of_ne_zero_of_card_eq_zero ℚ _ _ rfl

/-- The passage from the open diagrams to the mixed diagrams without skeleton and with one
label: the legs of an open diagram get the label, and the link relations of the label are
imposed. -/
def ofOpen (k : Type*) [CommRing k] :
    OpenSpace k →ₗ[k] MixedSpace k (fun _ : Empty => false) Unit :=
  (embedSites k (fun _ : Unit => SiteKind.circledAsterisk)
      (mixedKinds (fun _ : Empty => false) Unit) (isPartialInv_inr Empty Unit) fun _ => rfl).comp
    (toLinked (fun _ : Unit => SiteKind.asterisk) (fun _ : Unit => SiteKind.circledAsterisk)
      fun _ => Or.inr ⟨rfl, rfl⟩)

/-- The passage from the open diagrams sends the class of a diagram to the class of the same
diagram with its legs labelled. -/
theorem ofOpen_of (k : Type*) [CommRing k] (D : TangleDiagram Unit) :
    ofOpen k (of k _ D) = of k _ (D.embedSites (isPartialInv_inr Empty Unit)) := by
  rw [ofOpen, LinearMap.comp_apply, toLinked_of]
  exact embedSites_of k _ _ _ _ D

/-- `C(∅ | y) = B`: without skeleton and with one label the space is the space of open
diagrams. The link relations of the label cost nothing, since among the open diagrams the
diagrams in which a leg is merged into each of the other legs already add up to zero. -/
theorem ofOpen_bijective (k : Type*) [CommRing k] [Invertible (2 : k)] :
    Function.Bijective (ofOpen k) :=
  (embedSites_bijective k (fun _ : Unit => SiteKind.circledAsterisk)
    (mixedKinds (fun _ : Empty => false) Unit) (fun _ => rfl) (isPartialInv_inr Empty Unit)
    fun s => by
      rcases s with x | y
      · exact x.elim
      · exact ⟨y, rfl⟩).comp (toLinked_open_bijective k)

/-- Two struts with their legs in the order of two chords side by side and of two crossing
chords are identified as diagrams with free legs of one colour: the bijection of the legs that
exchanges the two middle ones carries the first to the second. -/
theorem iso_parallelChords_crossedChords :
    Iso (fun _ : Unit => SiteKind.circledAsterisk) parallelChords crossedChords := by
  refine ⟨Equiv.refl _, Equiv.swap (1 : Fin 4) (2 : Fin 4), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · change List.Perm [(0 : Fin 4), 1, 2, 3]
      ([(0 : Fin 4), 1, 2, 3].map (Equiv.swap (1 : Fin 4) (2 : Fin 4)))
    decide

/-- The legs of one label are not ordered: without skeleton and with one label, two struts give
the same class whether their four legs are listed as two chords side by side or as two crossing
chords. -/
theorem of_parallelChords_eq_of_crossedChords :
    @Eq (MixedSpace ℚ (fun _ : Empty => false) Unit)
      (of ℚ _ (parallelChords.embedSites (isPartialInv_inr Empty Unit)))
      (of ℚ _ (crossedChords.embedSites (isPartialInv_inr Empty Unit))) :=
  (of_iso (iso_parallelChords_crossedChords.embedSites (isPartialInv_inr Empty Unit)
    fun _ => rfl)).symm

/-- On a circle of the skeleton the two chord diagrams differ: a label is not a component of
the skeleton. -/
theorem of_parallelChords_ne_of_crossedChords :
    @Ne (MixedSpace ℚ (fun _ : Unit => true) Empty)
      (of ℚ _ (parallelChords.embedSites (isPartialInv_inl Unit Empty)))
      (of ℚ _ (crossedChords.embedSites (isPartialInv_inl Unit Empty))) := by
  intro h
  rw [← embedSites_of ℚ (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
      (fun _ => rfl) parallelChords,
    ← embedSites_of ℚ (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
      (fun _ => rfl) crossedChords] at h
  exact of_parallelChords_sub_of_crossedChords_ne_zero ℚ
    (sub_eq_zero.mpr (embedSites_injective ℚ _ _ _ _ h))

/-- Without skeleton and with two labels, the wheel with two spokes and one leg of each label
is zero: it is a link relation. -/
theorem of_mixedWheel_eq_zero :
    @Eq (MixedSpace ℚ (fun _ : Empty => false) (Fin 2))
      (of ℚ _ (GlueSanity.mixedWheel.embedSites (isPartialInv_inr Empty (Fin 2)))) 0 := by
  rw [← embedSites_of ℚ WheelingSanity.link2 _ (isPartialInv_inr Empty (Fin 2))
    (fun t => by fin_cases t <;> rfl) GlueSanity.mixedWheel, WheelingSanity.of_mixedWheel_eq_zero,
    map_zero]

/-- The same wheel is not zero among the diagrams with two plain colours and no link
relations: the link relations of the labels are part of the space. -/
theorem of_mixedWheel_ne_zero_plain :
    of ℚ (Sum.elim (fun _ : Empty => SiteKind.interval) fun _ : Fin 2 => SiteKind.asterisk)
      (GlueSanity.mixedWheel.embedSites (isPartialInv_inr Empty (Fin 2))) ≠ 0 := by
  intro h
  rw [← embedSites_of ℚ (fun _ : Fin 2 => SiteKind.asterisk) _ (isPartialInv_inr Empty (Fin 2))
    (fun _ => rfl) GlueSanity.mixedWheel] at h
  exact LinkRelationSanity.of_mixedWheel_ne_zero
    (embedSites_injective ℚ _ _ _ _ (h.trans (map_zero _).symm))

/-- A mixed diagram with a leg on the skeleton and a labelled leg: the chord that joins the
interval of the skeleton to a leg with the label is not zero. -/
theorem of_strandChord_mixed_ne_zero :
    @Ne (MixedSpace ℚ (fun _ : Unit => false) Unit)
      (of ℚ _ (strandChord (Sum.inl ()) (Sum.inr ()))) 0 :=
  of_ne_zero_of_card_eq_zero ℚ _ _ rfl

/-- The tripod with one leg on the interval of the skeleton and two labelled legs, with the
half-edges towards the two labelled legs exchanged, is the same mixed diagram: the legs of one
label are not ordered. -/
theorem iso_swapSlots_strandTripod_mixed :
    Iso (mixedKinds (fun _ : Unit => false) Unit)
      ((strandTripod (Sum.inl () : Unit ⊕ Unit) (Sum.inr ()) (Sum.inr ())).swapSlots () 1 2)
      (strandTripod (Sum.inl ()) (Sum.inr ()) (Sum.inr ())) := by
  refine ⟨Equiv.refl _, Equiv.swap (1 : Fin 3) (2 : Fin 3), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · rcases s with x | y
    · rfl
    · change List.Perm [(1 : Fin 3), 2] ([(1 : Fin 3), 2].map (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
      decide

/-- A mixed diagram that vanishes: the tripod with one leg on the interval of the skeleton and
two legs with the same label is zero, by antisymmetry at its vertex, the two labelled legs
being interchangeable. -/
theorem of_strandTripod_mixed_eq_zero :
    @Eq (MixedSpace ℚ (fun _ : Unit => false) Unit)
      (of ℚ _ (strandTripod (Sum.inl ()) (Sum.inr ()) (Sum.inr ()))) 0 := by
  have h := of_swapSlots (k := ℚ) (κ := mixedKinds (fun _ : Unit => false) Unit)
    (strandTripod (Sum.inl () : Unit ⊕ Unit) (Sum.inr ()) (Sum.inr ())) ()
    (by decide : (1 : Fin 3) ≠ 2)
  rw [← of_iso iso_swapSlots_strandTripod_mixed] at h
  have h2 : (2 : ℚ) • of ℚ (mixedKinds (fun _ : Unit => false) Unit)
      (strandTripod (Sum.inl ()) (Sum.inr ()) (Sum.inr ())) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end examples

end MixedSpaceSanity

end Jacobi

end
