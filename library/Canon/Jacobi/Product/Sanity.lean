import Canon.Jacobi.Product
import Canon.Jacobi.SymmetrizationAt.Sanity
import Canon.Jacobi.TangleSpace.Sanity
import Canon.Jacobi.UnionAt.Sanity
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.UnionAt
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.Wheeling.Closing
import Canon.Lemmas.Links2.JacobiDiagram.CutCircle
import Mathlib.Algebra.CharP.Invertible

/-!
# Tests for the products on the spaces of Jacobi diagrams

The disjoint union and the connected sum take the classes of two diagrams to the class of their
product, and they are the only bilinear maps that do; the empty diagram is a unit; on the spaces
of open and of closed diagrams they are commutative and associative; degrees add up. The connected
sum along an interval or a circle does not depend on the place where the Wilson loop of the closed
diagram is cut, nor on the place of the component where it is inserted. The product of two struts
is the chord diagram with two chords side by side, which is not zero, also when a chord of the
circle is inserted into an interval; among open diagrams it is also the diagram with two crossing
chords, and on the Wilson loop it is not. A chord inserted into one of two strands without legs
is not zero, is not the diagram without chords, and depends on the strand; the actions of two
closed diagrams along one component commute. The symmetrization map does not carry the disjoint
union of two struts to the connected sum of their images. A strut added at one of two colours is
not zero, is not the diagram without legs, and depends on the colour. The actions at a free colour
and along a component of the skeleton commute; with a circle and a free colour, the strut added
at the colour to the chord on the circle is not zero and is not a second chord on the circle.

Closing an interval is an isomorphism from the algebra of diagrams on an interval to that of closed
diagrams; through it the action along an interval is the one of the diagrams on an interval, and on
a single interval it is their product.
-/

namespace Jacobi

namespace ProductTest

open SmallDiagram TangleDiagram TangleSpace Diagram

section laws

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) (s : S)

/-! ### The disjoint union -/

/-- The disjoint union of the classes of two diagrams is the class of their product. -/
theorem union_of_of_eq (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (D : TangleDiagram Unit) (E : TangleDiagram S) :
    union k κ s hs (of k (fun _ : Unit => SiteKind.asterisk) D) (of k κ E) = of k κ (unionAt s D E) :=
  union_of_of k κ s hs D E

/-- The disjoint union is the only bilinear map that takes the classes of two diagrams to the
class of their product. -/
theorem union_unique (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (f : OpenSpace k →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ)
    (hf : ∀ (D : TangleDiagram Unit) (E : TangleDiagram S),
      f (of k (fun _ : Unit => SiteKind.asterisk) D) (of k κ E) = of k κ (unionAt s D E)) :
    f = union k κ s hs :=
  hom_ext fun D => hom_ext fun E => (hf D E).trans (union_of_of k κ s hs D E).symm

/-- The empty diagram acts trivially. -/
theorem union_empty_eq (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (x : TangleSpace k κ) : union k κ s hs (of k (fun _ : Unit => SiteKind.asterisk) (empty Unit)) x = x :=
  union_empty_left k κ s hs x

/-- Acting by a disjoint union of two open diagrams is acting by one after the other. -/
theorem union_union_eq (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (a b : OpenSpace k) (x : TangleSpace k κ) :
    union k κ s hs (union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) a b) x
      = union k κ s hs a (union k κ s hs b x) :=
  union_union k κ s hs a b x

/-- The disjoint union of open diagrams is commutative. -/
theorem union_comm_eq (a b : OpenSpace k) :
    union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) a b
      = union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) b a :=
  union_comm k a b

/-- Degrees add under the disjoint union. -/
theorem union_mem_degreePart_add
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) {i j : ℕ} {a : OpenSpace k}
    {x : TangleSpace k κ} (ha : a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) i)
    (hx : x ∈ degreePart k κ j) : union k κ s hs a x ∈ degreePart k κ (i + j) :=
  union_mem_degreePart k κ s hs ha hx

/-! ### The connected sum -/

/-- The connected sum of the classes of two diagrams is the class of their product. -/
theorem connSum_of_of_eq (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram Unit) (E : TangleDiagram S) :
    connSum k κ s hs (of k (fun _ : Unit => SiteKind.circle) D) (of k κ E)
      = of k κ (unionAt s D E) :=
  connSum_of_of k κ s hs D E

/-- The connected sum is the only bilinear map that takes the classes of two diagrams to the
class of their product. -/
theorem connSum_unique (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (f : ClosedSpace k →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ)
    (hf : ∀ (D : TangleDiagram Unit) (E : TangleDiagram S),
      f (of k (fun _ : Unit => SiteKind.circle) D) (of k κ E) = of k κ (unionAt s D E)) :
    f = connSum k κ s hs :=
  hom_ext fun D => hom_ext fun E => (hf D E).trans (connSum_of_of k κ s hs D E).symm

/-- The connected sum does not depend on the place where the Wilson loop of the closed diagram is
cut, nor, on a circle, on the place where that circle is cut: the product of diagrams identified
with the given ones, in particular of the diagrams whose legs on a circle are listed from
another starting point, has the same class. -/
theorem connSum_of_of_eq_of_iso (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    {D D' : TangleDiagram Unit} (hD : Iso (fun _ : Unit => SiteKind.circle) D D')
    {E E' : TangleDiagram S} (hE : Iso κ E E') :
    connSum k κ s hs (of k (fun _ : Unit => SiteKind.circle) D) (of k κ E)
      = of k κ (unionAt s D' E') := by
  rw [← of_iso hD, ← of_iso hE, connSum_of_of]

/-- The closed diagram may be inserted at any place of the component `s`, an interval or a
circle: if the legs of `E` on `s` are the list `l₁` followed by the list `l₂`, then the connected
sum is the class of the diagram in which the legs of `D` stand between `l₁` and `l₂`. -/
theorem connSum_of_of_eq_of_legs_eq (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram Unit) (E : TangleDiagram S) {l₁ l₂ : List E.L} (h : E.legs s = l₁ ++ l₂) :
    connSum k κ s hs (of k (fun _ : Unit => SiteKind.circle) D) (of k κ E)
      = of k κ ((unionAt s D E).setLegs s
          (l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr))) := by
  rw [connSum_of_of, UnionAtTest.of_unionAt_setLegs_eq k hs D E l₁ l₂ h]

/-- The empty diagram acts trivially. -/
theorem connSum_empty_eq (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (x : TangleSpace k κ) :
    connSum k κ s hs (of k (fun _ : Unit => SiteKind.circle) (empty Unit)) x = x :=
  connSum_empty_left k κ s hs x

/-- Acting by a connected sum of two closed diagrams is acting by one after the other. -/
theorem connSum_connSum_eq (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (a b : ClosedSpace k) (x : TangleSpace k κ) :
    connSum k κ s hs (connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a b) x
      = connSum k κ s hs a (connSum k κ s hs b x) :=
  connSum_connSum k κ s hs a b x

/-- The connected sum of closed diagrams is commutative. -/
theorem connSum_comm_eq (a b : ClosedSpace k) :
    connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a b
      = connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) b a :=
  connSum_comm k a b

/-- The actions of two closed diagrams along one component commute. -/
theorem connSum_connSum_comm (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (a b : ClosedSpace k) (x : TangleSpace k κ) :
    connSum k κ s hs a (connSum k κ s hs b x) = connSum k κ s hs b (connSum k κ s hs a x) := by
  rw [← connSum_connSum, ← connSum_connSum, connSum_comm]

/-- Degrees add under the connected sum. -/
theorem connSum_mem_degreePart_add (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    {i j : ℕ} {a : ClosedSpace k} {x : TangleSpace k κ}
    (ha : a ∈ degreePart k (fun _ : Unit => SiteKind.circle) i)
    (hx : x ∈ degreePart k κ j) : connSum k κ s hs a x ∈ degreePart k κ (i + j) :=
  connSum_mem_degreePart k κ s hs ha hx

end laws

/-! ### Diagrams on an interval -/

section interval

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- Closing an interval: the map from the diagrams on an interval to the closed diagrams that sends
the class of each diagram to the class of the same diagram on the Wilson loop. -/
noncomputable abbrev closing :
    TangleSpace k (fun _ : Unit => SiteKind.interval) →ₗ[k] ClosedSpace k :=
  closeIntervalAt k () _ _ rfl rfl fun t ht => absurd (Subsingleton.elim t ()) ht

/-- Diagrams on an interval are the same as closed diagrams: closing is bijective. -/
theorem bijective_closing : Function.Bijective (closing k) := by
  have hu : ∀ t : Unit, t ≠ () → False := fun t ht => ht (Subsingleton.elim t ())
  let g : ClosedSpace k →ₗ[k] TangleSpace k (fun _ : Unit => SiteKind.interval) :=
    Published2.JacobiDiagram.cutCircle (x := ()) rfl rfl (fun t ht => (hu t ht).elim)
      fun t ht => (hu t ht).elim
  have h1 : g ∘ₗ closing k = LinearMap.id := hom_ext fun D => by
    rw [LinearMap.comp_apply, closeIntervalAt_of, Published2.JacobiDiagram.cutCircle_of,
      LinearMap.id_apply]
  have h2 : closing k ∘ₗ g = LinearMap.id := hom_ext fun D => by
    rw [LinearMap.comp_apply, Published2.JacobiDiagram.cutCircle_of, closeIntervalAt_of,
      LinearMap.id_apply]
  exact Function.bijective_iff_has_inverse.2 ⟨g, LinearMap.congr_fun h1, LinearMap.congr_fun h2⟩

/-- Closing carries the product of diagrams on an interval, one after the other, to the connected
sum of closed diagrams. -/
theorem closing_stack (x y : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    closing k (stack k _ (fun _ => Or.inl rfl) x y) =
      connSum k _ () (Or.inr rfl) (closing k x) (closing k y) :=
  closeIntervalAt_stack k _ x y

/-- On one interval the action of the closure of a diagram is the product of diagrams on the
interval. -/
theorem connSum_closing (x y : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    connSum k _ () (Or.inl rfl) (closing k x) y = stack k _ (fun _ => Or.inl rfl) x y :=
  (stack_eq_connSum_closeIntervalAt k _ x y).symm

/-- Along an interval `s` of any skeleton the connected sum with the closure is the action of the
diagrams on an interval: the only bilinear map that inserts every diagram on an interval into `s`. -/
theorem connSum_closing_unique {S : Type} [DecidableEq S] {κ : S → SiteKind} {s : S}
    (hs : κ s = SiteKind.interval)
    (f : TangleSpace k (fun _ : Unit => SiteKind.interval) →ₗ[k]
      TangleSpace k κ →ₗ[k] TangleSpace k κ)
    (hf : ∀ (D : TangleDiagram Unit) (E : TangleDiagram S),
      f (of k _ D) (of k κ E) = of k κ (unionAt s D E)) :
    f = connSum k κ s (Or.inl hs) ∘ₗ closing k :=
  hom_ext fun D => hom_ext fun E => by
    rw [hf, LinearMap.comp_apply, closeIntervalAt_of, connSum_of_of]

end interval

/-! ### Products of two struts -/

/-- The disjoint union of two struts is the diagram with two chords side by side. -/
theorem union_strut_strut :
    union ℚ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
      = of ℚ (fun _ : Unit => SiteKind.asterisk) parallelChords := by
  rw [union_of_of]
  exact of_iso (UnionAtTest.parallelChords_iso_unionAt _)

/-- The square of the strut is not zero in the space of open diagrams. -/
theorem union_strut_strut_ne_zero :
    union ℚ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) ≠ 0 := by
  rw [union_strut_strut]
  exact of_ne_zero_of_card_eq_zero ℚ _ parallelChords rfl

/-- Among open diagrams the disjoint union of two struts is also the diagram with two crossing
chords: the legs have no order. -/
theorem union_strut_strut_eq_crossedChords :
    union ℚ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
      = of ℚ (fun _ : Unit => SiteKind.asterisk) crossedChords := by
  rw [union_strut_strut]
  exact TangleSpaceTest.openSpace_parallel_eq_crossed.symm

/-- The disjoint union with the tripod is zero, as the tripod is zero among open diagrams. -/
theorem union_tripod_eq_zero (x : OpenSpace ℚ) :
    union ℚ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)
      (of ℚ (fun _ : Unit => SiteKind.asterisk) tripod) x = 0 := by
  have h : of ℚ (fun _ : Unit => SiteKind.asterisk) tripod = 0 :=
    TangleSpaceTest.openSpace_tripod_eq_zero
  rw [h, map_zero, LinearMap.zero_apply]

/-- The connected sum of two chords is the diagram with two chords side by side. -/
theorem connSum_strut_strut :
    connSum ℚ (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
      = of ℚ (fun _ : Unit => SiteKind.circle) parallelChords := by
  rw [connSum_of_of]
  exact of_iso (UnionAtTest.parallelChords_iso_unionAt _)

/-- The action along an interval: a chord of the circle, inserted into an interval that carries
one chord, gives the two chords side by side on the interval. -/
theorem connSum_interval_strut_strut :
    connSum ℚ (fun _ : Unit => SiteKind.interval) () (Or.inl rfl)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (of ℚ (fun _ : Unit => SiteKind.interval) strut)
      = of ℚ (fun _ : Unit => SiteKind.interval) parallelChords := by
  rw [connSum_of_of]
  exact of_iso (UnionAtTest.parallelChords_iso_unionAt _)

/-- The connected sum of two chords is not the diagram with two crossing chords. -/
theorem connSum_strut_strut_ne_crossedChords :
    connSum ℚ (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
      ≠ of ℚ (fun _ : Unit => SiteKind.circle) crossedChords := by
  rw [connSum_strut_strut]
  intro h
  exact TangleSpaceTest.closedSpace_parallel_sub_crossed_ne_zero (sub_eq_zero.mpr h)

/-- The symmetrization map from open to closed diagrams does not carry the disjoint union to the
connected sum: the symmetrization of the disjoint union of two struts is not the connected sum
of the symmetrizations of the two struts. -/
theorem symmetrizationAt_union_strut_strut_ne :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (union ℚ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)
          (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
          (of ℚ (fun _ : Unit => SiteKind.asterisk) strut))
      ≠ connSum ℚ (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
          (symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (of ℚ (fun _ : Unit => SiteKind.asterisk) strut))
          (symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)) := by
  rw [union_strut_strut, ← SymmetrizationAtSanity.strut_eq,
    SymmetrizationAtSanity.symmetrizationAt_strut, SymmetrizationAtSanity.strut_eq,
    connSum_strut_strut, ← SymmetrizationAtSanity.twoStruts_eq]
  exact SymmetrizationAtSanity.symmetrizationAt_twoStruts_ne

/-! ### A chord on one of two strands -/

/-- The numbers of legs of the chord inserted into the strand `i` of two strands without legs:
two on the strand `i`, none on the other strand. -/
theorem numLegs_unionAt_strut_empty (i : Fin 2) :
    (unionAt i strut (empty (Fin 2))).numLegs = fun j => if j = i then 2 else 0 := by
  revert i
  decide

/-- The chord, inserted into a strand of two strands without legs, is the class of the isolated
chord on that strand, and it is not zero. -/
theorem connSum_strut_empty_ne_zero (i : Fin 2) :
    connSum ℚ (fun _ : Fin 2 => SiteKind.interval) i (Or.inl rfl)
      (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2))) ≠ 0 := by
  rw [connSum_of_of]
  exact of_ne_zero_of_card_eq_zero ℚ _ _ (by revert i; decide)

/-- The connected sum depends on the component: the chord on the first strand is not the chord
on the second strand. -/
theorem connSum_strut_empty_zero_ne_one :
    connSum ℚ (fun _ : Fin 2 => SiteKind.interval) 0 (Or.inl rfl)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2)))
      ≠ connSum ℚ (fun _ : Fin 2 => SiteKind.interval) 1 (Or.inl rfl)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2))) := by
  rw [connSum_of_of, connSum_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by decide) (by decide) ?_
  rw [numLegs_unionAt_strut_empty, numLegs_unionAt_strut_empty]
  intro h
  have := congrFun h 0
  simp at this

/-- The chord does not act as the identity: the isolated chord on a strand is not the diagram
without chords. -/
theorem connSum_strut_empty_ne_empty (i : Fin 2) :
    connSum ℚ (fun _ : Fin 2 => SiteKind.interval) i (Or.inl rfl)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2)))
      ≠ of ℚ _ (empty (Fin 2)) := by
  rw [connSum_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by revert i; decide) (by decide) ?_
  rw [numLegs_unionAt_strut_empty]
  intro h
  have := congrFun h i
  simp [TangleDiagram.numLegs, empty] at this

/-! ### A strut at one of two colours -/

/-- The strut, added at one of two colours with link relations to the diagram without legs, is
the class of the isolated strut of that colour, and it is not zero. -/
theorem union_strut_empty_ne_zero (i : Fin 2) :
    union ℚ (fun _ : Fin 2 => SiteKind.circledAsterisk) i (Or.inr rfl)
      (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Fin 2))) ≠ 0 := by
  rw [union_of_of]
  exact of_ne_zero_of_card_eq_zero ℚ _ _ (by revert i; decide)

/-- The disjoint union depends on the colour: the strut of the first colour is not the strut of
the second colour. -/
theorem union_strut_empty_zero_ne_one :
    union ℚ (fun _ : Fin 2 => SiteKind.circledAsterisk) 0 (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Fin 2)))
      ≠ union ℚ (fun _ : Fin 2 => SiteKind.circledAsterisk) 1 (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Fin 2))) := by
  rw [union_of_of, union_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by decide) (by decide) ?_
  rw [numLegs_unionAt_strut_empty, numLegs_unionAt_strut_empty]
  intro h
  have := congrFun h 0
  simp at this

/-- The strut does not act as the identity: the isolated strut of a colour is not the diagram
without legs. -/
theorem union_strut_empty_ne_empty (i : Fin 2) :
    union ℚ (fun _ : Fin 2 => SiteKind.circledAsterisk) i (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Fin 2)))
      ≠ of ℚ _ (empty (Fin 2)) := by
  rw [union_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by revert i; decide) (by decide) ?_
  rw [numLegs_unionAt_strut_empty]
  intro h
  have := congrFun h i
  simp [TangleDiagram.numLegs, empty] at this

/-! ### A free colour and a component of the skeleton -/

section twoSites

/-- The lists of legs of two products at different sites, taken in either order, correspond. -/
theorem legs_sumLeftComm {A B C : Type*} (c c' : Prop) [Decidable c] [Decidable c']
    (h : ¬(c ∧ c')) (P : List A) (Q : List B) (l : List C) :
    (if c' then Q.map Sum.inl else []) ++
        ((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map Sum.inr
      = ((if c then P.map Sum.inl else []) ++
          ((if c' then Q.map Sum.inl else []) ++ l.map Sum.inr).map Sum.inr).map
          ((Equiv.sumAssoc A B C).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm A B) (Equiv.refl C)).trans
              (Equiv.sumAssoc B A C))) := by
  split_ifs with h1 h2
  · exact absurd ⟨h2, h1⟩ h
  all_goals simp [Function.comp_def]

variable {S : Type} [DecidableEq S]

/-- Products at two different sites commute up to identification: the diagram `D` placed at `s`
and the diagram `D'` placed at `t`, in either order. -/
theorem iso_unionAt_unionAt_of_ne (κ : S → SiteKind) {s t : S} (hst : s ≠ t)
    (D D' : TangleDiagram Unit) (E : TangleDiagram S) :
    Iso κ (unionAt s D (unionAt t D' E)) (unionAt t D' (unionAt s D E)) := by
  have key1 : ∀ a : HalfEdge D.V D.L,
      halfEdgeEquiv
          ((Equiv.sumAssoc D.V D'.V E.V).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm D.V D'.V) (Equiv.refl E.V)).trans
              (Equiv.sumAssoc D'.V D.V E.V)))
          ((Equiv.sumAssoc D.L D'.L E.L).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm D.L D'.L) (Equiv.refl E.L)).trans
              (Equiv.sumAssoc D'.L D.L E.L)))
          (sumEquiv D.V (D'.V ⊕ E.V) D.L (D'.L ⊕ E.L) (Sum.inl a))
        = sumEquiv D'.V (D.V ⊕ E.V) D'.L (D.L ⊕ E.L)
            (Sum.inr (sumEquiv D.V E.V D.L E.L (Sum.inl a))) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have key2 : ∀ b : HalfEdge D'.V D'.L,
      halfEdgeEquiv
          ((Equiv.sumAssoc D.V D'.V E.V).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm D.V D'.V) (Equiv.refl E.V)).trans
              (Equiv.sumAssoc D'.V D.V E.V)))
          ((Equiv.sumAssoc D.L D'.L E.L).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm D.L D'.L) (Equiv.refl E.L)).trans
              (Equiv.sumAssoc D'.L D.L E.L)))
          (sumEquiv D.V (D'.V ⊕ E.V) D.L (D'.L ⊕ E.L)
            (Sum.inr (sumEquiv D'.V E.V D'.L E.L (Sum.inl b))))
        = sumEquiv D'.V (D.V ⊕ E.V) D'.L (D.L ⊕ E.L) (Sum.inl b) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have key3 : ∀ c : HalfEdge E.V E.L,
      halfEdgeEquiv
          ((Equiv.sumAssoc D.V D'.V E.V).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm D.V D'.V) (Equiv.refl E.V)).trans
              (Equiv.sumAssoc D'.V D.V E.V)))
          ((Equiv.sumAssoc D.L D'.L E.L).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm D.L D'.L) (Equiv.refl E.L)).trans
              (Equiv.sumAssoc D'.L D.L E.L)))
          (sumEquiv D.V (D'.V ⊕ E.V) D.L (D'.L ⊕ E.L)
            (Sum.inr (sumEquiv D'.V E.V D'.L E.L (Sum.inr c))))
        = sumEquiv D'.V (D.V ⊕ E.V) D'.L (D.L ⊕ E.L)
            (Sum.inr (sumEquiv D.V E.V D.L E.L (Sum.inr c))) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  refine Iso.of_pair
    ((Equiv.sumAssoc D.V D'.V E.V).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm D.V D'.V) (Equiv.refl E.V)).trans
        (Equiv.sumAssoc D'.V D.V E.V)))
    ((Equiv.sumAssoc D.L D'.L E.L).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm D.L D'.L) (Equiv.refl E.L)).trans
        (Equiv.sumAssoc D'.L D.L E.L))) (fun x => ?_) (fun u => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv D.V (D'.V ⊕ E.V) D.L (D'.L ⊕ E.L)).surjective x
    rcases x with a | y
    · exact ((congrArg _ (key1 a)).trans ((unionAt_pair_inr t D' (unionAt s D E) _).trans
        (congrArg (fun z => sumEquiv D'.V (D.V ⊕ E.V) D'.L (D.L ⊕ E.L) (Sum.inr z))
          (unionAt_pair_inl s D E a)))).trans
        (((congrArg _ (unionAt_pair_inl s D (unionAt t D' E) a)).trans (key1 _)).symm)
    · obtain ⟨y, rfl⟩ := (sumEquiv D'.V E.V D'.L E.L).surjective y
      rcases y with b | c
      · exact ((congrArg _ (key2 b)).trans (unionAt_pair_inl t D' (unionAt s D E) b)).trans
          (((congrArg _ ((unionAt_pair_inr s D (unionAt t D' E) _).trans
            (congrArg (fun z => sumEquiv D.V (D'.V ⊕ E.V) D.L (D'.L ⊕ E.L) (Sum.inr z))
              (unionAt_pair_inl t D' E b)))).trans (key2 _)).symm)
      · exact ((congrArg _ (key3 c)).trans ((unionAt_pair_inr t D' (unionAt s D E) _).trans
          (congrArg (fun z => sumEquiv D'.V (D.V ⊕ E.V) D'.L (D.L ⊕ E.L) (Sum.inr z))
            (unionAt_pair_inr s D E c)))).trans
          (((congrArg _ ((unionAt_pair_inr s D (unionAt t D' E) _).trans
            (congrArg (fun z => sumEquiv D.V (D'.V ⊕ E.V) D.L (D'.L ⊕ E.L) (Sum.inr z))
              (unionAt_pair_inr t D' E c)))).trans (key3 _)).symm)
  · exact SiteKind.SameLegs.of_eq _ (legs_sumLeftComm (u = s) (u = t)
      (fun h => hst (h.1.symm.trans h.2)) (D.legs ()) (D'.legs ()) (E.legs u))

variable (k : Type*) [CommRing k] [Invertible (2 : k)] (κ : S → SiteKind)

/-- The actions at a free colour `s` and along a component `t` of the skeleton commute: the
disjoint union with an open diagram and the connected sum with a closed diagram may be taken in
either order. -/
theorem union_connSum_comm {s t : S}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (a : OpenSpace k) (c : ClosedSpace k) (x : TangleSpace k κ) :
    union k κ s hs a (connSum k κ t ht c x) = connSum k κ t ht c (union k κ s hs a x) := by
  have hst : s ≠ t := by
    rintro rfl
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs] at ht <;> cases ht
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction c using induction_on with
    | h0 => simp
    | hof D' =>
      induction x using induction_on with
      | h0 => simp
      | hof E =>
        rw [connSum_of_of, union_of_of, union_of_of, connSum_of_of]
        exact (of_iso (iso_unionAt_unionAt_of_ne κ hst D D' E)).symm
      | hadd x x' hx hx' => simp only [map_add, hx, hx']
      | hsmul r x hx => simp only [map_smul, hx]
    | hadd c c' hc hc' => simp only [map_add, LinearMap.add_apply, hc, hc']
    | hsmul r c hc => simp only [map_smul, LinearMap.smul_apply, hc]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end twoSites

/-- A circle, the site `0`, and a colour with link relations, the site `1`: the strut added at
the colour to the chord on the circle is the chord inserted into the circle of the strut of that
colour. -/
theorem union_strut_connSum_strut_empty :
    union ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 1 (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (connSum ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 0 (Or.inr rfl)
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2))))
      = connSum ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 0 (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (union ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 1 (Or.inr rfl)
          (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Fin 2)))) :=
  union_connSum_comm ℚ _ _ _ _ _ _

/-- That class is not zero. -/
theorem union_strut_connSum_strut_empty_ne_zero :
    union ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 1 (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (connSum ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 0 (Or.inr rfl)
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2)))) ≠ 0 := by
  rw [connSum_of_of, union_of_of]
  exact of_ne_zero_of_card_eq_zero ℚ _ _ (by decide)

/-- The strut added at the colour is not a second chord on the circle. -/
theorem union_strut_connSum_strut_empty_ne :
    union ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 1 (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (connSum ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 0 (Or.inr rfl)
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2))))
      ≠ connSum ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 0 (Or.inr rfl)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (connSum ℚ ![SiteKind.circle, SiteKind.circledAsterisk] 0 (Or.inr rfl)
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2)))) := by
  rw [connSum_of_of, union_of_of, connSum_of_of]
  exact of_ne_of_numLegs_ne ℚ _ _ _ (by decide) (by decide) (by decide)

end ProductTest

end Jacobi
