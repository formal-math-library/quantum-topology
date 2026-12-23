import Canon.Jacobi.MixedConnSum
import Canon.Jacobi.MixedAction
import Canon.Jacobi.Product.Sanity
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.SmallDiagrams
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the module structure by connected sum on the spaces of mixed diagrams

The structure is the connected sum: a diagram on the interval acts on a mixed diagram by insertion
into the chosen component. The action is computed on diagrams, it does not depend on the
presentations of the two diagrams nor on the place of insertion, it is linear over the ground
ring, the empty diagram acts as the identity and a stacked diagram as the composition, the
actions of two diagrams commute, and so do the actions along two different components. On one
interval without labels it is the product of the algebra. When `2` is invertible it is the
action `Jacobi.MixedSpace.action` of the closed diagrams. Over every non-trivial ring, the field
with two elements included, the chord acting on the diagram without legs gives the isolated chord
on the chosen component, which is not zero, is not the diagram without legs and depends on the
component; inserted into a diagram of chords it adds, with coefficient one, two legs on the chosen
component and none elsewhere; on the circle with one label it acts on the diagram with one hair.
-/

namespace Jacobi

namespace MixedConnSumSanity

open SmallDiagram TangleDiagram TangleSpace MixedSpace

/-- A diagram on one site as a diagram on the skeleton of one strand, with the same legs
in the same order. -/
def onStrand (D : TangleDiagram Unit) : TangleDiagram (StringLinkStrand 1) where
  V := D.V
  L := D.L
  graph := D.graph
  legs _ := D.legs ()
  legs_nodup _ := D.legs_nodup ()
  legs_disjoint s t hst := absurd (Subsingleton.elim s t) hst
  legs_cover l := ⟨0, D.mem_legs_unit l⟩
  linked_leg := D.linked_leg

/-- The chord on the strand, the diagram of degree one of `C(x)`. -/
def chord : TangleDiagram (StringLinkStrand 1) :=
  onStrand strut

/-- The hair, one edge that joins a point of the component `x` to a leg labelled `y`, a
mixed diagram with one component and one label. -/
def hair : TangleDiagram (Unit ⊕ Unit) where
  V := Empty
  L := Fin 2
  graph := strut.graph
  legs := Sum.elim (fun _ => [0]) (fun _ => [1])
  legs_nodup := by rintro (s | s) <;> simp
  legs_disjoint := by rintro (s | s) (t | t) h <;> simp_all
  legs_cover l := by
    fin_cases l
    · exact ⟨Sum.inl (), by simp⟩
    · exact ⟨Sum.inr (), by simp⟩
  linked_leg v := v.elim

/-- The action of an element `a` of `C(x)` on an element `v` of the space of mixed
diagrams, for the structure of module by connected sum along the component `x`. -/
noncomputable def act (k : Type*) [CommRing k] {X : Type} [DecidableEq X] (closed : X → Bool)
    (Y : Type) [DecidableEq Y] (x : X) (a : stringLinkAlgebra k 1) (v : MixedSpace k closed Y) :
    MixedSpace k closed Y :=
  letI := connSumModule k closed Y x
  a • v

/-- A diagram on one strand as a mixed diagram with one component, an interval, and no
label: the same graph, with the legs of the strand, in their order, on the component. -/
def toMixed (D : TangleDiagram (StringLinkStrand 1)) : TangleDiagram (Unit ⊕ Empty) where
  V := D.V
  L := D.L
  graph := D.graph
  legs := Sum.elim (fun _ => D.legs 0) Empty.elim
  legs_nodup := by
    rintro (s | s)
    · exact D.legs_nodup 0
    · exact s.elim
  legs_disjoint := by
    rintro (s | s) (t | t) h
    · exact absurd rfl h
    · exact t.elim
    · exact s.elim
    · exact s.elim
  legs_cover l := by
    obtain ⟨s, hs⟩ := D.legs_cover l
    exact ⟨Sum.inl (), Subsingleton.elim s 0 ▸ hs⟩
  linked_leg := D.linked_leg

section laws

variable (k : Type*) [CommRing k] {X : Type} [DecidableEq X] (closed : X → Bool) (Y : Type)
  [DecidableEq Y] (x : X)

/-- The class of a diagram `D` of `C(x)` acts on the class of a mixed diagram `E` by insertion
into the component `x`: the result is the class of the diagram whose graph is the disjoint union
of the two graphs and in which the legs of `D`, in their order, stand on `x` before the legs of
`E`. -/
theorem of_smul_of (D : TangleDiagram (StringLinkStrand 1)) (E : TangleDiagram (X ⊕ Y)) :
    act k closed Y x (of k (stringLinkKinds 1) D) (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) (unionAt (Sum.inl x) D.ofStrand E) :=
  strandSum_of_of k _ _ _ D E

/-- The action is well defined on diagrams: it does not depend on the presentations of the two
diagrams, in particular not on the point where a circle of the skeleton is cut. -/
theorem of_smul_of_eq_of_iso {D D' : TangleDiagram (StringLinkStrand 1)}
    (hD : Iso (stringLinkKinds 1) D D') {E E' : TangleDiagram (X ⊕ Y)}
    (hE : Iso (mixedKinds closed Y) E E') :
    act k closed Y x (of k (stringLinkKinds 1) D) (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) (unionAt (Sum.inl x) D'.ofStrand E') := by
  rw [← of_iso hD, ← of_iso hE]
  exact strandSum_of_of k _ _ _ D' E'

/-- The action does not depend on the point of the component `x` where the diagram is inserted:
if the legs of `E` on `x` are the list `l₁` followed by the list `l₂`, the result is the class of
the diagram in which the legs of `D` stand between `l₁` and `l₂`. With `l₂` empty, `D` is
inserted after every leg of `E` on `x`. -/
theorem of_smul_of_eq_of_legs_eq (D : TangleDiagram (StringLinkStrand 1))
    (E : TangleDiagram (X ⊕ Y)) {l₁ l₂ : List E.L} (h : E.legs (Sum.inl x) = l₁ ++ l₂) :
    act k closed Y x (of k (stringLinkKinds 1) D) (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) ((unionAt (Sum.inl x) D.ofStrand E).setLegs (Sum.inl x)
          (l₁.map Sum.inr ++ ((D.ofStrand.legs ()).map Sum.inl ++ l₂.map Sum.inr))) :=
  (strandSum_of_of k _ _ _ D E).trans
    (of_unionAt_setLegs_snd (Sum.inl x) (mixedKinds_component closed Y x) D.ofStrand E l₁ l₂
      h).symm

/-- The diagram without vertices acts as the identity. -/
theorem of_empty_smul (v : MixedSpace k closed Y) :
    act k closed Y x (of k (stringLinkKinds 1) (empty (StringLinkStrand 1))) v = v :=
  strandSum_empty k _ _ _ v

/-- The stacking of two diagrams acts as the composition: the upper diagram acts last. -/
theorem of_stack_smul (D D' : TangleDiagram (StringLinkStrand 1)) (v : MixedSpace k closed Y) :
    act k closed Y x (of k (stringLinkKinds 1) (D.stack D')) v
      = act k closed Y x (of k (stringLinkKinds 1) D)
        (act k closed Y x (of k (stringLinkKinds 1) D') v) := by
  rw [← stack_of_of k (stringLinkKinds 1) (stringLinkKinds_free 1)]
  exact strandSum_stack k _ _ _ _ _ v

/-- The action is compatible with the scalars of the ground ring in the algebra. -/
theorem smul_smul_assoc (r : k) (a : stringLinkAlgebra k 1) (v : MixedSpace k closed Y) :
    act k closed Y x (r • a) v = r • act k closed Y x a v :=
  LinearMap.map_smul₂ (strandSum k (mixedKinds closed Y) (Sum.inl x)
    (mixedKinds_component closed Y x)) r a v

/-- The action of an element of `C(x)` is linear over the ground ring. -/
theorem smul_smul_comm (r : k) (a : stringLinkAlgebra k 1) (v : MixedSpace k closed Y) :
    act k closed Y x a (r • v) = r • act k closed Y x a v :=
  map_smul (strandSum k (mixedKinds closed Y) (Sum.inl x) (mixedKinds_component closed Y x) a)
    r v

/-- Along one component the connected sums with two elements commute. -/
theorem strandSum_comm {S : Type} [DecidableEq S] (κ : S → SiteKind) (s : S)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (a b : TangleSpace k (stringLinkKinds 1)) (v : TangleSpace k κ) :
    strandSum k κ s hs a (strandSum k κ s hs b v)
      = strandSum k κ s hs b (strandSum k κ s hs a v) := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof D' =>
      induction v using induction_on with
      | h0 => simp
      | hof E =>
        rw [strandSum_of_of, strandSum_of_of, strandSum_of_of, strandSum_of_of]
        exact of_unionAt_unionAt_comm s hs D.ofStrand D'.ofStrand E
      | hadd v w hv hw => simp only [map_add, hv, hw]
      | hsmul r v hv => simp only [map_smul, hv]
    | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The actions of two elements of `C(x)` commute: the right action is the left action, and the
module is two-sided. -/
theorem smul_comm_self (a b : stringLinkAlgebra k 1) (v : MixedSpace k closed Y) :
    act k closed Y x a (act k closed Y x b v) = act k closed Y x b (act k closed Y x a v) :=
  strandSum_comm k (mixedKinds closed Y) (Sum.inl x) (mixedKinds_component closed Y x) a b v

/-- The connected sums along two different components commute. -/
theorem strandSum_comm_of_ne {S : Type} [DecidableEq S] (κ : S → SiteKind) {s t : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle) (hst : s ≠ t)
    (a b : TangleSpace k (stringLinkKinds 1)) (v : TangleSpace k κ) :
    strandSum k κ s hs a (strandSum k κ t ht b v)
      = strandSum k κ t ht b (strandSum k κ s hs a v) := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof D' =>
      induction v using induction_on with
      | h0 => simp
      | hof E =>
        rw [strandSum_of_of, strandSum_of_of, strandSum_of_of, strandSum_of_of]
        exact (of_iso (ProductTest.iso_unionAt_unionAt_of_ne κ hst D.ofStrand D'.ofStrand
          E)).symm
      | hadd v w hv hw => simp only [map_add, hv, hw]
      | hsmul r v hv => simp only [map_smul, hv]
    | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The actions along two different components of the skeleton commute. -/
theorem smul_smul_comm_of_ne {x' : X} (h : x ≠ x') (a b : stringLinkAlgebra k 1)
    (v : MixedSpace k closed Y) :
    act k closed Y x a (act k closed Y x' b v) = act k closed Y x' b (act k closed Y x a v) :=
  strandSum_comm_of_ne k (mixedKinds closed Y) (mixedKinds_component closed Y x)
    (mixedKinds_component closed Y x') (fun e => h (Sum.inl_injective e)) a b v

/-- On one interval without labels the module is the algebra `C(x)` acting on itself by its
product: the class of `D` acts on the class of `E` as the class of `D` stacked on `E`. -/
theorem of_smul_of_toMixed (D E : TangleDiagram (StringLinkStrand 1)) :
    act k (fun _ : Unit => false) Empty () (of k (stringLinkKinds 1) D)
        (of k (mixedKinds (fun _ : Unit => false) Empty) (toMixed E))
      = of k (mixedKinds (fun _ : Unit => false) Empty) (toMixed (D.stack E)) := by
  rw [of_smul_of]
  refine of_iso (Iso.of_pair (Equiv.refl (D.V ⊕ E.V)) (Equiv.refl (D.L ⊕ E.L)) (fun y => ?_) ?_)
  · change (D.graph.sum E.graph).pair
        (halfEdgeEquiv (Equiv.refl (D.V ⊕ E.V)) (Equiv.refl (D.L ⊕ E.L)) y)
      = halfEdgeEquiv (Equiv.refl (D.V ⊕ E.V)) (Equiv.refl (D.L ⊕ E.L))
        ((D.graph.sum E.graph).pair y)
    rw [halfEdgeEquiv_refl]
    rfl
  · rintro (s | s)
    · refine SiteKind.SameLegs.of_eq _ ?_
      simp only [toMixed, TangleDiagram.stack, unionAt, ofStrand, Sum.elim_inl, if_true,
        List.map_append, List.map_map]
      rfl
    · exact s.elim

/-- When `2` is invertible in the ground ring the module structure is the action `#` of the
closed diagrams of `Jacobi.MixedSpace.action`: a diagram on the interval acts as the closed
diagram obtained by closing the interval. -/
theorem action_of_ofStrand [Invertible (2 : k)] (D : TangleDiagram (StringLinkStrand 1))
    (v : MixedSpace k closed Y) :
    MixedSpace.action k closed Y (Sum.inl x) (of k (fun _ : Unit => SiteKind.circle) D.ofStrand)
        v
      = act k closed Y x (of k (stringLinkKinds 1) D) v := by
  change connSum k (mixedKinds closed Y) (Sum.inl x) (mixedKinds_inl closed Y x)
      (of k _ D.ofStrand) v
    = strandSum k (mixedKinds closed Y) (Sum.inl x) (mixedKinds_component closed Y x)
      (of k _ D) v
  rw [connSum_of, strandSum_of]
  exact LinearMap.congr_fun (hom_ext fun E => by rw [unionAtRight_of, insertRight_of]) v

end laws

section values

variable (k : Type*) [CommRing k] [Nontrivial k] {X : Type} [DecidableEq X] (closed : X → Bool)
  (Y : Type) [DecidableEq Y]

/-- Over every non-trivial ring, the chord acting along a component `x` on the diagram without
legs is not zero. -/
theorem chord_smul_empty_ne_zero (x : X) :
    act k closed Y x (of k (stringLinkKinds 1) chord)
      (of k (mixedKinds closed Y) (empty (X ⊕ Y))) ≠ 0 := by
  rw [of_smul_of]
  exact of_ne_zero_of_card_eq_zero k _ _ (by simp [unionAt, chord, onStrand, ofStrand, strut,
    empty])

/-- The chord does not act as the identity: the isolated chord on `x` is not the diagram without
legs. -/
theorem chord_smul_empty_ne_empty (x : X) :
    act k closed Y x (of k (stringLinkKinds 1) chord)
        (of k (mixedKinds closed Y) (empty (X ⊕ Y)))
      ≠ of k (mixedKinds closed Y) (empty (X ⊕ Y)) := by
  rw [of_smul_of]
  refine of_ne_of_numLegs_ne k _ _ _ (by simp [unionAt, chord, onStrand, ofStrand, strut,
    empty]) rfl fun e => ?_
  have := congrFun e (Sum.inl x)
  rw [UnionAtTest.numLegs_unionAt_self] at this
  simp [numLegs, empty, chord, onStrand, ofStrand, strut] at this

/-- The module structure depends on the component: the chord acting along two different
components gives different classes. -/
theorem chord_smul_empty_ne_of_ne {x x' : X} (h : x ≠ x') :
    act k closed Y x (of k (stringLinkKinds 1) chord)
        (of k (mixedKinds closed Y) (empty (X ⊕ Y)))
      ≠ act k closed Y x' (of k (stringLinkKinds 1) chord)
        (of k (mixedKinds closed Y) (empty (X ⊕ Y))) := by
  rw [of_smul_of, of_smul_of]
  refine of_ne_of_numLegs_ne k _ _ _ (by simp [unionAt, chord, onStrand, ofStrand, strut,
    empty]) (by simp [unionAt, chord, onStrand, ofStrand, strut, empty]) fun e => ?_
  have := congrFun e (Sum.inl x)
  rw [UnionAtTest.numLegs_unionAt_self, UnionAtTest.numLegs_unionAt_of_ne _ _ _
    (fun e' => h (Sum.inl_injective e'))] at this
  simp [numLegs, empty, chord, onStrand, ofStrand, strut] at this

omit [Nontrivial k] in
/-- Over every ring, inserting the chord into the component `x` of a diagram `E` without
trivalent vertices gives, with coefficient one, a diagram without trivalent vertices that has two
more legs on `x` and as many legs as `E` at every other site. -/
theorem legCount_chord_smul (x : X) (g : (X ⊕ Y → ℕ) → k) (E : TangleDiagram (X ⊕ Y))
    (hE : Fintype.card E.V = 0) :
    legCount k (mixedKinds closed Y) g (act k closed Y x (of k (stringLinkKinds 1) chord)
        (of k (mixedKinds closed Y) E))
      = g fun s => E.numLegs s + if s = Sum.inl x then 2 else 0 := by
  rw [of_smul_of, legCount_of,
    if_pos (show Fintype.card (unionAt (Sum.inl x) chord.ofStrand E).V = 0 by
      simp [unionAt, chord, onStrand, ofStrand, strut, hE])]
  congr 1
  funext s
  by_cases hs : s = Sum.inl x
  · subst hs
    rw [UnionAtTest.numLegs_unionAt_self, if_pos rfl]
    simp [numLegs, chord, onStrand, ofStrand, strut, add_comm]
  · rw [UnionAtTest.numLegs_unionAt_of_ne _ _ _ hs, if_neg hs, Nat.add_zero]

/-- The module `C(x | y)` over the field with two elements, `x` a circle and `y` one label: the
chord acting on the hair is the class of the diagram with the chord inserted before the foot of
the hair, and it is not zero. -/
theorem chord_smul_hair :
    act (ZMod 2) (fun _ : Unit => true) Unit () (of (ZMod 2) (stringLinkKinds 1) chord)
        (of (ZMod 2) (mixedKinds (fun _ : Unit => true) Unit) hair)
      = of (ZMod 2) (mixedKinds (fun _ : Unit => true) Unit) (unionAt (Sum.inl ()) strut hair) ∧
    of (ZMod 2) (mixedKinds (fun _ : Unit => true) Unit) (unionAt (Sum.inl ()) strut hair) ≠ 0 :=
  ⟨of_smul_of (ZMod 2) (fun _ : Unit => true) Unit () chord hair,
    of_ne_zero_of_card_eq_zero (ZMod 2) _ _ (by simp [unionAt, strut, hair])⟩

end values

end MixedConnSumSanity

end Jacobi
