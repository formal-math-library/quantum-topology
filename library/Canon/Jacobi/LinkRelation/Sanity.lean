import Canon.Jacobi.LinkRelation
import Canon.Jacobi.MixedSpace
import Canon.Jacobi.TangleLift
import Canon.Jacobi.Wheeling.Sanity
import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.MixedSites
import Canon.Lemmas.Jacobi.Turn
import Canon.Lemmas.Jacobi.Wheeling.CircleInjective

/-!
# Tests for link relations

* In a space of diagrams in which the label `y` carries link relations, the class of every
  link relation of the label `y` is zero; it is the link relator of the lemma files.
* The relations of `Jacobi.TangleSpace`, stated there for a chosen leg at any site, are link
  relations of a leg with the label `y`.
* The terms: the relation of a leg `ℓ` has one term for each other leg with the label of `ℓ`, so
  its total coefficient is the number of legs with that label minus one. In each term the new
  trivalent vertex has, in this order, the half-edge to the leg `v`, the half-edge that was at
  `ℓ`, joined to the former neighbour of `ℓ`, and the half-edge joined to the former neighbour
  of `v`.
* Examples, with no skeleton: two struts with legs of three labels, the label `0` twice: the
  relation of one leg with the label `0` is the single diagram in which it is glued to the other
  one, on which the state sum of the alternating tensor, the leg with the label `j` evaluated
  on the basis vector `j`, is `1`; the relation of the only leg with the label `1` is zero.
  The same two struts with the other two legs on two components of a skeleton: the relation is
  again that single diagram, the vertices on the skeleton giving no term.
  The tripod with one leg of the label `0` and two of the label `1`: the relation of a leg with
  the label `1` is the wheel with two spokes and one leg of each label.
* With no skeleton and one label the link relations hold without being imposed. With two labels
  they do not: the wheel with two spokes and one leg of each label is not zero among the
  diagrams with two plain colours, and it is zero in the space `C(∅ | y⁰, y¹)` of mixed diagrams.
-/

noncomputable section

namespace Jacobi

namespace LinkRelationSanity

open TangleSpace TangleDiagram

section general

variable {k : Type*} [CommRing k] {X Y S : Type}

/-- Where the label `y` carries link relations, the class of a link relation of the label `y`
is zero: the diagrams are taken modulo all link relations. -/
theorem mk_linkRelation (closed : X → Bool) (κ : X ⊕ Y → SiteKind)
    (hκ : ∀ D E, TangleDiagram.EquivalentAt (mixedKinds closed Y) D E → of k κ D = of k κ E)
    (D : TangleDiagram (X ⊕ Y)) {y : Y} (hy : κ (Sum.inr y) = SiteKind.circledAsterisk)
    (ℓ : {l : D.L // l ∈ D.legs (Sum.inr y)}) :
    Finsupp.linearCombination k (Quot.lift (of k κ) hκ) (D.linkRelation k closed y ℓ) = 0 := by
  rw [linkRelation, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (of_link D hy ℓ.2)
  split_ifs
  · rw [Finsupp.linearCombination_single, one_smul]
  · exact map_zero _

/-- The class of a link relation, whatever the kinds of the sites, is the link relator of the
lemma files. -/
theorem mk_linkRelation_eq_linkRelator (closed : X → Bool) (κ : X ⊕ Y → SiteKind)
    (hκ : ∀ D E, TangleDiagram.EquivalentAt (mixedKinds closed Y) D E → of k κ D = of k κ E)
    (D : TangleDiagram (X ⊕ Y)) (y : Y) (ℓ : {l : D.L // l ∈ D.legs (Sum.inr y)}) :
    Finsupp.linearCombination k (Quot.lift (of k κ) hκ) (D.linkRelation k closed y ℓ) =
      linkRelator κ (Sum.inr y) D ℓ.1 := by
  rw [linkRelator_eq_mk, linkRelation, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [Finsupp.linearCombination_single, one_smul]
    rfl
  · rw [map_zero, map_zero]

/-- The relations that `Jacobi.TangleSpace` imposes at a label `y`, in which a leg `ℓ` at any
site is glued to the edges at the legs with the label `y`, are link relations: such a sum is
the link relation of a leg with the label `y` of the diagram in which `ℓ` has been given the
label `y`. -/
theorem exists_linkRelation_eq (closed : X → Bool) (D : TangleDiagram (X ⊕ Y)) (y : Y)
    (ℓ : D.L) :
    ∃ (D' : TangleDiagram (X ⊕ Y)) (ℓ' : {l : D'.L // l ∈ D'.legs (Sum.inr y)}),
      D'.linkRelation k closed y ℓ' =
        Finsupp.mapDomain (Quot.mk (TangleDiagram.EquivalentAt (mixedKinds closed Y)))
          (∑ v : {v : D.L // v ≠ ℓ},
            if v.1 ∈ D.legs (Sum.inr y) then Finsupp.single (D.fuse v.1 ℓ v.2) (1 : k) else 0) := by
  obtain ⟨D', ℓ', hℓ', h⟩ := exists_link_eq (k := k) D (Sum.inr y) ℓ
  refine ⟨D', ⟨ℓ', hℓ'⟩, ?_⟩
  rw [← h, linkRelation, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [Finsupp.mapDomain_single]
  · rw [Finsupp.mapDomain_zero]

/-- The total coefficient of a link relation is the number of legs with the label `y` minus
one: there is one term for each leg with the label `y` other than the chosen one. -/
theorem linearCombination_linkRelation (closed : X → Bool) (D : TangleDiagram (X ⊕ Y)) (y : Y)
    (ℓ : {l : D.L // l ∈ D.legs (Sum.inr y)}) :
    Finsupp.linearCombination k
        (fun _ : Quot (TangleDiagram.EquivalentAt (mixedKinds closed Y)) => (1 : k))
        (D.linkRelation k closed y ℓ) =
      ((D.numLegs (Sum.inr y) - 1 : ℕ) : k) := by
  classical
  have h1 : ∀ v : {v : D.L // v ≠ ℓ.1},
      Finsupp.linearCombination k
        (fun _ : Quot (TangleDiagram.EquivalentAt (mixedKinds closed Y)) => (1 : k))
        (if v.1 ∈ D.legs (Sum.inr y) then
          Finsupp.single (Quot.mk _ (D.fuse v.1 ℓ.1 v.2)) (1 : k) else 0) =
        if v.1 ∈ D.legs (Sum.inr y) then 1 else 0 := by
    intro v
    split_ifs
    · rw [Finsupp.linearCombination_single, one_smul]
    · exact map_zero _
  rw [linkRelation, map_sum, Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_boole]
  congr 1
  have h2 : (Finset.univ.filter fun v : {v : D.L // v ≠ ℓ.1} =>
      v.1 ∈ D.legs (Sum.inr y)).card = ((D.legs (Sum.inr y)).toFinset.erase ℓ.1).card := by
    refine Finset.card_bij (fun v _ => v.1) (fun v hv => ?_) (fun a _ b _ h => Subtype.ext h)
      fun b hb => ?_
    · exact Finset.mem_erase.mpr ⟨v.2, List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2⟩
    · obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
      exact ⟨⟨b, hb1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hb2⟩, rfl⟩
  rw [h2, Finset.card_erase_of_mem (List.mem_toFinset.mpr ℓ.2),
    List.toFinset_card_of_nodup (D.legs_nodup (Sum.inr y))]
  rfl

/-- In the term `D_v` the first half-edge of the new vertex goes to the leg `v`. -/
theorem fuse_pair_new_zero (D : TangleDiagram S) {v ℓ : D.L} (h : v ≠ ℓ) :
    (D.fuse v ℓ h).graph.pair (Sum.inl (none, 0)) = Sum.inr ⟨v, h⟩ :=
  fuse_pair_none_zero D h

/-- In the term `D_v` the second half-edge of the new vertex is the one that was at the leg
`ℓ`: it is joined to the former neighbour of `ℓ`. -/
theorem fuse_pair_new_one (D : TangleDiagram S) {v ℓ : D.L} (h : v ≠ ℓ) :
    (D.fuse v ℓ h).graph.pair (Sum.inl (none, 1)) =
      Diagram.fuseEquiv v ℓ h (Sum.inl (D.graph.pair (Sum.inr ℓ))) := by
  have key := fuse_pair_emb D h (Sum.inr ℓ)
  rwa [Diagram.fuseEquiv_inl_inr_right] at key

/-- In the term `D_v` the third half-edge of the new vertex is the one that was at the leg `v`:
it is joined to the former neighbour of `v`, towards the rest of the diagram. -/
theorem fuse_pair_new_two (D : TangleDiagram S) {v ℓ : D.L} (h : v ≠ ℓ) :
    (D.fuse v ℓ h).graph.pair (Sum.inl (none, 2)) =
      Diagram.fuseEquiv v ℓ h (Sum.inl (D.graph.pair (Sum.inr v))) := by
  have key := fuse_pair_emb D h (Sum.inr v)
  rwa [Diagram.fuseEquiv_inl_inr_left] at key

/-- Every term of a link relation is a diagram `D_v`, for a leg `v` with the label `y` other
than the chosen leg `ℓ`, and in it the new trivalent vertex has, in this order, the half-edge
to the leg `v`, the half-edge joined to the former neighbour of `ℓ` and the half-edge joined
to the former neighbour of `v`. -/
theorem exists_eq_fuse_of_mem_support (closed : X → Bool) (D : TangleDiagram (X ⊕ Y)) (y : Y)
    (ℓ : {l : D.L // l ∈ D.legs (Sum.inr y)})
    {E : Quot (TangleDiagram.EquivalentAt (mixedKinds closed Y))}
    (hE : E ∈ (D.linkRelation k closed y ℓ).support) :
    ∃ (v : D.L) (h : v ≠ ℓ.1), v ∈ D.legs (Sum.inr y) ∧ E = Quot.mk _ (D.fuse v ℓ.1 h) ∧
      (D.fuse v ℓ.1 h).graph.pair (Sum.inl (none, 0)) = Sum.inr ⟨v, h⟩ ∧
      (D.fuse v ℓ.1 h).graph.pair (Sum.inl (none, 1)) =
        Diagram.fuseEquiv v ℓ.1 h (Sum.inl (D.graph.pair (Sum.inr ℓ.1))) ∧
      (D.fuse v ℓ.1 h).graph.pair (Sum.inl (none, 2)) =
        Diagram.fuseEquiv v ℓ.1 h (Sum.inl (D.graph.pair (Sum.inr v))) := by
  classical
  rw [linkRelation] at hE
  obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hE)
  by_cases hl : v.1 ∈ D.legs (Sum.inr y)
  · rw [if_pos hl] at hv
    exact ⟨v.1, v.2, hl, Finset.mem_singleton.mp (Finsupp.support_single_subset hv),
      fuse_pair_new_zero D v.2, fuse_pair_new_one D v.2, fuse_pair_new_two D v.2⟩
  · rw [if_neg hl, Finsupp.support_zero] at hv
    exact absurd hv (Finset.notMem_empty _)

/-- With no skeleton and one label, the case of the open diagrams, the link relations hold
without being imposed: the class of a link relation among the diagrams with one plain colour is
zero. -/
theorem mk_linkRelation_open [Invertible (2 : k)] (closed : Empty → Bool)
    (hκ : ∀ D E, TangleDiagram.EquivalentAt (mixedKinds closed Unit) D E →
      of k (fun _ : Empty ⊕ Unit => SiteKind.asterisk) D = of k _ E)
    (D : TangleDiagram (Empty ⊕ Unit)) (ℓ : {l : D.L // l ∈ D.legs (Sum.inr ())}) :
    Finsupp.linearCombination k (Quot.lift (of k _) hκ) (D.linkRelation k closed () ℓ) = 0 := by
  classical
  have hmem : ∀ l : D.L, l ∈ D.legs (Sum.inr ()) := fun l => by
    obtain ⟨s, hs⟩ := D.legs_cover l
    rcases s with e | ⟨⟩
    · exact e.elim
    · exact hs
  rw [linkRelation, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
    (sum_fuse_eq_zero (k := k) (κ := fun _ : Empty ⊕ Unit => SiteKind.asterisk) D ℓ.1 Set.univ
      fun _ _ _ _ => Set.mem_univ _)
  rw [if_pos (hmem v.1), if_pos (Set.mem_univ _), Finsupp.linearCombination_single, one_smul]

/-- The plain colours forget the order of free legs as the labels do: diagrams that give one
mixed diagram have one class when the labels are read as plain colours. -/
theorem of_eq_of_iso_mixedKinds (closed : X → Bool) (D E : TangleDiagram (X ⊕ Y))
    (h : TangleDiagram.EquivalentAt (mixedKinds closed Y) D E) :
    of k (Sum.elim (fun x => cond (closed x) SiteKind.circle SiteKind.interval)
        fun _ => SiteKind.asterisk) D =
      of k (Sum.elim (fun x => cond (closed x) SiteKind.circle SiteKind.interval)
        fun _ => SiteKind.asterisk) E := by
  obtain ⟨f, g, r, hp, hl⟩ := h
  refine (of_eq_of_turnMap f g r hp fun s => ?_).symm
  rcases s with x | y
  · exact hl (Sum.inl x)
  · exact hl (Sum.inr y)

end general

section examples

open WheelingSanity GlueSanity

/-- Two struts with legs of three labels and no skeleton, the legs `0` and `1` with the label
`0`: the link relation of the leg `0` and the label `0` is the one diagram in which this leg is
glued to the edge at the leg `1`, the legs `2` and `3` having other labels. -/
theorem linkRelation_twoStruts (k : Type*) [Semiring k] :
    (SmallDiagram.twoStruts.embedSites (isPartialInv_inr Empty (Fin 3))).linkRelation k
        (fun _ => false) 0 ⟨(0 : Fin 4), (List.mem_cons_self : (0 : Fin 4) ∈ [0, 1])⟩ =
      Finsupp.single
        (Quot.mk _ ((SmallDiagram.twoStruts.embedSites (isPartialInv_inr Empty (Fin 3))).fuse
          (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0))) 1 := by
  unfold linkRelation
  refine (Finset.sum_eq_single (a := ⟨(1 : Fin 4), (by decide : (1 : Fin 4) ≠ 0)⟩)
    ?_ fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rintro ⟨v, hv⟩ - hne
    refine if_neg ?_
    have h : ∀ v : Fin 4, v ≠ 0 → v ≠ 1 → v ∉ ([0, 1] : List (Fin 4)) := by decide
    exact h v hv fun h1 => hne (Subtype.ext h1)
  · exact if_pos (by decide : (1 : Fin 4) ∈ ([0, 1] : List (Fin 4)))

/-- The state sum of the alternating tensor sees only the cyclic order at each trivalent vertex. -/
theorem so3Sum_eq_of_turnMap {R : Type*} [CommRing R] {S : Type} [Fintype S] {κ : S → SiteKind}
    (φ : S → List (Fin 3) → R) (hφ : ∀ s l l', (κ s).SameLegs l l' → φ s l = φ s l')
    {D E : TangleDiagram S} (f : D.V ≃ E.V) (g : D.L ≃ E.L) (r : D.V → Fin 3)
    (hpair : ∀ x, E.graph.pair (turnMap f g r x) = turnMap f g r (D.graph.pair x))
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g)) :
    E.so3Sum φ = D.so3Sum φ := by
  obtain ⟨l, hl⟩ := D.exists_turnPerm_eq r
  have hcomp : ∀ x, halfEdgeEquiv f g (D.turnPerm l x) = turnMap f g r x := by
    intro x
    rw [hl]
    rcases x with ⟨v, i⟩ | a <;> rfl
  have hiso : Iso κ (D.turn l) E := by
    refine Iso.of_pair (D := D.turn l) f g (fun y => ?_) hlegs
    obtain ⟨x, rfl⟩ := (D.turnPerm l).surjective y
    have hp : (D.turn l).graph.pair (D.turnPerm l x) = D.turnPerm l (D.graph.pair x) :=
      Diagram.map_pair_apply (D.turnPerm l) D.graph x
    rw [hp]
    change E.graph.pair (halfEdgeEquiv f g (D.turnPerm l x)) = _
    rw [hcomp, hpair, ← hcomp]
    rfl
  rw [so3Sum_iso φ hφ hiso]
  clear hiso hcomp hl
  induction l with
  | nil => congr 1
  | cons v l ih =>
    rw [turn_cons, so3Sum_swapSlots φ ((D.turn l).swapSlots v 1 2) v (by decide),
      so3Sum_swapSlots φ (D.turn l) v (by decide), neg_neg, ih]

/-- The state sum in which a leg with the label `j` is evaluated on the basis vector `j` takes
one value on the presentations of one mixed diagram. -/
theorem so3Sum_eq_of_iso (D E : TangleDiagram (Empty ⊕ Fin 3))
    (h : TangleDiagram.EquivalentAt (mixedKinds (fun _ : Empty => false) (Fin 3)) D E) :
    (D.so3Sum fun s l => (l.map fun i => if Sum.inr i = s then (1 : ℤ) else 0).prod) =
      E.so3Sum fun s l => (l.map fun i => if Sum.inr i = s then (1 : ℤ) else 0).prod := by
  obtain ⟨f, g, r, hp, hl⟩ := h
  refine (so3Sum_eq_of_turnMap (κ := mixedKinds (fun _ : Empty => false) (Fin 3)) _
    (fun s l l' hl => ?_) f g r hp hl).symm
  rcases s with e | y
  · exact e.elim
  · exact (List.Perm.map _ hl).prod_eq

/-- A value that sees the cyclic order at the new vertex: the state sum of the alternating
tensor on three colours, in which the leg with the label `j` is evaluated on the basis vector
`j`, takes the value `1` on this link relation. At the new vertex the tensor is evaluated on
the basis vectors `0`, `1`, `2`, which belong to the leg `v = 1`, to the neighbour of the
chosen leg and to the neighbour of `v`, in this order, and the tensor is alternating. -/
theorem so3Sum_linkRelation_twoStruts :
    Finsupp.linearCombination ℤ (Quot.lift _ so3Sum_eq_of_iso)
        ((SmallDiagram.twoStruts.embedSites (isPartialInv_inr Empty (Fin 3))).linkRelation ℤ
          (fun _ => false) 0
          ⟨(0 : Fin 4), (List.mem_cons_self : (0 : Fin 4) ∈ [0, 1])⟩) = 1 := by
  rw [linkRelation_twoStruts ℤ, Finsupp.linearCombination_single, one_smul]
  show TangleDiagram.so3Sum _ _ = 1
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ TangleSpaceTest.fuseStrutsEdge
      TangleSpaceTest.fuseStrutsEdge_surjective TangleSpaceTest.fuseStrutsEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The sites of two struts that join one label to two components of a skeleton: the colour
`0` is the label and the colours `1`, `2` are the components `0`, `1`. -/
def strutSite : Fin 3 → Fin 2 ⊕ Unit :=
  ![Sum.inr (), Sum.inl 0, Sum.inl 1]

/-- The colour of a site of these two struts. -/
def strutColour : Fin 2 ⊕ Unit → Option (Fin 3) :=
  Sum.elim ![some 1, some 2] fun _ => some 0

/-- The colour of a site is a partial inverse of the site of a colour. -/
theorem isPartialInv_strutSite : Function.IsPartialInv strutSite strutColour := by
  unfold Function.IsPartialInv
  decide

/-- With a skeleton: two struts, each of which joins a leg with the label `y` to a point of a
component of the skeleton. The link relation of one leg with the label has the single term in
which this leg is glued to the edge at the other leg with the label: the two vertices on the
skeleton are not legs with the label, and there is no term for them. -/
theorem linkRelation_twoStruts_skeleton (k : Type*) [Semiring k] (closed : Fin 2 → Bool) :
    (SmallDiagram.twoStruts.embedSites isPartialInv_strutSite).linkRelation k closed ()
        ⟨(0 : Fin 4), (List.mem_cons_self : (0 : Fin 4) ∈ [0, 1])⟩ =
      Finsupp.single
        (Quot.mk _ ((SmallDiagram.twoStruts.embedSites isPartialInv_strutSite).fuse
          (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0))) 1 := by
  unfold linkRelation
  refine (Finset.sum_eq_single (a := ⟨(1 : Fin 4), (by decide : (1 : Fin 4) ≠ 0)⟩)
    ?_ fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rintro ⟨v, hv⟩ - hne
    refine if_neg ?_
    have h : ∀ v : Fin 4, v ≠ 0 → v ≠ 1 → v ∉ ([0, 1] : List (Fin 4)) := by decide
    exact h v hv fun h1 => hne (Subtype.ext h1)
  · exact if_pos (by decide : (1 : Fin 4) ∈ ([0, 1] : List (Fin 4)))

/-- The same two struts: the label `1` has a single leg, so its link relation is the empty
sum. -/
theorem linkRelation_twoStruts_one :
    (SmallDiagram.twoStruts.embedSites (isPartialInv_inr Empty (Fin 3))).linkRelation ℚ
        (fun _ => false) 1 ⟨(2 : Fin 4), (List.mem_cons_self : (2 : Fin 4) ∈ [2])⟩ = 0 := by
  rw [linkRelation]
  refine Finset.sum_eq_zero fun v _ => if_neg ?_
  have h : ∀ v : Fin 4, v ≠ 2 → v ∉ ([2] : List (Fin 4)) := by decide
  exact h v.1 v.2

/-- The tripod with one leg of the label `0` and two legs of the label `1`, with no skeleton:
the link relation of the leg `2` and the label `1` is the one diagram in which this leg is glued
to the edge at the other leg with the label `1`. -/
theorem linkRelation_mixedTripod (closed : Empty → Bool) :
    (mixedTripod.embedSites (isPartialInv_inr Empty (Fin 2))).linkRelation ℚ closed 1
        ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ∈ [1, 2])⟩ =
      Finsupp.single
        (Quot.mk _ ((mixedTripod.embedSites (isPartialInv_inr Empty (Fin 2))).fuse (1 : Fin 3)
          (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2))) 1 := by
  unfold linkRelation
  refine (Finset.sum_eq_single (a := ⟨(1 : Fin 3), (by decide : (1 : Fin 3) ≠ 2)⟩)
    ?_ fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rintro ⟨v, hv⟩ - hne
    refine if_neg ?_
    have h : ∀ v : Fin 3, v ≠ 2 → v ≠ 1 → v ∉ ([1, 2] : List (Fin 3)) := by decide
    exact h v hv fun h1 => hne (Subtype.ext h1)
  · exact if_pos (by decide : (1 : Fin 3) ∈ ([1, 2] : List (Fin 3)))

/-- The class of this link relation, whatever the kinds of the sites, is the wheel with two
spokes and one leg of each label. -/
theorem mk_linkRelation_mixedTripod (closed : Empty → Bool) (κ : Empty ⊕ Fin 2 → SiteKind)
    (hκ : ∀ D E, TangleDiagram.EquivalentAt (mixedKinds closed (Fin 2)) D E → of ℚ κ D = of ℚ κ E) :
    Finsupp.linearCombination ℚ (Quot.lift (of ℚ κ) hκ)
        ((mixedTripod.embedSites (isPartialInv_inr Empty (Fin 2))).linkRelation ℚ closed 1
          ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ∈ [1, 2])⟩) =
      of ℚ κ (mixedWheel.embedSites (isPartialInv_inr Empty (Fin 2))) := by
  rw [linkRelation_mixedTripod, Finsupp.linearCombination_single, one_smul]
  exact (of_iso (iso_embedSites_fuse κ mixedTripod (isPartialInv_inr Empty (Fin 2))
    (by decide : (1 : Fin 3) ≠ 2))).symm.trans
      (of_iso ((iso_fuse_mixedTripod_mixedWheel fun t => κ (Sum.inr t)).embedSites
        (isPartialInv_inr Empty (Fin 2)) fun _ => rfl)).symm

/-- The wheel with two spokes and one leg of each colour is not zero in the space of diagrams
with two plain colours: the weight system of the cross product, with every leg evaluated on a
unit vector, takes the value `-2` on it. -/
theorem of_mixedWheel_ne_zero :
    of ℚ (fun _ : Fin 2 => SiteKind.asterisk) mixedWheel ≠ 0 := by
  intro h
  have h2 := congrArg (so3Lift ℚ (fun _ : Fin 2 => SiteKind.asterisk)
    (fun _ l => (l.map ![(1 : ℚ), 0, 0]).prod)
    (fun _ h => by cases h) (fun _ _ _ h => (List.Perm.map _ h).prod_eq)
    (fun _ h => by rcases h with h | h <;> cases h)) h
  rw [so3Lift_of, map_zero, TangleDiagram.so3Sum] at h2
  have h3 : ∀ c : Fin 2 → Fin 3, mixedWheel.graph.stateSum (epsilon ℚ) c
      = (((wheelGraph 2).stateSum epsilonInt c : ℤ) : ℚ) := fun c =>
    Diagram.stateSum_ringHom (Int.castRingHom ℚ) epsilonInt (wheelGraph 2) c
  simp only [h3, stateSum_epsilonInt_wheelGraph_two, Fin.prod_univ_two, Diagram.sum_fin_succ_fun,
    Diagram.sum_fin_zero_fun, Fin.sum_univ_three] at h2
  simp at h2

/-- With two plain colours a link relation does not hold by itself: the class of the link
relation of the tripod is not zero. -/
theorem mk_linkRelation_mixedTripod_ne_zero :
    Finsupp.linearCombination ℚ
        (Quot.lift _ (of_eq_of_iso_mixedKinds (k := ℚ) (Y := Fin 2) fun _ : Empty => false))
      ((mixedTripod.embedSites (isPartialInv_inr Empty (Fin 2))).linkRelation ℚ (fun _ => false) 1
        ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ∈ [1, 2])⟩) ≠ 0 := by
  rw [mk_linkRelation_mixedTripod,
    ← embedSites_of ℚ (fun _ : Fin 2 => SiteKind.asterisk) _ (isPartialInv_inr Empty (Fin 2))
      (fun _ => rfl) mixedWheel]
  exact fun h => of_mixedWheel_ne_zero
    (embedSites_injective ℚ _ _ _ _ (h.trans (map_zero _).symm))

/-- In the space `C(∅ | y⁰, y¹)` of mixed diagrams, where the two labels carry link relations,
the same class is zero. -/
theorem mk_linkRelation_mixedTripod_eq_zero :
    @Eq (MixedSpace ℚ (fun _ : Empty => false) (Fin 2))
      (Finsupp.linearCombination ℚ (Quot.lift (of ℚ _) fun _ _ h => by
        obtain ⟨f, g, r, hp, hl⟩ := h
        exact (of_eq_of_turnMap f g r hp hl).symm)
        ((mixedTripod.embedSites (isPartialInv_inr Empty (Fin 2))).linkRelation ℚ (fun _ => false)
          1 ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ∈ [1, 2])⟩)) 0 :=
  mk_linkRelation _ _ _ _ rfl _

/-- Presentations with the same slots that correspond are equivalent. -/
theorem equivalentAt_of_iso {S : Type} {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : TangleDiagram.Iso κ D E) : TangleDiagram.EquivalentAt κ D E := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine ⟨f, g, fun _ => 0, fun x => ?_, hl⟩
  have key : E.graph.pair (turnMap f g (fun _ => 0) x)
      = turnMap f g (fun _ => 0) (D.graph.pair x) := by
    rw [turnMap_zero, turnMap_zero]
    exact TangleDiagram.Iso.pair_eq hg x
  exact key

/-- In a link relation only the cyclic order at a trivalent vertex counts: the half-edges at a
vertex turned by one slot give one mixed diagram. -/
theorem mk_swapSlots_swapSlots {X Y : Type} (closed : X → Bool) (D : TangleDiagram (X ⊕ Y))
    (v : D.V) :
    Quot.mk (TangleDiagram.EquivalentAt (mixedKinds closed Y))
        ((D.swapSlots v 1 2).swapSlots v 0 1) = Quot.mk _ D := by
  refine (Quot.sound ⟨Equiv.refl D.V, Equiv.refl D.L, fun w : D.V => if w = v then 1 else 0,
    fun x => ?_,
    fun s => SiteKind.SameLegs.of_eq _ (List.map_id _).symm⟩).symm
  exact (congrArg ((D.swapSlots v 1 2).swapSlots v 0 1).graph.pair (turnMap_single D v x)).trans
    ((D.swapSlots_swapSlots_pair v x).trans (turnMap_single D v (D.graph.pair x)).symm)

/-- On a circle of the skeleton the point from which the legs are listed does not count: the two
presentations give one mixed diagram. On an interval there is no such identification. -/
theorem mk_setLegs_rotate (closed : Fin 2 → Bool) {x : Fin 2} (hx : closed x = true)
    (D : TangleDiagram (Fin 2 ⊕ Unit)) (n : ℕ) :
    Quot.mk (TangleDiagram.EquivalentAt (mixedKinds closed Unit))
        (D.setLegs (Sum.inl x) ((D.legs (Sum.inl x)).rotate n)) =
      Quot.mk _ D :=
  (Quot.sound (equivalentAt_of_iso (Iso.setLegs_of_isRotated D
    (show cond (closed x) SiteKind.circle SiteKind.interval = SiteKind.circle by rw [hx]; rfl)
    (List.rotate_perm _ n) (List.IsRotated.symm ⟨n, rfl⟩)))).symm

end examples

end LinkRelationSanity

end Jacobi

end
