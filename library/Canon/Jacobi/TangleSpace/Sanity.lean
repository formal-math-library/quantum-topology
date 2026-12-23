import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.IntervalTripod
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Jacobi.TangleDiagram.Sanity
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.Unfuse
import Canon.Lemmas.Jacobi.LowDegree
import Mathlib.Algebra.DirectSum.Module

/-!
# Tests for the spaces of Jacobi diagrams

The relations hold between the classes of diagrams, IHX at any slots and the class depending only
on the cyclic order at a vertex, and the classes span the space, which is the direct sum of its
parts of given degree. The tripod vanishes in the space of open diagrams and the strut does not.
The two chord diagrams with two chords agree as open diagrams and differ as closed diagrams, where
chord diagrams may be rotated; among closed diagrams the two crossing chords are not zero, the
chord is not the diagram with two chords side by side, and the lollipop vanishes; the STU relation
holds for closed diagrams and fails for open ones.
Merging two legs of the tripod joins the new vertex to the leg that is left, to the former partner
of the second leg and to that of the first, in this cyclic order.
The four kinds of sites are told apart: the order of the legs is kept on an interval, where it may
not be reversed, a circle allows rotations, a link relation kills the tripod with legs of three
colours, which does not vanish for plain colours, and for one colour the link relations change
nothing. The chosen leg of a link relation has any free colour; the relations whose chosen leg has
the colour summed over are all the link relations, and a relation with the chosen leg of another
colour, plain or with link relations, is computed on two struts. With no sites the only diagram is
the empty one and the space is the ground ring. The separating statements use the functional that
counts the diagrams without trivalent vertices and the weight system of the Lie algebra of the cross
product.
In degree two of the closed diagrams the two chord diagrams are linearly independent, the tripod is
their difference, not the difference taken the other way round, and is not zero, and the chord
diagrams span the space of closed diagrams, so that its part of degree two has rank two. The
four chord diagrams with at most two chords are linearly independent; the part of degree zero of
the closed diagrams consists of the multiples of the empty diagram and does not contain the chord.
Among open diagrams two struts and the wheel with two spokes are linearly independent, a diagram
with two legs at one trivalent vertex and the lollipop vanish, and the part of degree zero
consists of the multiples of the empty diagram.
-/

namespace Jacobi

namespace TangleSpaceTest

open SmallDiagram TangleSpace

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-! ### The relations -/

/-- Identified diagrams have the same class. -/
theorem of_eq_of_iso {D E : TangleDiagram S} (h : TangleDiagram.Iso κ D E) :
    of k κ E = of k κ D :=
  of_iso h

/-- AS: reversing the cyclic order at a trivalent vertex changes the sign. -/
theorem of_swapSlots_eq_neg (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k κ (D.swapSlots v i j) = - of k κ D :=
  of_swapSlots D v hij

/-- IHX, for an edge joining slot `0` of `v` to slot `0` of another vertex `w`. -/
theorem of_eq_add_ihxSwap (D : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    of k κ D = of k κ (D.ihxSwap v w 1 hD (by decide))
      + of k κ (D.ihxSwap v w 2 hD (by decide)) :=
  of_ihx D hD hvw

/-- STU, for two legs that follow each other on an interval or on a circle. -/
theorem of_fuse_eq_sub (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    of k κ (D.fuse p q hpq) = of k κ D - of k κ (D.permLegs (Equiv.swap p q)) :=
  of_stu D hpq hs hl

/-- The link relation, for a free leg `ℓ` of any colour `t` and a colour `s` of kind
`circledAsterisk`: the diagrams in which `ℓ` is attached to the edge at a leg of colour `s`,
taken over all the legs of colour `s` other than `ℓ`, add up to zero. -/
theorem sum_of_fuse_eq_zero (D : TangleDiagram S) {s t : S} {ℓ : D.L}
    (hs : κ s = SiteKind.circledAsterisk)
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then of k κ (D.fuse v.1 ℓ v.2) else 0) = 0 :=
  of_link_of_mem D hs ht hℓ

/-- The link relations in the form of Bar-Natan, Le and Thurston, in which the chosen leg has the
colour `s` over whose legs the sum is taken, are all the link relations: the formal sums for a
chosen leg of any free colour are those for a chosen leg of colour `s`. Attaching the chosen leg
to an edge removes it from the legs, so its colour does not matter: it may be moved to the
colour `s` first. -/
theorem link_relators_eq_same_colour (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) :
    {x : TangleDiagram S →₀ k | ∃ (D : TangleDiagram S) (s t : S) (ℓ : D.L),
        κ s = SiteKind.circledAsterisk ∧
        (κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) ∧ ℓ ∈ D.legs t ∧
        x = ∑ v : {v : D.L // v ≠ ℓ},
          if v.1 ∈ D.legs s then Finsupp.single (D.fuse v.1 ℓ v.2) (1 : k) else 0} =
      {x | ∃ (D : TangleDiagram S) (s : S) (ℓ : D.L), κ s = SiteKind.circledAsterisk ∧
        ℓ ∈ D.legs s ∧
        x = ∑ v : {v : D.L // v ≠ ℓ},
          if v.1 ∈ D.legs s then Finsupp.single (D.fuse v.1 ℓ v.2) (1 : k) else 0} := by
  ext x
  constructor
  · rintro ⟨D, s, t, ℓ, hs, -, -, rfl⟩
    obtain ⟨D', ℓ', hℓ', h⟩ := exists_link_eq (k := k) D s ℓ
    exact ⟨D', s, ℓ', hs, hℓ', h.symm⟩
  · rintro ⟨D, s, ℓ, hs, hℓ, rfl⟩
    exact ⟨D, s, s, ℓ, hs, Or.inr hs, hℓ, rfl⟩

/-- The class of a diagram depends only on the cyclic order of the half-edges at a trivalent
vertex: two exchanges of slots, which turn the three slots, do not change it. -/
theorem of_swapSlots_swapSlots (D : TangleDiagram S) (v : D.V) :
    of k κ ((D.swapSlots v 0 1).swapSlots v 1 2) = of k κ D := by
  rw [of_swapSlots (D.swapSlots v 0 1) v (by decide), of_swapSlots D v (by decide), neg_neg]

/-- IHX for an edge joining any slot `i` of `v` to any slot `j` of another vertex `w`: the
restriction of the defining relation to the slots `0` is harmless. -/
theorem of_eq_add_of_pair_slots (D : TangleDiagram S) {v w : D.V} (hvw : v ≠ w) {i j : Fin 3}
    (h : D.graph.pair (Sum.inl (v, i)) = Sum.inl (w, j))
    (h1 : (D.graph.conj (Equiv.swap (Sum.inl (v, i + 2)) (Sum.inl (w, j + 1)))).LegLinked)
    (h2 : (D.graph.conj (Equiv.swap (Sum.inl (v, i + 2)) (Sum.inl (w, j + 2)))).LegLinked) :
    of k κ D = of k κ (D.withGraph _ h1) + of k κ (D.withGraph _ h2) := by
  have key := congrArg (ofGraph (k := k) κ D) (Diagram.cls_ihx_slots (R := k) D.graph hvw h)
  rw [map_add, ofGraph_cls κ D _ D.linked_leg, ofGraph_cls κ D _ h1, ofGraph_cls κ D _ h2] at key
  exact key

/-- A diagram with a loop, an edge joining two half-edges of one trivalent vertex, vanishes. -/
theorem of_eq_zero_of_loop [Invertible (2 : k)] (D : TangleDiagram S) {v : D.V} {i j : Fin 3}
    (h : D.graph.pair (Sum.inl (v, i)) = Sum.inl (v, j)) : of k κ D = 0 := by
  have key := congrArg (ofGraph (k := k) κ D) (Diagram.cls_eq_zero_of_loop (R := k) D.graph h)
  rw [ofGraph_cls κ D _ D.linked_leg, map_zero] at key
  exact key

/-- The classes of the diagrams span the space. -/
theorem span_range_of_eq_top : Submodule.span k (Set.range (of k κ)) = ⊤ :=
  span_range_of

/-- The strut is not zero in any space of diagrams with one site. -/
theorem of_strut_ne_zero (κ : Unit → SiteKind) : of ℚ κ strut ≠ 0 :=
  of_ne_zero_of_card_eq_zero ℚ κ strut rfl

/-! ### The grading -/

/-- The class of a diagram lies in the part of its degree. -/
theorem of_mem_degreePart (D : TangleDiagram S) : of k κ D ∈ degreePart k κ D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- Every element is a sum of homogeneous elements. -/
theorem iSup_degreePart : ⨆ n, degreePart k κ n = ⊤ := by
  rw [eq_top_iff, ← span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  exact Submodule.mem_iSup_of_mem D.degree (of_mem_degreePart D)

/-- The strut has degree one. -/
theorem of_strut_mem_degreePart (κ : Unit → SiteKind) : of ℚ κ strut ∈ degreePart ℚ κ 1 :=
  of_mem_degreePart strut

/-- The functional counting the diagrams with `n` chords vanishes in the other degrees. -/
theorem vertexFree_degreePart (κ : S → SiteKind) {n m : ℕ} (h : m ≠ n) :
    degreePart k κ m ≤ LinearMap.ker (vertexFree k κ (2 * n)) := by
  rw [degreePart, Submodule.span_le]
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
  rintro ⟨hV, hL⟩
  unfold TangleDiagram.degree at hD
  omega

/-- The strut, of degree one, does not lie in the part of degree two. -/
theorem of_strut_notMem_degreePart (κ : Unit → SiteKind) : of ℚ κ strut ∉ degreePart ℚ κ 2 := by
  intro h
  have h1 := vertexFree_degreePart (k := ℚ) κ (n := 1) (m := 2) (by decide) h
  rw [LinearMap.mem_ker, vertexFree_of] at h1
  revert h1
  simp [strut]

/-- Identified diagrams have the same degree. -/
theorem degree_eq_of_iso {D E : TangleDiagram S} (h : TangleDiagram.Iso κ D E) :
    E.degree = D.degree := by
  obtain ⟨f, g, -, -⟩ := h
  unfold TangleDiagram.degree
  rw [Fintype.card_congr f, Fintype.card_congr g]

/-- Merging two legs at a new trivalent vertex keeps the degree. -/
theorem degree_fuse (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) :
    (D.fuse p q hpq).degree = D.degree := by
  have h1 : Fintype.card {l : D.L // l ≠ q} = Fintype.card D.L - 1 := by
    rw [Fintype.card_subtype_compl (· = q), Fintype.card_subtype_eq]
  have h2 : 0 < Fintype.card D.L := Fintype.card_pos_iff.mpr ⟨q⟩
  change (Fintype.card (Option D.V) + Fintype.card {l : D.L // l ≠ q}) / 2
    = (Fintype.card D.V + Fintype.card D.L) / 2
  rw [Fintype.card_option, h1]
  congr 1
  omega

variable (k κ) in
/-- The projection onto the part of degree `n`: the class of a diagram of degree `n` is kept and
the classes of the diagrams of other degrees go to zero. The relations are homogeneous. -/
noncomputable def degreeProj (n : ℕ) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => if D.degree = n then of k κ D else 0)
    (fun D E h => by
      rw [degree_eq_of_iso h]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      change (if D.degree = n then of k κ (D.swapSlots v i j) else 0)
        = -(if D.degree = n then of k κ D else 0)
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      change (if D.degree = n then of k κ D else 0)
        = (if D.degree = n then of k κ (D.ihxSwap v w 1 hD (by decide)) else 0)
          + (if D.degree = n then of k κ (D.ihxSwap v w 2 hD (by decide)) else 0)
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun D s l₁ l₂ p q hpq hs hl => by
      rw [degree_fuse]
      change (if D.degree = n then of k κ (D.fuse p q hpq) else 0)
        = (if D.degree = n then of k κ D else 0)
          - (if D.degree = n then of k κ (D.permLegs (Equiv.swap p q)) else 0)
      split_ifs
      · exact of_stu D hpq hs hl
      · exact (sub_zero 0).symm)
    (fun D s ℓ hs hℓ => by
      simp only [degree_fuse]
      by_cases h : D.degree = n
      · simp only [if_pos h]
        exact of_link D hs hℓ
      · simp only [if_neg h, ite_self, Finset.sum_const_zero])

theorem degreeProj_of (n : ℕ) (D : TangleDiagram S) :
    degreeProj k κ n (of k κ D) = if D.degree = n then of k κ D else 0 :=
  lift_of _ _ _ _ _ _ D

/-- The parts of different degrees are independent. -/
theorem iSupIndep_degreePart : iSupIndep (degreePart k κ) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : ∀ y ∈ degreePart k κ n, degreeProj k κ n y = y := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨D, hD, rfl⟩
      rw [degreeProj_of, if_pos hD]
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb]
    · intro r a _ ha
      rw [map_smul, ha]
  have h2 : (⨆ j, ⨆ (_ : j ≠ n), degreePart k κ j) ≤ LinearMap.ker (degreeProj k κ n) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    rw [degreePart, Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, degreeProj_of, if_neg (hD ▸ hj)]
  rw [← h1 x hx]
  exact h2 hx'

/-- The space of diagrams is the direct sum of its parts of degree `n`. -/
theorem isInternal_degreePart : DirectSum.IsInternal (degreePart k κ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_degreePart
    iSup_degreePart

/-! ### Open diagrams -/

/-- The strut is not zero in the space of open diagrams. -/
theorem openSpace_strut_ne_zero :
    (of ℚ (fun _ : Unit => SiteKind.asterisk) strut : OpenSpace ℚ) ≠ (0 : OpenSpace ℚ) :=
  of_strut_ne_zero _

/-- Free legs are unordered: a diagram with permuted legs is identified with the diagram. -/
theorem iso_permLegs (D : TangleDiagram Unit) (σ : Equiv.Perm D.L) :
    TangleDiagram.Iso (fun _ : Unit => SiteKind.asterisk) D (D.permLegs σ) := by
  refine TangleDiagram.Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun x => ?_) (fun s => ?_)
  · have e : ∀ z : HalfEdge D.V D.L,
        TangleDiagram.halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) z = z := fun z => by
      rcases z with ⟨v, i⟩ | l <;> rfl
    exact (congrArg D.graph.pair (e x)).trans (e _).symm
  · have hmem : ∀ l : D.L, l ∈ D.legs s := fun l => by
      obtain ⟨t, ht⟩ := D.legs_cover l
      exact Subsingleton.elim t s ▸ ht
    change ((D.legs s).map σ).Perm ((D.legs s).map (Equiv.refl _))
    rw [List.perm_ext_iff_of_nodup ((D.legs_nodup s).map σ.injective)
      ((D.legs_nodup s).map (Equiv.refl _).injective)]
    intro a
    simp only [List.mem_map, Equiv.refl_apply, exists_eq_right]
    exact ⟨fun _ => hmem a, fun _ => ⟨σ.symm a, hmem _, by simp⟩⟩

/-- The class of an open diagram does not depend on the order of its legs. -/
theorem openSpace_of_permLegs (D : TangleDiagram Unit) (σ : Equiv.Perm D.L) :
    (of ℚ (fun _ : Unit => SiteKind.asterisk) (D.permLegs σ) : OpenSpace ℚ)
      = of ℚ (fun _ : Unit => SiteKind.asterisk) D :=
  of_iso (iso_permLegs D σ)

/-- Reversing the cyclic order at the vertex of the tripod gives a diagram identified with the
tripod, for unordered legs. -/
theorem tripod_iso_swapSlots :
    TangleDiagram.Iso (fun _ : Unit => SiteKind.asterisk) tripod (tripod.swapSlots () 1 2) := by
  refine ⟨Equiv.refl _, Equiv.swap (1 : Fin 3) (2 : Fin 3), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · change List.Perm [(0 : Fin 3), 1, 2]
      ([(0 : Fin 3), 1, 2].map (Equiv.swap (1 : Fin 3) (2 : Fin 3)))
    decide

/-- The tripod vanishes in the space of open diagrams, by antisymmetry. -/
theorem openSpace_tripod_eq_zero :
    (of ℚ (fun _ : Unit => SiteKind.asterisk) tripod : OpenSpace ℚ) = (0 : OpenSpace ℚ) := by
  have h1 : of ℚ (fun _ : Unit => SiteKind.asterisk) (tripod.swapSlots () 1 2)
      = - of ℚ (fun _ : Unit => SiteKind.asterisk) tripod := of_swapSlots tripod () (by decide)
  have h2 : of ℚ (fun _ : Unit => SiteKind.asterisk) (tripod.swapSlots () 1 2)
      = of ℚ (fun _ : Unit => SiteKind.asterisk) tripod := of_iso tripod_iso_swapSlots
  have h3 : (2 : ℚ) • of ℚ (fun _ : Unit => SiteKind.asterisk) tripod = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  have h4 := congrArg (fun x => (2⁻¹ : ℚ) • x) h3
  simpa [smul_smul] using h4

/-- The two chord diagrams with two chords are identified when their legs are free. -/
theorem parallelChords_iso_crossedChords :
    TangleDiagram.Iso (fun _ : Unit => SiteKind.asterisk) parallelChords crossedChords := by
  refine ⟨Equiv.refl _, Equiv.swap (1 : Fin 4) (2 : Fin 4), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · change List.Perm [(0 : Fin 4), 1, 2, 3]
      ([(0 : Fin 4), 1, 2, 3].map (Equiv.swap (1 : Fin 4) (2 : Fin 4)))
    decide

/-- The two chord diagrams with two chords have the same class as open diagrams. -/
theorem openSpace_parallel_eq_crossed :
    (of ℚ (fun _ : Unit => SiteKind.asterisk) crossedChords : OpenSpace ℚ)
      = of ℚ (fun _ : Unit => SiteKind.asterisk) parallelChords :=
  of_iso parallelChords_iso_crossedChords

/-- The edge of the tripod with two legs merged to which a half-edge belongs: the edge of the
leg `0` is `0`, the two edges joining the trivalent vertices are `1` and `2`, and the edge of
the new leg is `3`. -/
def fuseEdge : HalfEdge (Option Unit) {l : Fin 3 // l ≠ 2} → Fin 4
  | Sum.inl (some _, i) => ![0, 1, 2] i
  | Sum.inl (none, i) => ![3, 2, 1] i
  | Sum.inr l => if l.1 = 0 then 0 else 3

/-- The graph of the tripod with the legs `1` and `2` merged. -/
def fuseGraph : Diagram (Option Unit) {l : Fin 3 // l ≠ 2} :=
  (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2)).graph

theorem fuseEdge_surjective : Function.Surjective fuseEdge := by decide

theorem fuseEdge_eq_iff : ∀ x y : HalfEdge (Option Unit) {l : Fin 3 // l ≠ 2},
    fuseEdge x = fuseEdge y ↔ y = x ∨ y = fuseGraph.pair x := by
  decide

/-- In the tripod with the legs `1` and `2` merged, slot `0` of the new vertex is joined to the
leg that is left at the place of the leg `1`, slot `1` to the former partner of the leg `2` and
slot `2` to the former partner of the leg `1`: the cyclic order at the new vertex is (edge to the
skeleton, edge of `q`, edge of `p`). -/
theorem fuseGraph_pair_none :
    fuseGraph.pair (Sum.inl (none, 0)) = Sum.inr ⟨1, by decide⟩ ∧
      fuseGraph.pair (Sum.inl (none, 1)) = Sum.inl (some (), 2) ∧
      fuseGraph.pair (Sum.inl (none, 2)) = Sum.inl (some (), 1) := by
  decide

/-- The integral state sum of the tripod with two legs merged, its legs evaluated on the first
basis vector. -/
theorem so3Sum_tripod_fuse :
    (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2)).so3Sum
      (fun _ l => (l.map ![(1 : ℤ), 0, 0]).prod) = -2 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _
    (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2)) fuseEdge
    fuseEdge_surjective fuseEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The tripod with two legs merged, the wheel with two spokes, is not zero among open
diagrams. -/
theorem openSpace_fuse_tripod_ne_zero :
    (of ℚ (fun _ : Unit => SiteKind.asterisk)
      (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2)) : OpenSpace ℚ)
      ≠ (0 : OpenSpace ℚ) := by
  intro h
  have h1 := congrArg (so3Open ℚ fun i => ((![(1 : ℤ), 0, 0] i : ℤ) : ℚ)) h
  have h2 : (fun (_ : Unit) (l : List (Fin 3)) =>
      (l.map fun i => ((![(1 : ℤ), 0, 0] i : ℤ) : ℚ)).prod)
      = fun _ l => (((l.map ![(1 : ℤ), 0, 0]).prod : ℤ) : ℚ) := by
    funext _ l
    rw [Int.cast_list_prod, List.map_map]
    rfl
  rw [so3Open_of, h2, TangleDiagram.so3Sum_intCast, so3Sum_tripod_fuse, map_zero] at h1
  norm_num at h1

/-- The STU relation fails for open diagrams: the tripod with two legs merged is not the
difference of the tripod and the tripod with these legs exchanged. -/
theorem openSpace_fuse_sub_add_ne_zero :
    (of ℚ (fun _ : Unit => SiteKind.asterisk)
        (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2))
      - of ℚ (fun _ : Unit => SiteKind.asterisk) tripod
      + of ℚ (fun _ : Unit => SiteKind.asterisk)
        (tripod.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3))) : OpenSpace ℚ)
      ≠ (0 : OpenSpace ℚ) := by
  rw [openSpace_of_permLegs, sub_add_cancel]
  exact openSpace_fuse_tripod_ne_zero

/-- The same statement for the class of the formal combination: the STU combination of the
tripod is not zero among open diagrams. -/
theorem openSpace_mk_stu_ne :
    OpenSpace.mk ℚ (Finsupp.single (tripod.fuse (1 : Fin 3) (2 : Fin 3)
        (by decide : (1 : Fin 3) ≠ 2)) 1 - Finsupp.single tripod 1
      + Finsupp.single (tripod.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3))) 1)
      ≠ OpenSpace.mk ℚ 0 := by
  intro h
  apply openSpace_fuse_sub_add_ne_zero
  have h0 : OpenSpace.mk ℚ 0 = 0 := map_zero (TangleSpace.mk ℚ _)
  rw [h0] at h
  rw [← h]
  exact (((TangleSpace.mk ℚ (fun _ : Unit => SiteKind.asterisk)).map_add _ _).trans
    (congrArg (· + _) ((TangleSpace.mk ℚ (fun _ : Unit => SiteKind.asterisk)).map_sub _ _))).symm

/-! ### Closed diagrams -/

/-- The diagram with one chord is not zero in the space of closed diagrams. -/
theorem closedSpace_strut_ne_zero :
    (of ℚ (fun _ : Unit => SiteKind.circle) strut : ClosedSpace ℚ) ≠ (0 : ClosedSpace ℚ) :=
  of_strut_ne_zero _

/-- The strut with its two legs exchanged is identified with the strut, in any order of the
legs. -/
theorem strut_iso_permLegs (c : SiteKind) :
    TangleDiagram.Iso (fun _ : Unit => c) strut
      (strut.permLegs (Equiv.swap (0 : Fin 2) (1 : Fin 2))) := by
  refine ⟨Equiv.refl _, Equiv.swap (0 : Fin 2) (1 : Fin 2), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · exact SiteKind.SameLegs.refl c _

/-- Of the two closed diagrams of degree one, the one with a trivalent vertex vanishes by the STU
relation: it is the difference of the chord and the chord. -/
theorem closedSpace_fuse_strut_eq_zero :
    (of ℚ (fun _ : Unit => SiteKind.circle)
      (strut.fuse (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1)) : ClosedSpace ℚ)
      = (0 : ClosedSpace ℚ) := by
  rw [of_stu (k := ℚ) (κ := (fun _ : Unit => SiteKind.circle)) strut (s := ()) (l₁ := [])
    (l₂ := []) (p := (0 : Fin 2)) (q := (1 : Fin 2)) (by decide : (0 : Fin 2) ≠ 1) (Or.inr rfl) rfl,
    sub_eq_zero]
  exact (of_iso (strut_iso_permLegs SiteKind.circle)).symm

/-- The STU relation for the tripod on the Wilson loop. -/
theorem closedSpace_fuse_sub_add_eq_zero :
    (of ℚ (fun _ : Unit => SiteKind.circle)
        (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2))
      - of ℚ (fun _ : Unit => SiteKind.circle) tripod
      + of ℚ (fun _ : Unit => SiteKind.circle)
        (tripod.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3))) : ClosedSpace ℚ)
      = (0 : ClosedSpace ℚ) := by
  rw [of_stu (k := ℚ) (κ := (fun _ : Unit => SiteKind.circle)) tripod (s := ())
    (l₁ := [(0 : Fin 3)]) (l₂ := [])
    (p := (1 : Fin 3)) (q := (2 : Fin 3)) (by decide : (1 : Fin 3) ≠ 2) (Or.inr rfl) rfl]
  abel

/-- Rotating a chord diagram along the circle: two chords side by side and two nested chords
are identified. -/
theorem parallelChords_iso_nestedChords :
    TangleDiagram.Iso (fun _ : Unit => SiteKind.circle) parallelChords nestedChords := by
  refine ⟨Equiv.refl _, finRotate 4, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · change List.IsRotated [(0 : Fin 4), 1, 2, 3] ([(0 : Fin 4), 1, 2, 3].map (finRotate 4))
    exact ⟨1, by decide⟩

/-- Chord diagrams on the Wilson loop may be rotated. -/
theorem closedSpace_nested_eq_parallel :
    (of ℚ (fun _ : Unit => SiteKind.circle) nestedChords : ClosedSpace ℚ)
      = of ℚ (fun _ : Unit => SiteKind.circle) parallelChords :=
  of_iso parallelChords_iso_nestedChords

/-- The chord of a chord diagram to which a half-edge belongs, for two chords side by side. -/
def parallelEdge : HalfEdge Empty (Fin 4) → Fin 2
  | Sum.inl (v, _) => v.elim
  | Sum.inr l => ![0, 0, 1, 1] l

/-- The chord of a chord diagram to which a half-edge belongs, for two crossing chords. -/
def crossedEdge : HalfEdge Empty (Fin 4) → Fin 2
  | Sum.inl (v, _) => v.elim
  | Sum.inr l => ![0, 1, 0, 1] l

/-- The graph of two chords side by side. -/
def parallelGraph : Diagram Empty (Fin 4) := parallelChords.graph

/-- The graph of two crossing chords. -/
def crossedGraph : Diagram Empty (Fin 4) := crossedChords.graph

theorem parallelEdge_surjective : Function.Surjective parallelEdge := by decide

theorem parallelEdge_eq_iff : ∀ x y : HalfEdge Empty (Fin 4),
    parallelEdge x = parallelEdge y ↔ y = x ∨ y = parallelGraph.pair x := by decide

theorem crossedEdge_surjective : Function.Surjective crossedEdge := by decide

theorem crossedEdge_eq_iff : ∀ x y : HalfEdge Empty (Fin 4),
    crossedEdge x = crossedEdge y ↔ y = x ∨ y = crossedGraph.pair x := by decide

/-- The integral state sum on the Wilson loop of two chords side by side. -/
theorem so3Sum_parallelChords : parallelChords.so3Sum (fun _ => so3Loop ℤ) = 12 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ parallelChords parallelEdge parallelEdge_surjective
    parallelEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The integral state sum on the Wilson loop of two crossing chords. -/
theorem so3Sum_crossedChords : crossedChords.so3Sum (fun _ => so3Loop ℤ) = 6 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ crossedChords crossedEdge crossedEdge_surjective
    crossedEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The two chord diagrams with two chords differ as closed diagrams. -/
theorem closedSpace_parallel_sub_crossed_ne_zero :
    (of ℚ (fun _ : Unit => SiteKind.circle) parallelChords
      - of ℚ (fun _ : Unit => SiteKind.circle) crossedChords : ClosedSpace ℚ)
      ≠ (0 : ClosedSpace ℚ) := by
  intro h
  have h1 := congrArg (so3Closed ℚ) h
  rw [map_sub, so3Closed_of_intCast, so3Closed_of_intCast, so3Sum_parallelChords,
    so3Sum_crossedChords, map_zero] at h1
  norm_num at h1

/-- The classes of the two chord diagrams with two chords, as formal combinations, differ among
closed diagrams. -/
theorem closedSpace_mk_parallel_ne_crossed :
    ClosedSpace.mk ℚ (Finsupp.single parallelChords 1)
      ≠ ClosedSpace.mk ℚ (Finsupp.single crossedChords 1) := fun h =>
  closedSpace_parallel_sub_crossed_ne_zero (sub_eq_zero.mpr h)

/-- Closed diagrams of different degrees are different: the chord is not the diagram with two
chords side by side. -/
theorem closedSpace_strut_ne_parallel :
    (of ℚ (fun _ : Unit => SiteKind.circle) strut : ClosedSpace ℚ)
      ≠ of ℚ (fun _ : Unit => SiteKind.circle) parallelChords := by
  intro h
  have h1 := congrArg (vertexFree ℚ (fun _ : Unit => SiteKind.circle) 2) h
  rw [vertexFree_of, vertexFree_of, if_pos ⟨by decide, by decide⟩, if_neg (by decide)] at h1
  exact one_ne_zero h1

/-- The diagram with two crossing chords is not zero in the space of closed diagrams. -/
theorem closedSpace_crossed_ne_zero :
    (of ℚ (fun _ : Unit => SiteKind.circle) crossedChords : ClosedSpace ℚ)
      ≠ (0 : ClosedSpace ℚ) :=
  of_ne_zero_of_card_eq_zero ℚ _ crossedChords (by decide)

/-- The lollipop, a trivalent vertex with a loop joined to one point of the Wilson loop, is zero
in the space of closed diagrams. -/
theorem closedSpace_lollipop_eq_zero :
    (of ℚ (fun _ : Unit => SiteKind.circle) TangleDiagramTest.lollipop : ClosedSpace ℚ)
      = (0 : ClosedSpace ℚ) :=
  of_eq_zero_of_loop TangleDiagramTest.lollipop (v := ()) (i := 1) (j := 2) rfl

/-! ### The kinds of sites -/

/-- The graph of two nested chords. -/
def nestedGraph : Diagram Empty (Fin 4) := nestedChords.graph

/-- On an interval the order of the legs is kept: two chords side by side and two nested chords
are not identified. -/
theorem not_iso_interval_parallel_nested :
    ¬ TangleDiagram.Iso (fun _ : Unit => SiteKind.interval) parallelChords nestedChords := by
  rintro ⟨f, (g : Fin 4 ≃ Fin 4), hG, hl⟩
  have h1 : [(0 : Fin 4), 1, 2, 3] = [(0 : Fin 4), 1, 2, 3].map g := hl ()
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  have h2 : nestedGraph.pair (Sum.inr (g (0 : Fin 4))) = Sum.inr (g (1 : Fin 4)) :=
    TangleDiagram.Iso.pair_eq hG (Sum.inr (0 : Fin 4))
  rw [← h1.1, ← h1.2.1] at h2
  have key : ¬ (nestedGraph.pair (Sum.inr (0 : Fin 4)) = Sum.inr (1 : Fin 4)) := by decide
  exact key h2

/-- The link relation at the first leg of colour `0` of the two struts: with link relations on the
colour `0`, the tripod with legs of three colours vanishes. -/
theorem of_fuse_twoStruts_eq_zero :
    of ℚ ![SiteKind.circledAsterisk, SiteKind.asterisk, SiteKind.asterisk]
      (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)) = 0 := by
  have h := of_link (k := ℚ)
    (κ := ![SiteKind.circledAsterisk, SiteKind.asterisk, SiteKind.asterisk]) twoStruts
    (s := (0 : Fin 3)) (ℓ := (0 : Fin 4)) rfl
    (by decide : (0 : Fin 4) ∈ ([0, 1] : List (Fin 4)))
  have h' : ∑ v : {v : Fin 4 // v ≠ 0}, (if v.1 ∈ ([0, 1] : List (Fin 4)) then
      of ℚ ![SiteKind.circledAsterisk, SiteKind.asterisk, SiteKind.asterisk]
        (twoStruts.fuse v.1 (0 : Fin 4) v.2) else 0) = 0 := h
  rw [Fintype.sum_eq_single (⟨(1 : Fin 4), by decide⟩ : {v : Fin 4 // v ≠ 0}),
    if_pos (by decide)] at h'
  · exact h'
  · rintro ⟨v, hv⟩ hne
    refine if_neg ?_
    have key : ∀ v : Fin 4, v ≠ 0 → v ≠ 1 → v ∉ ([0, 1] : List (Fin 4)) := by decide
    exact key v hv fun h1 => hne (Subtype.ext h1)

/-- A link relation whose chosen leg has another colour than the one summed over, of either
free kind: with link relations on the colour `1`, take the leg `1` of the two struts, which has
the colour `0`. The colour `1` has one leg, the leg `2`, so the relation has one term, the
diagram in which the leg `1` is attached to the edge at the leg `2`: this tripod vanishes. -/
theorem of_fuse_twoStruts_other_colour_eq_zero (κ : Fin 3 → SiteKind)
    (h0 : κ 0 = SiteKind.asterisk ∨ κ 0 = SiteKind.circledAsterisk)
    (h1 : κ 1 = SiteKind.circledAsterisk) :
    of ℚ κ (twoStruts.fuse (2 : Fin 4) (1 : Fin 4) (by decide : (2 : Fin 4) ≠ 1)) = 0 := by
  have h := of_link_of_mem (k := ℚ) (κ := κ) twoStruts (s := (1 : Fin 3)) (t := (0 : Fin 3))
    (ℓ := (1 : Fin 4)) h1 h0 (by decide : (1 : Fin 4) ∈ ([0, 1] : List (Fin 4)))
  have h' : ∑ v : {v : Fin 4 // v ≠ 1}, (if v.1 ∈ ([2] : List (Fin 4)) then
      of ℚ κ (twoStruts.fuse v.1 (1 : Fin 4) v.2) else 0) = 0 := h
  rw [Fintype.sum_eq_single (⟨(2 : Fin 4), by decide⟩ : {v : Fin 4 // v ≠ 1}),
    if_pos (by decide)] at h'
  · exact h'
  · rintro ⟨v, hv⟩ hne
    refine if_neg ?_
    have key : ∀ v : Fin 4, v ≠ 2 → v ∉ ([2] : List (Fin 4)) := by decide
    exact key v fun h1 => hne (Subtype.ext h1)

/-- The tripod of the last test has one trivalent vertex and one leg of each of the three
colours. -/
theorem numLegs_fuse_twoStruts_other_colour :
    Fintype.card (twoStruts.fuse (2 : Fin 4) (1 : Fin 4) (by decide : (2 : Fin 4) ≠ 1)).V = 1 ∧
      ∀ s : Fin 3,
        (twoStruts.fuse (2 : Fin 4) (1 : Fin 4) (by decide : (2 : Fin 4) ≠ 1)).numLegs s = 1 := by
  refine ⟨rfl, ?_⟩
  decide

/-- The last test for a plain chosen leg: link relations on the colour `1` only. -/
theorem of_fuse_twoStruts_plain_leg_eq_zero :
    of ℚ ![SiteKind.asterisk, SiteKind.circledAsterisk, SiteKind.asterisk]
      (twoStruts.fuse (2 : Fin 4) (1 : Fin 4) (by decide : (2 : Fin 4) ≠ 1)) = 0 :=
  of_fuse_twoStruts_other_colour_eq_zero _ (Or.inl rfl) rfl

/-- The last test for a chosen leg of a colour with link relations, when all three colours have
link relations: no colour is plain. -/
theorem of_fuse_twoStruts_circled_leg_eq_zero :
    of ℚ ![SiteKind.circledAsterisk, SiteKind.circledAsterisk, SiteKind.circledAsterisk]
      (twoStruts.fuse (2 : Fin 4) (1 : Fin 4) (by decide : (2 : Fin 4) ≠ 1)) = 0 :=
  of_fuse_twoStruts_other_colour_eq_zero _ (Or.inr rfl) rfl

/-- The link relation in the case of Bar-Natan, Le and Thurston, in which the chosen leg has the
colour `s` over whose legs the sum is taken. -/
theorem sum_of_fuse_eq_zero_of_mem (D : TangleDiagram S) {s : S} {ℓ : D.L}
    (hs : κ s = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then of k κ (D.fuse v.1 ℓ v.2) else 0) = 0 :=
  sum_of_fuse_eq_zero D hs (Or.inr hs) hℓ

/-- The edge of the two struts with the legs of colour `0` merged to which a half-edge belongs:
slot `i` of the new vertex lies on the edge `i`. -/
def fuseStrutsEdge : HalfEdge (Option Empty) {l : Fin 4 // l ≠ 0} → Fin 3
  | Sum.inl (_, i) => i
  | Sum.inr l => ![0, 0, 1, 2] l.1

/-- The graph of the two struts with the legs of colour `0` merged. -/
def fuseStrutsGraph : Diagram (Option Empty) {l : Fin 4 // l ≠ 0} :=
  (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)).graph

theorem fuseStrutsEdge_surjective : Function.Surjective fuseStrutsEdge := by decide

theorem fuseStrutsEdge_eq_iff : ∀ x y : HalfEdge (Option Empty) {l : Fin 4 // l ≠ 0},
    fuseStrutsEdge x = fuseStrutsEdge y ↔ y = x ∨ y = fuseStrutsGraph.pair x := by
  decide

/-- The integral state sum of the tripod with legs of three colours, the leg of colour `s`
evaluated on the basis vector `s`. -/
theorem so3Sum_fuse_twoStruts :
    (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)).so3Sum
      (fun s l => (l.map fun i => if i = s then (1 : ℤ) else 0).prod) = 1 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _
    (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)) fuseStrutsEdge
    fuseStrutsEdge_surjective fuseStrutsEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- Without link relations the tripod with legs of three colours does not vanish. -/
theorem of_fuse_twoStruts_ne_zero :
    of ℚ ![SiteKind.asterisk, SiteKind.asterisk, SiteKind.asterisk]
      (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)) ≠ 0 := by
  intro h
  have hκ : ∀ s : Fin 3,
      ![SiteKind.asterisk, SiteKind.asterisk, SiteKind.asterisk] s = SiteKind.asterisk := by
    decide
  have h1 := congrArg (so3Lift ℚ ![SiteKind.asterisk, SiteKind.asterisk, SiteKind.asterisk]
    (fun s l => (l.map fun i => if i = s then (1 : ℚ) else 0).prod)
    (fun s => by rw [hκ s]; decide)
    (fun s l l' hl => by
      rw [hκ s] at hl
      exact (List.Perm.map _ (show l.Perm l' from hl)).prod_eq)
    (fun s hs => by rw [hκ s] at hs; rcases hs with h | h <;> cases h)) h
  have h2 : (fun (s : Fin 3) (l : List (Fin 3)) =>
      (l.map fun i => if i = s then (1 : ℚ) else 0).prod)
      = fun s l => (((l.map fun i => if i = s then (1 : ℤ) else 0).prod : ℤ) : ℚ) := by
    funext s l
    rw [Int.cast_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    simp
  rw [so3Lift_of, map_zero] at h1
  rw [h2, TangleDiagram.so3Sum_intCast, so3Sum_fuse_twoStruts] at h1
  norm_num at h1

/-- Site factors for an interval and two free colours: on the interval an entry of the product of
the matrices of the colours met along it, and at the colours `1` and `2` the coordinates `1` and
`2`. -/
def intervalFactor : Fin 3 → List (Fin 3) → ℤ :=
  ![so3Entry ℤ 1 2, fun l => (l.map fun i => if i = 1 then 1 else 0).prod,
    fun l => (l.map fun i => if i = 2 then 1 else 0).prod]

/-- The integral state sum of the tripod with one leg on an interval and two free legs. -/
theorem so3Sum_fuse_twoStruts_interval :
    (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)).so3Sum
      intervalFactor = 1 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _
    (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)) fuseStrutsEdge
    fuseStrutsEdge_surjective fuseStrutsEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- Link relations are imposed on free colours only: the tripod with one leg on an interval and two
legs of plain colours does not vanish. A link relation over the legs of the interval would have
this tripod as its only term. -/
theorem of_fuse_twoStruts_interval_ne_zero :
    of ℚ ![SiteKind.interval, SiteKind.asterisk, SiteKind.asterisk]
      (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)) ≠ 0 := by
  intro h
  have h1 := congrArg (so3Lift ℚ ![SiteKind.interval, SiteKind.asterisk, SiteKind.asterisk]
    (fun s l => ((intervalFactor s l : ℤ) : ℚ)) (by decide)
    (fun s l l' hl => by
      fin_cases s
      · exact congrArg (fun m => ((intervalFactor 0 m : ℤ) : ℚ)) (show l = l' from hl)
      · exact congrArg Int.cast (List.Perm.map _ (show l.Perm l' from hl)).prod_eq
      · exact congrArg Int.cast (List.Perm.map _ (show l.Perm l' from hl)).prod_eq)
    (fun s hs m₁ m₂ a b => by
      fin_cases s
      · change ∑ e, epsilon ℚ e b a * ((so3Entry ℤ 1 2 (m₁ ++ e :: m₂) : ℤ) : ℚ) =
          ((so3Entry ℤ 1 2 (m₁ ++ a :: b :: m₂) : ℤ) : ℚ) -
            ((so3Entry ℤ 1 2 (m₁ ++ b :: a :: m₂) : ℤ) : ℚ)
        simp only [← so3Entry_intCast]
        exact so3Entry_stu ℚ 1 2 m₁ m₂ a b
      · rcases hs with h | h <;> cases h
      · rcases hs with h | h <;> cases h)) h
  rw [so3Lift_of, map_zero, TangleDiagram.so3Sum_intCast, so3Sum_fuse_twoStruts_interval] at h1
  norm_num at h1

/-- There is a kind of free colour, with unordered legs, in whose spaces the tripod with legs of
three colours vanishes. -/
theorem exists_kind_of_fuse_twoStruts_eq_zero :
    ∃ c : SiteKind, (∀ l l' : List ℕ, c.SameLegs l l' ↔ l.Perm l') ∧
      of ℚ ![c, SiteKind.asterisk, SiteKind.asterisk]
        (twoStruts.fuse (1 : Fin 4) (0 : Fin 4) (by decide : (1 : Fin 4) ≠ 0)) = 0 :=
  ⟨SiteKind.circledAsterisk, fun _ _ => Iff.rfl, of_fuse_twoStruts_eq_zero⟩

/-- With one colour the link relations follow from AS and IHX: a formal combination of diagrams
vanishes in the space with link relations on its colour exactly when it vanishes in the space of
open diagrams. -/
theorem ker_mk_circledAsterisk :
    LinearMap.ker (TangleSpace.mk ℚ (fun _ : Unit => SiteKind.circledAsterisk)) =
      LinearMap.ker (TangleSpace.mk ℚ (fun _ : Unit => SiteKind.asterisk)) := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hker : ∀ κ : Unit → SiteKind,
      LinearMap.ker (TangleSpace.mk ℚ κ) = Submodule.span ℚ (TangleSpace.relators ℚ κ) :=
    fun κ => Submodule.ker_mkQ _
  rw [hker, hker]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ((((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hD, hvw, rfl⟩) |
      ⟨D, s, l₁, l₂, p, q, hpq, hs, hl, rfl⟩) | ⟨D, s, t, ℓ, hs, ht, hℓ, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨D, E, h, rfl⟩))))
    · exact Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨D, v, i, j, hij, rfl⟩))))
    · exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨D, v, w, hD, hvw, rfl⟩)))
    · rcases hs with h | h <;> cases h
    · rw [SetLike.mem_coe, ← hker, LinearMap.mem_ker, map_sum]
      have key := sum_fuse_eq_zero (k := ℚ) (κ := fun _ : Unit => SiteKind.asterisk) D ℓ Set.univ
        (fun _ _ _ _ => trivial)
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
      have hv : v.1 ∈ D.legs s := by
        obtain ⟨t, ht⟩ := D.legs_cover v.1
        exact Subsingleton.elim t s ▸ ht
      rw [if_pos hv, if_pos (Set.mem_univ _)]
      rfl
  · refine Submodule.span_mono ?_
    rintro x ((((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hD, hvw, rfl⟩) |
      ⟨D, s, l₁, l₂, p, q, hpq, hs, hl, rfl⟩) | ⟨D, s, t, ℓ, hs, ht, hℓ, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨D, E, h, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨D, v, i, j, hij, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨D, v, w, hD, hvw, rfl⟩))
    · rcases hs with h | h <;> cases h
    · cases hs

/-! ### No sites -/

/-- With no sites a diagram is empty: it has no leg, since each leg lies on a site, and no
trivalent vertex, since each is joined to a leg. A trivalent graph without legs is not a
diagram. -/
theorem isEmpty_of_isEmpty [IsEmpty S] (D : TangleDiagram S) : IsEmpty D.V ∧ IsEmpty D.L := by
  have hL : IsEmpty D.L := ⟨fun l => isEmptyElim (D.legs_cover l).choose⟩
  exact ⟨⟨fun v => hL.false (D.linked_leg v).choose⟩, hL⟩

/-- With no sites any two diagrams are identified. -/
theorem iso_of_isEmpty [IsEmpty S] (D E : TangleDiagram S) : TangleDiagram.Iso κ D E := by
  obtain ⟨hV, hL⟩ := isEmpty_of_isEmpty D
  obtain ⟨hV', hL'⟩ := isEmpty_of_isEmpty E
  refine ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, ?_, fun s => isEmptyElim s⟩
  ext x
  rcases x with ⟨v, _⟩ | l
  · exact isEmptyElim v
  · exact isEmptyElim l

/-- With no sites the space of diagrams is the ground ring: the functional that is `1` on the
empty diagram is a bijection onto `k`. Since every component of a diagram has a leg, the
trivalent graphs without legs contribute nothing. -/
theorem vertexFree_bijective_of_isEmpty [IsEmpty S] :
    Function.Bijective (vertexFree k κ 0) := by
  have hone : ∀ D : TangleDiagram S, vertexFree k κ 0 (of k κ D) = 1 := fun D => by
    obtain ⟨hV, hL⟩ := isEmpty_of_isEmpty D
    rw [vertexFree_of, if_pos ⟨Fintype.card_eq_zero, Fintype.card_eq_zero⟩]
  let D₀ : TangleDiagram S :=
    { V := Empty
      L := Empty
      graph :=
        { pair := Equiv.refl _
          pair_pair := fun _ => rfl
          pair_ne := fun x => by rcases x with ⟨v, _⟩ | l <;> contradiction }
      legs := fun _ => []
      legs_nodup := fun _ => List.nodup_nil
      legs_disjoint := fun _ _ _ => List.disjoint_nil_left _
      legs_cover := fun l => l.elim
      linked_leg := fun v => v.elim }
  have key : ∀ x : TangleSpace k κ, x = vertexFree k κ 0 x • of k κ D₀ := by
    intro x
    have hx : x ∈ Submodule.span k (Set.range (of k κ)) := by
      rw [span_range_of_eq_top]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hy
      rw [hone, one_smul]
      exact (of_eq_of_iso (iso_of_isEmpty D₀ D))
    | zero => rw [map_zero, zero_smul]
    | add y z _ _ hy hz => rw [map_add, add_smul, ← hy, ← hz]
    | smul c y _ hy => rw [map_smul, smul_assoc, ← hy]
  refine ⟨fun x y h => ?_, fun c => ⟨c • of k κ D₀, ?_⟩⟩
  · rw [key x, key y, h]
  · rw [map_smul, hone, smul_eq_mul, mul_one]

/-! ### Closed diagrams of degree at most two -/

/-- The tripod on the Wilson loop is the difference of the two chord diagrams with two chords:
two chords side by side minus two crossing chords, by the STU relation at the middle ends of the
chords. -/
theorem closedSpace_mk_tripod_eq_sub :
    ClosedSpace.mk ℚ (Finsupp.single tripod 1) =
      ClosedSpace.mk ℚ (Finsupp.single parallelChords 1 - Finsupp.single crossedChords 1) :=
  (of_tripod_eq_sub (k := ℚ)).trans
    ((TangleSpace.mk ℚ (fun _ : Unit => SiteKind.circle)).map_sub _ _).symm

/-- The tripod, which vanishes in the space of open diagrams, is not zero in the space of closed
diagrams. -/
theorem closedSpace_tripod_ne_zero :
    (of ℚ (fun _ : Unit => SiteKind.circle) tripod : ClosedSpace ℚ) ≠ (0 : ClosedSpace ℚ) := by
  rw [of_tripod_eq_sub]
  exact of_parallelChords_sub_of_crossedChords_ne_zero ℚ

/-- The tripod is not zero on an interval: its legs are not identified with the same legs read
backwards. -/
theorem of_tripod_interval_ne_zero :
    of ℚ (fun _ : Unit => SiteKind.interval) tripod ≠ 0 :=
  ComplementaryLemmas.IntervalTripod.of_interval_tripod_ne_zero

/-- The STU relation has a sign: the tripod on the Wilson loop is not the difference of the two
chord diagrams taken the other way round, two crossing chords minus two chords side by side. -/
theorem closedSpace_mk_tripod_ne_crossed_sub_parallel :
    ClosedSpace.mk ℚ (Finsupp.single tripod 1) ≠
      ClosedSpace.mk ℚ (Finsupp.single crossedChords 1 - Finsupp.single parallelChords 1) := by
  intro h
  have h1 : ClosedSpace.mk ℚ (Finsupp.single crossedChords 1 - Finsupp.single parallelChords 1) =
      of ℚ (fun _ : Unit => SiteKind.circle) crossedChords -
        of ℚ (fun _ : Unit => SiteKind.circle) parallelChords :=
    (TangleSpace.mk ℚ (fun _ : Unit => SiteKind.circle)).map_sub _ _
  have h2 : ClosedSpace.mk ℚ (Finsupp.single tripod 1) =
      of ℚ (fun _ : Unit => SiteKind.circle) parallelChords -
        of ℚ (fun _ : Unit => SiteKind.circle) crossedChords := of_tripod_eq_sub (k := ℚ)
  rw [h1, h2] at h
  apply closedSpace_parallel_sub_crossed_ne_zero
  have h3 : (2 : ℚ) • (of ℚ (fun _ : Unit => SiteKind.circle) parallelChords -
      of ℚ (fun _ : Unit => SiteKind.circle) crossedChords : ClosedSpace ℚ) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    abel
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The two chord diagrams with two chords are linearly independent in the space of closed
diagrams: the functional counting the chord diagrams with four ends takes the values `1`, `1` on
them and the weight system of the cross product the values `12`, `6`. -/
theorem closedSpace_linearIndependent_chords :
    LinearIndependent ℚ ![ClosedSpace.mk ℚ (Finsupp.single parallelChords 1),
      ClosedSpace.mk ℚ (Finsupp.single crossedChords 1)] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h' : a • of ℚ (fun _ : Unit => SiteKind.circle) parallelChords
      + b • of ℚ (fun _ : Unit => SiteKind.circle) crossedChords = 0 := h
  have h1 := congrArg (so3Closed ℚ) h'
  have h2 := congrArg (vertexFree ℚ (fun _ : Unit => SiteKind.circle) 4) h'
  rw [map_add, map_smul, map_smul, so3Closed_parallelChords, so3Closed_crossedChords, map_zero,
    smul_eq_mul, smul_eq_mul] at h1
  rw [map_add, map_smul, map_smul, vertexFree_of, vertexFree_of, if_pos ⟨by decide, by decide⟩,
    if_pos ⟨by decide, by decide⟩, map_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  constructor <;> linarith

/-- The chord diagrams, the closed diagrams without trivalent vertices, span the space of closed
diagrams: by the STU relations every closed diagram is a combination of chord diagrams. -/
theorem closedSpace_span_chordDiagrams :
    Submodule.span ℚ {x : ClosedSpace ℚ | ∃ E : TangleDiagram Unit, IsEmpty E.V ∧
      x = ClosedSpace.mk ℚ (Finsupp.single E 1)} = ⊤ := by
  rw [eq_top_iff, ← span_range_of (k := ℚ) (κ := fun _ : Unit => SiteKind.circle),
    Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  exact of_mem_span_isEmpty (fun _ => Or.inr rfl) D

/-- The part of degree two of the space of closed diagrams has rank at least two. -/
theorem two_le_rank_closedSpace_degreePart_two :
    (2 : Cardinal) ≤ Module.rank ℚ (degreePart ℚ (fun _ : Unit => SiteKind.circle) 2) := by
  have hli : LinearIndependent ℚ
      ![(⟨of ℚ (fun _ : Unit => SiteKind.circle) parallelChords,
          of_mem_degreePart parallelChords⟩ : degreePart ℚ (fun _ : Unit => SiteKind.circle) 2),
        ⟨of ℚ (fun _ : Unit => SiteKind.circle) crossedChords,
          of_mem_degreePart crossedChords⟩] := by
    refine LinearIndependent.of_comp (degreePart ℚ (fun _ : Unit => SiteKind.circle) 2).subtype ?_
    convert closedSpace_linearIndependent_chords using 1
    funext i
    fin_cases i <;> rfl
  simpa using hli.cardinal_lift_le_rank

/-- A chord diagram with two chords has them side by side or crossing. -/
theorem iso_parallelChords_or_crossedChords (D : TangleDiagram Unit) [IsEmpty D.V]
    (h : D.degree = 2) :
    TangleDiagram.Iso (fun _ => SiteKind.circle) D parallelChords ∨
      TangleDiagram.Iso (fun _ => SiteKind.circle) D crossedChords := by
  have hmem (l : D.L) : l ∈ D.legs () := by
    obtain ⟨s, hs⟩ := D.legs_cover l
    exact hs
  have hcard : Fintype.card D.L = 4 := by
    have h₀ : 2 ∣ D.graph.pair.support.card :=
      Equiv.Perm.two_dvd_card_support (by ext x; simp [sq])
    have h₁ : D.graph.pair.support = Finset.univ := by
      ext x
      simp [Equiv.Perm.mem_support, D.graph.pair_ne]
    rw [h₁, Finset.card_univ, Fintype.card_sum, Fintype.card_eq_zero, zero_add] at h₀
    rw [TangleDiagram.degree, Fintype.card_eq_zero, zero_add] at h
    omega
  let e := (D.legs_nodup ()).getEquivOfForallMemList _ hmem
  have hlen : (D.legs ()).length = 4 := by
    rw [← hcard, ← Fintype.card_congr e, Fintype.card_fin]
  let g : D.L ≃ Fin 4 := e.symm.trans (finCongr hlen)
  have hg : (D.legs ()).map g = [0, 1, 2, 3] := by
    refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
    have hi'' : i < (D.legs ()).length := by simpa using hi
    have h₁ : e ⟨i, hi''⟩ = (D.legs ())[i] := rfl
    rw [List.getElem_map, ← h₁]
    simp only [g, Equiv.trans_apply, Equiv.symm_apply_apply]
    have : i < 4 := hlen ▸ hi''
    interval_cases i <;> rfl
  have hπ (l : D.L) : ∃ m, D.graph.pair (Sum.inr l) = Sum.inr m := by
    rcases D.graph.pair (Sum.inr l) with ⟨v, -⟩ | m
    · exact isEmptyElim v
    · exact ⟨m, rfl⟩
  choose π hπ using hπ
  let τ (l : Fin 4) : Fin 4 := g (π (g.symm l))
  have h₁ (l) : τ (τ l) = l := by
    have h : π (π (g.symm l)) = g.symm l :=
      Sum.inr_injective (by rw [← hπ, ← hπ, D.graph.pair_pair])
    simp [τ, h]
  have h₂ (l) : τ l ≠ l := fun h => D.graph.pair_ne (Sum.inr (g.symm l))
    ((hπ _).trans (congrArg Sum.inr (g.symm_apply_eq.2 h.symm).symm))
  have key : ∀ σ : Equiv.Perm (Fin 4), (∀ l, σ (σ l) = l) → (∀ l, σ l ≠ l) →
      σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        σ = Equiv.swap 0 3 * Equiv.swap 1 2 := by decide
  have hiso (σ h h') (r : Equiv.Perm (Fin 4)) (hr : [0, 1, 2, 3].IsRotated ([0, 1, 2, 3].map r))
      (hσ : ∀ l, σ (r l) = r (τ l)) :
      TangleDiagram.Iso (fun _ => SiteKind.circle) D (chords σ h h') := by
    refine ⟨Equiv.equivEmpty _, g.trans r, Diagram.ext fun x => ?_, fun _ => ?_⟩
    · obtain ⟨v, -⟩ | l := x
      · exact v.elim
      · obtain ⟨l, rfl⟩ := r.surjective l
        change Sum.inr (σ (r l)) =
          Equiv.sumCongr _ (g.trans r) (D.graph.pair (Sum.inr (g.symm (r.symm (r l)))))
        rw [r.symm_apply_apply, hπ]
        exact congrArg Sum.inr (hσ l)
    · change List.IsRotated [0, 1, 2, 3] ((D.legs ()).map (r ∘ g))
      rwa [← List.map_map, hg]
  obtain h | h | h := key ⟨τ, τ, h₁, h₁⟩ h₁ h₂
  · exact .inl (hiso _ _ _ 1 (by decide) fun l => congr($h.symm l))
  · exact .inr (hiso _ _ _ 1 (by decide) fun l => congr($h.symm l))
  · have h' : ∀ l, (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) (finRotate 4 l) =
        finRotate 4 ((Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) l) := by decide
    exact .inl (hiso _ _ _ (finRotate 4) ⟨1, by decide⟩ fun l =>
      (h' l).trans (congrArg (finRotate 4) congr($h.symm l)))

/-- The part of degree two of the space of closed diagrams has rank two. -/
theorem rank_closedSpace_degreePart_two :
    Module.rank ℚ (degreePart ℚ (fun _ : Unit => SiteKind.circle) 2) = 2 := by
  refine le_antisymm ?_ two_le_rank_closedSpace_degreePart_two
  let P : Submodule ℚ (ClosedSpace ℚ) := .span ℚ {of ℚ _ parallelChords, of ℚ _ crossedChords}
  have hP : degreePart ℚ (fun _ : Unit => SiteKind.circle) 2 ≤ P := by
    rw [degreePart, Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    have h₁ := Submodule.mem_map_of_mem (f := degreeProj ℚ _ 2)
      (of_mem_span_isEmpty (k := ℚ) (κ := fun _ : Unit => SiteKind.circle) (fun _ => .inr rfl) D)
    rw [degreeProj_of, if_pos hD] at h₁
    refine (Submodule.map_span_le ..).2 ?_ h₁
    rintro _ ⟨E, hE, rfl⟩
    rw [degreeProj_of]
    split_ifs with h
    · obtain h | h := iso_parallelChords_or_crossedChords E h
      · exact of_iso (k := ℚ) h ▸ Submodule.subset_span (.inl rfl)
      · exact of_iso (k := ℚ) h ▸ Submodule.subset_span (.inr rfl)
    · exact zero_mem P
  refine (Submodule.rank_mono hP).trans ((rank_span_le _).trans ?_)
  exact (Cardinal.mk_insert_le).trans (by simp; norm_num)

/-- The part of degree zero of the space of closed diagrams consists of the multiples of the
empty diagram, the Wilson loop without chords. -/
theorem closedSpace_eq_smul_empty_of_mem_degreePart_zero {x : ClosedSpace ℚ}
    (hx : x ∈ degreePart ℚ (fun _ : Unit => SiteKind.circle) 0) :
    ∃ c : ℚ, x = c • ClosedSpace.mk ℚ (Finsupp.single (TangleDiagram.empty Unit) 1) :=
  ⟨_, eq_smul_of_empty_of_mem_degreePart_zero ℚ _ hx⟩

/-- The four chord diagrams with at most two chords, the empty diagram, the chord, two chords
side by side and two crossing chords, are linearly independent in the space of closed diagrams:
the functionals counting the chord diagrams with no, two and four ends separate the numbers of
chords, and the weight system of the cross product separates the last two. -/
theorem closedSpace_linearIndependent_chords_le_two :
    LinearIndependent ℚ ![ClosedSpace.mk ℚ (Finsupp.single (TangleDiagram.empty Unit) 1),
      ClosedSpace.mk ℚ (Finsupp.single strut 1),
      ClosedSpace.mk ℚ (Finsupp.single parallelChords 1),
      ClosedSpace.mk ℚ (Finsupp.single crossedChords 1)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_four] at hg
  have h' : g 0 • of ℚ (fun _ : Unit => SiteKind.circle) (TangleDiagram.empty Unit)
      + g 1 • of ℚ (fun _ : Unit => SiteKind.circle) strut
      + g 2 • of ℚ (fun _ : Unit => SiteKind.circle) parallelChords
      + g 3 • of ℚ (fun _ : Unit => SiteKind.circle) crossedChords = 0 := hg
  have h0 := congrArg (vertexFree ℚ (fun _ : Unit => SiteKind.circle) 0) h'
  have h2 := congrArg (vertexFree ℚ (fun _ : Unit => SiteKind.circle) 2) h'
  have h4 := congrArg (vertexFree ℚ (fun _ : Unit => SiteKind.circle) 4) h'
  have hs := congrArg (so3Closed ℚ) h'
  simp only [map_add, map_smul, map_zero, vertexFree_of, smul_eq_mul] at h0 h2 h4
  rw [if_pos ⟨by decide, by decide⟩, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    at h0
  rw [if_neg (by decide), if_pos ⟨by decide, by decide⟩, if_neg (by decide), if_neg (by decide)]
    at h2
  rw [if_neg (by decide), if_neg (by decide), if_pos ⟨by decide, by decide⟩,
    if_pos ⟨by decide, by decide⟩] at h4
  have e0 : g 0 = 0 := by linarith
  have e1 : g 1 = 0 := by linarith
  rw [e0, e1, zero_smul, zero_smul, zero_add, zero_add, map_add, map_smul, map_smul,
    so3Closed_parallelChords, so3Closed_crossedChords, map_zero, smul_eq_mul, smul_eq_mul] at hs
  have e2 : g 2 = 0 := by linarith
  have e3 : g 3 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

/-- The chord is not of degree zero in the space of closed diagrams: an element of degree zero
is a multiple of the empty diagram, and the chord is not. -/
theorem closedSpace_mk_strut_notMem_degreePart_zero :
    ClosedSpace.mk ℚ (Finsupp.single strut 1)
      ∉ degreePart ℚ (fun _ : Unit => SiteKind.circle) 0 := by
  intro h
  obtain ⟨c, hc⟩ := closedSpace_eq_smul_empty_of_mem_degreePart_zero h
  have h2 := congrArg (vertexFree ℚ (fun _ : Unit => SiteKind.circle) 2) hc
  have h2' : vertexFree ℚ (fun _ : Unit => SiteKind.circle) 2
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
      = c • vertexFree ℚ (fun _ : Unit => SiteKind.circle) 2
        (of ℚ (fun _ : Unit => SiteKind.circle) (TangleDiagram.empty Unit)) := by
    rw [← map_smul]
    exact h2
  rw [vertexFree_of, vertexFree_of, if_pos ⟨by decide, by decide⟩, if_neg (by decide),
    smul_zero] at h2'
  exact one_ne_zero h2'

/-! ### Open diagrams of low degree -/

/-- Two struts and the wheel with two spokes are linearly independent in the space of open
diagrams: the functional counting the diagrams without trivalent vertices sees only the struts,
and the wheel is not zero. -/
theorem openSpace_linearIndependent_chords_wheel :
    LinearIndependent ℚ ![OpenSpace.mk ℚ (Finsupp.single parallelChords 1),
      OpenSpace.mk ℚ (Finsupp.single
        (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2)) 1)] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h' : a • of ℚ (fun _ : Unit => SiteKind.asterisk) parallelChords
      + b • of ℚ (fun _ : Unit => SiteKind.asterisk)
        (tripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide : (1 : Fin 3) ≠ 2)) = 0 := h
  have hv : Fintype.card (tripod.fuse (1 : Fin 3) (2 : Fin 3)
      (by decide : (1 : Fin 3) ≠ 2)).V ≠ 0 :=
    (Fintype.card_pos_iff.mpr ⟨(none : Option Unit)⟩).ne'
  have h2 := congrArg (vertexFree ℚ (fun _ : Unit => SiteKind.asterisk) 4) h'
  rw [map_add, map_smul, map_smul, vertexFree_of, vertexFree_of, if_pos ⟨by decide, by decide⟩,
    if_neg (fun h => hv h.1), map_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
    add_zero] at h2
  refine ⟨h2, ?_⟩
  rw [h2, zero_smul, zero_add] at h'
  exact (smul_eq_zero.mp h').resolve_right openSpace_fuse_tripod_ne_zero

/-- An open diagram with two legs at one trivalent vertex vanishes: the legs are free, so that
exchanging the two legs gives the same diagram, with the cyclic order at the vertex reversed. -/
theorem openSpace_of_eq_zero_of_two_legs (D : TangleDiagram Unit) {v : D.V} {l₁ l₂ : D.L}
    (h₁ : D.graph.pair (Sum.inl (v, 1)) = Sum.inr l₁)
    (h₂ : D.graph.pair (Sum.inl (v, 2)) = Sum.inr l₂) :
    (of ℚ (fun _ : Unit => SiteKind.asterisk) D : OpenSpace ℚ) = (0 : OpenSpace ℚ) := by
  have hiso : TangleDiagram.Iso (fun _ : Unit => SiteKind.asterisk) D (D.swapSlots v 1 2) := by
    refine TangleDiagram.Iso.of_pair (Equiv.refl _) (Equiv.swap l₁ l₂) (fun x => ?_) (fun s => ?_)
    · have hh : ∀ y : HalfEdge D.V D.L,
          TangleDiagram.halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap l₁ l₂) y
            = Equiv.swap (Sum.inr l₁) (Sum.inr l₂) y := by
        rintro (⟨w, i⟩ | m)
        · exact (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr).symm
        · exact (Sum.inr_injective.swap_apply l₁ l₂ m).symm
      have hπ := D.graph.pair_pair
      have aux : ∀ a b : HalfEdge D.V D.L, D.graph.pair a ≠ a → D.graph.pair a ≠ b →
          D.graph.pair b ≠ a → D.graph.pair b ≠ b →
          Equiv.swap a b (D.graph.pair (Equiv.swap a b
            (Equiv.swap (D.graph.pair a) (D.graph.pair b) x)))
            = Equiv.swap (D.graph.pair a) (D.graph.pair b) (D.graph.pair x) := by
        intro a b h1 h2 h3 h4
        by_cases ha : x = a
        · subst ha
          rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h3), Equiv.swap_apply_left x b,
            Equiv.swap_apply_of_ne_of_ne h3 h4,
            Equiv.swap_apply_left (D.graph.pair x) (D.graph.pair b)]
        by_cases hb : x = b
        · subst hb
          rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) (Ne.symm h4), Equiv.swap_apply_right a x,
            Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_right (D.graph.pair a) (D.graph.pair x)]
        by_cases hpa : x = D.graph.pair a
        · subst hpa
          rw [Equiv.swap_apply_left (D.graph.pair a) (D.graph.pair b),
            Equiv.swap_apply_of_ne_of_ne h3 h4, hπ, Equiv.swap_apply_right a b, hπ,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h3)]
        by_cases hpb : x = D.graph.pair b
        · subst hpb
          rw [Equiv.swap_apply_right (D.graph.pair a) (D.graph.pair b),
            Equiv.swap_apply_of_ne_of_ne h1 h2, hπ, Equiv.swap_apply_left a b, hπ,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) (Ne.symm h4)]
        · have hy1 : D.graph.pair x ≠ a := fun h => hpa (by rw [← h, hπ])
          have hy2 : D.graph.pair x ≠ b := fun h => hpb (by rw [← h, hπ])
          have hy3 : D.graph.pair x ≠ D.graph.pair a := fun h => ha (D.graph.pair.injective h)
          have hy4 : D.graph.pair x ≠ D.graph.pair b := fun h => hb (D.graph.pair.injective h)
          rw [Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_of_ne_of_ne ha hb,
            Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne hy3 hy4]
      have key := aux (Sum.inl (v, 1)) (Sum.inl (v, 2)) (by rw [h₁]; exact Sum.inr_ne_inl)
        (by rw [h₁]; exact Sum.inr_ne_inl) (by rw [h₂]; exact Sum.inr_ne_inl)
        (by rw [h₂]; exact Sum.inr_ne_inl)
      rw [h₁, h₂] at key
      have e1 : (D.swapSlots v 1 2).graph.pair
            (TangleDiagram.halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap l₁ l₂) x)
          = Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) (D.graph.pair
            (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))
              (Equiv.swap (Sum.inr l₁) (Sum.inr l₂) x))) := by
        rw [← hh x]
        rfl
      exact e1.trans (key.trans (hh _).symm)
    · have hmem : ∀ l : D.L, l ∈ D.legs s := fun l => by
        obtain ⟨t, ht⟩ := D.legs_cover l
        exact Subsingleton.elim t s ▸ ht
      change (D.legs s).Perm ((D.legs s).map (Equiv.swap l₁ l₂))
      rw [List.perm_ext_iff_of_nodup (D.legs_nodup s)
        ((D.legs_nodup s).map (Equiv.swap l₁ l₂).injective)]
      intro a
      simp only [List.mem_map]
      exact ⟨fun _ => ⟨Equiv.swap l₁ l₂ a, hmem _, Equiv.swap_apply_self l₁ l₂ a⟩,
        fun _ => hmem a⟩
  have h1 : of ℚ (fun _ : Unit => SiteKind.asterisk) (D.swapSlots v 1 2)
      = - of ℚ (fun _ : Unit => SiteKind.asterisk) D := of_swapSlots D v (by decide)
  have h2 : of ℚ (fun _ : Unit => SiteKind.asterisk) (D.swapSlots v 1 2)
      = of ℚ (fun _ : Unit => SiteKind.asterisk) D := of_iso hiso
  have h3 : (2 : ℚ) • of ℚ (fun _ : Unit => SiteKind.asterisk) D = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The lollipop, a trivalent vertex with a loop and one leg, is zero in the space of open
diagrams. -/
theorem openSpace_lollipop_eq_zero :
    (of ℚ (fun _ : Unit => SiteKind.asterisk) TangleDiagramTest.lollipop : OpenSpace ℚ)
      = (0 : OpenSpace ℚ) :=
  of_eq_zero_of_loop TangleDiagramTest.lollipop (v := ()) (i := 1) (j := 2) rfl

/-- The part of degree zero of the space of open diagrams consists of the multiples of the empty
diagram. -/
theorem openSpace_eq_smul_empty_of_mem_degreePart_zero {x : OpenSpace ℚ}
    (hx : x ∈ degreePart ℚ (fun _ : Unit => SiteKind.asterisk) 0) :
    ∃ c : ℚ, x = c • OpenSpace.mk ℚ (Finsupp.single (TangleDiagram.empty Unit) 1) :=
  ⟨_, eq_smul_of_empty_of_mem_degreePart_zero ℚ _ hx⟩

end TangleSpaceTest

end Jacobi
