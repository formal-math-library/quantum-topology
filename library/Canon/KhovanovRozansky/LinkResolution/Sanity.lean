import Canon.KhovanovRozansky.LinkResolution
import Canon.KhovanovRozansky.ClosedGraph.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.KhovanovRozansky.ResolutionCohomology
import Canon.Lemmas.KhovanovRozansky.OneCrossing
import Canon.Lemmas.KhovanovRozansky.SlOneResolution
import Canon.Lemmas.KhovanovRozansky.Subdivision
import Canon.KhovanovRozansky.CrossingExpansion.Sanity
import Canon.KhovanovRozansky.TensorPowerGrading.Sanity

/-!
# Tests for the resolutions of an oriented link diagram

The resolutions of a link diagram are tested on the diagrams without crossings and on the diagram
of the unknot with one crossing.  A resolution has a wide edge at each crossing where it is the
resolution `Γ¹`, two arcs at each of the others and one arc for each component without
crossings; all the resolutions of a diagram have the same parity.  The resolution `Γ¹` of the
diagram of the unknot with one crossing is the wide edge with two thin loops, each returning to
the wide edge on the side on which it left, and the resolution `Γ⁰` is two circles.

The marks of a wide edge and the arcs of `Γ⁰` are read off the strands: `x₁` and `x₂` lie on the
arcs along which the strands leave the crossing, `x₁` on the left, and every arc of `Γ⁰` runs
from an arriving strand to the leaving strand next to it.  In the diagram of the trefoil, where
the arcs at a crossing are four different ones, this fixes the direction of every arc.

For `n = 2` the cohomology of a resolution has total dimension `2 ^ k`, where `k` circles are
left when the wide edges are deleted, and the factorization of a resolution has no cohomology in
the parity other than `p(Γ)`.  For `n = 1` a resolution with a wide edge has no cohomology and
the oriented resolution has `ℚ` in degree `0`.

With the exponents `α(Γ)` of the crossings the resolutions give the polynomial of the link: for
`n = 1` it is `1` for every diagram, and for `n = 2` it is `q + q⁻¹` for both diagrams of the
unknot with one crossing and the unnormalised Jones polynomial for the trefoil.
-/

namespace KhovanovRozansky

section resolution

open ClosedGraph

open scoped TensorProduct DirectSum

/-- Property. The wide edges of a resolution are the crossings at which it is the resolution
`Γ¹`. -/
theorem resolution_wide_length (D : Diagram.PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) :
    (resolution D o s).wide.length = (List.finRange D.numCrossings).countP s := by
  show (resolutionWide D o s).length = _
  rw [resolutionWide, List.length_map, List.countP_eq_length_filter]

/-- Property. A resolution has two arcs for each crossing at which it is the resolution `Γ⁰`, and
one for each component without crossings. -/
theorem resolution_arcs_length (D : Diagram.PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) :
    (resolution D o s).arcs.length
      = 2 * (List.finRange D.numCrossings).countP (fun c => !s c) + D.loops := by
  show (resolutionArcs D o s).length = _
  rw [resolutionArcs, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, List.countP_eq_length_filter]
  simp [mul_comm]

/-- Property. A resolution has no loops without marks: every component carries a mark. -/
theorem resolution_loops (D : Diagram.PD) (o : D.Orientation) (s : Fin D.numCrossings → Bool) :
    (resolution D o s).loops = 0 :=
  rfl

/-- In every resolution of a diagram the relation `Follows` is the same: a mark follows another
when the two lie on the same side of a crossing, one on the strand arriving and one on the
strand leaving, or when both are the mark of a component without crossings. -/
theorem resolution_follows_iff (D : Diagram.PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) (m m' : D.Edge) :
    (resolution D o s).Follows m m' ↔
      (∃ c, (resolutionMarks D o c 3 = m ∧ resolutionMarks D o c 0 = m') ∨
        (resolutionMarks D o c 2 = m ∧ resolutionMarks D o c 1 = m')) ∨
      ∃ l, loopArc D l = m ∧ loopArc D l = m' := by
  show ((m', m) ∈ resolutionArcs D o s ∨ ∃ t ∈ resolutionWide D o s, _) ↔ _
  simp only [resolutionArcs, resolutionWide, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ((⟨c, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨l, h1, h2⟩) | ⟨t, ⟨c, -, rfl⟩, h⟩)
    · exact Or.inl ⟨c, Or.inl ⟨h2.symm, h1.symm⟩⟩
    · exact Or.inl ⟨c, Or.inr ⟨h2.symm, h1.symm⟩⟩
    · exact Or.inr ⟨l, h2, h1⟩
    · exact Or.inl ⟨c, h⟩
  · rintro (⟨c, h⟩ | ⟨l, h1, h2⟩)
    · cases hs : s c
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨c, hs, Or.inl ⟨h2.symm, h1.symm⟩⟩)
        · exact Or.inl (Or.inl ⟨c, hs, Or.inr ⟨h2.symm, h1.symm⟩⟩)
      · exact Or.inr ⟨_, ⟨c, hs, rfl⟩, h⟩
    · exact Or.inl (Or.inr ⟨l, h2, h1⟩)

/-- Property. All the resolutions of an oriented link diagram have the same parity. -/
theorem parity_resolution (D : Diagram.PD) (o : D.Orientation)
    (s s' : Fin D.numCrossings → Bool) :
    (resolution D o s).parity = (resolution D o s').parity := by
  have h : (resolution D o s).Follows = (resolution D o s').Follows := by
    funext m m'
    exact propext ((resolution_follows_iff D o s m m').trans
      (resolution_follows_iff D o s' m m').symm)
  rw [parity, parity, h]
  rfl

/-- Property. A wide edge of a resolution stands at a crossing `c` where the resolution is `Γ¹`.
When the strands leave `c` at the ends `i` and `i + 1`, counted counterclockwise, its marks `x₁`
and `x₂` lie on the arcs at the ends `i + 1` and `i`, along which the strands leave, and `x₃` and
`x₄` on the arcs at the ends `i + 3` and `i + 2`, along which they arrive: `x₁` and `x₄` are on
the left of the strands. -/
theorem exists_out_of_mem_wide_resolution (D : Diagram.PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) (t : Fin 4 → D.Edge) (ht : t ∈ (resolution D o s).wide) :
    ∃ c i, s c = true ∧ o.out (c, i) = true ∧ o.out (c, i + 1) = true ∧
      t = ![D.edgeOf (c, i + 1), D.edgeOf (c, i), D.edgeOf (c, i + 3), D.edgeOf (c, i + 2)] := by
  have ht' : t ∈ resolutionWide D o s := ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht'
  exact ⟨c, linkOutIndex D o c, (List.mem_filter.1 hc).2,
    (out_iff_linkOutIndex D o c _).2 (Or.inr rfl), (out_iff_linkOutIndex D o c _).2 (Or.inl rfl),
    rfl⟩

/-- Property. An arc of a resolution is a component without crossings of the diagram, or it lies
at a crossing `c` where the resolution is `Γ⁰` and follows the strands: it starts at the mark on
an arc along which a strand arrives at `c` and ends at the mark on the arc along which a strand
leaves `c` at a neighbouring end. -/
theorem exists_out_of_mem_arcs_resolution (D : Diagram.PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) (p : D.Edge × D.Edge) (hp : p ∈ (resolution D o s).arcs) :
    (∃ l, p = (loopArc D l, loopArc D l)) ∨
      ∃ c i j, s c = false ∧ o.out (c, i) = true ∧ o.out (c, j) = false ∧
        (j = i + 1 ∨ i = j + 1) ∧ p = (D.edgeOf (c, i), D.edgeOf (c, j)) := by
  have hp' : p ∈ resolutionArcs D o s := hp
  rcases List.mem_append.1 hp' with h | h
  · obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 h
    have hs : s c = false := by simpa using (List.mem_filter.1 hc).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    refine Or.inr ?_
    rcases hpc with rfl | rfl
    · exact ⟨c, linkOutIndex D o c + 1, linkOutIndex D o c + 2, hs,
        (out_iff_linkOutIndex D o c _).2 (Or.inl rfl),
        (out_eq_false_iff_linkOutIndex D o c _).2 (Or.inl rfl), Or.inl (by ring), rfl⟩
    · exact ⟨c, linkOutIndex D o c, linkOutIndex D o c + 3, hs,
        (out_iff_linkOutIndex D o c _).2 (Or.inr rfl),
        (out_eq_false_iff_linkOutIndex D o c _).2 (Or.inr rfl),
        Or.inr (by generalize linkOutIndex D o c = r; revert r; decide), rfl⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨l, rfl⟩

/-- Property. The graphs of the source are recovered as the resolutions of planar diagrams: for
`n = 2` the cohomology of every resolution of a planar oriented link diagram has the dimension
`2 ^ k`, where `k` is the number of circles left when its wide edges are deleted. -/
theorem finrank_cohomology_resolution_of_isPlanar (D : Diagram.PD) (o : D.Orientation)
    (h : D.IsPlanar) (s : Fin D.numCrossings → Bool) :
    Module.finrank ℚ (⨁ j : ℤ, (resolution D o s).cohomology 2 j)
      = 2 ^ (resolution D o s).numCirclesDeletingWideEdges := by
  obtain ⟨e⟩ := nonempty_cohomology_resolution_linearEquiv D o h s
  rw [e.finrank_eq, (finite_and_finrank_tensorPower_cohomologyRing _).2]

/-- Property. The factorization of a graph of the source has cohomology only in the parity
`p(Γ)`: for `n = 2` the factorization of every resolution of a planar oriented link diagram has
no cohomology in the other parity. -/
theorem subsingleton_cohomology_factorization_resolution_of_isPlanar (D : Diagram.PD)
    (o : D.Orientation) (h : D.IsPlanar) (s : Fin D.numCrossings → Bool) (j : ℤ) :
    Subsingleton (((resolution D o s).factorization 2).cohomology
      (((resolution D o s).parity : ZMod 2) + 1) j) := by
  refine (resolution D o s).subsingleton_cohomology_of_ne rfl ?_ j
  rw [wide_length_add_numCircles_resolution D o h s]
  generalize (((resolution D o s).parity : ℕ) : ZMod 2) = x
  revert x
  decide

/-- A diagram without crossings has as many arcs as components. -/
theorem natCard_edge_of_numCrossings_eq_zero (D : Diagram.PD) (h : D.numCrossings = 0) :
    Nat.card D.Edge = D.loops := by
  have hD : IsEmpty D.Dart := ⟨fun d => absurd d.1.isLt (by omega)⟩
  have hQ : IsEmpty (Quotient D.edgeSetoid) :=
    ⟨fun q => Quotient.inductionOn (motive := fun _ => False) q fun d => hD.elim d⟩
  show Nat.card (Quotient D.edgeSetoid ⊕ Fin D.loops) = D.loops
  rw [Nat.card_congr (Equiv.emptySum (Quotient D.edgeSetoid) (Fin D.loops)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Value. The resolution of a diagram without crossings consists of its components: it has as
many circles as the diagram has components. -/
theorem numCirclesDeletingWideEdges_resolution_of_numCrossings_eq_zero (D : Diagram.PD)
    (o : D.Orientation) (s : Fin D.numCrossings → Bool) (h : D.numCrossings = 0) :
    (resolution D o s).numCirclesDeletingWideEdges = D.loops := by
  have hJ : ∀ m m', (resolution D o s).Joined m m' → m = m' := by
    intro m m'
    show ((m', m) ∈ resolutionArcs D o s ∨ ∃ t ∈ resolutionWide D o s, _) → _
    simp only [resolutionArcs, resolutionWide, List.mem_append, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq]
    rintro ((⟨c, -⟩ | ⟨l, h1, h2⟩) | ⟨t, ⟨c, -⟩, -⟩)
    · exact absurd c.isLt (by omega)
    · exact h2.symm.trans h1
    · exact absurd c.isLt (by omega)
  rw [numCirclesDeletingWideEdges, natCard_quot_of_imp_eq _ hJ,
    natCard_edge_of_numCrossings_eq_zero D h]
  rfl

section kink

open Diagram.Example

/-- In the diagram of the unknot with one crossing the strands leave the crossing at the ends
`1` and `2`. -/
theorem linkOutIndex_kink (c : Fin 1) : linkOutIndex kink kinkOrientation c = 1 := by
  have h : ∀ c : Fin 1, linkOutIndex kink kinkOrientation c = (1 : ZMod 4) := by
    unfold linkOutIndex
    decide
  exact h c

/-- The diagram of the unknot with one crossing has two arcs. -/
theorem kink_edge_cases (m : kink.Edge) :
    m = kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)) ∨ m = kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)) := by
  revert m
  decide

/-- The marks around the crossing of the diagram of the unknot with one crossing: one arc
leaves the crossing on the left and returns to it on the left, the other on the right. -/
theorem resolutionMarks_kink (c : Fin 1) :
    resolutionMarks kink kinkOrientation c
      = ![kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)),
          kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), kink.edgeOf ((0 : Fin 1), (2 : ZMod 4))] := by
  have h : ∀ c : Fin 1, resolutionMarks kink kinkOrientation c
      = ![kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)), kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)),
          kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)), kink.edgeOf ((0 : Fin 1), (2 : ZMod 4))] := by
    unfold resolutionMarks linkOutIndex
    decide
  exact h c

/-- Value. Both resolutions of the diagram of the unknot with one crossing have parity two: the
oriented resolution of the crossing consists of two circles. -/
theorem parity_resolution_kink (s : Fin 1 → Bool) :
    (resolution kink kinkOrientation s).parity = 2 := by
  have hF : ∀ m m', (resolution kink kinkOrientation s).Follows m m' → m = m' := by
    intro m m' h
    rcases (resolution_follows_iff kink kinkOrientation s m m').1 h with ⟨c, h⟩ | ⟨l, -⟩
    · have e := resolutionMarks_kink c
      rw [e] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1.symm.trans h2
      · exact h1.symm.trans h2
    · exact l.elim0
  rw [parity, natCard_quot_of_imp_eq _ hF, Nat.card_eq_fintype_card]
  show Fintype.card kink.Edge + 0 = 2
  decide

/-- Value. The resolution `Γ⁰` of the diagram of the unknot with one crossing consists of two
circles. -/
theorem numCirclesDeletingWideEdges_resolution_kink_false :
    (resolution kink kinkOrientation fun _ => false).numCirclesDeletingWideEdges = 2 := by
  have hJ : ∀ m m', (resolution kink kinkOrientation fun _ => false).Joined m m' → m = m' := by
    unfold ClosedGraph.Joined
    decide
  rw [numCirclesDeletingWideEdges, natCard_quot_of_imp_eq _ hJ, Nat.card_eq_fintype_card]
  decide

/-- Value. The resolution `Γ¹` of the diagram of the unknot with one crossing is a wide edge
with two loops attached: without the wide edge it is one circle. -/
theorem numCirclesDeletingWideEdges_resolution_kink_true :
    (resolution kink kinkOrientation fun _ => true).numCirclesDeletingWideEdges = 1 := by
  have h20 : (resolution kink kinkOrientation fun _ => true).Joined
      (kink.edgeOf ((0 : Fin 1), (2 : ZMod 4))) (kink.edgeOf ((0 : Fin 1), (0 : ZMod 4))) := by
    unfold ClosedGraph.Joined
    decide
  have h : Nat.card (Quot (resolution kink kinkOrientation fun _ => true).Joined) = 1 := by
    refine natCard_quot_eq_one _ (kink.edgeOf ((0 : Fin 1), (2 : ZMod 4))) fun m => ?_
    rcases kink_edge_cases m with rfl | rfl
    · exact Relation.EqvGen.rel _ _ h20
    · exact Relation.EqvGen.refl _
  rw [numCirclesDeletingWideEdges, h]
  rfl

/-- Value. For `n = 2` the resolution `Γ⁰` of the diagram of the unknot with one crossing, two
circles, has cohomology of total dimension `4`. -/
theorem finrank_cohomology_resolution_kink_false :
    Module.finrank ℚ (⨁ j : ℤ, (resolution kink kinkOrientation fun _ => false).cohomology 2 j)
      = 4 := by
  rw [finrank_cohomology_resolution_of_isPlanar kink kinkOrientation (by decide),
    numCirclesDeletingWideEdges_resolution_kink_false]
  rfl

/-- Value. For `n = 2` the resolution `Γ¹` of the diagram of the unknot with one crossing, a
wide edge with two loops attached, has cohomology of total dimension `2`. -/
theorem finrank_cohomology_resolution_kink_true :
    Module.finrank ℚ (⨁ j : ℤ, (resolution kink kinkOrientation fun _ => true).cohomology 2 j)
      = 2 := by
  rw [finrank_cohomology_resolution_of_isPlanar kink kinkOrientation (by decide),
    numCirclesDeletingWideEdges_resolution_kink_true]
  rfl

end kink

section trefoil

open Diagram.Example

/-- Value. In the oriented resolution of the standard diagram of the left-handed trefoil the arcs
at the first crossing run from the arc arriving at its end `0` to the arc leaving at its end `3`,
and from the arc arriving at its end `1` to the arc leaving at its end `2`; no arc runs the other
way. -/
theorem mem_arcs_resolution_trefoilLeft :
    (trefoilLeft.edgeOf ((0 : Fin 3), (3 : ZMod 4)), trefoilLeft.edgeOf ((0 : Fin 3), (0 : ZMod 4)))
        ∈ (resolution trefoilLeft trefoilLeftOrientation fun _ => false).arcs ∧
      (trefoilLeft.edgeOf ((0 : Fin 3), (2 : ZMod 4)),
        trefoilLeft.edgeOf ((0 : Fin 3), (1 : ZMod 4)))
          ∈ (resolution trefoilLeft trefoilLeftOrientation fun _ => false).arcs ∧
      (trefoilLeft.edgeOf ((0 : Fin 3), (0 : ZMod 4)),
        trefoilLeft.edgeOf ((0 : Fin 3), (3 : ZMod 4)))
          ∉ (resolution trefoilLeft trefoilLeftOrientation fun _ => false).arcs := by
  decide

end trefoil

/-! ### The case `n = 1` -/

/-- Value. For `n = 1` a resolution with a wide edge has no cohomology in either parity and in
any degree. -/
theorem subsingleton_cohomology_factorization_resolution_one (D : Diagram.PD) (o : D.Orientation)
    (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) (hc : s c = true) (ε : ZMod 2)
    (j : ℤ) : Subsingleton (((resolution D o s).factorization 1).cohomology ε j) := by
  refine subsingleton_cohomology_factorization_one_of_wide _ rfl (fun h => ?_) ε j
  have hlen := resolution_wide_length D o s
  rw [h, List.length_nil] at hlen
  exact List.countP_pos_iff.2 ⟨c, List.mem_finRange c, hc⟩ |>.ne hlen

/-- Value. For `n = 1` the resolution of a diagram by oriented pieces alone, a family of circles,
has cohomology `ℚ` in the parity `p(Γ)` and in the degree `0`, and none besides: the homology of a
circle is `ℚ`. -/
theorem finrank_cohomology_factorization_resolution_one (D : Diagram.PD) (o : D.Orientation)
    (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ (((resolution D o fun _ => false).factorization 1).cohomology ε j)
      = if ε = ((resolution D o fun _ => false).parity : ZMod 2) ∧ j = 0 then 1 else 0 := by
  refine finrank_cohomology_factorization_one _ rfl (List.eq_nil_of_length_eq_zero ?_) ε j
  rw [resolution_wide_length]
  simp

/-- Value. For `n = 1` the circle without crossings has cohomology `ℚ` in degree `0`, and zero in
the other degrees. -/
theorem finrank_cohomology_resolution_unknot_one (o : Diagram.Example.unknot.Orientation) (j : ℤ) :
    Module.finrank ℚ ((resolution Diagram.Example.unknot o fun _ => false).cohomology 1 j)
      = if j = 0 then 1 else 0 :=
  (finrank_cohomology_factorization_resolution_one _ o _ j).trans (if_congr (by simp) rfl rfl)

/-- Value. For `n = 1` the graded dimensions of the resolutions of any diagram, each moved by the
exponent `α(Γ)` and counted with the sign `-` once for each wide edge, add up to the polynomial
`P₁ = 1`: to `1` in degree `0` and to `0` in the other degrees. -/
theorem sum_finrank_cohomology_resolution_one (D : Diagram.PD) (o : D.Orientation) (j : ℤ) :
    ∑ s : Fin D.numCrossings → Bool, (-1 : ℤ) ^ (resolution D o s).wide.length
        * Module.finrank ℚ
            ((resolution D o s).cohomology 1 (j - diagramResolutionExponent 1 D o s))
      = if j = 0 then 1 else 0 := by
  rw [Finset.sum_eq_single fun _ => false]
  · have h0 : diagramResolutionExponent 1 D o (fun _ => false) = 0 := by
      rw [CrossingExpansionSanity.diagramResolutionExponent_oriented]
      simp
    have hw : (resolution D o fun _ => false).wide.length = 0 := by
      rw [resolution_wide_length]
      simp
    have h := finrank_cohomology_factorization_resolution_one D o
      ((resolution D o fun _ => false).parity : ZMod 2) j
    rw [hw, pow_zero, one_mul, h0, sub_zero]
    refine (congrArg (Nat.cast : ℕ → ℤ) h).trans ?_
    by_cases hj : j = 0 <;> simp [hj]
  · intro s _ hs
    obtain ⟨c, hc⟩ : ∃ c, s c = true := by
      by_contra h
      exact hs (funext fun c => by simpa using fun hc => h ⟨c, hc⟩)
    have := subsingleton_cohomology_factorization_resolution_one D o s c hc
      ((resolution D o s).parity : ZMod 2) (j - diagramResolutionExponent 1 D o s)
    have h0 : Module.finrank ℚ
        ((resolution D o s).cohomology 1 (j - diagramResolutionExponent 1 D o s)) = 0 :=
      Module.finrank_zero_of_subsingleton (R := ℚ)
        (M := ((resolution D o s).factorization 1).cohomology _ _)
    rw [h0, Nat.cast_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The grading for `n = 2` -/

/-- For `n = 2` the dimension of the cohomology of a resolution of a planar diagram in the degree
`j` is the number of ways to choose `1` or `X` on each of the `k` circles, left when the wide
edges are deleted, with total degree `j`. -/
theorem finrank_cohomology_resolution_two (D : Diagram.PD) (o : D.Orientation) (h : D.IsPlanar)
    (s : Fin D.numCrossings → Bool) (j : ℤ) :
    Module.finrank ℚ ((resolution D o s).cohomology 2 j)
      = Nat.card {a : Fin (resolution D o s).numCirclesDeletingWideEdges → Fin 2 //
          ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - (2 : ℕ)) = j} := by
  obtain ⟨e, he⟩ := (resolution D o s).exists_cohomology_linearEquiv_mem_iff rfl
    (wide_length_add_numCircles_resolution D o h s)
  rw [← CohomologyRing.finrank_tensorPowerHomogeneousSubmodule]
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    ((e.toLinearMap ∘ₗ DirectSum.lof ℚ ℤ (fun j => (resolution D o s).cohomology 2 j) j
      ).codRestrict _ fun x => (he j _).2 ⟨x, rfl⟩) ⟨fun x y hxy => ?_, fun t => ?_⟩)
  · exact DirectSum.of_injective (β := fun j => (resolution D o s).cohomology 2 j) j
      (e.injective (congrArg Subtype.val hxy))
  · obtain ⟨x, hx⟩ := (he j t.1).1 t.2
    exact ⟨x, Subtype.ext hx⟩

/-- Property. For `n = 2` the cohomology `Hʲ(Γ)` of a resolution of a planar diagram vanishes
unless `|j| ≤ k`, where `k` circles are left when the wide edges are deleted; this is within the
bound `n e` of the source, as every circle runs along one of the `e` edges of `Γ`. -/
theorem abs_le_of_finrank_cohomology_resolution_ne_zero (D : Diagram.PD) (o : D.Orientation)
    (h : D.IsPlanar) (s : Fin D.numCrossings → Bool) (j : ℤ)
    (hj : Module.finrank ℚ ((resolution D o s).cohomology 2 j) ≠ 0) :
    |j| ≤ ((resolution D o s).numCirclesDeletingWideEdges : ℤ) := by
  rw [finrank_cohomology_resolution_two D o h s j] at hj
  obtain ⟨⟨a, ha⟩⟩ := (Nat.card_ne_zero.1 hj).1
  rw [← ha]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => ?_).trans (by simp)
  have := (a i).isLt
  rw [abs_le]
  push_cast
  omega

/-- For `n = 2` the signed sum of the graded dimensions of the resolutions of a planar diagram,
moved by their exponents, as a count of the choices of `1` or `X` on the circles of the states of
the resolutions. -/
theorem sum_finrank_cohomology_resolution_two (D : Diagram.PD) (o : D.Orientation)
    (h : D.IsPlanar) (j : ℤ) :
    ∑ s : Fin D.numCrossings → Bool, (-1 : ℤ) ^ (resolution D o s).wide.length
        * Module.finrank ℚ
            ((resolution D o s).cohomology 2 (j - diagramResolutionExponent 2 D o s))
      = ∑ s : Fin D.numCrossings → Bool, (-1 : ℤ) ^ (List.finRange D.numCrossings).countP s
        * ((Finset.univ.filter fun a : Fin (D.numCircles (resolutionState D o s)) → Fin 2 =>
            ∑ i, (2 * ((a i : ℕ) : ℤ) + 1 - (2 : ℕ))
              = j - diagramResolutionExponent 2 D o s).card : ℤ) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have hk : (resolution D o s).numCirclesDeletingWideEdges
      = D.numCircles (resolutionState D o s) := by
    rw [← natCard_quot_joined_resolution]
    rfl
  rw [resolution_wide_length, finrank_cohomology_resolution_two D o h s, hk,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

section weighted

open Diagram.Example

/-- Value. Both diagrams of the unknot with one crossing give `P₂ = q + q⁻¹`: the two resolutions,
two circles and one wide edge with two loops, moved by their exponents and added with signs, have
graded dimension `1` in the degrees `-1` and `1`, and `0` in the others between `-5` and `5`. -/
theorem sum_finrank_cohomology_resolution_kink :
    ∀ j ∈ [(-5 : ℤ), -4, -3, -2, -1, 0, 1, 2, 3, 4, 5],
      (∑ s : Fin kink.numCrossings → Bool, (-1 : ℤ) ^ (resolution kink kinkOrientation s).wide.length
          * Module.finrank ℚ ((resolution kink kinkOrientation s).cohomology 2
              (j - diagramResolutionExponent 2 kink kinkOrientation s))
        = if j = -1 ∨ j = 1 then 1 else 0) ∧
      (∑ s : Fin kinkNeg.numCrossings → Bool,
          (-1 : ℤ) ^ (resolution kinkNeg kinkNegOrientation s).wide.length
          * Module.finrank ℚ ((resolution kinkNeg kinkNegOrientation s).cohomology 2
              (j - diagramResolutionExponent 2 kinkNeg kinkNegOrientation s))
        = if j = -1 ∨ j = 1 then 1 else 0) := by
  intro j hj
  rw [sum_finrank_cohomology_resolution_two _ _ (by decide),
    sum_finrank_cohomology_resolution_two _ _ (by decide)]
  revert j
  decide +kernel

/-- Value. The eight resolutions of the standard diagram of the left-handed trefoil, moved by
their exponents and added with signs, give for `n = 2` the unnormalised Jones polynomial
`q⁻¹ + q⁻³ + q⁻⁵ - q⁻⁹`. -/
theorem sum_finrank_cohomology_resolution_trefoilLeft :
    ∀ j ∈ [(-11 : ℤ), -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1],
      ∑ s : Fin trefoilLeft.numCrossings → Bool,
          (-1 : ℤ) ^ (resolution trefoilLeft trefoilLeftOrientation s).wide.length
          * Module.finrank ℚ ((resolution trefoilLeft trefoilLeftOrientation s).cohomology 2
              (j - diagramResolutionExponent 2 trefoilLeft trefoilLeftOrientation s))
        = if j = -9 then -1 else if j = -5 ∨ j = -3 ∨ j = -1 then 1 else 0 := by
  intro j hj
  rw [sum_finrank_cohomology_resolution_two _ _ (by decide)]
  revert j
  decide +kernel

end weighted

end resolution

end KhovanovRozansky
