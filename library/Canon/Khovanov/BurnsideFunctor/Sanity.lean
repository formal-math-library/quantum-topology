/-
Tests for the Khovanov functor to the Burnside category.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.CubeChains.Functor
import Canon.Lemmas.Khovanov.BurnsideExists

/-!
# Tests for the Khovanov functor

The tests use the round circle, the two diagrams of the unknot with one crossing (`kink`, with a
positive crossing, and `kinkNeg`, with a negative one), and the functor on the cube that has
given sets at the vertices and no elements in the correspondences between different vertices
(`CubeChains.discreteFunctor`).

* Examples: for a diagram without crossings the functor of the generators is a Khovanov
  functor; so is, for the negative kink, the functor of the generators of quantum grading `1`,
  where the differential vanishes.  The Hopf link diagram, the trefoil diagram and the diagram of
  two overlapping circles, which has a ladybug configuration, have Khovanov functors in every
  set of quantum gradings.
* Values: the numbers of elements of the values of a Khovanov functor at the vertices, in given
  quantum gradings and in all of them, and the number of elements of the correspondence of an
  edge, which is the number of nonzero entries of the matrix of the Khovanov differential, in
  all quantum gradings and in each single one: the counts in single gradings tell the label `1`,
  of degree `1`, from the label `x`, of degree `-1`.
  For two overlapping circles the composition bijections on the ladybug face are read off on
  labels: pairs are identified when their middle generators agree on the circles through a dart
  of the right pair, and differ on the circles through a dart of the left pair.
* Non-examples: the functor without arrows on all generators of the kink, and a functor with
  empty values.
* Properties: the number of elements of an edge correspondence between two generators is the
  absolute value of the entry of the Khovanov differential; the composition bijections on the
  two-dimensional faces are determined by the ladybug matching, and on a face that is not a
  ladybug face by sources and targets alone; two Khovanov functors of a planar diagram in the
  same gradings have the same vertex sets, edge correspondences and identifications on the
  two-dimensional faces.
* The functor of the source: for the set of all integers the property asks for bijections with
  all labellings of the circles, with the same conditions on edges and ladybug faces, whatever
  the orientation; a Khovanov functor in a smaller set of gradings is the part of one in a
  larger set, on vertices and on edges; for the empty set the values are empty.
-/

namespace KhovanovB

namespace BurnsideFunctorSanity

open CategoryTheory Diagram

/-- The set that a functor `F` on the cube gives to the vertex `s`. -/
abbrev vertexSet {n : ℕ}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0})
    (s : Fin n → Bool) : Type :=
  (F.obj ⟨⟨s⟩⟩).carrier

/-- The correspondence that a functor `F` on the cube gives to an arrow `f`. -/
abbrev edgeCorr {n : ℕ}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0})
    {v w : LocallyDiscrete (Burnside.Cube n)} (f : v ⟶ w) : F.obj v ⟶ F.obj w :=
  F.map f

/-- The composition bijection of a functor `F` on the cube for two composable arrows: from the
composite of their correspondences onto the correspondence of the composite arrow. -/
abbrev compEquiv {n : ℕ}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0})
    {u v w : LocallyDiscrete (Burnside.Cube n)} (f : u ⟶ v) (g : v ⟶ w) :
    (edgeCorr F f ≫ edgeCorr F g).carrier ≃ (edgeCorr F (f ≫ g)).carrier :=
  (F.mapComp f g).toEquiv

/-- The composable pairs of a functor `F` on the cube over two composable arrows `f`, `g`: the
points of the composite of the two correspondences. -/
abbrev pairs {n : ℕ}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0})
    {u v w : LocallyDiscrete (Burnside.Cube n)} (f : u ⟶ v) (g : v ⟶ w) : Type :=
  (edgeCorr F f ≫ edgeCorr F g).carrier

/-- The source of a composable pair: the source of its first point. -/
abbrev pairSource {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0}}
    {u v w : LocallyDiscrete (Burnside.Cube n)} {f : u ⟶ v} {g : v ⟶ w} (p : pairs F f g) :
    (F.obj u).carrier :=
  (edgeCorr F f).source p.1.2

/-- The middle element of a composable pair: the target of its first point, which is the source
of its second. -/
abbrev pairMiddle {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0}}
    {u v w : LocallyDiscrete (Burnside.Cube n)} {f : u ⟶ v} {g : v ⟶ w} (p : pairs F f g) :
    (F.obj v).carrier :=
  (edgeCorr F f).target p.1.2

/-- The target of a composable pair: the target of its second point. -/
abbrev pairTarget {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0}}
    {u v w : LocallyDiscrete (Burnside.Cube n)} {f : u ⟶ v} {g : v ⟶ w} (p : pairs F f g) :
    (F.obj w).carrier :=
  (edgeCorr F g).target p.1.1

/-- The generators over the state `s` with quantum grading in `J`, for the tests. -/
abbrev Gen (D : PD) (o : D.Orientation) (J : Set ℤ) (s : D.State) : Type :=
  {l : D.Circle s → Bool //
    (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J}

/-- The functor with the generators of quantum grading in `J` at the vertices and no elements
between different vertices. -/
noncomputable abbrev discrete (D : PD) (o : D.Orientation) (J : Set ℤ) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0} :=
  CubeChains.discreteFunctor (Gen D o J)

/-- The edge of the cube from the vertex `s + c` to the vertex `s`. -/
def edgeHom {n : ℕ} (s : Fin n → Bool) (c : Fin n) (hc : s c = false) :
    (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨⟨s⟩⟩ :=
  (show (⟨Function.update s c true⟩ : Burnside.Cube n) ⟶ ⟨s⟩ from ⟨⟨fun i => by
    change s i ≤ Function.update s c true i
    by_cases hi : i = c
    · subst hi
      rw [hc]
      exact Bool.false_le _
    · rw [Function.update_of_ne hi]⟩⟩).toLoc

/-- Two overlapping circles: the Hopf link diagram with the crossing `0` changed.  Its two
crossings form a ladybug configuration at the state `00`. -/
abbrev overlap : PD := Example.hopf.crossingChange (0 : Fin 2)

/-- The state `00` of two overlapping circles. -/
abbrev s₀ : overlap.State := fun _ => false

/-- The crossing `0` of two overlapping circles. -/
abbrev a₀ : overlap.Crossing := ⟨0, by decide⟩

/-- The crossing `1` of two overlapping circles. -/
abbrev b₀ : overlap.Crossing := ⟨1, by decide⟩

/-- The state `10` of two overlapping circles: the crossing `0` has the `1`-smoothing. -/
abbrev s₁₀ : overlap.State := Function.update s₀ a₀ true

/-- The state `01` of two overlapping circles: the crossing `1` has the `1`-smoothing. -/
abbrev s₀₁ : overlap.State := Function.update s₀ b₀ true

/-- The state `11` of two overlapping circles. -/
abbrev s₁₁ : overlap.State := Function.update (Function.update s₀ a₀ true) b₀ true

/-- Example. For a diagram without crossings, such as the round circle, the functor that has
the generators of quantum grading in `J` at the only vertex of the cube is a Khovanov
functor. -/
theorem isBurnsideFunctor_discrete_of_numCrossings_eq_zero (D : PD) (h0 : D.numCrossings = 0)
    (o : D.Orientation) (J : Set ℤ) : IsBurnsideFunctor D o J (discrete D o J) := by
  refine ⟨fun s => Equiv.refl (Gen D o J s), ?_, ?_⟩
  · intro s c
    have hlt := c.isLt
    omega
  · intro s a
    have hlt := a.isLt
    omega

/-- Example. The round circle has a Khovanov functor in every set of quantum gradings. -/
theorem isBurnsideFunctor_discrete_unknot (o : Example.unknot.Orientation) (J : Set ℤ) :
    IsBurnsideFunctor Example.unknot o J (discrete Example.unknot o J) :=
  isBurnsideFunctor_discrete_of_numCrossings_eq_zero _ rfl o J

/-- The number of labellings with a given quantum grading, as the number of elements of the
value of a Khovanov functor at a vertex. -/
theorem card_obj_eq {D : PD} {o : D.Orientation} {j : ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o {j} F) (s : D.State) :
    Nat.card (vertexSet F s) =
      (Finset.univ.filter fun l : D.Circle s → Bool =>
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j).card := by
  obtain ⟨e, -, -⟩ := h
  rw [Nat.card_congr (e s), Nat.card_congr (Equiv.subtypeEquivRight fun _ => Set.mem_singleton_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Value. A Khovanov functor of the round circle has one element in the quantum gradings `1`
and `-1`, for the labels `1` and `x`, and none in the quantum grading `0`. -/
theorem card_obj_unknot (o : Example.unknot.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.unknot.numCrossings))
      Burnside.FiniteSet.{0}) (s : Example.unknot.State) :
    (IsBurnsideFunctor Example.unknot o {1} F → Nat.card (vertexSet F s) = 1) ∧
      (IsBurnsideFunctor Example.unknot o {-1} F → Nat.card (vertexSet F s) = 1) ∧
      (IsBurnsideFunctor Example.unknot o {0} F → Nat.card (vertexSet F s) = 0) := by
  have hp : (Finset.univ.filter fun c => Example.unknot.sign o c = 1).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0)
  have hn : (Finset.univ.filter fun c => Example.unknot.sign o c = -1).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [card_obj_eq h, hp, hn]
    revert s
    decide
  · rw [card_obj_eq h, hp, hn]
    revert s
    decide
  · rw [card_obj_eq h, hp, hn]
    revert s
    decide

/-- Value. A Khovanov functor of the diagram of the unknot with one negative crossing has, at
the vertices `0` and `1` of the cube, `0` and `1` elements in the quantum grading `1`, then `1`
and `2` elements in the quantum grading `-1`, then `1` and `1` elements in the quantum grading
`-3`, and none in the quantum grading `3`.  The alternating sums are `1`, `1` and `0`, the ranks
of the Khovanov homology of the unknot in these gradings. -/
theorem card_obj_kinkNeg
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings))
      Burnside.FiniteSet.{0}) :
    (IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {1} F →
        Nat.card (vertexSet F (fun _ => false)) = 0 ∧
          Nat.card (vertexSet F (fun _ => true)) = 1) ∧
      (IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {-1} F →
        Nat.card (vertexSet F (fun _ => false)) = 1 ∧
          Nat.card (vertexSet F (fun _ => true)) = 2) ∧
      (IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {-3} F →
        Nat.card (vertexSet F (fun _ => false)) = 1 ∧
          Nat.card (vertexSet F (fun _ => true)) = 1) ∧
      (IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {3} F →
        Nat.card (vertexSet F (fun _ => false)) = 0 ∧
          Nat.card (vertexSet F (fun _ => true)) = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [card_obj_eq h, card_obj_eq h]
    decide
  · rw [card_obj_eq h, card_obj_eq h]
    decide
  · rw [card_obj_eq h, card_obj_eq h]
    decide
  · rw [card_obj_eq h, card_obj_eq h]
    decide

/-- Value. A Khovanov functor of the diagram of the unknot with one positive crossing has, at
the vertices `0` and `1` of the cube, `1` and `1` elements in the quantum grading `3`, then `2`
and `1` elements in the quantum grading `1`, then `1` and `0` elements in the quantum grading
`-1`, and none in the quantum grading `-3`.  The alternating sums are `0`, `1` and `1`. -/
theorem card_obj_kink
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kink.numCrossings))
      Burnside.FiniteSet.{0}) :
    (IsBurnsideFunctor Example.kink Example.kinkOrientation {3} F →
        Nat.card (vertexSet F (fun _ => false)) = 1 ∧
          Nat.card (vertexSet F (fun _ => true)) = 1) ∧
      (IsBurnsideFunctor Example.kink Example.kinkOrientation {1} F →
        Nat.card (vertexSet F (fun _ => false)) = 2 ∧
          Nat.card (vertexSet F (fun _ => true)) = 1) ∧
      (IsBurnsideFunctor Example.kink Example.kinkOrientation {-1} F →
        Nat.card (vertexSet F (fun _ => false)) = 1 ∧
          Nat.card (vertexSet F (fun _ => true)) = 0) ∧
      (IsBurnsideFunctor Example.kink Example.kinkOrientation {-3} F →
        Nat.card (vertexSet F (fun _ => false)) = 0 ∧
          Nat.card (vertexSet F (fun _ => true)) = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [card_obj_eq h, card_obj_eq h]
    decide
  · rw [card_obj_eq h, card_obj_eq h]
    decide
  · rw [card_obj_eq h, card_obj_eq h]
    decide
  · rw [card_obj_eq h, card_obj_eq h]
    decide

/-- Example. For the diagram of the unknot with one negative crossing, the functor that has the
generators of quantum grading `1` at the vertices and no elements between different vertices is
a Khovanov functor: the only generator of this grading lies over the vertex `1`, so the
differential vanishes on it. -/
theorem isBurnsideFunctor_discrete_kinkNeg :
    IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {1}
      (discrete Example.kinkNeg Example.kinkNegOrientation {1}) := by
  have hgen : ∀ (s : Example.kinkNeg.State) (c : Example.kinkNeg.Crossing), s c = false →
      ∀ l : Example.kinkNeg.Circle s → Bool,
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c =>
          Example.kinkNeg.sign Example.kinkNegOrientation c = 1).card -
          2 * (Finset.univ.filter fun c =>
            Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card ≠ 1 := by
    decide
  refine ⟨fun s => Equiv.refl (Gen _ _ _ s), ?_, ?_⟩
  · intro s c hc f x y
    exact absurd (Set.mem_singleton_iff.1 (show Gen _ _ _ s from y).2) (hgen s c hc _)
  · intro s a b hab
    exact absurd (@Subsingleton.elim (Fin 1) _ a b) hab.1

/-- Example. A planar diagram has a Khovanov functor in every set of quantum gradings: the
functor of the cube of labellings whose quantum grading lies in the set, with the ladybug
matching on the ladybug faces. -/
theorem exists_isBurnsideFunctor_of_isPlanar {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (J : Set ℤ) : ∃ F, IsBurnsideFunctor D o J F := by
  obtain ⟨F, e, he, hf⟩ := exists_cubeFunctor_of_isPlanar hD
    (fun s l => (EnhancedState.mk s l).qDegree +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J)
    (fun s c l l' _ hl h0 => by
      have hq := (incidence_ne_zero hD h0).2
      rw [hq]
      exact hl)
  exact ⟨F, e, he, hf⟩

/-- Example. The Hopf link diagram, with any orientation, has a Khovanov functor in every set
of quantum gradings. -/
theorem exists_isBurnsideFunctor_hopf (o : Example.hopf.Orientation) (J : Set ℤ) :
    ∃ F, IsBurnsideFunctor Example.hopf o J F :=
  exists_isBurnsideFunctor_of_isPlanar (by decide) o J

/-- Example. The diagram of the left-handed trefoil, with any orientation, has a Khovanov
functor in every set of quantum gradings. -/
theorem exists_isBurnsideFunctor_trefoilLeft (o : Example.trefoilLeft.Orientation) (J : Set ℤ) :
    ∃ F, IsBurnsideFunctor Example.trefoilLeft o J F :=
  exists_isBurnsideFunctor_of_isPlanar (by decide) o J

/-- Example. The diagram of two overlapping circles, the Hopf link diagram with one crossing
changed, has a ladybug configuration at the state `00`; with any orientation it has a Khovanov
functor in all quantum gradings. -/
theorem exists_isBurnsideFunctor_overlap (o : overlap.Orientation) :
    ∃ F, IsBurnsideFunctor overlap o Set.univ F :=
  exists_isBurnsideFunctor_of_isPlanar (by decide) o Set.univ

/-- The number of elements of the correspondence that a Khovanov functor, in all quantum
gradings, gives to an edge of the cube is the number of nonzero entries of the matrix of the
Khovanov differential along that edge. -/
theorem card_map_eq {D : PD} {o : D.Orientation}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o Set.univ F) (s : D.State) (c : D.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
      ⟨⟨s⟩⟩) :
    Nat.card (edgeCorr F f).carrier =
      (Finset.univ.filter fun p :
          (D.Circle (Function.update s c true) → Bool) × (D.Circle s → Bool) =>
        differentialCoeff D ⟨Function.update s c true, p.1⟩ ⟨s, p.2⟩ ≠ 0).card := by
  classical
  obtain ⟨e, he, -⟩ := h
  have hfin := (edgeCorr F f).finite
  have hX := (F.obj ⟨⟨Function.update s c true⟩⟩).finite
  have hY := (F.obj ⟨⟨s⟩⟩).finite
  let := Fintype.ofFinite (vertexSet F (Function.update s c true))
  let := Fintype.ofFinite (vertexSet F s)
  have h1 : Nat.card (edgeCorr F f).carrier =
      ∑ xy : vertexSet F (Function.update s c true) × vertexSet F s,
        Nat.card {t : (edgeCorr F f).carrier //
          (edgeCorr F f).source t = xy.1 ∧ (edgeCorr F f).target t = xy.2} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr ((Equiv.sigmaFiberEquiv fun t =>
      ((edgeCorr F f).source t, (edgeCorr F f).target t)).symm.trans
        (Equiv.sigmaCongrRight fun xy => Equiv.subtypeEquivRight fun t => Prod.ext_iff))
  rw [h1, Finset.sum_congr rfl fun xy _ => (he s c hc f xy.1 xy.2).trans (ite_not _ _ _).symm,
    ← Finset.card_filter]
  exact Finset.card_equiv (Equiv.prodCongr
      ((e _).trans (Equiv.subtypeUnivEquiv fun _ => Set.mem_univ _))
      ((e _).trans (Equiv.subtypeUnivEquiv fun _ => Set.mem_univ _))) (fun xy => by
    simp)

/-- Value. For the diagram of the unknot with one positive crossing, where the edge of the cube
merges two circles into one, the correspondence of the edge has three elements, one for each
nonzero entry of the multiplication: `1 ⊗ 1` to `1`, and `1 ⊗ x` and `x ⊗ 1` to `x`. -/
theorem card_map_kink
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kink.numCrossings))
      Burnside.FiniteSet.{0})
    (h : IsBurnsideFunctor Example.kink Example.kinkOrientation Set.univ F)
    (s : Example.kink.State) (c : Example.kink.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ :
      LocallyDiscrete (Burnside.Cube Example.kink.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    Nat.card (edgeCorr F f).carrier = 3 := by
  rw [card_map_eq h s c hc f]
  clear f
  revert s c
  decide +kernel

/-- Value. For the diagram of the unknot with one negative crossing, where the edge of the cube
splits one circle into two, the correspondence of the edge has three elements, one for each
nonzero entry of the comultiplication: `1` to `1 ⊗ x` and to `x ⊗ 1`, and `x` to `x ⊗ x`. -/
theorem card_map_kinkNeg
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings))
      Burnside.FiniteSet.{0})
    (h : IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation Set.univ F)
    (s : Example.kinkNeg.State) (c : Example.kinkNeg.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ :
      LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    Nat.card (edgeCorr F f).carrier = 3 := by
  rw [card_map_eq h s c hc f]
  clear f
  revert s c
  decide +kernel

/-- The number of elements of the correspondence that a Khovanov functor in the quantum grading
`j` gives to an edge of the cube is the number of nonzero entries of the matrix of the Khovanov
differential along that edge between generators of quantum grading `j`. -/
theorem card_map_eq_of_grading {D : PD} {o : D.Orientation} {j : ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o {j} F) (s : D.State) (c : D.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
      ⟨⟨s⟩⟩) :
    Nat.card (edgeCorr F f).carrier =
      (Finset.univ.filter fun p :
          (D.Circle (Function.update s c true) → Bool) × (D.Circle s → Bool) =>
        ((EnhancedState.mk (Function.update s c true) p.1).qDegree +
            (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j ∧
          (EnhancedState.mk s p.2).qDegree +
            (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j) ∧
          differentialCoeff D ⟨Function.update s c true, p.1⟩ ⟨s, p.2⟩ ≠ 0).card := by
  classical
  obtain ⟨e, he, -⟩ := h
  have hfin := (edgeCorr F f).finite
  have hX := (F.obj ⟨⟨Function.update s c true⟩⟩).finite
  have hY := (F.obj ⟨⟨s⟩⟩).finite
  let := Fintype.ofFinite (vertexSet F (Function.update s c true))
  let := Fintype.ofFinite (vertexSet F s)
  have h1 : Nat.card (edgeCorr F f).carrier =
      ∑ xy : vertexSet F (Function.update s c true) × vertexSet F s,
        Nat.card {t : (edgeCorr F f).carrier //
          (edgeCorr F f).source t = xy.1 ∧ (edgeCorr F f).target t = xy.2} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr ((Equiv.sigmaFiberEquiv fun t =>
      ((edgeCorr F f).source t, (edgeCorr F f).target t)).symm.trans
        (Equiv.sigmaCongrRight fun xy => Equiv.subtypeEquivRight fun t => Prod.ext_iff))
  rw [h1, Finset.sum_congr rfl fun xy _ => (he s c hc f xy.1 xy.2).trans (ite_not _ _ _).symm,
    ← Finset.card_filter]
  refine Finset.card_bij (fun xy _ => ((e _ xy.1).1, (e s xy.2).1)) (fun xy hxy => ?_)
    (fun xy _ xy' _ hh => ?_) (fun p hp => ?_)
  · rw [Finset.mem_filter] at hxy ⊢
    exact ⟨Finset.mem_univ _, ⟨Set.mem_singleton_iff.1 (e _ xy.1).2,
      Set.mem_singleton_iff.1 (e s xy.2).2⟩, hxy.2⟩
  · rw [Prod.ext_iff] at hh
    exact Prod.ext ((e _).injective (Subtype.ext hh.1)) ((e s).injective (Subtype.ext hh.2))
  · rw [Finset.mem_filter] at hp
    refine ⟨((e _).symm ⟨p.1, Set.mem_singleton_iff.2 hp.2.1.1⟩,
      (e s).symm ⟨p.2, Set.mem_singleton_iff.2 hp.2.1.2⟩), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hp.2.2
    · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Value. For the diagram of the unknot with one positive crossing, where the edge of the cube
merges two circles into one, the correspondence of the edge has one element in the quantum
grading `3`, for the entry `1 ⊗ 1` to `1` of the multiplication, two elements in the quantum
grading `1`, for `1 ⊗ x` and `x ⊗ 1` to `x`, and none in the quantum grading `-1`, where
`x ⊗ x` goes to `0`: so `1` is the label of degree `1` and `x` that of degree `-1`. -/
theorem card_map_kink_of_grading
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kink.numCrossings))
      Burnside.FiniteSet.{0})
    (s : Example.kink.State) (c : Example.kink.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ :
      LocallyDiscrete (Burnside.Cube Example.kink.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    (IsBurnsideFunctor Example.kink Example.kinkOrientation {3} F →
        Nat.card (edgeCorr F f).carrier = 1) ∧
      (IsBurnsideFunctor Example.kink Example.kinkOrientation {1} F →
        Nat.card (edgeCorr F f).carrier = 2) ∧
      (IsBurnsideFunctor Example.kink Example.kinkOrientation {-1} F →
        Nat.card (edgeCorr F f).carrier = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [card_map_eq_of_grading h s c hc f]
    clear f h
    revert s c
    decide +kernel
  · rw [card_map_eq_of_grading h s c hc f]
    clear f h
    revert s c
    decide +kernel
  · rw [card_map_eq_of_grading h s c hc f]
    clear f h
    revert s c
    decide +kernel

/-- Value. For the diagram of the unknot with one negative crossing, where the edge of the cube
splits one circle into two, the correspondence of the edge has two elements in the quantum
grading `-1`, for the entries `1` to `1 ⊗ x` and to `x ⊗ 1` of the comultiplication, one
element in the quantum grading `-3`, for `x` to `x ⊗ x`, and none in the quantum grading `1`. -/
theorem card_map_kinkNeg_of_grading
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings))
      Burnside.FiniteSet.{0})
    (s : Example.kinkNeg.State) (c : Example.kinkNeg.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ :
      LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    (IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {-1} F →
        Nat.card (edgeCorr F f).carrier = 2) ∧
      (IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {-3} F →
        Nat.card (edgeCorr F f).carrier = 1) ∧
      (IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {1} F →
        Nat.card (edgeCorr F f).carrier = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [card_map_eq_of_grading h s c hc f]
    clear f h
    revert s c
    decide +kernel
  · rw [card_map_eq_of_grading h s c hc f]
    clear f h
    revert s c
    decide +kernel
  · rw [card_map_eq_of_grading h s c hc f]
    clear f h
    revert s c
    decide +kernel

/-- Non-example. For the diagram of the unknot with one positive crossing, the functor that has
all generators at the vertices and no elements between different vertices is not a Khovanov
functor: the Khovanov differential of this diagram does not vanish. -/
theorem not_isBurnsideFunctor_discrete_kink :
    ¬ IsBurnsideFunctor Example.kink Example.kinkOrientation Set.univ
      (discrete Example.kink Example.kinkOrientation Set.univ) := by
  intro h
  have h3 := card_map_kink _ h (fun _ => false) (0 : Fin 1) rfl
    (edgeHom (fun _ => false) (0 : Fin 1) rfl)
  have h0 : IsEmpty ((discrete Example.kink Example.kinkOrientation Set.univ).map
      (edgeHom (fun _ => false) (0 : Fin 1) rfl)).carrier :=
    CubeChains.isEmpty_discreteFunctor_map _ _
      (fun h => absurd (congrArg (fun v : Burnside.Cube 1 => v.vertex 0) h) (by decide))
  exact absurd (h3.symm.trans (@Nat.card_of_isEmpty _ h0)) (by norm_num)

/-- Non-example. A functor with an empty value at a vertex is not a Khovanov functor of the
round circle in the quantum grading `1`. -/
theorem not_isBurnsideFunctor_unknot_of_isEmpty (o : Example.unknot.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.unknot.numCrossings))
      Burnside.FiniteSet.{0}) (s : Example.unknot.State) (h : IsEmpty (vertexSet F s)) :
    ¬ IsBurnsideFunctor Example.unknot o {1} F := by
  intro hF
  have h1 := (card_obj_unknot o F s).1 hF
  rw [Nat.card_of_isEmpty] at h1
  exact absurd h1 (by norm_num)

/-- Between two given generators, the correspondence that a Khovanov functor gives to an edge of
the cube has at most one element. -/
theorem card_fibre_le_one {D : PD} {o : D.Orientation} {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o J F) (s : D.State) (c : D.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
      ⟨⟨s⟩⟩)
    (x : vertexSet F (Function.update s c true)) (y : vertexSet F s) :
    Nat.card {t : (edgeCorr F f).carrier //
        (edgeCorr F f).source t = x ∧ (edgeCorr F f).target t = y} ≤ 1 := by
  obtain ⟨e, he, -⟩ := h
  rw [he s c hc f x y]
  split_ifs
  · exact Nat.zero_le 1
  · exact le_rfl

/-- Property. For a Khovanov functor the number of elements of the correspondence of an edge
between two generators is the absolute value of the entry of the matrix of the Khovanov
differential, which is `0`, `1` or `-1`: the functor decategorifies to the Khovanov complex up
to the signs of the edges. -/
theorem exists_equiv_card_fibre_eq_natAbs {D : PD} {o : D.Orientation} {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o J F) :
    ∃ e : ∀ s : D.State, vertexSet F s ≃ Gen D o J s,
      ∀ (s : D.State) (c : D.Crossing), s c = false →
        ∀ (f : (⟨⟨Function.update s c true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (x : vertexSet F (Function.update s c true)) (y : vertexSet F s),
          Nat.card {t : (edgeCorr F f).carrier //
              (edgeCorr F f).source t = x ∧ (edgeCorr F f).target t = y} =
            (differentialCoeff D ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩).natAbs := by
  obtain ⟨e, he, -⟩ := h
  exact ⟨e, fun s c hc f x y => card_fibre_eq_natAbs_incidence he hc f x y⟩

/-- Property. For a Khovanov functor of a planar diagram and two crossings `a ≠ b` with the
`0`-smoothing in the state `s`, a composable pair through the vertex `s + a` and a composable
pair through the vertex `s + b` are identified by the two composition bijections exactly when
they have the same source and the same target and, in case the crossings form a ladybug
configuration, their middle generators carry equal labels on the circles that the ladybug
matching matches.  So the listed values determine the composition bijections on all
two-dimensional faces, and the other matching of the circles is excluded. -/
theorem exists_equiv_mapComp_eq_iff {D : PD} (hD : D.IsPlanar) {o : D.Orientation} {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o J F) :
    ∃ e : ∀ s : D.State, vertexSet F s ≃ Gen D o J s,
      ∀ (s : D.State) (a b : D.Crossing), a ≠ b → s a = false → s b = false →
        ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
          (f₂ : (⟨⟨Function.update s a true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
          (g₂ : (⟨⟨Function.update s b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (p : pairs F f₁ f₂) (q : pairs F g₁ g₂),
          compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
            pairSource p = pairSource q ∧
              pairTarget p = pairTarget q ∧
              (IsLadybug D s a b → ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
                (e _ (pairMiddle p)).1 Z₁ =
                  (e _ (pairMiddle q)).1 Z₂) := by
  obtain ⟨e, he, hf⟩ := h
  exact ⟨e, fun s a b hab hsa hsb f₁ f₂ g₁ g₂ p q =>
    mapComp_eq_iff_of_clauses hD he hf hab hsa hsb f₁ f₂ g₁ g₂ p q⟩

/-- Property. On a two-dimensional face that is not a ladybug face nothing has to be chosen:
for a Khovanov functor of a planar diagram, a composable pair through the vertex `s + a` is
determined by its source and its target, so the composition bijection is forced. -/
theorem comp_eq_of_not_isLadybug_of_isBurnsideFunctor {D : PD} (hD : D.IsPlanar)
    {o : D.Orientation} {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o J F) {s : D.State} {a b : D.Crossing} (hab : a ≠ b)
    (hsa : s a = false) (hsb : s b = false) (hnl : ¬ IsLadybug D s a b)
    (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
    (f₂ : (⟨⟨Function.update s a true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    {p p' : pairs F f₁ f₂}
    (hs : pairSource p = pairSource p')
    (ht : pairTarget p = pairTarget p') : p = p' := by
  obtain ⟨e, he, -⟩ := h
  exact comp_eq_of_not_isLadybug hD he hab hsa hsb hnl f₁ f₂ hs ht

/-- Bijections `φ` between the vertex sets of two functors `F` and `F'` on the cube of a diagram
respect the composition bijections: around every two-dimensional face, composable pairs of `F`
and of `F'` that correspond under `φ` at their sources, middles and targets are identified by the
composition bijections of `F` exactly when they are identified by those of `F'`. -/
def FacesAgree {D : PD}
    (F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0})
    (φ : ∀ s : D.State, vertexSet F s ≃ vertexSet F' s) : Prop :=
  ∀ (s : D.State) (a b : D.Crossing), a ≠ b → s a = false → s b = false →
    ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
          LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
      (f₂ : (⟨⟨Function.update s a true⟩⟩ :
          LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
          LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
      (g₂ : (⟨⟨Function.update s b true⟩⟩ :
          LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (p : pairs F f₁ f₂) (q : pairs F g₁ g₂)
      (p' : pairs F' f₁ f₂) (q' : pairs F' g₁ g₂),
      pairSource p' = φ _ (pairSource p) →
      pairMiddle p' = φ _ (pairMiddle p) →
      pairTarget p' = φ _ (pairTarget p) →
      pairSource q' = φ _ (pairSource q) →
      pairMiddle q' = φ _ (pairMiddle q) →
      pairTarget q' = φ _ (pairTarget q) →
      (compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
        compEquiv F' f₁ f₂ p' = compEquiv F' g₁ g₂ q')

/-- Property. Two Khovanov functors of a planar diagram in the same quantum gradings have the
same values on vertices, edges and two-dimensional faces: there are bijections `φ` between their
values at the vertices such that the correspondences of every edge are in bijection over `φ`,
and such that composable pairs around a face that correspond under `φ` at their sources, middles
and targets are identified by the composition bijections of one functor exactly when they are
identified by those of the other. -/
theorem exists_equiv_of_isBurnsideFunctor {D : PD} (hD : D.IsPlanar) {o : D.Orientation}
    {J : Set ℤ}
    {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o J F) (h' : IsBurnsideFunctor D o J F') :
    ∃ φ : ∀ s : D.State, vertexSet F s ≃ vertexSet F' s,
      (∀ (s : D.State) (c : D.Crossing), s c = false →
        ∀ f : (⟨⟨Function.update s c true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩,
          ∃ ψ : (edgeCorr F f).carrier ≃ (edgeCorr F' f).carrier, ∀ t : (edgeCorr F f).carrier,
            (edgeCorr F' f).source (ψ t) = φ _ ((edgeCorr F f).source t) ∧
              (edgeCorr F' f).target (ψ t) = φ _ ((edgeCorr F f).target t)) ∧
      FacesAgree F F' φ := by
  obtain ⟨e, he, hf⟩ := h
  obtain ⟨e', he', hf'⟩ := h'
  refine ⟨fun s => (e s).trans (e' s).symm, fun s c hc f => ?_,
    fun s a b hab hsa hsb f₁ f₂ g₁ g₂ p q p' q' h1 h2 h3 h4 h5 h6 => ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_edge_equiv_of_edges he he' hc f
    exact ⟨ψ, fun t => ⟨(Equiv.eq_symm_apply _).2 (hψ t).1, (Equiv.eq_symm_apply _).2 (hψ t).2⟩⟩
  · exact mapComp_eq_iff_mapComp_eq hD he hf he' hf' hab hsa hsb f₁ f₂ g₁ g₂
      ⟨(Equiv.eq_symm_apply _).1 h1, (Equiv.eq_symm_apply _).1 h2, (Equiv.eq_symm_apply _).1 h3⟩
      ⟨(Equiv.eq_symm_apply _).1 h4, (Equiv.eq_symm_apply _).1 h5, (Equiv.eq_symm_apply _).1 h6⟩

/-- The rule of the ladybug matching on the face of two overlapping circles, read on the labels
that the identification `e` gives to the middle generators: a composable pair through the vertex
`10` and a composable pair through the vertex `01` with the same source and the same target are
identified by the composition bijections exactly when their middle generators carry the same
label on the circles through the dart `(0, 1)`, and exactly when they carry different labels on
the circles through the dart `(0, 0)`. -/
def OverlapRule (o : overlap.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube overlap.numCrossings))
      Burnside.FiniteSet.{0})
    (f₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₁₀⟩⟩)
    (f₂ : (⟨⟨s₁₀⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (g₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀₁⟩⟩)
    (g₂ : (⟨⟨s₀₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (e : ∀ s : overlap.State, vertexSet F s ≃ Gen overlap o Set.univ s) : Prop :=
  ∀ (p : pairs F f₁ f₂) (q : pairs F g₁ g₂),
    pairSource p = pairSource q →
    pairTarget p = pairTarget q →
    (compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
        (e _ (pairMiddle p)).1 (overlap.dartCircle _ (a₀, 1)) =
          (e _ (pairMiddle q)).1 (overlap.dartCircle _ (a₀, 1))) ∧
      (compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
        (e _ (pairMiddle p)).1 (overlap.dartCircle _ (a₀, 0)) ≠
          (e _ (pairMiddle q)).1 (overlap.dartCircle _ (a₀, 0)))

/-- Value. The ladybug matching in a Khovanov functor of two overlapping circles, in all quantum
gradings.  A composable pair through the vertex `10` and a composable pair through the vertex
`01` with the same source and the same target are identified by the composition bijections
exactly when their middle generators carry the same label on the circles through the dart
`(0, 1)`, which the `0`-smoothing joins to the next dart counterclockwise, and exactly when they
carry different labels on the circles through the dart `(0, 0)`.  There are pairs that are
identified, and pairs with the same source and the same target that are not. -/
theorem mapComp_eq_iff_overlap (o : overlap.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube overlap.numCrossings))
      Burnside.FiniteSet.{0})
    (h : IsBurnsideFunctor overlap o Set.univ F)
    (f₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₁₀⟩⟩)
    (f₂ : (⟨⟨s₁₀⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (g₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀₁⟩⟩)
    (g₂ : (⟨⟨s₀₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩) :
    ∃ e : ∀ s : overlap.State, vertexSet F s ≃ Gen overlap o Set.univ s,
      OverlapRule o F f₁ f₂ g₁ g₂ e ∧
      (∃ (p : pairs F f₁ f₂) (q : pairs F g₁ g₂),
        compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q) ∧
      ∃ (p : pairs F f₁ f₂) (q : pairs F g₁ g₂),
        pairSource p = pairSource q ∧
          pairTarget p = pairTarget q ∧
          compEquiv F f₁ f₂ p ≠ compEquiv F g₁ g₂ q := by
  obtain ⟨e, he, hf⟩ := h
  have hD : overlap.IsPlanar := by decide
  have hab : a₀ ≠ b₀ := by decide
  have hlady : IsLadybug overlap s₀ a₀ b₀ := by decide
  have hu : Function.update (Function.update s₀ a₀ true) b₀ true =
      Function.update (Function.update s₀ b₀ true) a₀ true := by decide
  have key1 : ∀ (lz : overlap.Circle s₀ → Bool)
      (ly : overlap.Circle (Function.update s₀ a₀ true) → Bool)
      (ly' : overlap.Circle (Function.update s₀ b₀ true) → Bool)
      (lx : overlap.Circle (Function.update (Function.update s₀ a₀ true) b₀ true) → Bool),
      differentialCoeff overlap ⟨Function.update s₀ a₀ true, ly⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ a₀ true, ly⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update s₀ b₀ true, ly'⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ b₀ true, ly'⟩ ≠ 0 →
      ((∀ Z₁ Z₂, LadybugMatched overlap s₀ a₀ b₀ Z₁ Z₂ → ly Z₁ = ly' Z₂) ↔
        ly (overlap.dartCircle _ (a₀, 1)) = ly' (overlap.dartCircle _ (a₀, 1))) := by
    decide +kernel
  have key0 : ∀ (lz : overlap.Circle s₀ → Bool)
      (ly : overlap.Circle (Function.update s₀ a₀ true) → Bool)
      (ly' : overlap.Circle (Function.update s₀ b₀ true) → Bool)
      (lx : overlap.Circle (Function.update (Function.update s₀ a₀ true) b₀ true) → Bool),
      differentialCoeff overlap ⟨Function.update s₀ a₀ true, ly⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ a₀ true, ly⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update s₀ b₀ true, ly'⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ b₀ true, ly'⟩ ≠ 0 →
      ((∀ Z₁ Z₂, LadybugMatched overlap s₀ a₀ b₀ Z₁ Z₂ → ly Z₁ = ly' Z₂) ↔
        ly (overlap.dartCircle _ (a₀, 0)) ≠ ly' (overlap.dartCircle _ (a₀, 0))) := by
    decide +kernel
  have hiff : ∀ (p : (edgeCorr F f₁ ≫ edgeCorr F f₂).carrier)
      (q : (edgeCorr F g₁ ≫ edgeCorr F g₂).carrier),
      (edgeCorr F f₁).source p.1.2 = (edgeCorr F g₁).source q.1.2 →
      (edgeCorr F f₂).target p.1.1 = (edgeCorr F g₂).target q.1.1 →
      (compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
          (e _ ((edgeCorr F f₁).target p.1.2)).1 (overlap.dartCircle _ (a₀, 1)) =
            (e _ ((edgeCorr F g₁).target q.1.2)).1 (overlap.dartCircle _ (a₀, 1))) ∧
        (compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
          (e _ ((edgeCorr F f₁).target p.1.2)).1 (overlap.dartCircle _ (a₀, 0)) ≠
            (e _ ((edgeCorr F g₁).target q.1.2)).1 (overlap.dartCircle _ (a₀, 0))) := by
    intro p q hs ht
    have i1 := incidence_ne_zero_of_edges he (show s₀ a₀ = false from rfl) rfl f₂ p.1.1
    have i2 := incidence_ne_zero_of_edges he
      (show Function.update s₀ a₀ true b₀ = false by decide) rfl f₁ p.1.2
    have j1 := incidence_ne_zero_of_edges he (show s₀ b₀ = false from rfl) rfl g₂ q.1.1
    have j2 := incidence_ne_zero_of_edges he
      (show Function.update s₀ b₀ true a₀ = false by decide) hu g₁ q.1.2
    rw [← p.2] at i1
    rw [← q.2, ← ht] at j1
    rw [← hs] at j2
    have k1 := key1 _ _ _ _ i1 i2 j1 j2
    have k0 := key0 _ _ _ _ i1 i2 j1 j2
    rw [mapComp_eq_iff_of_clauses hD he hf hab rfl rfl f₁ f₂ g₁ g₂ p q]
    exact ⟨⟨fun h3 => k1.1 (h3.2.2 hlady), fun h4 => ⟨hs, ht, fun _ => k1.2 h4⟩⟩,
      ⟨fun h3 => k0.1 (h3.2.2 hlady), fun h4 => ⟨hs, ht, fun _ => k0.2 h4⟩⟩⟩
  -- two middle generators, over `10` and over `01`, with different labels at the dart `(0, 1)`
  obtain ⟨m, m', hm1, hm2, hm3, hm4, hmm⟩ :
      ∃ (m : overlap.Circle (Function.update s₀ a₀ true) → Bool)
        (m' : overlap.Circle (Function.update s₀ b₀ true) → Bool),
        differentialCoeff overlap ⟨Function.update s₀ a₀ true, m⟩ ⟨s₀, fun _ => false⟩ ≠ 0 ∧
        differentialCoeff overlap
          ⟨Function.update (Function.update s₀ a₀ true) b₀ true, fun _ => true⟩
          ⟨Function.update s₀ a₀ true, m⟩ ≠ 0 ∧
        differentialCoeff overlap ⟨Function.update s₀ b₀ true, m'⟩ ⟨s₀, fun _ => false⟩ ≠ 0 ∧
        differentialCoeff overlap
          ⟨Function.update (Function.update s₀ a₀ true) b₀ true, fun _ => true⟩
          ⟨Function.update s₀ b₀ true, m'⟩ ≠ 0 ∧
        m (overlap.dartCircle _ (a₀, 1)) ≠ m' (overlap.dartCircle _ (a₀, 1)) := by
    decide +kernel
  obtain ⟨X, hX⟩ : ∃ X, (e (Function.update (Function.update s₀ a₀ true) b₀ true) X).1 =
      fun _ => true := ⟨(e _).symm ⟨_, Set.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Y, hY⟩ : ∃ Y, (e (Function.update s₀ a₀ true) Y).1 = m :=
    ⟨(e _).symm ⟨_, Set.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', (e (Function.update s₀ b₀ true) Y').1 = m' :=
    ⟨(e _).symm ⟨_, Set.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, (e s₀ Z).1 = fun _ => false :=
    ⟨(e _).symm ⟨_, Set.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩
  have c1 := he (Function.update s₀ a₀ true) b₀ (by decide) f₁ X Y
  rw [hX, hY, if_neg hm2] at c1
  obtain ⟨⟨t₁, ht₁⟩⟩ := (Nat.card_pos_iff.1 (c1 ▸ Nat.one_pos)).1
  have c2 := he s₀ a₀ rfl f₂ Y Z
  rw [hY, hZ, if_neg hm1] at c2
  obtain ⟨⟨t₂, ht₂⟩⟩ := (Nat.card_pos_iff.1 (c2 ▸ Nat.one_pos)).1
  have c3 := card_fibre_of_edges he (show Function.update s₀ b₀ true a₀ = false by decide) hu
    g₁ X Y'
  rw [hX, hY', if_neg (show incidence overlap _ _ ≠ 0 from hm4)] at c3
  obtain ⟨⟨u₁, hu₁⟩⟩ := (Nat.card_pos_iff.1 (c3 ▸ Nat.one_pos)).1
  have c4 := he s₀ b₀ rfl g₂ Y' Z
  rw [hY', hZ, if_neg hm3] at c4
  obtain ⟨⟨u₂, hu₂⟩⟩ := (Nat.card_pos_iff.1 (c4 ▸ Nat.one_pos)).1
  let p : (edgeCorr F f₁ ≫ edgeCorr F f₂).carrier := ⟨(t₂, t₁), ht₁.2.trans ht₂.1.symm⟩
  let q' : (edgeCorr F g₁ ≫ edgeCorr F g₂).carrier := ⟨(u₂, u₁), hu₁.2.trans hu₂.1.symm⟩
  refine ⟨e, hiff, ⟨p, (compEquiv F g₁ g₂).symm (compEquiv F f₁ f₂ p),
    (Equiv.apply_symm_apply _ _).symm⟩, p, q', ht₁.1.trans hu₁.1.symm, ht₂.2.trans hu₂.2.symm,
    fun hpq => ?_⟩
  have h1 := ((hiff p q' (ht₁.1.trans hu₁.1.symm) (ht₂.2.trans hu₂.2.symm)).1).1 hpq
  have hp : (edgeCorr F f₁).target p.1.2 = Y := ht₁.2
  have hq : (edgeCorr F g₁).target q'.1.2 = Y' := hu₁.2
  rw [hp, hq, hY, hY'] at h1
  exact hmm h1

/-- Property. The vertices of a Khovanov functor in quantum grading `j` carry the Khovanov chain
groups of that quantum grading, with the grading conventions of `KhovanovB.homology`: over a
field, the values at the vertices with `i + n₋` coordinates `1` have together as many elements
as the dimension of the space of chains of which `KhovanovB.homology K D o i j` is the
homology, where `n₋` is the number of negative crossings. -/
theorem card_obj_eq_finrank_bracketPiece (K : Type) [Field K] {D : PD} {o : D.Orientation}
    {j : ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o {j} F) (i : ℤ) :
    Nat.card (Σ s : {s : D.State // ((Finset.univ.filter fun c => s c = true).card : ℤ) =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card},
        vertexSet F s.1) =
      Module.finrank K (bracketPiece K D
        (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
        (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) := by
  obtain ⟨e, -, -⟩ := h
  exact card_sigma_obj_eq_finrank_bracketPiece K e _

/-- Value. In all quantum gradings the value of a Khovanov functor at a vertex consists of all
Khovanov generators over the vertex: for a state with `k` circles it has `2 ^ k` elements. -/
theorem card_obj_univ {D : PD} {o : D.Orientation}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o Set.univ F) (s : D.State) :
    Nat.card (vertexSet F s) = 2 ^ Fintype.card (D.Circle s) := by
  obtain ⟨e, -, -⟩ := h
  rw [Nat.card_congr ((e s).trans (Equiv.subtypeUnivEquiv fun _ => Set.mem_univ _)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

/-- Property. A Khovanov functor in a set `J` of quantum gradings is the part of a Khovanov
functor in a larger set `J'` on the generators with quantum grading in `J`, on vertices and on
edges: the values of the first at the vertices embed into the values of the second, onto the
elements whose generator has its quantum grading in `J`, and the correspondence of an edge has
as many elements between two generators for the first functor as between their images for the
second.  With `J'` the set of all integers and `J` a single grading, this is the part of the
Khovanov functor in one quantum grading. -/
theorem exists_embedding_of_subset {D : PD} {o : D.Orientation} {J J' : Set ℤ} (hJ : J ⊆ J')
    {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o J F) (h' : IsBurnsideFunctor D o J' F') :
    ∃ (e' : ∀ s : D.State, vertexSet F' s ≃ Gen D o J' s)
      (ι : ∀ s : D.State, vertexSet F s ↪ vertexSet F' s),
      (∀ (s : D.State) (y : vertexSet F' s), y ∈ Set.range (ι s) ↔
        (EnhancedState.mk s (e' s y).1).qDegree +
          (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J) ∧
      ∀ (s : D.State) (c : D.Crossing), s c = false →
        ∀ (f : (⟨⟨Function.update s c true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (x : vertexSet F (Function.update s c true)) (y : vertexSet F s),
          Nat.card {t : (edgeCorr F f).carrier //
              (edgeCorr F f).source t = x ∧ (edgeCorr F f).target t = y} =
            Nat.card {t : (edgeCorr F' f).carrier //
              (edgeCorr F' f).source t = ι _ x ∧ (edgeCorr F' f).target t = ι _ y} := by
  obtain ⟨e, he, -⟩ := h
  obtain ⟨e', he', -⟩ := h'
  have hlab : ∀ (s : D.State) (x : vertexSet F s),
      (e' s ((e' s).symm ⟨(e s x).1, hJ (e s x).2⟩)).1 = (e s x).1 := fun s x => by
    rw [Equiv.apply_symm_apply]
  refine ⟨e', fun s => ⟨fun x => (e' s).symm ⟨(e s x).1, hJ (e s x).2⟩, fun x y hxy => ?_⟩,
    fun s y => ⟨?_, fun hy => ⟨(e s).symm ⟨(e' s y).1, hy⟩, ?_⟩⟩, fun s c hc f x y => ?_⟩
  · have h1 := (e' s).symm.injective hxy
    have h2 : (e s x).1 = (e s y).1 := Subtype.mk.inj h1
    exact (e s).injective (Subtype.ext h2)
  · rintro ⟨x, rfl⟩
    change (EnhancedState.mk s (e' s ((e' s).symm ⟨(e s x).1, hJ (e s x).2⟩)).1).qDegree +
      _ - _ ∈ J
    rw [hlab]
    exact (e s x).2
  · change (e' s).symm ⟨(e s ((e s).symm ⟨(e' s y).1, hy⟩)).1, _⟩ = y
    simp only [Equiv.apply_symm_apply]
    exact (e' s).symm_apply_apply y
  · rw [he s c hc f x y, he' s c hc f]
    change _ = if differentialCoeff D
      ⟨Function.update s c true, (e' _ ((e' _).symm ⟨(e _ x).1, hJ (e _ x).2⟩)).1⟩
      ⟨s, (e' s ((e' s).symm ⟨(e s y).1, hJ (e s y).2⟩)).1⟩ = 0
      then 0 else 1
    rw [hlab, hlab]

/-- The condition of the ladybug matching for a functor `F` on the cube of a diagram whose vertex
sets are identified by `e` with the labellings of the circles: on every ladybug face, two
composable pairs through the two intermediate vertices that the composition bijections identify
have middle generators with equal labels on the circles that the ladybug matching matches. -/
def LadybugRule {D : PD}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0})
    (e : ∀ s : D.State, vertexSet F s ≃ (D.Circle s → Bool)) : Prop :=
  ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
    ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
          LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
      (f₂ : (⟨⟨Function.update s a true⟩⟩ :
          LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
          LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
      (g₂ : (⟨⟨Function.update s b true⟩⟩ :
          LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (p : pairs F f₁ f₂) (q : pairs F g₁ g₂),
      compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q →
      ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
        e _ (pairMiddle p) Z₁ = e _ (pairMiddle q) Z₂

/-- Property. In all quantum gradings the property is that of the Khovanov functor of the
source, which has neither a set of gradings nor an orientation: `F` is a Khovanov functor for
the set of all integers exactly when there are bijections from the sets `F s` to the sets of all
labellings of the circles of the states `s`, with the conditions on the edges and on the ladybug
faces. -/
theorem isBurnsideFunctor_univ_iff {D : PD} (o : D.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}) :
    IsBurnsideFunctor D o Set.univ F ↔
      ∃ e : ∀ s : D.State, vertexSet F s ≃ (D.Circle s → Bool),
        (∀ (s : D.State) (c : D.Crossing), s c = false →
          ∀ (f : (⟨⟨Function.update s c true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
            (x : vertexSet F (Function.update s c true)) (y : vertexSet F s),
            Nat.card {t : (edgeCorr F f).carrier //
                (edgeCorr F f).source t = x ∧ (edgeCorr F f).target t = y} =
              if differentialCoeff D ⟨Function.update s c true, e _ x⟩ ⟨s, e s y⟩ = 0 then 0
              else 1) ∧
        LadybugRule F e := by
  constructor
  · rintro ⟨e, he, hl⟩
    exact ⟨fun s => (e s).trans (Equiv.subtypeUnivEquiv fun _ => Set.mem_univ _), he, hl⟩
  · rintro ⟨e, he, hl⟩
    exact ⟨fun s => (e s).trans (Equiv.subtypeUnivEquiv fun _ => Set.mem_univ _).symm, he, hl⟩

/-- Property. In all quantum gradings the orientation plays no role: a Khovanov functor for the
set of all integers with respect to one orientation is one with respect to every orientation. -/
theorem isBurnsideFunctor_univ_of_orientation {D : PD} (o o' : D.Orientation)
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsBurnsideFunctor D o Set.univ F) : IsBurnsideFunctor D o' Set.univ F :=
  (isBurnsideFunctor_univ_iff o' F).2 ((isBurnsideFunctor_univ_iff o F).1 h)

/-- Value. For the empty set of quantum gradings the property holds exactly for the functors
with empty values at all vertices: the part of the Khovanov functor in no quantum grading. -/
theorem isBurnsideFunctor_empty_iff {D : PD} (o : D.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}) :
    IsBurnsideFunctor D o ∅ F ↔ ∀ s : D.State, IsEmpty (vertexSet F s) := by
  constructor
  · rintro ⟨e, -, -⟩ s
    exact ⟨fun x => Set.notMem_empty _ (e s x).2⟩
  · intro h
    have : ∀ s : D.State, IsEmpty (Gen D o ∅ s) := fun s =>
      ⟨fun l => Set.notMem_empty _ l.2⟩
    exact ⟨fun s => @Equiv.equivOfIsEmpty _ _ (h s) _, fun s c _ f x y => (h s).elim y,
      fun s a b _ f₁ f₂ g₁ g₂ p q _ Z₁ Z₂ _ => (h _).elim ((F.map f₁).target p.1.2)⟩

end BurnsideFunctorSanity

end KhovanovB
