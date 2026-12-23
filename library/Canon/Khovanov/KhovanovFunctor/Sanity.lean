/-
Tests for the Khovanov functor in one quantum degree.
-/
import Canon.Khovanov.KhovanovFunctor
import Canon.Khovanov.BurnsideFunctor.Sanity
import Canon.Diagram.Skein
import Canon.Khovanov.LadybugLeft.Sanity

/-!
# Tests: the Khovanov functor in a quantum degree

* examples: every diagram has a Khovanov functor in every quantum degree, for instance the Hopf
  link diagram and the round circle;
* values: the numbers of elements at the vertices and along the edge for the round circle and for
  the two diagrams of the unknot with one crossing, in each quantum degree; the composition
  bijections on the ladybug face of two overlapping circles, in the quantum degree `0`;
* non-examples: the functor without elements between different vertices on the positive kink in
  degree `1`; a functor of all quantum degrees; a functor of another degree;
* properties: the functor of one degree is the part of the functor of all degrees on the
  generators of that degree; two Khovanov functors of a diagram in one degree have the same
  values on vertices, edges and faces; the vertices carry the Khovanov chain groups of that
  quantum degree.
-/

namespace KhovanovB

namespace KhovanovFunctorSanity

open CategoryTheory Diagram BurnsideFunctorSanity

/-- Example. Every oriented diagram has a Khovanov functor in every quantum degree. -/
theorem exists_isKhovanovFunctor (D : PD) (o : D.Orientation) (j : ℤ) :
    ∃ F, IsKhovanovFunctor D o j F :=
  exists_isBurnsideFunctor_of_isPlanar D.isPlanar o {j}

/-- Example. The Hopf link diagram, with any orientation, has a Khovanov functor in every
quantum degree. -/
theorem exists_isKhovanovFunctor_hopf (o : Example.hopf.Orientation) (j : ℤ) :
    ∃ F, IsKhovanovFunctor Example.hopf o j F :=
  exists_isBurnsideFunctor_hopf o {j}

/-- Example. For the round circle the functor that has the generators of quantum grading `j` at
the only vertex of the cube is a Khovanov functor in the quantum degree `j`. -/
theorem isKhovanovFunctor_discrete_unknot (o : Example.unknot.Orientation) (j : ℤ) :
    IsKhovanovFunctor Example.unknot o j (discrete Example.unknot o {j}) :=
  isBurnsideFunctor_discrete_unknot o {j}

/-- Value. A Khovanov functor of the round circle has one element in each of the quantum degrees
`1` and `-1`, the labels `x₊` and `x₋` of the circle, and none in the quantum degree `0`. -/
theorem card_vertex_unknot (o : Example.unknot.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.unknot.numCrossings))
      Burnside.FiniteSet.{0}) (s : Example.unknot.State) :
    (IsKhovanovFunctor Example.unknot o 1 F → Nat.card (F.obj ⟨⟨s⟩⟩).carrier = 1) ∧
      (IsKhovanovFunctor Example.unknot o (-1) F → Nat.card (F.obj ⟨⟨s⟩⟩).carrier = 1) ∧
      (IsKhovanovFunctor Example.unknot o 0 F → Nat.card (F.obj ⟨⟨s⟩⟩).carrier = 0) :=
  card_obj_unknot o F s

/-- Value. A Khovanov functor of the diagram of the unknot with one positive crossing has, at
the vertices `0` and `1` of the cube, `1` and `1` elements in the quantum degree `3`, then `2`
and `1` elements in the quantum degree `1`, then `1` and `0` elements in the quantum degree
`-1`, and none in the quantum degree `-3`. -/
theorem card_vertex_kink
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kink.numCrossings))
      Burnside.FiniteSet.{0}) :
    (IsKhovanovFunctor Example.kink Example.kinkOrientation 3 F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) ∧
      (IsKhovanovFunctor Example.kink Example.kinkOrientation 1 F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 2 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) ∧
      (IsKhovanovFunctor Example.kink Example.kinkOrientation (-1) F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 0) ∧
      (IsKhovanovFunctor Example.kink Example.kinkOrientation (-3) F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 0 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 0) :=
  card_obj_kink F

/-- Value. In the quantum degree `3` a Khovanov functor of the diagram of the unknot with one
positive crossing has exactly one element at the vertex `0` of the cube, the circle labelled
`x₊` with the shift by the positive crossing; in the quantum degree `-3` it has none, by
`card_vertex_kink`, so the sign of the quantum degree matters. -/
theorem card_vertex_kink_three
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kink.numCrossings))
      Burnside.FiniteSet.{0})
    (h : IsKhovanovFunctor Example.kink Example.kinkOrientation 3 F) :
    Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 :=
  ((card_vertex_kink F).1 h).1

/-- Value. A Khovanov functor of the diagram of the unknot with one negative crossing has, at
the vertices `0` and `1` of the cube, `0` and `1` elements in the quantum degree `1`, then `1`
and `2` elements in the quantum degree `-1`, then `1` and `1` elements in the quantum degree
`-3`, and none in the quantum degree `3`: the quantum grading carries the shift by the numbers
of positive and negative crossings. -/
theorem card_vertex_kinkNeg
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings))
      Burnside.FiniteSet.{0}) :
    (IsKhovanovFunctor Example.kinkNeg Example.kinkNegOrientation 1 F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 0 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) ∧
      (IsKhovanovFunctor Example.kinkNeg Example.kinkNegOrientation (-1) F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 2) ∧
      (IsKhovanovFunctor Example.kinkNeg Example.kinkNegOrientation (-3) F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 1 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) ∧
      (IsKhovanovFunctor Example.kinkNeg Example.kinkNegOrientation 3 F →
        Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 0 ∧
          Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 0) :=
  card_obj_kinkNeg F

/-- Value. For the diagram of the unknot with one positive crossing the edge of the cube merges
two circles into one.  The correspondence of the edge has one element in the quantum degree `3`,
where `x₊ ⊗ x₊` goes to `x₊`; two elements in the quantum degree `1`, where `x₊ ⊗ x₋` and
`x₋ ⊗ x₊` go to `x₋`; and none in the quantum degree `-1`, where `x₋ ⊗ x₋` goes to `0`. -/
theorem card_edge_kink
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kink.numCrossings))
      Burnside.FiniteSet.{0})
    (s : Example.kink.State) (c : Example.kink.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ :
      LocallyDiscrete (Burnside.Cube Example.kink.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    (IsKhovanovFunctor Example.kink Example.kinkOrientation 3 F →
        Nat.card (F.map f).carrier = 1) ∧
      (IsKhovanovFunctor Example.kink Example.kinkOrientation 1 F →
        Nat.card (F.map f).carrier = 2) ∧
      (IsKhovanovFunctor Example.kink Example.kinkOrientation (-1) F →
        Nat.card (F.map f).carrier = 0) :=
  card_map_kink_of_grading F s c hc f

/-- Value. For the diagram of the unknot with one negative crossing the edge of the cube splits
one circle into two.  The correspondence of the edge has two elements in the quantum degree
`-1`, where `x₊` goes to `x₊ ⊗ x₋ + x₋ ⊗ x₊`; one element in the quantum degree `-3`, where
`x₋` goes to `x₋ ⊗ x₋`; and none in the quantum degree `1`. -/
theorem card_edge_kinkNeg
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings))
      Burnside.FiniteSet.{0})
    (s : Example.kinkNeg.State) (c : Example.kinkNeg.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ :
      LocallyDiscrete (Burnside.Cube Example.kinkNeg.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    (IsKhovanovFunctor Example.kinkNeg Example.kinkNegOrientation (-1) F →
        Nat.card (F.map f).carrier = 2) ∧
      (IsKhovanovFunctor Example.kinkNeg Example.kinkNegOrientation (-3) F →
        Nat.card (F.map f).carrier = 1) ∧
      (IsKhovanovFunctor Example.kinkNeg Example.kinkNegOrientation 1 F →
        Nat.card (F.map f).carrier = 0) :=
  card_map_kinkNeg_of_grading F s c hc f

/-- An orientation of two overlapping circles, for which one crossing is positive and one is
negative: that of the Hopf link diagram, which has the same arcs. -/
abbrev overlapOrientation : overlap.Orientation :=
  Example.hopfOrientation.crossingChange (0 : Fin 2)

/-- The rule of the ladybug matching of the right pair on the face of two overlapping circles,
in the quantum degree `0`, read on the labels that the identification `e` gives to the middle
generators: a composable pair through the vertex `10` and a composable pair through the vertex
`01` with the same source and the same target are identified by the composition bijections
exactly when their middle generators carry the same label on the circles through the dart
`(0, 1)`, which the ladybug matching of the right pair matches. -/
def OverlapRuleZero
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube overlap.numCrossings))
      Burnside.FiniteSet.{0})
    (f₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₁₀⟩⟩)
    (f₂ : (⟨⟨s₁₀⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (g₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀₁⟩⟩)
    (g₂ : (⟨⟨s₀₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (e : ∀ s : overlap.State, vertexSet F s ≃ Gen overlap overlapOrientation {0} s) : Prop :=
  ∀ (p : pairs F f₁ f₂) (q : pairs F g₁ g₂),
    pairSource p = pairSource q → pairTarget p = pairTarget q →
      (compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
        (e _ (pairMiddle p)).1 (overlap.dartCircle _ (a₀, 1)) =
          (e _ (pairMiddle q)).1 (overlap.dartCircle _ (a₀, 1)))

/-- Value. The ladybug face of two overlapping circles, in the quantum degree `0`.  Over the state
`00` the circle labelled `1 = x₊`, over the state `11` the circle labelled `x = x₋` and over
each of the states `10` and `01` the two labellings of the two circles by one `1` and one `x`
have the quantum degree `0`, and the face is a ladybug configuration.  For a Khovanov functor in
the quantum degree `0` the composition bijections on this face follow the ladybug matching of
the right pair, `OverlapRuleZero`; and there are a composable pair through the vertex `10` and
one through the vertex `01` with the same source and the same target that are not identified. -/
theorem mapComp_eq_iff_overlap_zero
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube overlap.numCrossings))
      Burnside.FiniteSet.{0})
    (h : IsKhovanovFunctor overlap overlapOrientation 0 F)
    (f₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₁₀⟩⟩)
    (f₂ : (⟨⟨s₁₀⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (g₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀₁⟩⟩)
    (g₂ : (⟨⟨s₀₁⟩⟩ : LocallyDiscrete (Burnside.Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩) :
    ∃ e : ∀ s : overlap.State, vertexSet F s ≃ Gen overlap overlapOrientation {0} s,
      OverlapRuleZero F f₁ f₂ g₁ g₂ e ∧
      ∃ (p : pairs F f₁ f₂) (q : pairs F g₁ g₂),
        pairSource p = pairSource q ∧ pairTarget p = pairTarget q ∧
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
  have hiff : ∀ (p : (edgeCorr F f₁ ≫ edgeCorr F f₂).carrier)
      (q : (edgeCorr F g₁ ≫ edgeCorr F g₂).carrier),
      (edgeCorr F f₁).source p.1.2 = (edgeCorr F g₁).source q.1.2 →
      (edgeCorr F f₂).target p.1.1 = (edgeCorr F g₂).target q.1.1 →
      (compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
          (e _ ((edgeCorr F f₁).target p.1.2)).1 (overlap.dartCircle _ (a₀, 1)) =
            (e _ ((edgeCorr F g₁).target q.1.2)).1 (overlap.dartCircle _ (a₀, 1))) := by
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
    rw [mapComp_eq_iff_of_clauses hD he hf hab rfl rfl f₁ f₂ g₁ g₂ p q]
    exact ⟨fun h3 => k1.1 (h3.2.2 hlady), fun h4 => ⟨hs, ht, fun _ => k1.2 h4⟩⟩
  -- two middle generators, over `10` and over `01`, with different labels at the dart `(0, 1)`
  obtain ⟨m, m', hm1, hm2, hm3, hm4, hmm, hq, hq'⟩ :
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
        m (overlap.dartCircle _ (a₀, 1)) ≠ m' (overlap.dartCircle _ (a₀, 1)) ∧
        (EnhancedState.mk (Function.update s₀ a₀ true) m).qDegree +
            (Finset.univ.filter fun c => overlap.sign overlapOrientation c = 1).card -
          2 * (Finset.univ.filter fun c => overlap.sign overlapOrientation c = -1).card = 0 ∧
        (EnhancedState.mk (Function.update s₀ b₀ true) m').qDegree +
            (Finset.univ.filter fun c => overlap.sign overlapOrientation c = 1).card -
          2 * (Finset.univ.filter fun c => overlap.sign overlapOrientation c = -1).card = 0 := by
    decide +kernel
  have hqX : (EnhancedState.mk (Function.update (Function.update s₀ a₀ true) b₀ true)
      (fun _ => true)).qDegree +
        (Finset.univ.filter fun c => overlap.sign overlapOrientation c = 1).card -
      2 * (Finset.univ.filter fun c => overlap.sign overlapOrientation c = -1).card = 0 := by
    decide +kernel
  have hqZ : (EnhancedState.mk s₀ (fun _ => false)).qDegree +
        (Finset.univ.filter fun c => overlap.sign overlapOrientation c = 1).card -
      2 * (Finset.univ.filter fun c => overlap.sign overlapOrientation c = -1).card = 0 := by
    decide +kernel
  obtain ⟨X, hX⟩ : ∃ X, (e (Function.update (Function.update s₀ a₀ true) b₀ true) X).1 =
      fun _ => true := ⟨(e _).symm ⟨_, hqX⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Y, hY⟩ : ∃ Y, (e (Function.update s₀ a₀ true) Y).1 = m :=
    ⟨(e _).symm ⟨_, hq⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', (e (Function.update s₀ b₀ true) Y').1 = m' :=
    ⟨(e _).symm ⟨_, hq'⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, (e s₀ Z).1 = fun _ => false :=
    ⟨(e _).symm ⟨_, hqZ⟩, by rw [Equiv.apply_symm_apply]⟩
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
  refine ⟨e, hiff, p, q', ht₁.1.trans hu₁.1.symm, ht₂.2.trans hu₂.2.symm, fun hpq => ?_⟩
  have h1 := (hiff p q' (ht₁.1.trans hu₁.1.symm) (ht₂.2.trans hu₂.2.symm)).1 hpq
  have hp : (edgeCorr F f₁).target p.1.2 = Y := ht₁.2
  have hq2 : (edgeCorr F g₁).target q'.1.2 = Y' := hu₁.2
  rw [hp, hq2, hY, hY'] at h1
  exact hmm h1

/-- Non-example. For the diagram of the unknot with one positive crossing, the functor that has
the generators of quantum grading `1` at the vertices and no elements between different
vertices is not a Khovanov functor in the quantum degree `1`: the Khovanov differential joins
these generators. -/
theorem not_isKhovanovFunctor_discrete_kink :
    ¬ IsKhovanovFunctor Example.kink Example.kinkOrientation 1
      (discrete Example.kink Example.kinkOrientation {1}) := by
  intro h
  have h2 := (card_edge_kink _ (fun _ => false) (0 : Fin 1) rfl
    (edgeHom (fun _ => false) (0 : Fin 1) rfl)).2.1 h
  have h0 : IsEmpty ((discrete Example.kink Example.kinkOrientation {1}).map
      (edgeHom (fun _ => false) (0 : Fin 1) rfl)).carrier :=
    CubeChains.isEmpty_discreteFunctor_map _ _
      (fun h => absurd (congrArg (fun v : Burnside.Cube 1 => v.vertex 0) h) (by decide))
  exact absurd (h2.symm.trans (@Nat.card_of_isEmpty _ h0)) (by norm_num)

/-- Non-example. A Khovanov functor of the round circle in all quantum gradings, which has two
elements at the vertex, is not a Khovanov functor in any one quantum degree. -/
theorem not_isKhovanovFunctor_unknot_of_isBurnsideFunctor_univ (o : Example.unknot.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.unknot.numCrossings))
      Burnside.FiniteSet.{0}) (h : IsBurnsideFunctor Example.unknot o Set.univ F) (j : ℤ) :
    ¬ IsKhovanovFunctor Example.unknot o j F := by
  intro hj
  have hs : Example.unknot.State := fun c => c.elim0
  have h2 : Nat.card (vertexSet F hs) = 2 := by
    rw [card_obj_univ h hs]
    revert hs
    decide
  obtain ⟨e, -, -⟩ := h
  obtain ⟨e', -, -⟩ := hj
  have hle : Nat.card (vertexSet F hs) ≤ 1 := by
    rw [Nat.card_congr (e' hs)]
    refine Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => Subtype.ext ?_⟩
    have ha := Set.mem_singleton_iff.1 a.2
    have hb := Set.mem_singleton_iff.1 b.2
    have key : ∀ (s : Example.unknot.State) (l l' : Example.unknot.Circle s → Bool),
        (EnhancedState.mk s l).qDegree = (EnhancedState.mk s l').qDegree → l = l' := by
      decide
    exact key hs a.1 b.1 (by linarith)
  omega

/-- Non-example. A Khovanov functor of the round circle in the quantum degree `1` is not one in
the quantum degree `0`: the degree is part of the notion. -/
theorem not_isKhovanovFunctor_unknot_zero_of_one (o : Example.unknot.Orientation)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube Example.unknot.numCrossings))
      Burnside.FiniteSet.{0}) (h : IsKhovanovFunctor Example.unknot o 1 F) :
    ¬ IsKhovanovFunctor Example.unknot o 0 F := by
  intro h0
  have hs : Example.unknot.State := fun c => c.elim0
  have h1 := (card_vertex_unknot o F hs).1 h
  have h2 := (card_vertex_unknot o F hs).2.2 h0
  omega

/-- Property. The Khovanov functor in the quantum degree `j` is the part, on the generators of
quantum grading `j`, of the Khovanov functor of all quantum gradings: the sets of the first at
the vertices embed into those of the second, onto the generators of quantum grading `j`, and an
edge has as many elements between two generators for the first functor as between their images
for the second. -/
theorem exists_embedding_of_isKhovanovFunctor {D : PD} {o : D.Orientation} {j : ℤ}
    {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsKhovanovFunctor D o j F) (h' : IsBurnsideFunctor D o Set.univ F') :
    ∃ (e' : ∀ s : D.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃ Gen D o Set.univ s)
      (ι : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ↪ (F'.obj ⟨⟨s⟩⟩).carrier),
      (∀ (s : D.State) (y : (F'.obj ⟨⟨s⟩⟩).carrier), y ∈ Set.range (ι s) ↔
        (EnhancedState.mk s (e' s y).1).qDegree +
          (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j) ∧
      ∀ (s : D.State) (c : D.Crossing), s c = false →
        ∀ (f : (⟨⟨Function.update s c true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
          Nat.card {t : (F.map f).carrier //
              (F.map f).source t = x ∧ (F.map f).target t = y} =
            Nat.card {t : (F'.map f).carrier //
              (F'.map f).source t = ι _ x ∧ (F'.map f).target t = ι _ y} := by
  obtain ⟨e', ι, h1, h2⟩ := exists_embedding_of_subset (Set.subset_univ {j}) h h'
  exact ⟨e', ι, fun s y => (h1 s y).trans Set.mem_singleton_iff, h2⟩

/-- Property. Two Khovanov functors of a diagram in the same quantum degree have the same
values on vertices, edges and two-dimensional faces: there are bijections `φ` between their sets
at the vertices, over which the correspondences of every edge are in bijection, and for which
composable pairs around a face that correspond under `φ` are identified by the composition
bijections of one functor exactly when they are identified by those of the other.  These are
the data that fix a functor on the cube up to natural isomorphism. -/
theorem exists_equiv_of_isKhovanovFunctor {D : PD} {o : D.Orientation} {j : ℤ}
    {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsKhovanovFunctor D o j F) (h' : IsKhovanovFunctor D o j F') :
    ∃ φ : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ (F'.obj ⟨⟨s⟩⟩).carrier,
      (∀ (s : D.State) (c : D.Crossing), s c = false →
        ∀ f : (⟨⟨Function.update s c true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩,
          ∃ ψ : (F.map f).carrier ≃ (F'.map f).carrier, ∀ t : (F.map f).carrier,
            (F'.map f).source (ψ t) = φ _ ((F.map f).source t) ∧
              (F'.map f).target (ψ t) = φ _ ((F.map f).target t)) ∧
      FacesAgree F F' φ :=
  exists_equiv_of_isBurnsideFunctor D.isPlanar h h'

/-- Property. The vertices of a Khovanov functor in the quantum degree `j` carry the Khovanov
chain groups of that quantum degree: over a field, the sets at the vertices with `i + n₋`
coordinates `1` have together as many elements as the dimension of the space of chains of which
`KhovanovB.homology K D o i j` is the homology, where `n₋` is the number of negative
crossings. -/
theorem card_vertex_eq_finrank_bracketPiece (K : Type) [Field K] {D : PD} {o : D.Orientation}
    {j : ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}}
    (h : IsKhovanovFunctor D o j F) (i : ℤ) :
    Nat.card (Σ s : {s : D.State // ((Finset.univ.filter fun c => s c = true).card : ℤ) =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card},
        (F.obj ⟨⟨s.1⟩⟩).carrier) =
      Module.finrank K (bracketPiece K D
        (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
        (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) :=
  card_obj_eq_finrank_bracketPiece K h i

end KhovanovFunctorSanity

end KhovanovB

namespace KhovanovB

namespace KhovanovFunctorSanity

open CategoryTheory Diagram

/-! ### The pair of the ladybug matching

On two overlapping circles the matchings of the right pair and of the left pair differ by the
exchange of the two circles, which the bijections with the generators absorb.  The diagram
`LadybugLeftSanity.curl`, two overlapping circles with a curl in one of them, has no such
symmetry: there the functors made with the two pairs are different, and a Khovanov functor is
made with the right pair. -/

/-- Non-example. The pair of the ladybug matching matters.  For the diagram `curl`, two
overlapping circles with a curl, a Khovanov functor in the quantum degree `0` is not a functor
made with the ladybug matching of the left pair: on the ladybug face of the crossings `0` and
`1` the two pairs ask for different identifications of the composites. -/
theorem not_isBurnsideFunctorLeft_curl_of_isKhovanovFunctor
    (F : StrictlyUnitaryLaxFunctor
      (LocallyDiscrete (Burnside.Cube LadybugLeftSanity.curl.numCrossings))
      Burnside.FiniteSet.{0})
    (h : IsKhovanovFunctor LadybugLeftSanity.curl LadybugLeftSanity.curlOrientation 0 F) :
    ¬ IsBurnsideFunctorLeft LadybugLeftSanity.curl LadybugLeftSanity.curlOrientation {0} F :=
  fun h' => LadybugLeftSanity.not_isBurnsideFunctor_and_isBurnsideFunctorLeft_curl F ⟨h, h'⟩

/-- Example. The diagram `curl` has a functor made with the left pair in the quantum degree `0`,
and it is not a Khovanov functor in that degree. -/
theorem exists_isBurnsideFunctorLeft_curl_and_not_isKhovanovFunctor :
    ∃ F, IsBurnsideFunctorLeft LadybugLeftSanity.curl LadybugLeftSanity.curlOrientation {0} F ∧
      ¬ IsKhovanovFunctor LadybugLeftSanity.curl LadybugLeftSanity.curlOrientation 0 F :=
  LadybugLeftSanity.exists_isBurnsideFunctorLeft_and_not_isBurnsideFunctor_curl

end KhovanovFunctorSanity

end KhovanovB
