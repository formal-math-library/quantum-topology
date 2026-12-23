/-
Tests for the Khovanov spectrum.
-/
import Canon.Khovanov.Spectrum
import Canon.Khovanov.BurnsideFunctor.Sanity
import Canon.Khovanov.Homology.Sanity
import Canon.Topology.StableSpace.Sanity
import Canon.Lemmas.BoxMap.WedgeMap
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.CoherentExists
import Canon.Lemmas.Burnside.EmptyRefinement
import Canon.Lemmas.Burnside.RealizationBottom
import Canon.Lemmas.Burnside.RealizationOneCohomology
import Canon.Lemmas.Burnside.RealizationOneSphere
import Canon.Lemmas.Burnside.RealizationSphere
import Canon.Lemmas.Burnside.RealizationZero

/-!
# Tests for the Khovanov spectrum

The tests use the round circle and the two diagrams of the unknot with one crossing (`kink`, with
a positive crossing, and `kinkNeg`, with a negative one).

* Examples: a planar diagram with `n` crossings, `n₋` of them negative, has a Khovanov spectrum
  in every set of quantum gradings, and one of every degree `-k - n₋` with `k ≥ n`.
* Values: the Khovanov spectra of the round circle. In the quantum gradings `1` and `-1` they
  are the pairs of a `k`-dimensional sphere and `-k`, so they are the sphere spectrum; in the
  quantum grading `0`, where the unknot has no generator, the space is a point; for all quantum
  gradings it is a wedge of two spheres. The spheres are those of the little boxes,
  `BoxMap.Wedge`.
* Values: the degree of a Khovanov spectrum is `-k - n₋` for a natural number `k`, the dimension
  of the spatial refinement, so it is at most `-n₋`; for the negative kink it is at most `-1`,
  and for the positive kink the degree `-1` occurs.
* Non-examples: a formal suspension of degree `0` is not a Khovanov spectrum of the negative
  kink, and a formal suspension of positive degree is not a Khovanov spectrum of any diagram.
* The round circle up to stable homotopy equivalence, with the sphere spectrum `(S⁰, 0)` and
  the one-point space of the tests for formal suspensions. In the quantum gradings `1` and
  `-1` every Khovanov spectrum of the round circle is stably homotopy equivalent to the sphere
  spectrum; in every quantum grading, any two of its Khovanov spectra are stably homotopy
  equivalent, and the reduced cohomology with integer coefficients of a Khovanov spectrum in
  degree `i` is the Khovanov homology of the round circle in the bidegree `(i, j)`.
* Non-examples for the round circle: in the quantum gradings `1` and `-1`, no formal suspension
  of the one-point space and no formal suspension `(S⁰, m)` with `m ≠ 0` of the sphere spectrum
  is a Khovanov spectrum; in the other quantum gradings no `(S⁰, m)` is one.
* A diagram with a crossing: in the quantum grading `-1` every Khovanov spectrum of the positive
  kink is stably homotopy equivalent to the sphere spectrum, as for the round circle, and its
  reduced cohomology with integer coefficients in degree `i` is the Khovanov homology of the
  kink in the bidegree `(i, -1)`. The generator of this grading lies over the vertex `0` of the
  cube `2^1`, so the homotopy colimit over `2^1_+` attaches nothing to its sphere.
* The desuspension for a negative crossing: in the quantum grading `1` the generator of the
  negative kink lies over the vertex `1` of the cube, the homotopy colimit over `2^1_+` suspends
  its sphere once, and the desuspension for the negative crossing undoes this. So every
  Khovanov spectrum of the negative kink in this grading is stably homotopy equivalent to the
  sphere spectrum, and its reduced cohomology in degree `i` is the Khovanov homology of the
  negative kink in the bidegree `(i, 1)`.
* Two generators joined by an edge of the cube: in the quantum grading `3` the positive kink has
  one generator over each vertex of the cube, and the merge sends one to the other; in the
  quantum grading `-3` the negative kink has one over each vertex, and the split sends one to
  the other. The homotopy colimit over `2^1_+` is then the mapping cone of a map of spheres of
  degree one, so in these gradings every Khovanov spectrum is stably homotopy equivalent to the
  one-point space, and its reduced cohomology is the Khovanov homology, which vanishes.
* The merge and the split on cohomology: in the quantum grading `1` the positive kink has two
  generators over the vertex `0` and one over the vertex `1`, and the merge sends both to it;
  in the quantum grading `-1` the negative kink has one generator over the vertex `0`, and the
  split sends it to the two generators over the vertex `1`. The reduced cohomology of the
  realisation is the cohomology of the complex of functions on the generators, with the
  pull-back along the correspondence of the edge as its differential, so in these gradings the
  reduced cohomology of every Khovanov spectrum is the Khovanov homology: the integers in
  degree `0`, and zero otherwise.
* The cohomology of the Khovanov spectra of the two kinks in every bidegree: the gradings above
  are those in which the kinks have a generator, and in the other quantum gradings the Khovanov
  functor is empty and the cohomology of the realisation vanishes. So for the round circle and
  for both kinks, for every quantum grading `j`, every Khovanov spectrum `X` in the grading `j`
  and every `i`, the reduced cohomology of `X` with integer coefficients in degree `i` is the
  Khovanov homology in the bidegree `(i, j)`.
-/

namespace KhovanovB

namespace SpectrumSanity

open CategoryTheory Diagram

/-- Value. The degree of a Khovanov spectrum of a diagram with `n₋` negative crossings is
`-k - n₋` for a natural number `k`. -/
theorem exists_degree_eq {D : PD} {o : D.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrum D o J X) :
    ∃ k : ℕ, X.degree =
      -(k : ℤ) - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
  obtain ⟨F, -, k, R, rfl⟩ := h
  exact ⟨k, rfl⟩

/-- Value. The degree of a Khovanov spectrum of a diagram with `n₋` negative crossings is at
most `-n₋`: the realisation of a spatial refinement has a degree at most `0`, and it is
desuspended once for every negative crossing. -/
theorem degree_le {D : PD} {o : D.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrum D o J X) :
    X.degree ≤
      -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) := by
  obtain ⟨k, hk⟩ := exists_degree_eq h
  omega

/-- Example. A planar diagram with `n` crossings, `n₋` of them negative, has in every set of
quantum gradings a Khovanov spectrum of degree `-k - n₋`, for every `k ≥ n`. -/
theorem exists_isSpectrum_of_isPlanar {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (J : Set ℤ) (k : ℕ) (hk : D.numCrossings ≤ k) :
    ∃ X : Topology.FormalSuspension.{0}, IsSpectrum D o J X ∧ X.degree =
      -(k : ℤ) - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
  obtain ⟨F, hF⟩ := BurnsideFunctorSanity.exists_isBurnsideFunctor_of_isPlanar hD o J
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F k hk
  exact ⟨_, ⟨F, hF, k, R, rfl⟩, rfl⟩

/-- Example. The round circle has a Khovanov spectrum of degree `0` in every set of quantum
gradings. -/
theorem exists_isSpectrum_unknot (o : Example.unknot.Orientation) (J : Set ℤ) :
    ∃ X : Topology.FormalSuspension.{0}, IsSpectrum Example.unknot o J X ∧ X.degree = 0 := by
  obtain ⟨X, hX, hd⟩ := exists_isSpectrum_of_isPlanar (D := Example.unknot) (by decide) o J 0
    (by decide)
  refine ⟨X, hX, ?_⟩
  have h0 : (Finset.univ.filter fun c : Fin Example.unknot.numCrossings =>
      Example.unknot.sign o c = -1) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun c => c.elim0
  rw [hd, h0]
  rfl

/-- A Khovanov spectrum of the round circle is, for some `k`, the `k`-fold formal desuspension
of the wedge of `k`-dimensional spheres over the value of a Khovanov functor at the vertex of
the cube `2^0`, by a homeomorphism that preserves the base points. -/
theorem exists_homeomorph_wedge_unknot {o : Example.unknot.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrum Example.unknot o J X) :
    ∃ (F : StrictlyUnitaryLaxFunctor
        (LocallyDiscrete (Burnside.Cube Example.unknot.numCrossings)) Burnside.FiniteSet.{0})
      (k : ℕ), IsBurnsideFunctor Example.unknot o J F ∧ X.degree = -(k : ℤ) ∧
        ∃ e : X.space.right ≃ₜ
            BoxMap.Wedge (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) k,
          e X.space.pt = BoxMap.Wedge.base := by
  obtain ⟨F, hF, k, R, rfl⟩ := h
  have h0 : (Finset.univ.filter fun c : Fin Example.unknot.numCrossings =>
      Example.unknot.sign o c = -1) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun c => c.elim0
  obtain ⟨e, he, -⟩ := Burnside.CubePlus.exists_homeomorph_hocolim_extend_zero R.diagram
    (⟨fun i => i.elim0⟩ : Burnside.Cube 0)
  refine ⟨F, k, hF, ?_, e.symm, ?_⟩
  · change -(k : ℤ) + -((Finset.univ.filter fun c : Fin Example.unknot.numCrossings =>
      Example.unknot.sign o c = -1).card : ℤ) = -(k : ℤ)
    rw [h0]
    simp
  · exact e.symm_apply_eq.2 he.symm

/-- Value. A Khovanov spectrum of the round circle in the quantum grading `1` is a sphere with
its formal desuspension to degree `0`: for some `k` it is the pair of the `k`-dimensional
sphere and `-k`, by a homeomorphism that preserves the base points. This is the sphere
spectrum, as the Khovanov homology of the unknot in this grading is `ℤ` in degree `0`. -/
theorem isSpectrum_unknot_one {o : Example.unknot.Orientation}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrum Example.unknot o {1} X) :
    ∃ k : ℕ, X.degree = -(k : ℤ) ∧
      ∃ e : X.space.right ≃ₜ BoxMap.Wedge PUnit.{1} k, e X.space.pt = BoxMap.Wedge.base := by
  obtain ⟨F, k, hF, hd, e, he⟩ := exists_homeomorph_wedge_unknot h
  have hc := (BurnsideFunctorSanity.card_obj_unknot o F fun i => i.elim0).1 hF
  obtain ⟨hs, hn⟩ := Nat.card_eq_one_iff_unique.1 hc
  obtain ⟨x⟩ := hn
  have : Unique (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) :=
    ⟨⟨x⟩, fun y => hs.elim _ _⟩
  refine ⟨k, hd, e.trans (BoxMap.Wedge.homeomorphOfEquiv
      (Equiv.ofUnique (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) PUnit.{1})), ?_⟩
  rw [Homeomorph.trans_apply, he]
  rfl

/-- Value. A Khovanov spectrum of the round circle in the quantum grading `-1` is a sphere
with its formal desuspension to degree `0`, as in the quantum grading `1`. -/
theorem isSpectrum_unknot_neg_one {o : Example.unknot.Orientation}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrum Example.unknot o {-1} X) :
    ∃ k : ℕ, X.degree = -(k : ℤ) ∧
      ∃ e : X.space.right ≃ₜ BoxMap.Wedge PUnit.{1} k, e X.space.pt = BoxMap.Wedge.base := by
  obtain ⟨F, k, hF, hd, e, he⟩ := exists_homeomorph_wedge_unknot h
  have hc := (BurnsideFunctorSanity.card_obj_unknot o F fun i => i.elim0).2.1 hF
  obtain ⟨hs, hn⟩ := Nat.card_eq_one_iff_unique.1 hc
  obtain ⟨x⟩ := hn
  have : Unique (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) :=
    ⟨⟨x⟩, fun y => hs.elim _ _⟩
  refine ⟨k, hd, e.trans (BoxMap.Wedge.homeomorphOfEquiv
      (Equiv.ofUnique (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) PUnit.{1})), ?_⟩
  rw [Homeomorph.trans_apply, he]
  rfl

/-- Value. A Khovanov spectrum of the round circle in the quantum grading `0`, in which the
unknot has no Khovanov generator, is a point. -/
theorem isSpectrum_unknot_zero {o : Example.unknot.Orientation}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrum Example.unknot o {0} X) :
    Subsingleton X.space.right := by
  obtain ⟨F, k, hF, -, e, -⟩ := exists_homeomorph_wedge_unknot h
  have hc := (BurnsideFunctorSanity.card_obj_unknot o F fun i => i.elim0).2.2 hF
  have hemp : IsEmpty (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) := by
    rcases Nat.card_eq_zero.1 hc with h' | h'
    · exact h'
    · exact absurd (F.obj ⟨⟨fun i => i.elim0⟩⟩).finite h'.not_finite
  have hsub :
      Subsingleton (BoxMap.Wedge (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) k) := by
    refine ⟨fun a b => ?_⟩
    induction a using BoxMap.Wedge.ind with
    | hmk x p => exact hemp.elim x
    | hbase =>
      induction b using BoxMap.Wedge.ind with
      | hmk x p => exact hemp.elim x
      | hbase => rfl
  exact e.injective.subsingleton

/-- Value. A Khovanov spectrum of the round circle for all quantum gradings is a wedge of two
spheres with its formal desuspension to degree `0`: the wedge sum of the spectra in the quantum
gradings `1` and `-1`. -/
theorem isSpectrum_unknot_univ {o : Example.unknot.Orientation}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrum Example.unknot o Set.univ X) :
    ∃ k : ℕ, X.degree = -(k : ℤ) ∧
      ∃ e : X.space.right ≃ₜ BoxMap.Wedge Bool k, e X.space.pt = BoxMap.Wedge.base := by
  obtain ⟨F, k, hF, hd, e, he⟩ := exists_homeomorph_wedge_unknot h
  have hc := BurnsideFunctorSanity.card_obj_univ hF fun i => i.elim0
  have h1 : Fintype.card (Example.unknot.Circle fun i => i.elim0) = 1 := by decide
  rw [h1, pow_one] at hc
  have hfin : Finite (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) :=
    (F.obj ⟨⟨fun i => i.elim0⟩⟩).finite
  have hb : Nat.card (BurnsideFunctorSanity.vertexSet F fun i => i.elim0) = Nat.card Bool := by
    rw [hc, Nat.card_eq_fintype_card, Fintype.card_bool]
  obtain ⟨f⟩ := Finite.card_eq.1 hb
  refine ⟨k, hd, e.trans (BoxMap.Wedge.homeomorphOfEquiv f), ?_⟩
  rw [Homeomorph.trans_apply, he]
  rfl

/-- Value. A Khovanov spectrum of the diagram of the unknot with one negative crossing has
degree at most `-1`: it is desuspended once for the negative crossing. -/
theorem degree_le_kinkNeg {J : Set ℤ} {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kinkNeg Example.kinkNegOrientation J X) : X.degree ≤ -1 := by
  obtain ⟨k, hk⟩ := exists_degree_eq h
  have hn : ((Finset.univ.filter fun c : Fin Example.kinkNeg.numCrossings =>
      Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card : ℤ) = 1 := by
    decide
  rw [hk, hn]
  omega

/-- Value. The diagram of the unknot with one negative crossing has a Khovanov spectrum of
degree `-2`: the refinement has dimension `1` and there is one negative crossing. -/
theorem exists_isSpectrum_kinkNeg (J : Set ℤ) :
    ∃ X : Topology.FormalSuspension.{0},
      IsSpectrum Example.kinkNeg Example.kinkNegOrientation J X ∧ X.degree = -2 := by
  obtain ⟨X, hX, hd⟩ := exists_isSpectrum_of_isPlanar (D := Example.kinkNeg) (by decide)
    Example.kinkNegOrientation J 1 (by decide)
  refine ⟨X, hX, ?_⟩
  rw [hd]
  decide

/-- Value. The diagram of the unknot with one positive crossing has a Khovanov spectrum of
degree `-1`: the refinement has dimension `1` and there is no negative crossing. -/
theorem exists_isSpectrum_kink (J : Set ℤ) :
    ∃ X : Topology.FormalSuspension.{0},
      IsSpectrum Example.kink Example.kinkOrientation J X ∧ X.degree = -1 := by
  obtain ⟨X, hX, hd⟩ := exists_isSpectrum_of_isPlanar (D := Example.kink) (by decide)
    Example.kinkOrientation J 1 (by decide)
  refine ⟨X, hX, ?_⟩
  rw [hd]
  decide

/-- Non-example. A formal suspension of degree `0` is not a Khovanov spectrum of the diagram
of the unknot with one negative crossing. -/
theorem not_isSpectrum_kinkNeg_of_degree_eq_zero {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (hX : X.degree = 0) :
    ¬ IsSpectrum Example.kinkNeg Example.kinkNegOrientation J X := by
  intro h
  have := degree_le_kinkNeg h
  omega

/-- Non-example. A formal suspension of positive degree is not a Khovanov spectrum of any
diagram. -/
theorem not_isSpectrum_of_degree_pos {D : PD} {o : D.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (hX : 0 < X.degree) : ¬ IsSpectrum D o J X := by
  intro h
  obtain ⟨k, hk⟩ := exists_degree_eq h
  omega

/-- The vertex of the cube of dimension zero. -/
def vertexZero : Burnside.Cube 0 :=
  ⟨fun i => i.elim0⟩

/-- A Khovanov spectrum of the round circle is the realisation of a spatial refinement of a
Khovanov functor on the cube of dimension zero: there is no crossing to desuspend for. -/
theorem exists_eq_realization_of_isSpectrum_unknot {o : Example.unknot.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrum Example.unknot o J X) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 0)) Burnside.FiniteSet.{0})
      (_ : IsBurnsideFunctor Example.unknot o J F) (k : ℕ) (R : Burnside.SpatialRefinement F k),
      X = R.realization := by
  obtain ⟨F, hF, k, R, rfl⟩ := h
  refine ⟨F, hF, k, R, ?_⟩
  have h0 : (Finset.univ.filter fun c : Fin Example.unknot.numCrossings =>
      Example.unknot.sign o c = -1) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun c => c.elim0
  rw [h0]
  exact Topology.FormalSuspension.suspend_zero _

/-- The generators of the round circle have the quantum gradings `1` and `-1`. -/
theorem qDegree_unknot (s : Example.unknot.State) (l : Example.unknot.Circle s → Bool) :
    (EnhancedState.mk s l).qDegree = 1 ∨ (EnhancedState.mk s l).qDegree = -1 := by
  revert s
  decide

/-- Value. A Khovanov functor of the round circle in the quantum grading `1` or `-1` has one
element at the vertex of the cube. -/
theorem nonempty_unique_vertex_unknot {o : Example.unknot.Orientation} {j : ℤ}
    (hj : j = 1 ∨ j = -1)
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 0)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.unknot o {j} F) :
    Nonempty (Unique (F.obj ⟨vertexZero⟩).carrier) := by
  have hcard : Nat.card (F.obj ⟨vertexZero⟩).carrier = 1 := by
    rcases hj with rfl | rfl
    · exact (BurnsideFunctorSanity.card_obj_unknot o F vertexZero.vertex).1 hF
    · exact (BurnsideFunctorSanity.card_obj_unknot o F vertexZero.vertex).2.1 hF
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
  exact ⟨uniqueOfSubsingleton x⟩

/-- Value. A Khovanov functor of the round circle in a quantum grading other than `1` and `-1`
has the empty set at the vertex of the cube. -/
theorem isEmpty_vertex_unknot {o : Example.unknot.Orientation} {j : ℤ}
    (hj : ¬ (j = 1 ∨ j = -1))
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 0)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.unknot o {j} F) :
    IsEmpty (F.obj ⟨vertexZero⟩).carrier := by
  have hcard : Nat.card (F.obj ⟨vertexZero⟩).carrier = 0 := by
    refine (BurnsideFunctorSanity.card_obj_eq hF vertexZero.vertex).trans ?_
    rw [HomologySanity.card_sign_unknot, HomologySanity.card_sign_unknot, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro l _ hl
    rcases qDegree_unknot _ l with h | h
    · exact hj (Or.inl (by rw [← hl, h]; rfl))
    · exact hj (Or.inr (by rw [← hl, h]; rfl))
  have hfin : Finite (F.obj ⟨vertexZero⟩).carrier := (F.obj ⟨vertexZero⟩).finite
  rcases Nat.card_eq_zero.1 hcard with h | h
  · exact h
  · exact absurd hfin (not_finite_iff_infinite.2 h)

/-- **Value: the Khovanov spectrum of the unknot.**  In the quantum gradings `1` and `-1` every
Khovanov spectrum of the round circle is stably homotopy equivalent to the sphere spectrum
`(S⁰, 0)`. -/
theorem stablyEquivalent_sphereSpectrum_of_isSpectrum_unknot (o : Example.unknot.Orientation)
    {j : ℤ} (hj : j = 1 ∨ j = -1) {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.unknot o {j} X) :
    X.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_unknot h
  obtain ⟨u⟩ := nonempty_unique_vertex_unknot hj hF
  exact Burnside.SpatialRefinement.stablyEquivalent_realization_zero_of_unique R vertexZero

/-- Value. In a quantum grading other than `1` and `-1` the space of a Khovanov spectrum of the
round circle is a point. -/
theorem subsingleton_space_of_isSpectrum_unknot (o : Example.unknot.Orientation)
    {j : ℤ} (hj : ¬ (j = 1 ∨ j = -1)) {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.unknot o {j} X) : Subsingleton X.space.right := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_unknot h
  have := isEmpty_vertex_unknot hj hF
  exact Burnside.SpatialRefinement.subsingleton_realization_zero_of_isEmpty R vertexZero

/-- **Value: the cohomology of the Khovanov spectrum of the unknot is its Khovanov homology.**
For every quantum grading `j` and every Khovanov spectrum `X` of the round circle in the grading
`j`, the reduced cohomology of `X` with integer coefficients in degree `i` is the Khovanov
homology of the round circle in the bidegree `(i, j)`: the integers for `i = 0` and `j = 1` or
`j = -1`, and zero otherwise. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_unknot (o : Example.unknot.Orientation)
    (j : ℤ) {X : Topology.FormalSuspension.{0}} (h : IsSpectrum Example.unknot o {j} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ] homology ℤ Example.unknot o i j) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_unknot h
  by_cases hj : j = 1 ∨ j = -1
  · obtain ⟨u⟩ := nonempty_unique_vertex_unknot hj hF
    by_cases hi : i = 0
    · subst hi
      obtain ⟨e⟩ := Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_zero_of_unique
        ℤ ℤ R vertexZero
      rcases hj with rfl | rfl
      · obtain ⟨e'⟩ := (HomologySanity.homology_unknot ℤ o).1
        exact ⟨e.trans e'.symm⟩
      · obtain ⟨e'⟩ := (HomologySanity.homology_unknot ℤ o).2
        exact ⟨e.trans e'.symm⟩
    · have h₁ :=
        Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_zero_of_unique
          ℤ ℤ R vertexZero hi
      have h₂ := HomologySanity.homology_unknot_eq_zero ℤ o i j
        ⟨fun h => hi (Prod.mk.inj h).1, fun h => hi (Prod.mk.inj h).1⟩
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · have := isEmpty_vertex_unknot hj hF
    have h₁ := Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_zero_of_isEmpty
      ℤ ℤ R vertexZero i
    have h₂ := HomologySanity.homology_unknot_eq_zero ℤ o i j
      ⟨fun h => hj (Or.inl (Prod.mk.inj h).2), fun h => hj (Or.inr (Prod.mk.inj h).2)⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **Value: independence of the choices, for the unknot.**  Any two Khovanov spectra of the
round circle in the same quantum grading are stably homotopy equivalent, whatever the Khovanov
functors, the dimensions of the spatial refinements and their little boxes are. -/
theorem stablyEquivalent_of_isSpectrum_unknot (o : Example.unknot.Orientation) (j : ℤ)
    {X X' : Topology.FormalSuspension.{0}} (h : IsSpectrum Example.unknot o {j} X)
    (h' : IsSpectrum Example.unknot o {j} X') : X.StablyEquivalent X' := by
  by_cases hj : j = 1 ∨ j = -1
  · exact (stablyEquivalent_sphereSpectrum_of_isSpectrum_unknot o hj h).trans
      (stablyEquivalent_sphereSpectrum_of_isSpectrum_unknot o hj h').symm
  · obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_unknot h
    obtain ⟨F', hF', k', R', rfl⟩ := exists_eq_realization_of_isSpectrum_unknot h'
    have := isEmpty_vertex_unknot hj hF
    have := isEmpty_vertex_unknot hj hF'
    exact (Burnside.SpatialRefinement.stablyEquivalent_realization_zero R vertexZero).trans
      ((Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv
        (E := ⟨BoxMap.Wedge.pointed (F.obj ⟨vertexZero⟩).carrier 0, 0⟩)
        (F := ⟨BoxMap.Wedge.pointed (F'.obj ⟨vertexZero⟩).carrier 0, 0⟩) rfl
        (BoxMap.Wedge.nonempty_basedHomotopyEquiv_of_isEmpty _ _ 0 0)).trans
        (Burnside.SpatialRefinement.stablyEquivalent_realization_zero R' vertexZero).symm)

/-- Non-example. A formal suspension of the one-point space is not a Khovanov spectrum of the
round circle in the quantum gradings `1` and `-1`. -/
theorem not_isSpectrum_unknot_point (o : Example.unknot.Orientation) {j : ℤ}
    (hj : j = 1 ∨ j = -1) (n : ℤ) :
    ¬ IsSpectrum Example.unknot o {j} ⟨FormalSuspensionSanity.point, n⟩ := fun h =>
  FormalSuspensionSanity.not_stablyEquivalent_sphereSpectrum_point 0 n
    (stablyEquivalent_sphereSpectrum_of_isSpectrum_unknot o hj h).symm

/-- Non-example. A formal suspension `(S⁰, m)` of the sphere spectrum with `m ≠ 0` is not a
Khovanov spectrum of the round circle in the quantum gradings `1` and `-1`: the Khovanov
homology of the round circle lies in the homological degree `0`. -/
theorem not_isSpectrum_unknot_sphereSpectrum_of_ne (o : Example.unknot.Orientation) {j : ℤ}
    (hj : j = 1 ∨ j = -1) {m : ℤ} (hm : m ≠ 0) :
    ¬ IsSpectrum Example.unknot o {j} (FormalSuspensionSanity.sphereSpectrum m) := fun h =>
  hm ((FormalSuspensionSanity.stablyEquivalent_sphereSpectrum_iff m 0).1
    (stablyEquivalent_sphereSpectrum_of_isSpectrum_unknot o hj h))

/-- Non-example. No formal suspension `(S⁰, m)` of the sphere spectrum is a Khovanov spectrum of
the round circle in a quantum grading other than `1` and `-1`, where the Khovanov homology
vanishes. -/
theorem not_isSpectrum_unknot_sphereSpectrum (o : Example.unknot.Orientation) {j : ℤ}
    (hj : ¬ (j = 1 ∨ j = -1)) (m : ℤ) :
    ¬ IsSpectrum Example.unknot o {j} (FormalSuspensionSanity.sphereSpectrum m) := by
  intro h
  have hsub : Subsingleton Bool := subsingleton_space_of_isSpectrum_unknot o hj h
  exact Bool.noConfusion (Subsingleton.elim true false)

/-- The diagram of the unknot with one positive crossing has no negative crossing. -/
theorem card_neg_kink :
    (Finset.univ.filter fun c : Fin Example.kink.numCrossings =>
      Example.kink.sign Example.kinkOrientation c = -1).card = 0 := by
  decide

/-- A Khovanov spectrum of the diagram of the unknot with one positive crossing is the
realisation of a spatial refinement of a Khovanov functor on the cube of dimension one: there is
no negative crossing to desuspend for. -/
theorem exists_eq_realization_of_isSpectrum_kink {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kink Example.kinkOrientation J X) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0})
      (_ : IsBurnsideFunctor Example.kink Example.kinkOrientation J F) (k : ℕ)
      (R : Burnside.SpatialRefinement F k), X = R.realization := by
  obtain ⟨F, hF, k, R, rfl⟩ := h
  refine ⟨F, hF, k, R, ?_⟩
  rw [card_neg_kink]
  exact Topology.FormalSuspension.suspend_zero _

/-- The morphism of the cube of dimension one is the edge from the vertex `0` with its
coordinate raised to the vertex `0`: what holds for every such edge holds for it. -/
theorem edgeOne_induction
    {P : ∀ w : Burnside.Cube 1, (w ⟶ (⟨fun _ => false⟩ : Burnside.Cube 1)) → Prop}
    (h : ∀ f : (⟨Function.update (fun _ => false) (0 : Fin 1) true⟩ : Burnside.Cube 1) ⟶
      ⟨fun _ => false⟩, P _ f) : P _ Burnside.CubePlus.edgeOne := by
  have key : ∀ (w : Burnside.Cube 1),
      w = ⟨Function.update (fun _ => false) (0 : Fin 1) true⟩ →
        ∀ f : w ⟶ ⟨fun _ => false⟩, P w f := by
    rintro _ rfl f
    exact h f
  refine key _ (congrArg Burnside.Cube.mk (funext fun i => ?_)) _
  have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
  rw [hi, Function.update_self]

/-- The diagram of the unknot with one positive crossing has one positive crossing. -/
theorem card_pos_kink :
    (Finset.univ.filter fun c : Fin Example.kink.numCrossings =>
      Example.kink.sign Example.kinkOrientation c = 1).card = 1 := by
  decide

/-- The Khovanov homology of the diagram of the unknot with one positive crossing vanishes in
the homological degrees other than `0` and `1`, the numbers of `1`-smoothings of its two
states, and in the quantum gradings other than `-1`, `1` and `3`, those of its generators. -/
theorem subsingleton_homology_kink_of_ne {i j : ℤ}
    (h : (i ≠ 0 ∧ i ≠ 1) ∨ (j ≠ -1 ∧ j ≠ 1 ∧ j ≠ 3)) :
    Subsingleton (homology ℤ Example.kink Example.kinkOrientation i j) := by
  refine ((HomologySanity.homologyEquiv ℤ Example.kink Example.kinkOrientation i j i (j - 1)
    (by rw [card_neg_kink]; simp)
    (by rw [card_neg_kink, card_pos_kink]; simp)).toEquiv.subsingleton_congr).2
    (HomologySanity.subsingleton_bracketHomology ℤ Example.kink i (j - 1) fun x hx => ?_)
  have hmem := HomologySanity.degree_mem HomologySanity.degrees_kink x
  rw [hx.1, hx.2] at hmem
  simp at hmem
  omega

/-- If a functor on the cube of dimension one has the empty set at both vertices, the reduced
cohomology of the realisation of a spatial refinement of it vanishes in every degree. -/
theorem subsingleton_reducedCohomology_realization_one_of_isEmpty
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    {k : ℕ} (R : Burnside.SpatialRefinement F k)
    (hE : ∀ v : Burnside.Cube 1, IsEmpty (F.obj ⟨v⟩).carrier) (i : ℤ) :
    Subsingleton (R.realization.reducedCohomology ℤ ℤ i) := by
  have h0 := hE ⟨fun _ => false⟩
  have h1 := hE ⟨fun _ => true⟩
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨e⟩ :=
      Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_zero_equiv R ℤ ℤ
    exact e.toEquiv.subsingleton
  by_cases hi1 : i = 1
  · subst hi1
    obtain ⟨e⟩ :=
      Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_one_equiv R ℤ ℤ
    have := (Submodule.Quotient.mk_surjective (LinearMap.range
      ((F.map Burnside.CubePlus.edgeOne.toLoc).pullback ℤ ℤ))).subsingleton
    exact e.toEquiv.subsingleton
  · exact Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_one_of_ne R ℤ ℤ
      hi0 hi1

/-- Value. A Khovanov functor of the diagram of the unknot with one positive crossing in the
quantum grading `-1` is concentrated at the vertex `0` of the cube, where it has one element:
the generator of this grading lies over the `0`-resolution, two circles with the label `x`. -/
theorem vertex_kink_neg_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.kink Example.kinkOrientation {-1} F) :
    Nonempty (Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier) ∧
      ∀ w : Burnside.Cube 1, w ≠ ⟨fun _ => false⟩ →
        IsEmpty (F.obj ⟨w⟩).carrier := by
  obtain ⟨h0, h1⟩ := (BurnsideFunctorSanity.card_obj_kink F).2.2.1 hF
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h0
    exact ⟨⟨⟨x⟩, fun y => hs.elim y x⟩⟩
  · have hw' : w = ⟨fun _ => true⟩ := by
      obtain ⟨w⟩ := w
      refine congrArg Burnside.Cube.mk (funext fun i => ?_)
      by_contra hi
      refine hw (congrArg Burnside.Cube.mk (funext fun i' => ?_))
      have hii : i' = i := (inferInstance : Subsingleton (Fin 1)).elim i' i
      rw [hii]
      exact Bool.eq_false_iff.2 hi
    subst hw'
    have hfin : Finite (F.obj ⟨⟨fun _ => true⟩⟩).carrier := (F.obj ⟨⟨fun _ => true⟩⟩).finite
    rcases Nat.card_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd hfin (not_finite_iff_infinite.2 h)

/-- **Value: a diagram with a crossing.**  In the quantum grading `-1` every Khovanov spectrum
of the diagram of the unknot with one positive crossing is stably homotopy equivalent to the
sphere spectrum `(S⁰, 0)`, as for the round circle: the generator lies over the vertex `0` of
the cube, and no cell is attached to its sphere. -/
theorem stablyEquivalent_sphereSpectrum_of_isSpectrum_kink {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kink Example.kinkOrientation {-1} X) :
    X.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_kink h
  obtain ⟨⟨u⟩, hE⟩ := vertex_kink_neg_one hF
  exact Burnside.SpatialRefinement.stablyEquivalent_realization_of_isEmpty_of_unique R hE

/-- The Khovanov homology of the diagram of the unknot with one positive crossing in the
quantum grading `-1` vanishes in every homological degree other than `0`. -/
theorem subsingleton_homology_kink_neg_one {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (homology ℤ Example.kink Example.kinkOrientation i (-1)) := by
  refine ((HomologySanity.homologyEquiv ℤ Example.kink Example.kinkOrientation i (-1) i (-2)
    (by rw [card_neg_kink]; simp) (by rw [card_neg_kink]; decide)).toEquiv.subsingleton_congr).2
    (HomologySanity.subsingleton_bracketHomology ℤ Example.kink i (-2) fun x hx => ?_)
  have hmem := HomologySanity.degree_mem HomologySanity.degrees_kink x
  rw [hx.1, hx.2] at hmem
  simp at hmem
  omega

/-- **Value: the cohomology of a Khovanov spectrum of a diagram with a crossing is its Khovanov
homology.**  For every Khovanov spectrum `X` of the diagram of the unknot with one positive
crossing in the quantum grading `-1`, the reduced cohomology of `X` with integer coefficients in
degree `i` is the Khovanov homology of the diagram in the bidegree `(i, -1)`: the integers for
`i = 0`, and zero otherwise. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kink
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kink Example.kinkOrientation {-1} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kink Example.kinkOrientation i (-1)) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_kink h
  obtain ⟨⟨u⟩, hE⟩ := vertex_kink_neg_one hF
  by_cases hi : i = 0
  · subst hi
    obtain ⟨e⟩ :=
      Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_of_isEmpty_of_unique
        ℤ ℤ R hE
    obtain ⟨e'⟩ := (HomologySanity.homology_kink ℤ).2.1
    exact ⟨e.trans e'.symm⟩
  · have h₁ :=
      Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_of_isEmpty_of_unique
        ℤ ℤ R hE hi
    have h₂ := subsingleton_homology_kink_neg_one hi
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Value. A Khovanov functor of the diagram of the unknot with one positive crossing in the
quantum grading `3` has one element at each vertex of the cube, and the correspondence of the
edge of the cube has one element: over the `0`-resolution the two circles carry the label `1`,
over the `1`-resolution the circle carries the label `1`, and the merge sends the first
generator to the second. -/
theorem vertex_kink_three
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.kink Example.kinkOrientation {3} F) :
    Nonempty (Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier) ∧
      Nonempty (Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier) ∧
      Nat.card (F.map Burnside.CubePlus.edgeOne.toLoc).carrier = 1 := by
  obtain ⟨h0, h1⟩ := (BurnsideFunctorSanity.card_obj_kink F).1 hF
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
    exact ⟨⟨⟨x⟩, fun y => hs.elim y x⟩⟩
  · obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h0
    exact ⟨⟨⟨x⟩, fun y => hs.elim y x⟩⟩
  · exact edgeOne_induction (P := fun w f => Nat.card (F.map f.toLoc).carrier = 1) fun f =>
      (BurnsideFunctorSanity.card_map_kink_of_grading F (fun _ => false) (0 : Fin 1) rfl
        f.toLoc).1 hF

/-- **Value: two generators joined by an edge.**  In the quantum grading `3` every Khovanov
spectrum of the diagram of the unknot with one positive crossing is stably homotopy equivalent
to the one-point space: the generators over the two vertices of the cube are joined by the
merge, so the homotopy colimit over `2^1_+` is the mapping cone of a map of spheres of degree
one. -/
theorem stablyEquivalent_point_of_isSpectrum_kink {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kink Example.kinkOrientation {3} X) :
    X.StablyEquivalent ⟨FormalSuspensionSanity.point, 0⟩ := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_kink h
  obtain ⟨⟨u₁⟩, ⟨u₀⟩, hf⟩ := vertex_kink_three hF
  have := FormalSuspensionSanity.subsingleton_point
  exact Burnside.SpatialRefinement.stablyEquivalent_realization_one_of_subsingleton R _ hf _ 0

/-- The Khovanov homology of the diagram of the unknot with one positive crossing vanishes in
the quantum grading `3`. -/
theorem subsingleton_homology_kink_three (i : ℤ) :
    Subsingleton (homology ℤ Example.kink Example.kinkOrientation i 3) := by
  by_cases h0 : i = 0
  · subst h0
    exact (HomologySanity.homology_kink ℤ).2.2.1
  by_cases h1 : i = 1
  · subst h1
    exact (HomologySanity.homology_kink ℤ).2.2.2.2
  exact subsingleton_homology_kink_of_ne (Or.inl ⟨h0, h1⟩)

/-- **Value: the cohomology of a Khovanov spectrum in a grading where two generators cancel.**
For every Khovanov spectrum `X` of the diagram of the unknot with one positive crossing in the
quantum grading `3`, the reduced cohomology of `X` with integer coefficients in degree `i` is
the Khovanov homology of the diagram in the bidegree `(i, 3)`: both vanish, although the
Khovanov functor has a generator over each vertex of the cube. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kink_three
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kink Example.kinkOrientation {3} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kink Example.kinkOrientation i 3) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_kink h
  obtain ⟨⟨u₁⟩, ⟨u₀⟩, hf⟩ := vertex_kink_three hF
  have h₁ :=
    Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_one ℤ ℤ R _ hf i
  have h₂ := subsingleton_homology_kink_three i
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Value. A Khovanov functor of the diagram of the unknot with one positive crossing in the
quantum grading `1` has one element at the vertex `1` of the cube and two at the vertex `0`,
and the target map of the correspondence of the edge is bijective: over the `0`-resolution the
generators are `1 ⊗ x` and `x ⊗ 1`, over the `1`-resolution the generator is `x`, and the merge
sends both to it. -/
theorem vertex_kink_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.kink Example.kinkOrientation {1} F) :
    Nonempty (Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier) ∧
      Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 2 ∧
      Function.Bijective (F.map Burnside.CubePlus.edgeOne.toLoc).target := by
  obtain ⟨h0, h1⟩ := (BurnsideFunctorSanity.card_obj_kink F).2.1 hF
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
  have hsub : Subsingleton (F.obj ⟨⟨fun _ => true⟩⟩).carrier := ⟨fun a b => hs.elim a b⟩
  have hedge := edgeOne_induction
    (P := fun w f => Nat.card (F.map f.toLoc).carrier = 2 ∧
      ∀ x y, Nat.card {t : (F.map f.toLoc).carrier //
        (F.map f.toLoc).source t = x ∧ (F.map f.toLoc).target t = y} ≤ 1)
    fun f => ⟨(BurnsideFunctorSanity.card_map_kink_of_grading F (fun _ => false) (0 : Fin 1) rfl
      f.toLoc).2.1 hF,
      BurnsideFunctorSanity.card_fibre_le_one hF (fun _ => false) (0 : Fin 1) rfl f.toLoc⟩
  have hfin : Finite (F.obj ⟨⟨fun _ => false⟩⟩).carrier := (F.obj ⟨⟨fun _ => false⟩⟩).finite
  refine ⟨⟨⟨⟨x⟩, fun y => hs.elim y x⟩⟩, h0, ?_⟩
  exact (Burnside.Correspondence.injective_target_of_card_fibre_le_one _
    hedge.2).bijective_of_nat_card_le (le_of_eq (h0.trans hedge.1.symm))

/-- **Value: the merge on cohomology.**  For every Khovanov spectrum `X` of the diagram of the
unknot with one positive crossing in the quantum grading `1`, the reduced cohomology of `X`
with integer coefficients in degree `i` is the Khovanov homology of the diagram in the bidegree
`(i, 1)`: the integers for `i = 0`, and zero otherwise.  The cohomology of the realisation is
that of the complex `ℤ² → ℤ` of the functions on the generators, whose differential, the
pull-back along the correspondence of the merge, is the sum of the two values: its kernel is
a copy of the integers and it is surjective. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kink_one
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kink Example.kinkOrientation {1} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kink Example.kinkOrientation i 1) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_kink h
  obtain ⟨⟨u₁⟩, h0, ht⟩ := vertex_kink_one hF
  have hne : Nonempty (F.obj ⟨⟨fun _ => false⟩⟩).carrier :=
    (Nat.card_pos_iff.1 (h0 ▸ Nat.zero_lt_two)).1
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨e⟩ :=
      Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_zero_equiv R ℤ ℤ
    obtain ⟨e'⟩ := Burnside.Correspondence.nonempty_ker_pullback_linearEquiv
      (F.map Burnside.CubePlus.edgeOne.toLoc) ℤ ℤ h0 ht
    obtain ⟨e''⟩ := (HomologySanity.homology_kink ℤ).1
    exact ⟨(e.trans e').trans e''.symm⟩
  by_cases hi1 : i = 1
  · subst hi1
    obtain ⟨e⟩ :=
      Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_one_equiv R ℤ ℤ
    have h₁ : Subsingleton (((F.obj ⟨⟨fun _ => true⟩⟩).carrier → ℤ) ⧸
        LinearMap.range ((F.map Burnside.CubePlus.edgeOne.toLoc).pullback ℤ ℤ)) := by
      rw [LinearMap.range_eq_top.2 (Burnside.Correspondence.surjective_pullback_of_bijective_target
        (F.map Burnside.CubePlus.edgeOne.toLoc) ℤ ℤ ht)]
      infer_instance
    have h₁' := e.toEquiv.subsingleton
    have h₂ := (HomologySanity.homology_kink ℤ).2.2.2.1
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · have h₁ :=
      Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_one_of_ne R ℤ ℤ
        hi0 hi1
    have h₂ : Subsingleton (homology ℤ Example.kink Example.kinkOrientation i 1) :=
      subsingleton_homology_kink_of_ne (Or.inl ⟨hi0, hi1⟩)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Value. A Khovanov functor of the diagram of the unknot with one positive crossing in a
quantum grading other than `-1`, `1` and `3` has the empty set at both vertices of the cube:
the diagram has no generator in such a grading. -/
theorem isEmpty_vertex_kink {j : ℤ} (hj : j ≠ -1 ∧ j ≠ 1 ∧ j ≠ 3)
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.kink Example.kinkOrientation {j} F) (v : Burnside.Cube 1) :
    IsEmpty (F.obj ⟨v⟩).carrier := by
  obtain ⟨e, -, -⟩ := hF
  refine ⟨fun a => ?_⟩
  obtain ⟨l, hl⟩ := e v.vertex a
  have hmem := HomologySanity.degree_mem HomologySanity.degrees_kink ⟨v.vertex, l⟩
  rw [card_neg_kink, card_pos_kink] at hl
  simp at hmem hl
  omega

/-- **Value: the cohomology of the Khovanov spectrum of the positive kink is its Khovanov
homology, in every bidegree.**  For every quantum grading `j` and every Khovanov spectrum `X`
of the diagram of the unknot with one positive crossing in the grading `j`, the reduced
cohomology of `X` with integer coefficients in degree `i` is the Khovanov homology of the
diagram in the bidegree `(i, j)`: the integers for `(i, j) = (0, 1)` and `(0, -1)`, as for the
round circle, and zero otherwise. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kink_of_grading (j : ℤ)
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kink Example.kinkOrientation {j} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kink Example.kinkOrientation i j) := by
  by_cases h1 : j = -1
  · subst h1
    exact nonempty_reducedCohomology_linearEquiv_homology_kink h i
  by_cases h2 : j = 1
  · subst h2
    exact nonempty_reducedCohomology_linearEquiv_homology_kink_one h i
  by_cases h3 : j = 3
  · subst h3
    exact nonempty_reducedCohomology_linearEquiv_homology_kink_three h i
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_realization_of_isSpectrum_kink h
  have h₁ := subsingleton_reducedCohomology_realization_one_of_isEmpty R
    (isEmpty_vertex_kink ⟨h1, h2, h3⟩ hF) i
  have h₂ : Subsingleton (homology ℤ Example.kink Example.kinkOrientation i j) :=
    subsingleton_homology_kink_of_ne (Or.inr ⟨h1, h2, h3⟩)
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- The diagram of the unknot with one negative crossing has one negative crossing. -/
theorem card_neg_kinkNeg :
    (Finset.univ.filter fun c : Fin Example.kinkNeg.numCrossings =>
      Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card = 1 := by
  decide

/-- The diagram of the unknot with one negative crossing has no positive crossing. -/
theorem card_pos_kinkNeg :
    (Finset.univ.filter fun c : Fin Example.kinkNeg.numCrossings =>
      Example.kinkNeg.sign Example.kinkNegOrientation c = 1).card = 0 := by
  decide

/-- A Khovanov spectrum of the diagram of the unknot with one negative crossing is the
realisation of a spatial refinement of a Khovanov functor on the cube of dimension one,
formally desuspended once. -/
theorem exists_eq_suspend_realization_of_isSpectrum_kinkNeg {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kinkNeg Example.kinkNegOrientation J X) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0})
      (_ : IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation J F) (k : ℕ)
      (R : Burnside.SpatialRefinement F k), X = R.realization.suspend (-1) := by
  obtain ⟨F, hF, k, R, rfl⟩ := h
  refine ⟨F, hF, k, R, ?_⟩
  rw [card_neg_kinkNeg]
  rfl

/-- The Khovanov homology of the diagram of the unknot with one negative crossing vanishes in
the homological degrees other than `-1` and `0`, the numbers of `1`-smoothings of its two
states lowered by the number of negative crossings, and in the quantum gradings other than
`-3`, `-1` and `1`, those of its generators. -/
theorem subsingleton_homology_kinkNeg_of_ne {i j : ℤ}
    (h : (i ≠ 0 ∧ i ≠ -1) ∨ (j ≠ -3 ∧ j ≠ -1 ∧ j ≠ 1)) :
    Subsingleton (homology ℤ Example.kinkNeg Example.kinkNegOrientation i j) := by
  refine ((HomologySanity.homologyEquiv ℤ Example.kinkNeg Example.kinkNegOrientation i j (i + 1)
    (j + 2) (by rw [card_neg_kinkNeg]; rfl)
    (by rw [card_neg_kinkNeg, card_pos_kinkNeg]; simp)).toEquiv.subsingleton_congr).2
    (HomologySanity.subsingleton_bracketHomology ℤ Example.kinkNeg (i + 1) (j + 2)
      fun x hx => ?_)
  have hmem := HomologySanity.degree_mem HomologySanity.degrees_kinkNeg x
  rw [hx.1, hx.2] at hmem
  simp at hmem
  omega

/-- Value. A Khovanov functor of the diagram of the unknot with one negative crossing in the
quantum grading `1` has no element at the vertex `0` of the cube and one element at the vertex
`1`: the generator of this grading lies over the `1`-resolution, two circles with the label
`1`. -/
theorem vertex_kinkNeg_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {1} F) :
    IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier ∧
      Nonempty (Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier) := by
  obtain ⟨h0, h1⟩ := (BurnsideFunctorSanity.card_obj_kinkNeg F).1 hF
  refine ⟨?_, ?_⟩
  · have hfin : Finite (F.obj ⟨⟨fun _ => false⟩⟩).carrier := (F.obj ⟨⟨fun _ => false⟩⟩).finite
    rcases Nat.card_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd hfin (not_finite_iff_infinite.2 h)
  · obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
    exact ⟨⟨⟨x⟩, fun y => hs.elim y x⟩⟩

/-- **Value: a negative crossing.**  In the quantum grading `1` every Khovanov spectrum of the
diagram of the unknot with one negative crossing is stably homotopy equivalent to the sphere
spectrum `(S⁰, 0)`, as for the round circle.  The generator lies over the vertex `1` of the
cube, so the homotopy colimit over `2^1_+` suspends its sphere once, and the realisation is the
sphere spectrum formally suspended once; the desuspension for the negative crossing undoes
this. -/
theorem stablyEquivalent_sphereSpectrum_of_isSpectrum_kinkNeg
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kinkNeg Example.kinkNegOrientation {1} X) :
    X.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_suspend_realization_of_isSpectrum_kinkNeg h
  obtain ⟨hE, ⟨u⟩⟩ := vertex_kinkNeg_one hF
  have h₁ := (Burnside.SpatialRefinement.stablyEquivalent_realization_one_suspension R).suspend (-1)
  exact h₁.trans (Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
    (BoxMap.Wedge.nonempty_basedHomotopyEquiv_zero_bool (F.obj ⟨⟨fun _ => true⟩⟩).carrier))

/-- The Khovanov homology of the diagram of the unknot with one negative crossing in the
quantum grading `1` vanishes in every homological degree other than `0`. -/
theorem subsingleton_homology_kinkNeg_one {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (homology ℤ Example.kinkNeg Example.kinkNegOrientation i 1) := by
  refine ((HomologySanity.homologyEquiv ℤ Example.kinkNeg Example.kinkNegOrientation i 1 (i + 1) 3
    (by rw [card_neg_kinkNeg]; rfl)
    (by rw [card_neg_kinkNeg, card_pos_kinkNeg]; decide)).toEquiv.subsingleton_congr).2
    (HomologySanity.subsingleton_bracketHomology ℤ Example.kinkNeg (i + 1) 3 fun x hx => ?_)
  have hmem := HomologySanity.degree_mem HomologySanity.degrees_kinkNeg x
  rw [hx.1, hx.2] at hmem
  simp at hmem
  omega

/-- **Value: the desuspension for a negative crossing.**  For every Khovanov spectrum `X` of the
diagram of the unknot with one negative crossing in the quantum grading `1`, the reduced
cohomology of `X` with integer coefficients in degree `i` is the Khovanov homology of the
diagram in the bidegree `(i, 1)`: the integers for `i = 0`, and zero otherwise.  The class of
the realisation lies in degree `1`, the number of coordinates `1` of its vertex, and the
desuspension for the negative crossing moves it to the degree `0`. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kinkNeg
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kinkNeg Example.kinkNegOrientation {1} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kinkNeg Example.kinkNegOrientation i 1) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_suspend_realization_of_isSpectrum_kinkNeg h
  obtain ⟨hE, ⟨u⟩⟩ := vertex_kinkNeg_one hF
  have key : ∀ i' : ℤ, i' = i + 1 + -1 →
      Nonempty ((R.realization.suspend (-1)).reducedCohomology ℤ ℤ i' ≃ₗ[ℤ]
        R.realization.reducedCohomology ℤ ℤ (i + 1)) := by
    rintro _ rfl
    exact ⟨Topology.FormalSuspension.reducedCohomologySuspendEquiv ℤ ℤ R.realization (-1) (i + 1)⟩
  obtain ⟨e₀⟩ := key i (by ring)
  by_cases hi : i = 0
  · subst hi
    obtain ⟨e⟩ :=
      Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_suspension ℤ ℤ R
    obtain ⟨e'⟩ := HomologySanity.homology_kinkNeg_zero_one ℤ
    exact ⟨(e₀.trans e).trans e'.symm⟩
  · have h₁ :=
      Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_one_suspension ℤ ℤ R
        (i := i + 1) (by omega)
    have h₁' := e₀.toEquiv.subsingleton
    have h₂ := subsingleton_homology_kinkNeg_one hi
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Value. A Khovanov functor of the diagram of the unknot with one negative crossing in the
quantum grading `-3` has one element at each vertex of the cube, and the correspondence of the
edge of the cube has one element: over the `0`-resolution the circle carries the label `x`,
over the `1`-resolution the two circles carry the label `x`, and the split sends the first
generator to the second. -/
theorem vertex_kinkNeg_neg_three
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {-3} F) :
    Nonempty (Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier) ∧
      Nonempty (Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier) ∧
      Nat.card (F.map Burnside.CubePlus.edgeOne.toLoc).carrier = 1 := by
  obtain ⟨h0, h1⟩ := (BurnsideFunctorSanity.card_obj_kinkNeg F).2.2.1 hF
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
    exact ⟨⟨⟨x⟩, fun y => hs.elim y x⟩⟩
  · obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h0
    exact ⟨⟨⟨x⟩, fun y => hs.elim y x⟩⟩
  · exact edgeOne_induction (P := fun w f => Nat.card (F.map f.toLoc).carrier = 1) fun f =>
      (BurnsideFunctorSanity.card_map_kinkNeg_of_grading F (fun _ => false) (0 : Fin 1) rfl
        f.toLoc).2.1 hF

/-- **Value: two generators joined by an edge, with the desuspension.**  In the quantum grading
`-3` every Khovanov spectrum of the diagram of the unknot with one negative crossing is stably
homotopy equivalent to the one-point space: the generators over the two vertices of the cube
are joined by the split. -/
theorem stablyEquivalent_point_of_isSpectrum_kinkNeg {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kinkNeg Example.kinkNegOrientation {-3} X) :
    X.StablyEquivalent ⟨FormalSuspensionSanity.point, 0⟩ := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_suspend_realization_of_isSpectrum_kinkNeg h
  obtain ⟨⟨u₁⟩, ⟨u₀⟩, hf⟩ := vertex_kinkNeg_neg_three hF
  have := FormalSuspensionSanity.subsingleton_point
  obtain ⟨K, hK0, hK1, hKpt⟩ :=
    Burnside.SpatialRefinement.exists_contraction_realization_one R _ hf
  exact Topology.FormalSuspension.stablyEquivalent_of_contraction (R.realization.suspend (-1)) K
    hK0 hK1 hKpt _ 0

/-- The Khovanov homology of the diagram of the unknot with one negative crossing vanishes in
the quantum grading `-3`. -/
theorem subsingleton_homology_kinkNeg_neg_three (i : ℤ) :
    Subsingleton (homology ℤ Example.kinkNeg Example.kinkNegOrientation i (-3)) := by
  by_cases h0 : i = 0
  · subst h0
    exact (HomologySanity.homology_kinkNeg ℤ).2.1
  by_cases h1 : i = -1
  · subst h1
    exact (HomologySanity.homology_kinkNeg ℤ).2.2.2
  exact subsingleton_homology_kinkNeg_of_ne (Or.inl ⟨h0, h1⟩)

/-- **Value: the cohomology of a Khovanov spectrum of the negative kink in a grading where two
generators cancel.**  For every Khovanov spectrum `X` of the diagram of the unknot with one
negative crossing in the quantum grading `-3`, the reduced cohomology of `X` with integer
coefficients in degree `i` is the Khovanov homology of the diagram in the bidegree `(i, -3)`:
both vanish. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kinkNeg_neg_three
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kinkNeg Example.kinkNegOrientation {-3} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kinkNeg Example.kinkNegOrientation i (-3)) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_suspend_realization_of_isSpectrum_kinkNeg h
  obtain ⟨⟨u₁⟩, ⟨u₀⟩, hf⟩ := vertex_kinkNeg_neg_three hF
  obtain ⟨K, hK0, hK1, hKpt⟩ :=
    Burnside.SpatialRefinement.exists_contraction_realization_one R _ hf
  have h₁ := Topology.FormalSuspension.subsingleton_reducedCohomology_of_contraction ℤ ℤ
    (R.realization.suspend (-1)) K hK0 hK1 hKpt i
  have h₂ := subsingleton_homology_kinkNeg_neg_three i
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Value. A Khovanov functor of the diagram of the unknot with one negative crossing in the
quantum grading `-1` has two elements at the vertex `1` of the cube and one at the vertex `0`,
and the source map of the correspondence of the edge is bijective: over the `0`-resolution the
generator is `1`, over the `1`-resolution the generators are `1 ⊗ x` and `x ⊗ 1`, and the split
sends the first to both. -/
theorem vertex_kinkNeg_neg_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {-1} F) :
    Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 2 ∧
      Nonempty (Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier) ∧
      Function.Bijective (F.map Burnside.CubePlus.edgeOne.toLoc).source := by
  obtain ⟨h0, h1⟩ := (BurnsideFunctorSanity.card_obj_kinkNeg F).2.1 hF
  obtain ⟨hs, ⟨y⟩⟩ := Nat.card_eq_one_iff_unique.1 h0
  have hsub : Subsingleton (F.obj ⟨⟨fun _ => false⟩⟩).carrier := ⟨fun a b => hs.elim a b⟩
  have hedge := edgeOne_induction
    (P := fun w f => Nat.card (F.map f.toLoc).carrier = 2 ∧
      ∀ x y, Nat.card {t : (F.map f.toLoc).carrier //
        (F.map f.toLoc).source t = x ∧ (F.map f.toLoc).target t = y} ≤ 1)
    fun f => ⟨(BurnsideFunctorSanity.card_map_kinkNeg_of_grading F (fun _ => false) (0 : Fin 1)
      rfl f.toLoc).1 hF,
      BurnsideFunctorSanity.card_fibre_le_one hF (fun _ => false) (0 : Fin 1) rfl f.toLoc⟩
  have hfin : Finite (F.obj ⟨⟨fun _ => true⟩⟩).carrier := (F.obj ⟨⟨fun _ => true⟩⟩).finite
  refine ⟨h1, ⟨⟨⟨y⟩, fun z => hs.elim z y⟩⟩, ?_⟩
  exact (Burnside.Correspondence.injective_source_of_card_fibre_le_one _
    hedge.2).bijective_of_nat_card_le (le_of_eq (h1.trans hedge.1.symm))

/-- **Value: the split on cohomology, with the desuspension.**  For every Khovanov spectrum
`X` of the diagram of the unknot with one negative crossing in the quantum grading `-1`, the
reduced cohomology of `X` with integer coefficients in degree `i` is the Khovanov homology of
the diagram in the bidegree `(i, -1)`: the integers for `i = 0`, and zero otherwise.  The
cohomology of the realisation is that of the complex `ℤ → ℤ²` of the functions on the
generators, whose differential, the pull-back along the correspondence of the split, is the
diagonal: it is injective and its cokernel is a copy of the integers, in degree `1`; the
desuspension for the negative crossing moves this class to the degree `0`. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kinkNeg_neg_one
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kinkNeg Example.kinkNegOrientation {-1} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kinkNeg Example.kinkNegOrientation i (-1)) := by
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_suspend_realization_of_isSpectrum_kinkNeg h
  obtain ⟨h1, ⟨u₀⟩, hs⟩ := vertex_kinkNeg_neg_one hF
  have hne : Nonempty (F.obj ⟨⟨fun _ => true⟩⟩).carrier :=
    (Nat.card_pos_iff.1 (h1 ▸ Nat.zero_lt_two)).1
  have key : ∀ i' j : ℤ, i' = j + -1 →
      Nonempty ((R.realization.suspend (-1)).reducedCohomology ℤ ℤ i' ≃ₗ[ℤ]
        R.realization.reducedCohomology ℤ ℤ j) := by
    rintro _ j rfl
    exact ⟨Topology.FormalSuspension.reducedCohomologySuspendEquiv ℤ ℤ R.realization (-1) j⟩
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨e₀⟩ := key 0 1 rfl
    obtain ⟨e⟩ :=
      Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_one_equiv R ℤ ℤ
    obtain ⟨e'⟩ := Burnside.Correspondence.nonempty_quotient_range_pullback_linearEquiv
      (F.map Burnside.CubePlus.edgeOne.toLoc) ℤ ℤ h1 hs
    obtain ⟨e''⟩ := (HomologySanity.homology_kinkNeg ℤ).1
    exact ⟨((e₀.trans e).trans e').trans e''.symm⟩
  by_cases hi1 : i = -1
  · subst hi1
    obtain ⟨e₀⟩ := key (-1) 0 rfl
    obtain ⟨e⟩ :=
      Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_zero_equiv R ℤ ℤ
    have h₁ : Subsingleton
        (LinearMap.ker ((F.map Burnside.CubePlus.edgeOne.toLoc).pullback ℤ ℤ)) := by
      rw [LinearMap.ker_eq_bot.2 (Burnside.Correspondence.injective_pullback_of_bijective_source
        (F.map Burnside.CubePlus.edgeOne.toLoc) ℤ ℤ hs)]
      infer_instance
    have h₁' := (e₀.trans e).toEquiv.subsingleton
    have h₂ := (HomologySanity.homology_kinkNeg ℤ).2.2.1
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · obtain ⟨e₀⟩ := key i (i + 1) (by ring)
    have h₁ :=
      Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_one_of_ne R ℤ ℤ
        (i := i + 1) (by omega) (by omega)
    have h₁' := e₀.toEquiv.subsingleton
    have h₂ : Subsingleton (homology ℤ Example.kinkNeg Example.kinkNegOrientation i (-1)) :=
      subsingleton_homology_kinkNeg_of_ne (Or.inl ⟨hi0, hi1⟩)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Value. A Khovanov functor of the diagram of the unknot with one negative crossing in a
quantum grading other than `-3`, `-1` and `1` has the empty set at both vertices of the cube:
the diagram has no generator in such a grading. -/
theorem isEmpty_vertex_kinkNeg {j : ℤ} (hj : j ≠ -3 ∧ j ≠ -1 ∧ j ≠ 1)
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    (hF : IsBurnsideFunctor Example.kinkNeg Example.kinkNegOrientation {j} F)
    (v : Burnside.Cube 1) : IsEmpty (F.obj ⟨v⟩).carrier := by
  obtain ⟨e, -, -⟩ := hF
  refine ⟨fun a => ?_⟩
  obtain ⟨l, hl⟩ := e v.vertex a
  have hmem := HomologySanity.degree_mem HomologySanity.degrees_kinkNeg ⟨v.vertex, l⟩
  rw [card_neg_kinkNeg, card_pos_kinkNeg] at hl
  simp at hmem hl
  omega

/-- **Value: the cohomology of the Khovanov spectrum of the negative kink is its Khovanov
homology, in every bidegree.**  For every quantum grading `j` and every Khovanov spectrum `X`
of the diagram of the unknot with one negative crossing in the grading `j`, the reduced
cohomology of `X` with integer coefficients in degree `i` is the Khovanov homology of the
diagram in the bidegree `(i, j)`: the integers for `(i, j) = (0, 1)` and `(0, -1)`, as for the
round circle, and zero otherwise.  So the two diagrams of the unknot with one crossing and the
round circle have Khovanov spectra with the same cohomology. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kinkNeg_of_grading (j : ℤ)
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrum Example.kinkNeg Example.kinkNegOrientation {j} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kinkNeg Example.kinkNegOrientation i j) := by
  by_cases h1 : j = 1
  · subst h1
    exact nonempty_reducedCohomology_linearEquiv_homology_kinkNeg h i
  by_cases h2 : j = -1
  · subst h2
    exact nonempty_reducedCohomology_linearEquiv_homology_kinkNeg_neg_one h i
  by_cases h3 : j = -3
  · subst h3
    exact nonempty_reducedCohomology_linearEquiv_homology_kinkNeg_neg_three h i
  obtain ⟨F, hF, k, R, rfl⟩ := exists_eq_suspend_realization_of_isSpectrum_kinkNeg h
  have h₁ := subsingleton_reducedCohomology_realization_one_of_isEmpty R
    (isEmpty_vertex_kinkNeg ⟨h3, h2, h1⟩ hF) (i + 1)
  have h₁' := (Topology.FormalSuspension.reducedCohomologySuspendEquiv ℤ ℤ R.realization (-1)
    (i + 1)).toEquiv.subsingleton
  have h₂ : Subsingleton (homology ℤ Example.kinkNeg Example.kinkNegOrientation i j) :=
    subsingleton_homology_kinkNeg_of_ne (Or.inr ⟨h3, h2, h1⟩)
  have hi : i + 1 + -1 = i := by ring
  rw [hi] at h₁'
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end SpectrumSanity

end KhovanovB
