/-
Tests for the Khovanov spectrum made with the left pair.
-/
import Canon.Khovanov.SpectrumLeft
import Canon.Khovanov.Spectrum.Sanity
import Canon.Khovanov.LadybugLeft.Sanity
import Canon.Lemmas.Khovanov.SpectrumCohomologyVertex
import Canon.Lemmas.Khovanov.SpectrumCurlLine
import Canon.Lemmas.Khovanov.SpectrumTurnOver

/-!
# Tests for the Khovanov spectrum made with the left pair

The spectra made with the left pair are compared with the Khovanov spectra
`KhovanovB.IsSpectrum`, which are made with the right pair.

* Link: on a diagram without ladybug configurations no pair is chosen and the two classes of
  spectra are the same. This holds for the round circle, for the two diagrams of the unknot
  with one crossing and for the diagram of the left-handed trefoil. It also holds for every
  diagram in the empty set of quantum gradings, where all functors have empty values, and for
  the diagram `overlap` of two overlapping circles, which has a ladybug configuration: there
  the Khovanov functors of the two pairs are the same functors.
* The set of gradings: the spectra depend on the set of quantum gradings only through the
  gradings in which the diagram has generators.
* Turning a diagram over: the spectra made with the left pair of every diagram `D` are the
  Khovanov spectra, made with the right pair, of `D.turnOver`, the diagram seen from the other
  side of the sphere. In particular the spectra made with the left pair of the diagram
  `curlTurned`, which is `curl` seen from the other side of the plane, are the Khovanov spectra
  of `curl`.
* Examples: a planar diagram with `n` crossings, `n₋` of them negative, has a spectrum made
  with the left pair in every set of quantum gradings and of every degree `-k - n₋` with
  `k ≥ n`; so have the diagrams `overlap` and `curl` of the tests of the left pair, which have
  ladybug configurations. For `curl`, in the quantum grading `0`, one of these spectra is the
  realisation of a functor that is not a Khovanov functor made with the right pair.  In the
  quantum grading `2` of `curl` a refinement of dimension `1` exists for the left pair, so
  that there is a spectrum of degree `-2`; for the right pair there is no such refinement.
* Values: the spectra of the round circle are a sphere in the quantum gradings `1` and `-1`, a
  point in the quantum grading `0` and a wedge of two spheres for all quantum gradings, each
  with its formal desuspension to degree `0`; the degree of a spectrum is `-k - n₋` for a
  natural number `k`.
* Values: for the positive Hopf link the reduced cohomology of a spectrum made with the left
  pair is that of a sphere of dimension `0` in the quantum gradings `0` and `2` and of dimension
  `2` in the gradings `4` and `6`, in the degree of the sphere.
* Values: the reduced cohomology of a spectrum made with the left pair of any diagram in a
  single quantum grading is the Khovanov homology in that grading. It is given also
  for the round circle in every quantum grading, for the unknot with one positive crossing in
  the quantum grading `-1` and for the unknot with one negative crossing in the quantum grading
  `1`, where the desuspension for the negative crossing is seen; in these cases it is stably
  homotopy equivalent to every Khovanov spectrum made with the right pair.
* Non-examples: a formal suspension of degree `0` is not a spectrum of the diagram of the
  unknot with one negative crossing, and one of positive degree is not a spectrum of any
  diagram.

That the spectra made with the left pair and with the right pair of a diagram with ladybug
configurations are stably homotopy equivalent is a theorem of Lipshitz and Sarkar, and it is
not a test.
-/

namespace KhovanovB

namespace SpectrumLeftSanity

open CategoryTheory Diagram LadybugLeftSanity

/-! ### The link with the Khovanov spectra -/

/-- Property. On a diagram without ladybug configurations no pair is chosen, and the Khovanov
spectra made with the left pair are the Khovanov spectra. -/
theorem isSpectrumLeft_iff_isSpectrum_of_forall_not_isLadybug {D : PD}
    (hD : ∀ (s : D.State) (a b : D.Crossing), ¬ IsLadybug D s a b) (o : D.Orientation)
    (J : Set ℤ) (X : Topology.FormalSuspension.{0}) :
    IsSpectrumLeft D o J X ↔ IsSpectrum D o J X := by
  constructor
  · rintro ⟨F, hF, k, R, rfl⟩
    exact ⟨F, (isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD o J F).1 hF,
      k, R, rfl⟩
  · rintro ⟨F, hF, k, R, rfl⟩
    exact ⟨F, (isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD o J F).2 hF,
      k, R, rfl⟩

/-- Property. The round circle has no crossing, and its spectra made with the left pair are
its Khovanov spectra. -/
theorem isSpectrumLeft_unknot_iff (o : Example.unknot.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) :
    IsSpectrumLeft Example.unknot o J X ↔ IsSpectrum Example.unknot o J X :=
  isSpectrumLeft_iff_isSpectrum_of_forall_not_isLadybug (fun _ a _ => a.elim0) o J X

/-- Property. The diagram of the left-handed trefoil has no ladybug configuration, and its
spectra made with the left pair are its Khovanov spectra. -/
theorem isSpectrumLeft_trefoilLeft_iff (o : Example.trefoilLeft.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) :
    IsSpectrumLeft Example.trefoilLeft o J X ↔ IsSpectrum Example.trefoilLeft o J X :=
  isSpectrumLeft_iff_isSpectrum_of_forall_not_isLadybug (by decide) o J X

/-- Property. In the empty set of quantum gradings a functor of either kind has empty values,
the condition on the ladybug faces says nothing, and the spectra made with the left pair are
the Khovanov spectra, for every diagram. -/
theorem isSpectrumLeft_empty_iff (D : PD) (o : D.Orientation)
    (X : Topology.FormalSuspension.{0}) : IsSpectrumLeft D o ∅ X ↔ IsSpectrum D o ∅ X := by
  constructor
  · rintro ⟨F, ⟨e, he, -⟩, k, R, rfl⟩
    exact ⟨F, ⟨e, he, fun s a b _ f₁ _ _ _ p _ _ _ _ _ =>
      absurd (e _ ((F.map f₁).target p.1.2)).2 (Set.notMem_empty _)⟩, k, R, rfl⟩
  · rintro ⟨F, ⟨e, he, -⟩, k, R, rfl⟩
    exact ⟨F, ⟨e, he, fun s a b _ f₁ _ _ _ p _ _ _ _ _ =>
      absurd (e _ ((F.map f₁).target p.1.2)).2 (Set.notMem_empty _)⟩, k, R, rfl⟩

/-- Property. The diagram of two overlapping circles has a ladybug configuration, and still
its spectra made with the left pair are its Khovanov spectra: a functor on its cube is a
Khovanov functor for one pair exactly when it is one for the other, the two matchings differing
by the exchange of the two circles of one state. -/
theorem isSpectrumLeft_overlap_iff (o : overlap.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) :
    IsSpectrumLeft overlap o J X ↔ IsSpectrum overlap o J X := by
  constructor
  · rintro ⟨F, hF, k, R, rfl⟩
    exact ⟨F, (isBurnsideFunctorLeft_overlap_iff o J F).1 hF, k, R, rfl⟩
  · rintro ⟨F, hF, k, R, rfl⟩
    exact ⟨F, (isBurnsideFunctorLeft_overlap_iff o J F).2 hF, k, R, rfl⟩

/-- Property. Turning the diagram over exchanges the two kinds of spectra: the spectra made with
the left pair of the diagram `curl` seen from the other side of the plane are the Khovanov
spectra of `curl`, which are made with the right pair, in every set of quantum gradings.  The
two diagrams have the same cube, generators and differential and the same number of negative
crossings, and the left pair of one is the right pair of the other; in the quantum grading `0`
the functors of the two pairs of `curl` are different. -/
theorem isSpectrumLeft_curlTurned_iff (J : Set ℤ) (X : Topology.FormalSuspension.{0}) :
    IsSpectrumLeft curlTurned curlTurnedOrientation J X ↔ IsSpectrum curl curlOrientation J X := by
  have hn : (Finset.univ.filter fun c : Fin curlTurned.numCrossings =>
        curlTurned.sign curlTurnedOrientation c = -1).card =
      (Finset.univ.filter fun c : Fin curl.numCrossings =>
        curl.sign curlOrientation c = -1).card := card_sign_curlTurned.2
  constructor
  · rintro ⟨F, hF, k, R, rfl⟩
    refine ⟨F, (isBurnsideFunctorLeft_curlTurned_iff J F).1 hF, k, R, ?_⟩
    rw [hn]
  · rintro ⟨F, hF, k, R, rfl⟩
    refine ⟨F, (isBurnsideFunctorLeft_curlTurned_iff J F).2 hF, k, R, ?_⟩
    rw [hn]

/-- Property. For every oriented diagram the spectra made with the left pair are the Khovanov
spectra, made with the right pair, of the diagram seen from the other side of the sphere: the
reflection exchanges the two pairs of every ladybug configuration. -/
theorem isSpectrumLeft_iff_isSpectrum_turnOver (D : PD) (o : D.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) :
    IsSpectrumLeft D o J X ↔ IsSpectrum D.turnOver o.turnOver J X :=
  isSpectrumLeft_iff_turnOver D o J X

/-! ### The set of quantum gradings -/

/-- Property. The spectra made with the left pair depend on the set of quantum gradings only
through the gradings of the Khovanov generators: two sets that contain the same of these
gradings give the same spectra. -/
theorem isSpectrumLeft_iff_of_mem_iff {D : PD} (o : D.Orientation) {J J' : Set ℤ}
    (h : ∀ (s : D.State) (l : D.Circle s → Bool),
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J ↔
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J')
    (X : Topology.FormalSuspension.{0}) :
    IsSpectrumLeft D o J X ↔ IsSpectrumLeft D o J' X := by
  constructor
  · rintro ⟨F, ⟨e, he, hl⟩, k, R, rfl⟩
    exact ⟨F, ⟨fun s => (e s).trans (Equiv.subtypeEquivRight (h s)), he, hl⟩, k, R, rfl⟩
  · rintro ⟨F, ⟨e, he, hl⟩, k, R, rfl⟩
    exact ⟨F, ⟨fun s => (e s).trans (Equiv.subtypeEquivRight fun l => (h s l).symm), he, hl⟩,
      k, R, rfl⟩

/-! ### Degrees and examples -/

/-- Value. The degree of a spectrum made with the left pair of a diagram with `n₋` negative
crossings is `-k - n₋` for a natural number `k`. -/
theorem exists_degree_eq {D : PD} {o : D.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrumLeft D o J X) :
    ∃ k : ℕ, X.degree =
      -(k : ℤ) - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
  obtain ⟨F, -, k, R, rfl⟩ := h
  exact ⟨k, rfl⟩

/-- Value. The degree of a spectrum made with the left pair of a diagram with `n₋` negative
crossings is at most `-n₋`: the realisation of a spatial refinement has a degree at most `0`,
and it is desuspended once for every negative crossing. -/
theorem degree_le {D : PD} {o : D.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrumLeft D o J X) :
    X.degree ≤
      -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) := by
  obtain ⟨k, hk⟩ := exists_degree_eq h
  omega

/-- Example. A planar diagram with `n` crossings, `n₋` of them negative, has in every set of
quantum gradings a spectrum made with the left pair of degree `-k - n₋`, for every `k ≥ n`. -/
theorem exists_isSpectrumLeft_of_isPlanar {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (J : Set ℤ) (k : ℕ) (hk : D.numCrossings ≤ k) :
    ∃ X : Topology.FormalSuspension.{0}, IsSpectrumLeft D o J X ∧ X.degree =
      -(k : ℤ) - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
  obtain ⟨F, hF⟩ := exists_isBurnsideFunctorLeft_of_isPlanar hD o J
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F k hk
  exact ⟨_, ⟨F, hF, k, R, rfl⟩, rfl⟩

/-- Example. The diagram of two overlapping circles, which has a ladybug configuration, has
with any orientation a spectrum made with the left pair in every set of quantum gradings. -/
theorem exists_isSpectrumLeft_overlap (o : overlap.Orientation) (J : Set ℤ) :
    ∃ X : Topology.FormalSuspension.{0}, IsSpectrumLeft overlap o J X := by
  obtain ⟨X, hX, -⟩ := exists_isSpectrumLeft_of_isPlanar (D := overlap) (by decide) o J 2
    (by decide)
  exact ⟨X, hX⟩

/-- Example. For the diagram `curl`, in the quantum grading `0`, where no functor is a Khovanov
functor for both pairs, there is a functor that is not a Khovanov functor made with the right
pair and a spatial refinement of it whose realisation, desuspended once for the negative
crossing, is a spectrum made with the left pair. -/
theorem exists_isSpectrumLeft_curl_not_isBurnsideFunctor :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube curl.numCrossings))
        Burnside.FiniteSet.{0}) (R : Burnside.SpatialRefinement F 3),
      ¬ IsBurnsideFunctor curl curlOrientation {0} F ∧
        IsSpectrumLeft curl curlOrientation {0} (R.realization.suspend (-1)) := by
  obtain ⟨F, hF, hn⟩ := exists_isBurnsideFunctorLeft_and_not_isBurnsideFunctor_curl
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F 3
    (by decide)
  refine ⟨F, R, hn, F, hF, 3, R, ?_⟩
  have h1 : ((Finset.univ.filter fun c : Fin curl.numCrossings =>
      curl.sign curlOrientation c = -1).card : ℤ) = 1 := by
    decide
  rw [h1]

/-- Value. For the diagram `curl` the quantum grading `2` has a spectrum made with the left
pair of degree `-2`: a refinement of dimension `1` suffices there, below the number `3` of the
crossings, because the fibres of this functor can be ordered compatibly with the composition.
For the functor made with the right pair the three faces next to each other forbid such
orders. -/
theorem exists_isSpectrumLeft_curl_two :
    ∃ X : Topology.FormalSuspension.{0},
      IsSpectrumLeft curl curlOrientation {2} X ∧ X.degree = -2 := by
  obtain ⟨F, hF⟩ := exists_isBurnsideFunctorLeft_of_isPlanar (D := curl) (by decide)
    curlOrientation {2}
  obtain ⟨R⟩ := CurlLine.nonempty_spatialRefinement (F := F) hF
  refine ⟨_, ⟨F, hF, 1, R, rfl⟩, ?_⟩
  have hn : ((Finset.univ.filter fun c : Fin curl.numCrossings =>
      curl.sign curlOrientation c = -1).card : ℤ) = 1 := by
    decide
  change -((1 : ℕ) : ℤ) + -((Finset.univ.filter fun c : Fin curl.numCrossings =>
    curl.sign curlOrientation c = -1).card : ℤ) = -2
  rw [hn]
  rfl

/-! ### The round circle -/

/-- Value. A spectrum made with the left pair of the round circle in the quantum grading `1` is
a sphere with its formal desuspension to degree `0`: for some `k` it is the pair of the
`k`-dimensional sphere and `-k`, by a homeomorphism that preserves the base points. -/
theorem isSpectrumLeft_unknot_one {o : Example.unknot.Orientation}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrumLeft Example.unknot o {1} X) :
    ∃ k : ℕ, X.degree = -(k : ℤ) ∧
      ∃ e : X.space.right ≃ₜ BoxMap.Wedge PUnit.{1} k, e X.space.pt = BoxMap.Wedge.base :=
  SpectrumSanity.isSpectrum_unknot_one ((isSpectrumLeft_unknot_iff o _ X).1 h)

/-- Value. A spectrum made with the left pair of the round circle in the quantum grading `-1`
is a sphere with its formal desuspension to degree `0`. -/
theorem isSpectrumLeft_unknot_neg_one {o : Example.unknot.Orientation}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrumLeft Example.unknot o {-1} X) :
    ∃ k : ℕ, X.degree = -(k : ℤ) ∧
      ∃ e : X.space.right ≃ₜ BoxMap.Wedge PUnit.{1} k, e X.space.pt = BoxMap.Wedge.base :=
  SpectrumSanity.isSpectrum_unknot_neg_one ((isSpectrumLeft_unknot_iff o _ X).1 h)

/-- Value. A spectrum made with the left pair of the round circle in the quantum grading `0`,
in which the unknot has no Khovanov generator, is a point. -/
theorem isSpectrumLeft_unknot_zero {o : Example.unknot.Orientation}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrumLeft Example.unknot o {0} X) :
    Subsingleton X.space.right :=
  SpectrumSanity.isSpectrum_unknot_zero ((isSpectrumLeft_unknot_iff o _ X).1 h)

/-- Value. A spectrum made with the left pair of the round circle for all quantum gradings is
a wedge of two spheres with its formal desuspension to degree `0`. -/
theorem isSpectrumLeft_unknot_univ {o : Example.unknot.Orientation}
    {X : Topology.FormalSuspension.{0}} (h : IsSpectrumLeft Example.unknot o Set.univ X) :
    ∃ k : ℕ, X.degree = -(k : ℤ) ∧
      ∃ e : X.space.right ≃ₜ BoxMap.Wedge Bool k, e X.space.pt = BoxMap.Wedge.base :=
  SpectrumSanity.isSpectrum_unknot_univ ((isSpectrumLeft_unknot_iff o _ X).1 h)

/-! ### The diagrams of the unknot with one crossing -/

/-- Value. A spectrum made with the left pair of the diagram of the unknot with one negative
crossing has degree at most `-1`: it is desuspended once for the negative crossing. -/
theorem degree_le_kinkNeg {J : Set ℤ} {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrumLeft Example.kinkNeg Example.kinkNegOrientation J X) : X.degree ≤ -1 := by
  obtain ⟨k, hk⟩ := exists_degree_eq h
  have hn : ((Finset.univ.filter fun c : Fin Example.kinkNeg.numCrossings =>
      Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card : ℤ) = 1 := by
    decide
  rw [hk, hn]
  omega

/-- Value. The diagram of the unknot with one negative crossing has a spectrum made with the
left pair of degree `-2`: the refinement has dimension `1` and there is one negative
crossing. -/
theorem exists_isSpectrumLeft_kinkNeg (J : Set ℤ) :
    ∃ X : Topology.FormalSuspension.{0},
      IsSpectrumLeft Example.kinkNeg Example.kinkNegOrientation J X ∧ X.degree = -2 := by
  obtain ⟨X, hX, hd⟩ := exists_isSpectrumLeft_of_isPlanar (D := Example.kinkNeg) (by decide)
    Example.kinkNegOrientation J 1 (by decide)
  refine ⟨X, hX, ?_⟩
  rw [hd]
  decide

/-- Value. The diagram of the unknot with one positive crossing has a spectrum made with the
left pair of degree `-1`: the refinement has dimension `1` and there is no negative
crossing. -/
theorem exists_isSpectrumLeft_kink (J : Set ℤ) :
    ∃ X : Topology.FormalSuspension.{0},
      IsSpectrumLeft Example.kink Example.kinkOrientation J X ∧ X.degree = -1 := by
  obtain ⟨X, hX, hd⟩ := exists_isSpectrumLeft_of_isPlanar (D := Example.kink) (by decide)
    Example.kinkOrientation J 1 (by decide)
  refine ⟨X, hX, ?_⟩
  rw [hd]
  decide

/-- Non-example. A formal suspension of degree `0` is not a spectrum made with the left pair
of the diagram of the unknot with one negative crossing. -/
theorem not_isSpectrumLeft_kinkNeg_of_degree_eq_zero {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (hX : X.degree = 0) :
    ¬ IsSpectrumLeft Example.kinkNeg Example.kinkNegOrientation J X := by
  intro h
  have := degree_le_kinkNeg h
  omega

/-- Non-example. A formal suspension of positive degree is not a spectrum made with the left
pair of any diagram. -/
theorem not_isSpectrumLeft_of_degree_pos {D : PD} {o : D.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (hX : 0 < X.degree) : ¬ IsSpectrumLeft D o J X := by
  intro h
  obtain ⟨k, hk⟩ := exists_degree_eq h
  omega

/-! ### Cohomology and stable homotopy type -/

/-- Property. The diagrams of the unknot with one crossing have no ladybug configuration, and
their spectra made with the left pair are their Khovanov spectra. -/
theorem isSpectrumLeft_kink_iff (J : Set ℤ) (X : Topology.FormalSuspension.{0}) :
    (IsSpectrumLeft Example.kink Example.kinkOrientation J X ↔
        IsSpectrum Example.kink Example.kinkOrientation J X) ∧
      (IsSpectrumLeft Example.kinkNeg Example.kinkNegOrientation J X ↔
        IsSpectrum Example.kinkNeg Example.kinkNegOrientation J X) :=
  ⟨isSpectrumLeft_iff_isSpectrum_of_forall_not_isLadybug (by decide) _ J X,
    isSpectrumLeft_iff_isSpectrum_of_forall_not_isLadybug (by decide) _ J X⟩

/-- Property. The reduced cohomology of a spectrum made with the left pair of any oriented
diagram in a quantum grading `j` is the Khovanov homology of the diagram: in degree `i` it is the
homology in the bidegree `(i, j)`, with coefficients in any commutative ring. Only the edges of
the cube enter the cochains, and there the two pairs do not differ. -/
theorem nonempty_reducedCohomology_linearEquiv_homology (S : Type) [CommRing S] {D : PD}
    {o : D.Orientation} {j : ℤ} {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrumLeft D o {j} X) (i : ℤ) :
    Nonempty (X.reducedCohomology S S i ≃ₗ[S] homology S D o i j) := by
  obtain ⟨F, ⟨e, hedge, -⟩, k, R, rfl⟩ := h
  have h1 : ∀ (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings),
      CubeCommutes.edgeSign s c * CubeCommutes.edgeSign s c = 1 := fun s c => by
    unfold CubeCommutes.edgeSign
    rw [← mul_pow]
    simp
  have hanti := fun (s : Fin D.numCrossings → Bool) c c' hcc hc hc' =>
    CubeCommutes.edgeSign_antisymm s (c := c) (c' := c') hcc hc hc'
  obtain ⟨τ, hτ⟩ := R.exists_vertexEquiv S S CubeCommutes.edgeSign h1 hanti
  obtain ⟨hlow, hcoh⟩ := R.cohomology_realization_of_vertexEquiv S S CubeCommutes.edgeSign τ hτ
    (R.subsingleton_restrictCohomology_singleton S S)
  refine KhovanovB.nonempty_reducedCohomology_linearEquiv_homology S
    (R.realization.suspend
      (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ))) k
    (sub_eq_add_neg _ _).symm hlow (fun m => ?_) i
  have hiff : ∀ (s : D.State) (l : D.Circle s → Bool),
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ) ↔
        (EnhancedState.mk s l).qDegree =
          j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
            2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card := by
    intro s l
    rw [Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  obtain ⟨e₁⟩ := hcoh m
  obtain ⟨e₂⟩ := BurnsideCochain.nonempty_linearEquiv_bracketHomology_of_edges S
    (fun s => (e s).trans (Equiv.subtypeEquivRight (hiff s)))
    (fun s c hs f x y => hedge s c hs f x y) CubeCommutes.edgeSign h1 hanti m
  exact ⟨e₁.trans e₂⟩

/-- Value. The positive Hopf link: the spectra made with the left pair have the reduced
cohomology of a sphere of dimension `0` in the quantum gradings `0` and `2` and of a sphere of
dimension `2` in the quantum gradings `4` and `6`, so it is the integers in that degree. -/
theorem nonempty_reducedCohomology_linearEquiv_hopf :
    ∀ {X : Topology.FormalSuspension.{0}},
      (IsSpectrumLeft Example.hopf Example.hopfOrientation {0} X →
          Nonempty (X.reducedCohomology ℤ ℤ 0 ≃ₗ[ℤ] ℤ)) ∧
        (IsSpectrumLeft Example.hopf Example.hopfOrientation {2} X →
          Nonempty (X.reducedCohomology ℤ ℤ 0 ≃ₗ[ℤ] ℤ)) ∧
        (IsSpectrumLeft Example.hopf Example.hopfOrientation {4} X →
          Nonempty (X.reducedCohomology ℤ ℤ 2 ≃ₗ[ℤ] ℤ) ∧
            Subsingleton (X.reducedCohomology ℤ ℤ 0)) ∧
        (IsSpectrumLeft Example.hopf Example.hopfOrientation {6} X →
          Nonempty (X.reducedCohomology ℤ ℤ 2 ≃ₗ[ℤ] ℤ)) := by
  intro X
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩, h04, -⟩ := HomologySanity.homology_hopf ℤ
  refine ⟨fun h => ?_, fun h => ?_, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨f⟩ := nonempty_reducedCohomology_linearEquiv_homology ℤ h 0
    exact ⟨f.trans a⟩
  · obtain ⟨f⟩ := nonempty_reducedCohomology_linearEquiv_homology ℤ h 0
    exact ⟨f.trans b⟩
  · obtain ⟨f⟩ := nonempty_reducedCohomology_linearEquiv_homology ℤ h 2
    exact ⟨f.trans c⟩
  · obtain ⟨f⟩ := nonempty_reducedCohomology_linearEquiv_homology ℤ h 0
    exact f.toEquiv.subsingleton_congr.2 h04
  · obtain ⟨f⟩ := nonempty_reducedCohomology_linearEquiv_homology ℤ h 2
    exact ⟨f.trans d⟩

/-- Value. The reduced cohomology of a spectrum made with the left pair of the round circle is
the Khovanov homology of the round circle: for every quantum grading `j` and every degree `i`,
the reduced cohomology with integer coefficients in degree `i` is the Khovanov homology in the
bidegree `(i, j)`. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_unknot (o : Example.unknot.Orientation)
    (j : ℤ) {X : Topology.FormalSuspension.{0}} (h : IsSpectrumLeft Example.unknot o {j} X)
    (i : ℤ) : Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ] homology ℤ Example.unknot o i j) :=
  SpectrumSanity.nonempty_reducedCohomology_linearEquiv_homology_unknot o j
    ((isSpectrumLeft_unknot_iff o _ X).1 h) i

/-- Value. The reduced cohomology of a spectrum made with the left pair of the diagram of the
unknot with one positive crossing, in the quantum grading `-1`, is the Khovanov homology of the
diagram in the bidegrees `(i, -1)`: the integers for `i = 0`, and zero otherwise. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kink
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrumLeft Example.kink Example.kinkOrientation {-1} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kink Example.kinkOrientation i (-1)) :=
  SpectrumSanity.nonempty_reducedCohomology_linearEquiv_homology_kink
    ((isSpectrumLeft_kink_iff _ X).1.1 h) i

/-- Value. The reduced cohomology of a spectrum made with the left pair of the diagram of the
unknot with one negative crossing, in the quantum grading `1`, is the Khovanov homology of the
diagram in the bidegrees `(i, 1)`: the integers for `i = 0`, and zero otherwise.  The class of
the realisation lies in degree `1`, and the desuspension for the negative crossing moves it to
the degree `0`. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_kinkNeg
    {X : Topology.FormalSuspension.{0}}
    (h : IsSpectrumLeft Example.kinkNeg Example.kinkNegOrientation {1} X) (i : ℤ) :
    Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ]
      homology ℤ Example.kinkNeg Example.kinkNegOrientation i 1) :=
  SpectrumSanity.nonempty_reducedCohomology_linearEquiv_homology_kinkNeg
    ((isSpectrumLeft_kink_iff _ X).2.1 h) i

/-- Value. The choice of the pair does not change the stable homotopy type in these examples: a
spectrum made with the left pair is stably homotopy equivalent to every Khovanov spectrum, which
is made with the right pair, for the round circle in every quantum grading, for the diagram of
the unknot with one positive crossing in the quantum grading `-1` and for the diagram of the
unknot with one negative crossing in the quantum grading `1`.  In the last two cases both are
stably homotopy equivalent to the sphere spectrum. -/
theorem stablyEquivalent_of_isSpectrum_of_isSpectrumLeft {X X' : Topology.FormalSuspension.{0}} :
    (∀ (o : Example.unknot.Orientation) (j : ℤ), IsSpectrum Example.unknot o {j} X →
        IsSpectrumLeft Example.unknot o {j} X' → X.StablyEquivalent X') ∧
      (IsSpectrum Example.kink Example.kinkOrientation {-1} X →
        IsSpectrumLeft Example.kink Example.kinkOrientation {-1} X' → X.StablyEquivalent X') ∧
      (IsSpectrum Example.kinkNeg Example.kinkNegOrientation {1} X →
        IsSpectrumLeft Example.kinkNeg Example.kinkNegOrientation {1} X' →
          X.StablyEquivalent X') :=
  ⟨fun o j h h' => SpectrumSanity.stablyEquivalent_of_isSpectrum_unknot o j h
      ((isSpectrumLeft_unknot_iff o _ X').1 h'),
    fun h h' => (SpectrumSanity.stablyEquivalent_sphereSpectrum_of_isSpectrum_kink h).trans
      (SpectrumSanity.stablyEquivalent_sphereSpectrum_of_isSpectrum_kink
        ((isSpectrumLeft_kink_iff _ X').1.1 h')).symm,
    fun h h' => (SpectrumSanity.stablyEquivalent_sphereSpectrum_of_isSpectrum_kinkNeg h).trans
      (SpectrumSanity.stablyEquivalent_sphereSpectrum_of_isSpectrum_kinkNeg
        ((isSpectrumLeft_kink_iff _ X').2.1 h')).symm⟩

/-- Non-example. A formal suspension of the one-point space is not a spectrum made with the left
pair of the round circle in the quantum gradings `1` and `-1`, and a formal suspension `(S⁰, m)`
of the sphere spectrum with `m ≠ 0` is not one either: the Khovanov homology of the round circle
in these gradings is not zero and lies in the degree `0`. -/
theorem not_isSpectrumLeft_unknot (o : Example.unknot.Orientation) {j : ℤ}
    (hj : j = 1 ∨ j = -1) :
    (∀ n : ℤ, ¬ IsSpectrumLeft Example.unknot o {j} ⟨FormalSuspensionSanity.point, n⟩) ∧
      ∀ m : ℤ, m ≠ 0 →
        ¬ IsSpectrumLeft Example.unknot o {j} (FormalSuspensionSanity.sphereSpectrum m) :=
  ⟨fun n h => SpectrumSanity.not_isSpectrum_unknot_point o hj n
      ((isSpectrumLeft_unknot_iff o _ _).1 h),
    fun _ hm h => SpectrumSanity.not_isSpectrum_unknot_sphereSpectrum_of_ne o hj hm
      ((isSpectrumLeft_unknot_iff o _ _).1 h)⟩

end SpectrumLeftSanity

end KhovanovB
