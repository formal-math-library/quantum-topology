/-
Tests of the maps of edges with signs and of the systems that they form.
-/
import Canon.FloerApplications.ContactIndependence.SignedRelation.Sanity
import Canon.FloerApplications.ContactIndependence.SignedSystem
import Canon.FloerAnalysis.Naturality.IntegralLift
import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.FloerAnalysis.Naturality.Deformation.Sanity
import Canon.FloerAnalysis.Naturality.Stabilisation.Sanity
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Lemmas.FloerTheory.TriangleStepTests.GenusZeroMaps
import Canon.Lemmas.FurtherNotions.SignedEdges.StayingFamily
import Canon.Lemmas.FurtherNotions.SignedEdges.SurfaceDeformation
import Canon.Lemmas.StatementNotions.SignedStepMap.FingerVertex
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram
import Canon.Models.FurtherNotions.ContactIndependence.SphereStabilisation
import Canon.Models.FurtherNotions.SignedEdges.TwoGenerators
import Canon.StatementNotions.SignedPerturbation
import Canon.StatementNotions.SignedTriangleMap.Sanity
import Mathlib.Tactic
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap.Sanity
import Canon.Models.FurtherNotions.GenusOneTriangles.ChainMaps
import Canon.Models.FurtherNotions.SignedEdges.FingerOdd
import Canon.Lemmas.FloerTheory.StabilisedVertexValues
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingCarrying
import Canon.Lemmas.FloerApplications.ContactIndependence.ScalarMaps
import Canon.Models.FloerApplications.ContactIndependence.SphereStabilisation

/-!
# Tests for `Canon.FloerApplications.ContactIndependence.SignedSystem`

* With each of the maps its negative is one, for every kind of edge; so the maps of a change of path
  are more than the signed counts of strips of the source.
* Values: the matching of each generator with itself and the sign `u` gives `u` times the
  identity; on the sphere a change of path or of the data has `± id` and nothing else, and on the
  hat group these two maps and zero differ.
* Values of genus one: on the standard diagram of the three-sphere the constant family gives the
  identity and its negative for a change of path, and the identity for a change of the data.
* Values in every genus: a change from a generic path to itself, and a change of the data that
  leaves them as they are, have the identity and its negative as maps.
* Values with two generators: on the diagram of `S² × S¹` with two bigons a change from a path to
  itself, and a change of the data of the diagram to itself, have `± id` and nothing else; there the
  maps of two changes compose up to sign to that of the whole change.
* Non-example with two generators: the matching of each generator with itself with different signs
  is a map of hat homology, but of no change of path or of the data.
* The tautological edge of the identity has the identity and its negative as maps, in every genus.
* Handleslide edges: on the sphere an upper and a lower edge with no circles have the identity as
  map modulo two and the identity and its negative as their only maps over the integers.
* Finger edges in genus one: the finger moves of the upper and of the lower circle have, for all
  systems of orientations, a map that is bijective and not zero.
* Non-example: twice the identity is no map of the edge of genus zero on the hat group, in
  particular in the structure of the frame, which has a generator.
* The systems at the two ends of a change of path are equivalent by signs at the generators.
* A change of the orientations at the far end composes the map of a change of path or of the data
  with the matching by the signs of the change.
* Non-example: diagrams with different basepoints have no map of a change of the data.
* Example: on the sphere the stabilisation edge from genus zero to genus one has, for either
  sign, a map, and it is not zero.
* A stabilisation raises the genus by one; before its change of path it sends `[x, j]` to
  `± [x × c, j]`; a destabilisation inverts one.
* Non-example: on the sphere the negated identity at a vertex of genus zero is the comparison of
  no signed system, so the negatives of a system form none.
* In a signed system the comparison of a vertex with itself is the identity, a round trip returns
  every element, and every element extends to one compatible family.  Signs at the vertices make of
  it another signed system.
* Asking exact transitivity is harmless: comparisons transitive up to sign can be re-signed to a
  transitive system that agrees with them up to sign, and signs at the vertices re-sign a system.
* In a model of two copies of `ℤ` whose one edge has the identity as its map, the identities form
  a signed system, their negatives at every pair none, and no system lacks a map up to sign on an
  edge.
-/

noncomputable section

namespace FarFloer.ContactIndependence.SignedSystemSanity

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis StatementNotions
open SignedRelationSanity (isInducedBySignedRelation_eq_iff isInducedBySignedRelation_neg)

section Maps

variable {R : Type*} [CommRing R] {G G' : Type*} {cG : G → G → ℤ → R} {cG' : G' → G' → ℤ → R}
  {L : Set ℤ}

/-- With a map its negative is induced by the negative. -/
theorem inducesOnHomology_neg {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L} (h : InducesOnHomology f m) :
    InducesOnHomology (-f) (-m) := by
  refine ⟨by rw [LinearMap.neg_comp, h.1, LinearMap.comp_neg],
    by rw [LinearMap.neg_comp, h.2.1, LinearMap.comp_neg], fun v hv => ?_⟩
  obtain ⟨hfv, e⟩ := h.2.2 v hv
  refine ⟨by simpa using neg_mem hfv, ?_⟩
  refine (LinearMap.neg_apply m _).trans ?_
  refine (congrArg Neg.neg e).trans ((Submodule.Quotient.mk_neg _).symm.trans
    (congrArg _ (Subtype.ext ?_)))
  simp

/-- Negative coefficients give the negative map. -/
theorem levelMap_neg (c : G → G' → ℤ → R) (L : Set ℤ) :
    levelMap (fun x y n => -c x y n) L = -levelMap c L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [levelMap, LinearMap.neg_apply, Finsupp.linearCombination_single, Finsupp.single_neg,
    finsum_neg_distrib, smul_neg]

/-- Negative coefficients induce the negative map. -/
theorem inducesOnHomology_levelMap_neg {c c' : G → G' → ℤ → R}
    {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L}
    (hc : ∀ x y n, c' x y n = -c x y n) (h : InducesOnHomology (levelMap c L) m) :
    InducesOnHomology (levelMap c' L) (-m) := by
  rw [show c' = fun x y n => -c x y n from funext₃ hc, levelMap_neg]
  exact inducesOnHomology_neg h

end Maps

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

section Neg

variable {D D' : AnalyticDiagram X.orientation} {o : D.Orientations} {o' : D'.Orientations}
  {J : D.StructurePath} {J' : D'.StructurePath}

/-- With the map of a change of path its negative is one. -/
theorem isSignedContinuation_neg {o₂ : D.Orientations} {J₂ : D.StructurePath}
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o₂ J₂ f (D.spinGenerators s)}
    (h : IsSignedContinuation o o₂ f s J J₂ m) : IsSignedContinuation o o₂ f s J J₂ (-m) := by
  obtain ⟨T, K, ε, hK, hr, hc, hm⟩ := h
  refine ⟨T, K, fun x => -ε x, hK, hr,
    OrientationTransportSanity.carriesOrientation_neg_iff.2 hc, ?_⟩
  refine inducesOnHomology_levelMap_neg (fun x y n => ?_) hm
  simp

/-- For one system the signed count of the strips itself, with no sign at the generators, is a map
of a change of path: the free signs add only the overall sign and the changes of system. -/
theorem isSignedContinuation_of_count
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {T : ℝ} {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {J₂ : D.StructurePath}
    (hK : IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric
      Set.univ J J₂ T K)
    (hr : IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) K)
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J₂ f (D.spinGenerators s)}
    (hm : InducesOnHomology (levelMap (fun x y : D.spinGenerators s => fun n : ℤ =>
      signedStripCount D.basepoint o J K T x.1 y.1 n) f.levels) m) :
    IsSignedContinuation o o f s J J₂ m :=
  ⟨T, K, fun _ => 1, hK, hr, OrientationTransportSanity.carriesOrientation_refl o hJ hJ.1,
    by simpa using hm⟩

/-- What is wrong with the notion: besides the signed count of strips of the source, for one system
of orientations, it admits the negative of the count. -/
theorem isSignedContinuation_of_isSignedStripCount {J₂ : D.StructurePath}
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J₂ f (D.spinGenerators s)}
    (h : IsSignedStripCount o J J₂ m) :
    IsSignedContinuation o o f s J J₂ m ∧ IsSignedContinuation o o f s J J₂ (-m) := by
  obtain ⟨T, K, hK, hr, hm⟩ := h
  have := isSignedContinuation_of_count
    (NaturalityContinuationSanity.isNearlySymmetricPathFor_left hK) hK hr hm
  exact ⟨this, isSignedContinuation_neg this⟩

/-- With the map of a change of the data its negative is one. -/
theorem isSignedDeformation_neg
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)}
    (h : IsSignedDeformation o o' f s J J' m) : IsSignedDeformation o o' f s J J' (-m) := by
  obtain ⟨T, E, F, F', K, ε, hK, hc, hm⟩ := h
  refine ⟨T, E, F, F', K, fun x => -ε x, hK,
    OrientationTransportSanity.carriesOrientation_neg_iff.2 hc, ?_⟩
  refine inducesOnHomology_levelMap_neg (fun x y n => ?_) hm
  rw [← finsum_neg_distrib]
  refine finsum_congr fun x' => ?_
  rw [← finsum_neg_distrib]
  exact finsum_congr fun _ => by simp

end Neg

section Change

variable {D D' : AnalyticDiagram X.orientation} {o : D.Orientations} {o' : D'.Orientations}
  {J : D.StructurePath} {J' : D'.StructurePath}

/-- A system carried to another is carried to the changed one with the signs changed at the
images. -/
theorem carriesOrientation_change (F : D.SymProduct → D'.SymProduct) {L : ℝ → D.StructurePath}
    {ε : D.Generator → ℤˣ} (h : CarriesOrientation univ F L J' o o' ε) (η : D'.Generator → ℤˣ) :
    CarriesOrientation univ F L J' o (FloerAnalysis.Orientation.changeAtGenerators o' η)
      (fun x => (open Classical in if h : F x.1 ∈ _ then η ⟨F x.1, h⟩ else 1) * ε x) := by
  refine ⟨h.1, h.2.1, fun x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  have key := h.2.2 x y x' y' hx hy φ φ' e r r' f b σ h1 h2 h3 h4 h5 h6 h7
  show ((η x' * η y' : ℤˣ) : ℤ) * o'.sign φ' J' r' (extendBorder e b) = _
  simp only [key, dif_pos (hx ▸ x'.2 : F x.1 ∈ _), dif_pos (hy ▸ y'.2 : F y.1 ∈ _)]
  rw [ show (⟨F x.1, _⟩ : D'.Generator) = x' from
    Subtype.ext hx, show (⟨F y.1, _⟩ : D'.Generator) = y' from Subtype.ext hy]
  push_cast
  ring

/-- A signed map of matching of each generator with itself multiplies the coefficients into a
generator by its sign. -/
theorem levelMap_comp_sign {G : Set D.Generator} {G' : Set D'.Generator} (η : D'.Generator → ℤˣ)
    (c : G → G' → ℤ → ℤ) (L : Set ℤ) :
    levelMap (signedPointCoefficient (fun x y : G' => x.1.1 = y.1.1) fun y _ => η y.1) L ∘ₗ
      levelMap c L = levelMap (fun x y n => (η y.1 : ℤ) * c x y n) L := by
  set σ := levelMap (signedPointCoefficient (fun x y : G' => x.1.1 = y.1.1) fun y _ => η y.1) L
  have hσ : ∀ (q : G' × L) (r : ℤ), σ (Finsupp.single q r) = Finsupp.single q ((η q.1.1 : ℤ) * r) :=
    fun q r => by
      simp only [σ, levelMap, Finsupp.linearCombination_single]
      rw [finsum_eq_single _ q]
      · simp [signedPointCoefficient, mul_comm]
      · rintro ⟨y, j⟩ hne
        rw [Finsupp.single_eq_zero, signedPointCoefficient, if_neg]
        rintro ⟨hj, hy⟩
        exact hne (Prod.ext (Subtype.ext (Subtype.ext hy.symm))
          (Subtype.ext (show (j : ℤ) = (q.2 : ℤ) by simp at hj; omega)))
  have hinv : ∀ v, σ (σ v) = v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single q r => rw [hσ, hσ, ← mul_assoc, ← Units.val_mul, Int.units_mul_self]; simp
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [levelMap, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
  congr 1
  refine (σ.toAddMonoidHom.map_finsum_of_injective
    (Function.LeftInverse.injective hinv) _).trans (finsum_congr fun q => ?_)
  exact (hσ q _).trans rfl

/-- The systems at the two ends of a change of path are equivalent: there are signs at the
generators such that every framing for the first path has in the second system its sign in the
first times the signs at the two ends. -/
theorem exists_equivalent_of_isSignedContinuation {o₂ : D.Orientations} {J₂ : D.StructurePath}
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o₂ J₂ f (D.spinGenerators s)}
    (h : IsSignedContinuation o o₂ f s J J₂ m) :
    ∃ ε : D.Generator → ℤˣ, ∀ (x y : D.Generator) φ (r : StripRep (D.genus + 1 - 1) D.SymProduct)
      (b : StripBorder (D.genus + 1 - 1)), r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
        CoherentOrientation.sign o₂ (x := x) (y := y) φ J r b =
          (ε x * ε y : ℤˣ) * CoherentOrientation.sign o (x := x) (y := y) φ J r b := by
  obtain ⟨T, K, ε, -, -, hc, -⟩ := h
  exact ⟨ε, fun x y φ r b hr hb =>
    OrientationTransportSanity.sign_eq_of_carriesOrientation_id hc φ hr hb⟩

/-- A change of the orientations at the far end composes the map of a change of path with the
matching by the signs of the change. -/
theorem isSignedContinuation_change {o₂ : D.Orientations} {J₂ : D.StructurePath}
    (η : D.Generator → ℤˣ) {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o₂ J₂ f (D.spinGenerators s)}
    (h : IsSignedContinuation o o₂ f s J J₂ m)
    {σ : D.integralHomology o₂ J₂ f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology (FloerAnalysis.Orientation.changeAtGenerators o₂ η) J₂ f
        (D.spinGenerators s)}
    (hσ : IsInducedBySignedRelation (fun x y => x = y) η o₂
      (FloerAnalysis.Orientation.changeAtGenerators o₂ η) f J₂ J₂ _ _ σ) :
    IsSignedContinuation o (FloerAnalysis.Orientation.changeAtGenerators o₂ η) f s J J₂
      (σ ∘ₗ m) := by
  obtain ⟨T, K, ε, hK, hr, hc, hm⟩ := h
  refine ⟨T, K, fun x => η x * ε x, hK, hr,
    OrientationTransportSanity.carriesOrientation_change_target hc η fun x => x.2, ?_⟩
  have := LevelMapSanity.inducesOnHomology_comp hm (hasCoefficients_iff.1 hσ)
  rw [levelMap_comp_sign η] at this
  refine (congrArg (fun g => InducesOnHomology (levelMap g f.levels) _)
    (funext₃ fun x y n => ?_)).mp this
  push_cast
  ring

/-- A change of the orientations at the far end composes the map of a change of the data with the
matching by the signs of the change. -/
theorem isSignedDeformation_change (η : D'.Generator → ℤˣ)
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)}
    (h : IsSignedDeformation o o' f s J J' m)
    {σ : D'.integralHomology o' J' f (D'.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology (FloerAnalysis.Orientation.changeAtGenerators o' η) J' f
        (D'.spinGenerators s)}
    (hσ : IsInducedBySignedRelation (fun x y => x = y) η o'
      (FloerAnalysis.Orientation.changeAtGenerators o' η) f J' J' _ _ σ) :
    IsSignedDeformation o (FloerAnalysis.Orientation.changeAtGenerators o' η) f s J J'
      (σ ∘ₗ m) := by
  obtain ⟨T, E, F, F', K, ε, hK, hc, hm⟩ := h
  refine ⟨T, E, F, F', K, _, hK, carriesOrientation_change F' hc η, ?_⟩
  have := LevelMapSanity.inducesOnHomology_comp hm (hasCoefficients_iff.1 hσ)
  rw [levelMap_comp_sign η] at this
  refine (congrArg (fun g => InducesOnHomology (levelMap g f.levels) _)
    (funext₃ fun x y n => ?_)).mp this
  rw [mul_finsum_mem]
  refine finsum_mem_congr rfl fun x' hx' => ?_
  have hmem : F' x'.1 ∈ torus (range ∘ D'.lower) ∩ torus (range ∘ D'.upper) := by
    rw [show F' x'.1 = y.1.1 from hx']; exact y.1.2
  rw [dif_pos hmem, show (⟨F' x'.1, hmem⟩ : D'.Generator) = y.1 from Subtype.ext hx']
  push_cast
  ring

end Change

section Stabilisation

variable {n n' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path} {η : ℝ}
  {J' : n'.diagram.StructurePath} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {m : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s)}

/-- With the map of a stabilisation its negative is one. -/
theorem isSignedStabilisation_neg (h : IsSignedStabilisation K η J' o o' m) :
    IsSignedStabilisation K η J' o o' (-m) := by
  obtain ⟨hη, h, o'', F, ε, σ, c, hg, hp, hF, hc, hσ, hk, rfl⟩ := h
  exact ⟨hη, h, o'', F, fun x => -ε x, -σ, c, hg, hp, hF,
    OrientationTransportSanity.carriesOrientation_neg_iff.2 hc, isInducedBySignedRelation_neg hσ,
    hk,
    (LinearMap.comp_neg _ _).symm⟩

/-- A stabilisation raises the genus by one. -/
theorem genus_of_isSignedStabilisation (h : IsSignedStabilisation K η J' o o' m) :
    n'.diagram.genus = n.diagram.genus + 1 := by
  obtain ⟨-, -, -, -, -, -, -, hg, -⟩ := h
  exact hg.1

/-- Non-example: a vertex is no stabilisation of itself, whatever the map. -/
theorem not_isSignedStabilisation_self (n : FloerVertex X f s)
    (K : StabilisationDatum n.diagram n.path) (η : ℝ) (J' : n.diagram.StructurePath)
    (o o' : n.diagram.Orientations)
    (m : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n.diagram.integralHomology o' n.path f (n.diagram.spinGenerators s)) :
    ¬ IsSignedStabilisation K η J' o o' m := fun h => by
  have := genus_of_isSignedStabilisation h
  omega

/-- Value: where `y` is the one generator related to `x`, the signed relation sends `[x, j]` to
`ε x y [y, j]`. -/
theorem levelMap_signedPointCoefficient_single {G G' : Type*} (r : G → G' → Prop) (ε : G → G' → ℤˣ)
    (L : Set ℤ) (x : G) (y : G') (hy : ∀ y', r x y' ↔ y' = y) (j : L) :
    levelMap (signedPointCoefficient r ε) L (Finsupp.single (x, j) 1) =
      Finsupp.single (y, j) (ε x y : ℤ) := by
  rw [levelMap, Finsupp.linearCombination_single, one_smul, finsum_eq_single _ (y, j)]
  · simp [signedPointCoefficient, (hy y).2 rfl]
  · rintro ⟨y', j'⟩ hne
    rw [Finsupp.single_eq_zero, signedPointCoefficient, if_neg]
    rintro ⟨hj, hr⟩
    exact hne (Prod.ext ((hy y').1 hr) (Subtype.ext (show (j' : ℤ) = (j : ℤ) by simp at hj; omega)))

/-- Value: a stabilisation is a change of path after a map of chains that sends `[x, j]` to
`± [x × c, j]`, with one sign for each generator. -/
theorem exists_value_of_isSignedStabilisation (h : IsSignedStabilisation K η J' o o' m) :
    ∃ (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 4)) (e : K.ConnectedSum ⟨η, hη⟩ ≃ₜ n'.diagram.Surface)
      (o'' : n'.diagram.Orientations) (ε : n.diagram.Generator → ℤˣ)
      (F : (n.diagram.spinGenerators s × f.levels →₀ ℤ) →ₗ[ℤ]
        (n'.diagram.spinGenerators s × f.levels →₀ ℤ))
      (σ : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
        n'.diagram.integralHomology o'' J' f (n'.diagram.spinGenerators s))
      (c : n'.diagram.integralHomology o'' J' f (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
        n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s)),
      InducesOnHomology F σ ∧ IsSignedContinuation o'' o' f s J' n'.path c ∧ m = c ∘ₗ σ ∧
        ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) (j : f.levels),
          K.AppendsCrossing ⟨η, hη⟩ e x.1.1 y.1.1 →
            F (Finsupp.single (x, j) 1) = Finsupp.single (y, j) (ε x.1 : ℤ) := by
  obtain ⟨hη, e, o'', -, ε, σ, c, -, -, -, -, hσ, hc, rfl⟩ := h
  exact ⟨hη, e, o'', ε, _, σ, c, hσ, hc, rfl, fun x y j hxy =>
    levelMap_signedPointCoefficient_single _ _ _ x y (fun y' => ⟨fun hy' =>
      Subtype.ext (Subtype.ext (StabilisationTests.appendsCrossing_unique K hy' hxy)),
      fun h => h ▸ hxy⟩) j⟩

end Stabilisation

/-- An edge has with a map its negative, of whatever kind it is. -/
theorem isSignedEdgeMap_neg {n n' : FloerVertex X f s} (μ : ElementaryMove n n')
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    {m : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s)}
    (h : IsSignedEdgeMap μ o o' m) : IsSignedEdgeMap μ o o' (-m) := by
  cases μ with
  | tautological _ _ φ hφ t =>
    obtain ⟨h, F, ε, ht, hF, hc, hm⟩ := h
    exact ⟨h, F, fun x => -ε x, ht, hF,
      OrientationTransportSanity.carriesOrientation_neg_iff.2 hc, isInducedBySignedRelation_neg hm⟩
  | continuation J hP => exact isSignedContinuation_neg h
  | deformation _ _ j => exact isSignedDeformation_neg h
  | upper _ _ σ => exact SignedTriangleMapSanity.isSignedUpperMap_neg h
  | lower _ _ σ => exact SignedTriangleMapSanity.isSignedLowerMap_neg h
  | stabilisation _ _ K hs hgen η J' hst hl => exact isSignedStabilisation_neg h
  | destabilisation _ _ K hs hgen η J' hst hl =>
    obtain ⟨e, he, rfl⟩ := h
    refine ⟨e.trans (LinearEquiv.neg _), ?_, ?_⟩
    · exact isSignedStabilisation_neg he
    · exact LinearMap.ext fun v => (map_neg e.symm v).symm

section SphereEdge

open FloerTheory FloerAnalysis.StabilisationExample

/-- On the sphere every system of the torus is carried from every one of the point, with either
sign. -/
theorem carriesOrientation_sphere (o : base.Orientations) (o' : stabilisedBase.Orientations)
    (U : Set base.SymProduct) (F : base.SymProduct → stabilisedBase.SymProduct) (u : ℤˣ) :
    CarriesOrientation U F (fun _ _ => complexStructure base.SymProduct)
      (fun _ => complexStructure stabilisedBase.SymProduct) o o' fun _ => u := by
  have : Subsingleton (SymmetricProductSpace base.Surface (base.genus + 1 - 1)) :=
    SphereDiagram.subsingleton_symmetricProduct base.Surface
  have hI : ∀ (t : ℝ) (y : SymmetricProductSpace AngleTorus 1) (v : Fin 1 → ℂ),
      (show Fin 1 → ℂ from complexStructurePath (SymmetricProductSpace AngleTorus 1) t y v) =
        Complex.I • v := fun _ _ _ => rfl
  let : ChartedSpace (Fin 0 → ℂ) base.SymProduct :=
    (inferInstance : ChartedSpace (Fin (base.genus + 1 - 1) → ℂ) base.SymProduct)
  have : IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ base.SymProduct :=
    (inferInstance : IsManifold 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ) ∞ base.SymProduct)
  let : ChartedSpace (Fin 1 → ℂ) stabilisedBase.SymProduct :=
    (inferInstance : ChartedSpace (Fin (stabilisedBase.genus + 1 - 1) → ℂ)
      stabilisedBase.SymProduct)
  have : IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ stabilisedBase.SymProduct :=
    (inferInstance : IsManifold 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ) ∞
      stabilisedBase.SymProduct)
  have : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω stabilisedBase.SymProduct :=
    (inferInstance : IsManifold 𝓘(ℂ, Fin (stabilisedBase.genus + 1 - 1) → ℂ) ω
      stabilisedBase.SymProduct)
  exact carriesOrientation_crossing (X₀ := base.SymProduct)
    (X := stabilisedBase.SymProduct) o o' _ _
    StabilisationExample.isNearlySymmetric_baseInterp StabilisedVertex.isNearlySymmetricPathFor
    ComplexStructurePath.isAlmostComplexPath_smul_I hI _

/-- Example: the stabilisation edge of the sphere from genus zero to genus one has, for every pair
of systems at its ends and either sign `u`, a map of a stabilisation that is not zero, induced by
the matching of the tuple with the crossing times `u`. -/
theorem exists_isSignedStabilisation_sphereVertex (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n n' : FloerVertex baseSphere f s) (μ : ElementaryMove n n')
      (K : StabilisationDatum n.diagram n.path) (η : Set.Ioo (0 : ℝ) (1 / 4))
      (J' : n'.diagram.StructurePath) (h : K.ConnectedSum η ≃ₜ n'.diagram.Surface),
      n.diagram.genus = 0 ∧ n'.diagram.genus = 1 ∧ Nonempty n.diagram.Orientations ∧
      Nonempty n'.diagram.Orientations ∧
      ∀ (o : n.diagram.Orientations) (o' : n'.diagram.Orientations) (u : ℤˣ),
        ∃ m, IsInducedBySignedRelation (K.AppendsCrossing η h) (fun _ _ => u) o o' f n.path n'.path
            (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) m ∧
          IsSignedStabilisation K η J' o o' m ∧ IsSignedEdgeMap μ o o' m ∧ m ≠ 0 := by
  have hS : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex baseSphere f s := sphereVertex f s
  let n' : FloerVertex baseSphere f s := StabilisedVertexValues.vertex f s
  have hadm : base.IsAdmissibleFor Flavour.minus s :=
    SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ s
  have hst := (SystemSanity.isLongNeck_example s).1
  refine ⟨n, n', .stabilisation n n' StabilisationTests.datum hadm
      (StabilisationTests.isGeneralPosition_datum s) (1 / 8) StabilisedVertex.path hst
      (SystemSanity.isLongNeck_example s).2,
    StabilisationTests.datum, StabilisationTests.eighth, StabilisedVertex.path,
    Homeomorph.refl AngleTorus, rfl, rfl, n.diagram.nonempty_orientations,
    n'.diagram.nonempty_orientations, fun o o' u => ?_⟩
  have hone := StabilisedVertex.subsingleton_spinGenerators s
  have hpoint := SphereDiagram.subsingleton_symmetricProduct base.Surface
  obtain ⟨⟨x₀⟩, ⟨y₀⟩⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  have happ : ∀ (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s),
      StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
        (Homeomorph.refl AngleTorus) x.1.1 y.1.1 := fun x y => by
    rw [StabilisedVertex.coe_generator]
    exact StabilisationTests.appendsCrossing_sphere _ _
  obtain ⟨e, he⟩ := exists_equiv_isInducedBySignedRelation (X := baseSphere)
    (J := basePath) (J' := StabilisedVertex.path)
    (R := StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
      (Homeomorph.refl AngleTorus)) f
    ⟨fun _ : base.spinGenerators s => y₀, fun _ => x₀,
      fun _ => Subtype.ext (Subtype.ext (hpoint.elim _ _)), fun _ => hone.elim _ _⟩
    (fun x y => ⟨fun _ => hone.elim _ _, fun _ => happ x y⟩) o o'
    (fun _ _ n => ScalarMaps.count_eq_zero (S := base.Surface) _ _ _ _ _ _ _ n)
    fun x y n => count_stabilised_eq_zero x y _ n
  have hne : e.toLinearMap ≠ 0 := fun h0 => by
    obtain ⟨e', -, hk⟩ :=
      FurtherNotions.SphereStabilisation.exists_equiv_isSignedStabilisationMap_iff f s o o'
    have h1 : e'.toLinearMap = 0 := LinearMap.ext fun v => by
      have hv : v = 0 := e.injective ((LinearMap.congr_fun h0 v).trans (map_zero e).symm)
      exact (congrArg e' hv).trans (map_zero e')
    exact absurd (hk 0 (by rw [h1, smul_zero])) zero_ne_one
  have hid : IsSignedContinuation (D := stabilisedBase) o' o' f s StabilisedVertex.path
      StabilisedVertex.path LinearMap.id := by
    simpa using FurtherNotions.SignedEdges.isSignedContinuation_smul_id
      StabilisedVertex.mem_genericPaths o' f s 1
  have key : ∀ (u : ℤˣ) m, IsInducedBySignedRelation (StabilisationTests.datum.AppendsCrossing
      StabilisationTests.eighth (Homeomorph.refl AngleTorus)) (fun _ _ => u) o o' f basePath
      StabilisedVertex.path (base.spinGenerators s) (stabilisedBase.spinGenerators s) m →
      IsSignedStabilisation (n := n) (n' := n') StabilisationTests.datum
        (StabilisationTests.eighth : ℝ) StabilisedVertex.path o o' m := fun u m hm =>
    ⟨StabilisationTests.eighth.2, Homeomorph.refl AngleTorus, o',
      fun _ => StabilisedVertex.crossing, fun _ => u, m, LinearMap.id, hst,
      StabilisationTests.isPlacedBy_example,
      fun x _ => StabilisationTests.appendsCrossing_sphere StabilisationTests.eighth x,
      carriesOrientation_sphere o o' _ _ u, hm, hid, (LinearMap.id_comp m).symm⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨_, he, key 1 _ he, key 1 _ he, hne⟩
  · have := isInducedBySignedRelation_neg he
    exact ⟨_, this, key (-1) _ this, key (-1) _ this, neg_ne_zero.2 hne⟩

/-- Example: the stabilisation from genus zero to genus one of the sphere has a map of a
stabilisation that is not zero. -/
theorem exists_isSignedStabilisation_ne_zero (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n n' : FloerVertex baseSphere f s) (K : StabilisationDatum n.diagram n.path) (η : ℝ)
      (J' : n'.diagram.StructurePath) (o : n.diagram.Orientations) (o' : n'.diagram.Orientations)
      (m : _), IsSignedStabilisation K η J' o o' m ∧ m ≠ 0 ∧ n.diagram.genus = 0 ∧
        n'.diagram.genus = 1 := by
  obtain ⟨n, n', μ, K, η, J', h, hg, hg', ⟨o⟩, ⟨o'⟩, hm⟩ :=
    exists_isSignedStabilisation_sphereVertex f s
  obtain ⟨m, -, hst, -, hne⟩ := hm o o' 1
  exact ⟨n, n', K, η, J', o, o', m, hst, hne, hg, hg'⟩

/-- Example of an edge that changes the genus: the stabilisation edge of the sphere has a map with
signs that is not zero, and its negative is one too. -/
theorem exists_isSignedEdgeMap_stabilisation (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n n' : FloerVertex baseSphere f s) (μ : ElementaryMove n n') (o : n.diagram.Orientations)
      (o' : n'.diagram.Orientations) (m : _), IsSignedEdgeMap μ o o' m ∧ m ≠ 0 ∧
        IsSignedEdgeMap μ o o' (-m) ∧ n.diagram.genus = 0 ∧ n'.diagram.genus = 1 := by
  obtain ⟨n, n', μ, K, η, J', h, hg, hg', ⟨o⟩, ⟨o'⟩, hm⟩ :=
    exists_isSignedStabilisation_sphereVertex f s
  obtain ⟨m, -, -, hedge, hne⟩ := hm o o' 1
  exact ⟨n, n', μ, o, o', m, hedge, hne, isSignedEdgeMap_neg μ hedge, hg, hg'⟩

end SphereEdge

section Handleslide

open StabilisationExample (baseSphere base)

/-- With no circles the identity is a map modulo two of every change of the upper or of the lower
circles from a vertex to itself. -/
theorem isMap_id_of_genus_eq_zero (n : FloerVertex X f s) (h : n.diagram.genus = 0) :
    (∀ σ, (ElementaryMove.upper n n σ).IsMap LinearMap.id) ∧
      ∀ σ, (ElementaryMove.lower n n σ).IsMap LinearMap.id := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  have hs : ∀ (e : n.diagram.Surface → n.diagram.Surface) (x y : n.diagram.SymProduct),
      x = y ∧ Carries e x y := by
    suffices ∀ d, d = 0 → ∀ (e : n.diagram.Surface → n.diagram.Surface)
        (x y : SymmetricProductSpace n.diagram.Surface d), x = y ∧ Carries e x y from this _ hd
    rintro _ rfl e x y
    exact ⟨Subsingleton.elim _ _, fun k => k.elim0, .refl _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  have : Subsingleton (n.diagram.spinGenerators s) :=
    ⟨fun x y => Subtype.ext (Subtype.ext (hs id _ _).1)⟩
  have key : ∀ e : n.diagram.Surface → n.diagram.Surface, InducesOnHomology (levelMap
      (pointCoefficient fun x y : n.diagram.spinGenerators s => Carries e x.1.1 y.1.1) f.levels)
      (LinearMap.id : n.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup) := fun e => by
    rw [GenusZeroTriangles.levelMap_eq_id f.levels fun x y k => by
      simp [pointCoefficient, (hs e _ _).2]]
    exact InducesOnHomology.id
  exact ⟨fun σ => (FloerTheory.TriangleStepTests.isMap_upper_iff σ h _).2 (key _),
    fun σ => (FloerTheory.TriangleStepTests.isMap_lower_iff σ h _).2 (key _)⟩

/-- Values: the edge of a change of the upper circles with no circles between two copies of the
vertex of genus zero of the sphere is given modulo two by the identity, and over the integers by
the identity and its negative alone. -/
theorem exists_upperEdge_sphere (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n : FloerVertex baseSphere .hat s)
      (σ : UpperTriangleStep .hat s n.diagram n.path n.diagram n.path) (o : n.diagram.Orientations),
      n.diagram = base ∧ (ElementaryMove.upper n n σ).IsMap LinearMap.id ∧
      ∀ m, IsSignedEdgeMap (ElementaryMove.upper n n σ) o o m ↔
        m = LinearMap.id ∨ m = -LinearMap.id := by
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero base rfl
  obtain ⟨σ, o, h, -⟩ := NoCircles.exists_isSignedUpperMap_iff s J
  let n : FloerVertex baseSphere .hat s :=
    ⟨base, J, rfl, SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ s, hJ⟩
  exact ⟨n, σ, o, rfl, (isMap_id_of_genus_eq_zero n rfl).1 σ, h⟩

/-- Values: the same for a change of the lower circles. -/
theorem exists_lowerEdge_sphere (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n : FloerVertex baseSphere .hat s)
      (σ : LowerTriangleStep .hat s n.diagram n.path n.diagram n.path) (o : n.diagram.Orientations),
      n.diagram = base ∧ (ElementaryMove.lower n n σ).IsMap LinearMap.id ∧
      ∀ m, IsSignedEdgeMap (ElementaryMove.lower n n σ) o o m ↔
        m = LinearMap.id ∨ m = -LinearMap.id := by
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero base rfl
  obtain ⟨σ, o, h, -⟩ := NoCircles.exists_isSignedLowerMap_iff s J
  let n : FloerVertex baseSphere .hat s :=
    ⟨base, J, rfl, SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ s, hJ⟩
  exact ⟨n, σ, o, rfl, (isMap_id_of_genus_eq_zero n rfl).2 σ, h⟩

end Handleslide

section Finger

open CliffordFinger FingerVertex FloerTheory.CliffordMoves StabilisationExample

/-- Example of genus one: the edge from the longitude of the torus of the three-sphere to its
finger has for all systems of orientations a map that is bijective and not zero. -/
theorem exists_upperEdge_finger (s : (sphereAt point).SpinClass) :
    ∃ σ, ∀ o o', ∃ m, IsSignedEdgeMap (ElementaryMove.upper (standardVertex point_away .hat s)
      (longitudeVertex .hat s) σ) o o' m ∧ Function.Bijective m ∧ m ≠ 0 := by
  obtain ⟨σ, -, h⟩ := exists_isSignedUpperMap_finger s
  exact ⟨{ σ with }, h⟩

/-- Example of genus one: the edge from the meridian to its finger has such a map too. -/
theorem exists_lowerEdge_finger (s : (sphereAt (swap point)).SpinClass) :
    ∃ σ, ∀ o o', ∃ m, IsSignedEdgeMap (ElementaryMove.lower (standardVertex swap_point_away .hat s)
      (meridianVertex .hat s) σ) o o' m ∧ Function.Bijective m ∧ m ≠ 0 := by
  obtain ⟨σ, -, h⟩ := exists_isSignedLowerMap_finger s
  exact ⟨{ σ with }, h⟩

end Finger

section Value

/-- Value in every genus: the tautological edge of the identity from a vertex to itself has, for
every system of orientations, the identity and its negative as maps over the integers. -/
theorem isSignedEdgeMap_tautological_self (n : FloerVertex X f s) (d : BasedDiffeomorphism X X)
    (hd : ∀ x, d.toDiffeomorph x = x) (hφ : d.IsIsotopicToId) (t : n.IsImage d n)
    (o : n.diagram.Orientations) (u : ℤˣ) :
    IsSignedEdgeMap (ElementaryMove.tautological n n d hφ t) o o ((u : ℤ) • LinearMap.id) := by
  obtain rfl : d = BasedDiffeomorphism.refl X := BasedDiffeomorphism.ext hd
  have hc := OrientationTransportSanity.carriesOrientation_refl o n.mem_generic.1
    n.mem_generic.1.1
  refine ⟨Homeomorph.refl _, id, fun _ => u, DiagramImageSanity.isTransport_id n.diagram n.path,
    fun x => (DiagramImageSanity.carries_id_iff x x).2 rfl, ?_, ?_⟩
  · rcases Int.units_eq_one_or u with rfl | rfl
    exacts [hc, OrientationTransportSanity.carriesOrientation_neg_iff.2 hc]
  · rw [show (Carries (Homeomorph.refl n.diagram.Surface) :
        n.diagram.SymProduct → n.diagram.SymProduct → Prop) = fun x y => x = y from
      funext fun x => funext fun y =>
        propext ((DiagramImageSanity.carries_id_iff x y).trans eq_comm)]
    exact (isInducedBySignedRelation_eq_iff u _).2 rfl

end Value

section Sphere

/-- With no circles a system is carried to itself by the identity, with any signs. -/
theorem carriesOrientation_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (a b : Fin 0 → Set S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)} (hJ : J ∈ 𝒥)
    (ε : ↥(torus a ∩ torus b) → ℤˣ) : CarriesOrientation univ id (fun _ => J) J o o ε :=
  OrientationTransportSanity.carriesOrientation_point o o _ _ hJ hJ ε

open DeformationSanity (sphere0)


/-- Value: on the diagram of genus zero of the sphere the maps of a change from a path to itself
are the identity and its negative. -/
theorem isSignedContinuation_sphere_iff (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier)
    (o : SphereDiagram.analyticDiagram.Orientations)
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (m : SphereDiagram.analyticDiagram.integralHomology o J f
        (SphereDiagram.analyticDiagram.spinGenerators s) →ₗ[ℤ[X]]
      SphereDiagram.analyticDiagram.integralHomology o J f
        (SphereDiagram.analyticDiagram.spinGenerators s)) :
    IsSignedContinuation (X := sphere0) o o f s J J m ↔
      ∃ u : ℤˣ, m = (u : ℤ) • LinearMap.id := by
  have hsub : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    DeformationSanity.subsingleton_sphere
  have hgen : Subsingleton (SphereDiagram.analyticDiagram.spinGenerators s) :=
    ⟨fun p q => Subtype.ext (Subtype.ext (hsub.elim _ _))⟩
  have hJ := PointOrientation.isNearlySymmetricPathFor_zeroDim
    (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl SymmetricProductSpace.mk
    SphereDiagram.analyticDiagram.nearDiagonal SphereDiagram.analyticDiagram.metric J
  have hval : ∀ (T : ℝ) K (ε : SphereDiagram.analyticDiagram.Generator → ℤˣ) (u : ℤˣ),
      (∀ y, ε y = u) →
      levelMap (fun x y : SphereDiagram.analyticDiagram.spinGenerators s => fun n : ℤ =>
        (ε y.1 : ℤ) * signedStripCount SphereDiagram.analyticDiagram.basepoint o J K T x.1 y.1 n)
        f.levels = (u : ℤ) • LinearMap.id := fun T K ε u hu =>
    ScalarMaps.levelMap_eq_smul _ _ fun x y n => by
      rw [hu]
      erw [OrientationTransportSanity.signedStripCount_point
        (S := SphereDiagram.analyticDiagram.Surface) _ _ _ o hJ K T x.1 y.1 n]
      split_ifs <;> simp
  constructor
  · rintro ⟨T, K, ε, -, -, -, hm⟩
    rcases isEmpty_or_nonempty (SphereDiagram.analyticDiagram.spinGenerators s) with he | ⟨⟨y₀⟩⟩
    · exact ⟨1, LevelMapSanity.inducesOnHomology_unique hm
        ((congrArg (fun g => InducesOnHomology g _) (ScalarMaps.levelMap_eq_smul _
          ((1 : ℤˣ) : ℤ) fun x => (he.false x).elim)).mpr
            (ScalarMaps.inducesOnHomology_smul_id _))⟩
    · have hu : ∀ y : SphereDiagram.analyticDiagram.Generator, ε y = ε y₀.1 := fun y =>
        congrArg ε (Subtype.ext (hsub.elim _ _))
      exact ⟨ε y₀.1, LevelMapSanity.inducesOnHomology_unique
        ((congrArg (fun g => InducesOnHomology g m) (hval T K ε _ hu)).mp hm)
        (ScalarMaps.inducesOnHomology_smul_id _)⟩
  · rintro ⟨u, rfl⟩
    refine ⟨1, fun r _ => J r, fun _ => u,
      (NaturalityContinuationSanity.isStripFamily_const_iff
        SphereDiagram.analyticDiagram.exists_isNearlySymmetric.choose_spec.1).2
          ⟨hJ, fun _ _ => trivial⟩,
      NaturalityContinuationSanity.isRegularStripFamily_point
        (S := SphereDiagram.analyticDiagram.Surface) _ _ _,
      carriesOrientation_zero (S := SphereDiagram.analyticDiagram.Surface) _ _ o hJ _, ?_⟩
    exact (congrArg (fun g => InducesOnHomology g _) (hval _ _ _ u fun _ => rfl)).mpr
      (ScalarMaps.inducesOnHomology_smul_id _)

/-- Values: on the diagram of genus zero of the sphere the maps of a change of the data from the
diagram to itself are the identity and its negative. -/
theorem isSignedDeformation_sphere_iff (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier)
    (o : SphereDiagram.analyticDiagram.Orientations)
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (m : SphereDiagram.analyticDiagram.integralHomology o J f
        (SphereDiagram.analyticDiagram.spinGenerators s) →ₗ[ℤ[X]]
      SphereDiagram.analyticDiagram.integralHomology o J f
        (SphereDiagram.analyticDiagram.spinGenerators s)) :
    IsSignedDeformation (X := sphere0) o o f s J J m ↔ ∃ u : ℤˣ, m = (u : ℤ) • LinearMap.id := by
  have hsub : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    DeformationSanity.subsingleton_sphere
  have hgen : Subsingleton (SphereDiagram.analyticDiagram.spinGenerators s) :=
    ⟨fun p q => Subtype.ext (Subtype.ext (hsub.elim _ _))⟩
  have hJ := PointOrientation.isNearlySymmetricPathFor_zeroDim
    (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl SymmetricProductSpace.mk
    SphereDiagram.analyticDiagram.nearDiagonal SphereDiagram.analyticDiagram.metric J
  have hval : ∀ (T : ℝ) K
      (F' : SphereDiagram.analyticDiagram.SymProduct → SphereDiagram.analyticDiagram.SymProduct)
      (ε : SphereDiagram.analyticDiagram.Generator → ℤˣ) (u : ℤˣ), (∀ y, ε y = u) →
      levelMap (fun x y : SphereDiagram.analyticDiagram.spinGenerators s => fun n : ℤ =>
        ∑ᶠ x' ∈ {x' : SphereDiagram.analyticDiagram.Generator | F' x'.1 = y.1.1},
          (ε x' : ℤ) * signedStripCount SphereDiagram.analyticDiagram.basepoint o J K T x.1 x' n)
        f.levels = (u : ℤ) • LinearMap.id := fun T K F' ε u hu =>
    ScalarMaps.levelMap_eq_smul _ _ fun x y n => by
      refine (finsum_eq_single _ (y.1 : SphereDiagram.analyticDiagram.Generator) fun x' hx' =>
        absurd (Subtype.ext (hsub.elim _ _)) hx').trans ?_
      refine (finsum_eq_if).trans ?_
      rw [if_pos (show (y.1 : SphereDiagram.analyticDiagram.Generator) ∈
        {x' : SphereDiagram.analyticDiagram.Generator | F' x'.1 = y.1.1} from hsub.elim _ _), hu]
      erw [OrientationTransportSanity.signedStripCount_point
        (S := SphereDiagram.analyticDiagram.Surface) _ _ _ o hJ K T x.1 y.1 n]
      split_ifs <;> simp
  constructor
  · rintro ⟨T, E, F, F', K, ε, -, -, hm⟩
    rcases isEmpty_or_nonempty (SphereDiagram.analyticDiagram.spinGenerators s) with he | ⟨⟨y₀⟩⟩
    · exact ⟨1, LevelMapSanity.inducesOnHomology_unique hm
        ((congrArg (fun g => InducesOnHomology g _) (ScalarMaps.levelMap_eq_smul _
          ((1 : ℤˣ) : ℤ) fun x => (he.false x).elim)).mpr
            (ScalarMaps.inducesOnHomology_smul_id _))⟩
    · have hu : ∀ y : SphereDiagram.analyticDiagram.Generator, ε y = ε y₀.1 := fun y =>
        congrArg ε (Subtype.ext (hsub.elim _ _))
      exact ⟨ε y₀.1, LevelMapSanity.inducesOnHomology_unique
        ((congrArg (fun g => InducesOnHomology g m) (hval T K F' ε _ hu)).mp hm)
        (ScalarMaps.inducesOnHomology_smul_id _)⟩
  · rintro ⟨u, rfl⟩
    refine ⟨0, _, _, id, _, fun _ => u, DeformationSanity.isGenericDeformation_sphere J,
      carriesOrientation_zero (S := SphereDiagram.analyticDiagram.Surface) _ _ o hJ _, ?_⟩
    exact (congrArg (fun g => InducesOnHomology g _) (hval _ _ _ _ u fun _ => rfl)).mpr
      (ScalarMaps.inducesOnHomology_smul_id _)

/-- Non-example: between two diagrams of the sphere with different basepoints no map is the map
of a change of the data. -/
theorem exists_not_isSignedDeformation
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ D D' : AnalyticDiagram (BasedThreeManifold.sphere3 w).orientation, D.genus = 1 ∧
      ∀ f s o o' J J' m,
        ¬ IsSignedDeformation (X := BasedThreeManifold.sphere3 w) (D := D) (D' := D') o o' f s J J'
          m := by
  obtain ⟨D, D', hg, h⟩ := DeformationSanity.exists_not_joined_sphere w
  refine ⟨D, D', hg, fun f s o o' J J' m hm => h J J' ?_⟩
  obtain ⟨T, E, F, F', K, ε, hK, -⟩ := hm
  exact ⟨T, E, F, F', K, hK⟩

/-- Value: on the hat group of a generator of the sphere the multiples of the identity differ, so
the identity, its negative and zero are three maps. -/
theorem smul_id_injective_sphere (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier)
    (o : SphereDiagram.analyticDiagram.Orientations)
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (x₀ : SphereDiagram.analyticDiagram.spinGenerators s) {k l : ℤ}
    (h : (k • LinearMap.id : SphereDiagram.analyticDiagram.integralHomology o J Flavour.hat
        (SphereDiagram.analyticDiagram.spinGenerators s) →ₗ[ℤ[X]]
      SphereDiagram.analyticDiagram.integralHomology o J Flavour.hat
        (SphereDiagram.analyticDiagram.spinGenerators s)) = l • LinearMap.id) : k = l := by
  have hsub : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    DeformationSanity.subsingleton_sphere
  let G := SphereDiagram.analyticDiagram.spinGenerators s
  have hd : levelDifferential (fun x y : G =>
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
        (range ∘ SphereDiagram.analyticDiagram.lower) (range ∘ SphereDiagram.analyticDiagram.upper)
        SphereDiagram.analyticDiagram.basepoint J
        (x.1 : SphereDiagram.analyticDiagram.SymProduct) y.1.1
        (fun φ O => CoherentOrientation.diskSign o (x := x.1) (y := y.1) J φ O))
      Flavour.hat.levels = 0 := by
    refine Finsupp.lhom_ext fun p r => ?_
    rw [levelDifferential, Finsupp.linearCombination_single]
    have hc : ∀ (x y : G) (n : ℤ),
        AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
          (range ∘ SphereDiagram.analyticDiagram.lower)
          (range ∘ SphereDiagram.analyticDiagram.upper) SphereDiagram.analyticDiagram.basepoint J
          (x.1 : SphereDiagram.analyticDiagram.SymProduct) y.1.1
          (fun φ O => CoherentOrientation.diskSign o (x := x.1) (y := y.1) J φ O) n = 0 :=
      fun x y n => by
        exact ScalarMaps.count_eq_zero (S := SphereDiagram.analyticDiagram.Surface) _ _ _ _ _ _ _ n
    exact (congrArg (r • ·) (finsum_eq_zero_of_forall_eq_zero fun p' =>
      Finsupp.single_eq_zero.2 (hc _ _ _))).trans (smul_zero r)
  exact ScalarMaps.smul_id_injective (G := G) hd (x₀, ⟨0, rfl⟩) h

/-- Example: the edge of a change of path from a path to itself at a vertex of genus zero has the
identity as a map with signs. -/
theorem exists_isSignedEdgeMap_id (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier) :
    ∃ (n : FloerVertex sphere0 f s) (μ : ElementaryMove n n) (o : n.diagram.Orientations),
      n.diagram.genus = 0 ∧ IsSignedEdgeMap μ o o LinearMap.id := by
  obtain ⟨J, hJ⟩ := VertexSanity.nonempty_genericPaths_sphereDiagram
  obtain ⟨o⟩ : Nonempty SphereDiagram.analyticDiagram.Orientations :=
    PointOrientation.nonempty_coherentOrientation_zeroDim
      (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _
  let n : FloerVertex sphere0 f s := ⟨SphereDiagram.analyticDiagram, J, rfl,
    InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
      VertexSanity.periodicDomain_eq_zero_sphereDiagram f, hJ⟩
  refine ⟨n, ElementaryMove.continuation n J hJ, o, rfl, ?_⟩
  exact (isSignedContinuation_sphere_iff f s o J _).2 ⟨1, (one_smul ℤ _).symm⟩

/-- Non-example: on the hat group of a generator of the sphere twice the identity is no map of
that edge. -/
theorem exists_not_isSignedEdgeMap_two_smul
    (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier)
    (x₀ : SphereDiagram.analyticDiagram.spinGenerators s) :
    ∃ (n : FloerVertex sphere0 Flavour.hat s) (μ : ElementaryMove n n) (o : n.diagram.Orientations),
      n.diagram.genus = 0 ∧ ¬ IsSignedEdgeMap μ o o ((2 : ℤ) • LinearMap.id) := by
  obtain ⟨J, hJ⟩ := VertexSanity.nonempty_genericPaths_sphereDiagram
  obtain ⟨o⟩ : Nonempty SphereDiagram.analyticDiagram.Orientations :=
    PointOrientation.nonempty_coherentOrientation_zeroDim
      (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _
  let n : FloerVertex sphere0 Flavour.hat s := ⟨SphereDiagram.analyticDiagram, J, rfl,
    InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
      VertexSanity.periodicDomain_eq_zero_sphereDiagram Flavour.hat, hJ⟩
  refine ⟨n, ElementaryMove.continuation n J hJ, o, rfl, fun h => ?_⟩
  obtain ⟨u, hu⟩ := (isSignedContinuation_sphere_iff Flavour.hat s o J _).1 h
  have h2 := smul_id_injective_sphere s o J x₀ hu
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp at h2

/-- Non-example with a generator given: on the sphere, in the structure of the frame, twice the
identity is no map of the edge of genus zero on the hat group. -/
theorem exists_not_isSignedEdgeMap_two_smul_frame :
    ∃ (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier) (n : FloerVertex sphere0 Flavour.hat s)
      (μ : ElementaryMove n n) (o : n.diagram.Orientations),
      ¬ IsSignedEdgeMap μ o o ((2 : ℤ) • LinearMap.id) := by
  obtain ⟨x₀, hx₀⟩ := SphereDiagram.spinGenerators_nonempty
  obtain ⟨n, μ, o, -, hn⟩ := exists_not_isSignedEdgeMap_two_smul _ ⟨x₀, hx₀⟩
  exact ⟨_, n, μ, o, hn⟩

end Sphere

section Clifford

open AnalyticDiagramSanity TorusSphereMaps Metric
open BasedThreeManifold (sphere3)
open HeegaardFloer (AngleTorus)

variable {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The count of the constant strip of the standard diagram of genus one, with a sign `u` at the
crossing. -/
theorem levelMap_clifford (hι : IsCliffordEmbedding ι) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere3 w).carrier)
    (o : (cliffordDiagram hι).Orientations) (u : ℤˣ) (T : ℝ) :
    levelMap (fun x y : (cliffordDiagram hι).spinGenerators s => fun n : ℤ =>
      (u : ℤ) * signedStripCount (cliffordDiagram hι).basepoint o (complexStructurePath _)
        (fun r _ => complexStructurePath _ r) T x.1 y.1 n) f.levels = (u : ℤ) • LinearMap.id := by
  obtain ⟨hu⟩ := nonempty_unique_generator hι
  have hsub : Subsingleton ((cliffordDiagram hι).spinGenerators s) :=
    ⟨fun p q => Subtype.ext ((hu.uniq p.1).trans (hu.uniq q.1).symm)⟩
  have hJ : complexStructurePath (cliffordDiagram hι).SymProduct ∈
      nearlySymmetricFor (cliffordDiagram hι).nearDiagonal (cliffordDiagram hι).metric :=
    (VertexSanity.complexStructurePath_mem_genericPaths_clifford hι).1
  refine ScalarMaps.levelMap_eq_smul _ _ fun x y n => ?_
  suffices ∀ (a b : Fin 1 → Set AngleTorus)
      (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)))
      (o : CoherentOrientation 𝒥 (torus a) (torus b)) (p q : ↥(torus a ∩ torus b)),
      a = TorusModel.meridian (Circle.exp Real.pi) → b = TorusModel.longitude (Circle.exp Real.pi) →
      complexStructurePath (SymmetricProductSpace AngleTorus 1) ∈ 𝒥 →
      signedStripCount (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2)))) o (complexStructurePath _)
        (fun r _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) r) T p q n =
        if n = 0 then 1 else 0 by
    refine (congrArg ((u : ℤ) * ·)
      (this _ _ _ o x.1 y.1 range_lowerCircle range_upperCircle hJ)).trans ?_
    split_ifs <;> simp
  rintro a b 𝒥 o p q rfl rfl hJ'
  exact OrientationTransportSanity.signedStripCount_torus o hJ' T p q n

/-- Value of genus one: on the standard diagram of the sphere the change from the complex structure
to itself has the identity and its negative as maps. -/
theorem isSignedContinuation_clifford (hι : IsCliffordEmbedding ι) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere3 w).carrier)
    (o : (cliffordDiagram hι).Orientations) (u : ℤˣ) :
    IsSignedContinuation (X := sphere3 w) o o f s (complexStructurePath _) (complexStructurePath _)
      ((u : ℤ) • LinearMap.id) := by
  have h1 : IsSignedContinuation (X := sphere3 w) o o f s (complexStructurePath _)
      (complexStructurePath _) (((1 : ℤˣ) : ℤ) • LinearMap.id) := by
    refine ⟨0, fun r _ => complexStructurePath _ r, fun _ => 1,
      (NaturalityContinuationSanity.isStripFamily_const_iff
        (cliffordDiagram hι).exists_isNearlySymmetric.choose_spec.1).2
          ⟨(VertexSanity.complexStructurePath_mem_genericPaths_clifford hι).1, fun _ _ => trivial⟩,
      ?_, OrientationTransportSanity.carriesOrientation_refl o
        (VertexSanity.complexStructurePath_mem_genericPaths_clifford hι).1
        ComplexStructurePath.isAlmostComplexPath_smul_I,
      (congrArg (fun g => InducesOnHomology g _) (levelMap_clifford hι f s o 1 0)).mpr
        (ScalarMaps.inducesOnHomology_smul_id _)⟩
    show IsRegularStripFamily (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
      (fun r _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) r)
    rw [range_lowerCircle, range_upperCircle]
    exact DeformationSanity.isRegularStripFamily_crossingPi
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact h1
  · simpa using isSignedContinuation_neg h1

/-- Example of genus one: the constant deformation of the standard diagram gives the identity. -/
theorem isSignedDeformation_clifford (hι : IsCliffordEmbedding ι) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere3 w).carrier)
    (o : (cliffordDiagram hι).Orientations) :
    IsSignedDeformation (X := sphere3 w) o o f s (complexStructurePath _) (complexStructurePath _)
      LinearMap.id := by
  refine ⟨0, _, _, id, _, fun _ => 1, DeformationSanity.isGenericDeformation_clifford w hι,
    OrientationTransportSanity.carriesOrientation_refl o
      (VertexSanity.complexStructurePath_mem_genericPaths_clifford hι).1
      ComplexStructurePath.isAlmostComplexPath_smul_I, ?_⟩
  refine (congrArg (fun g => InducesOnHomology g LinearMap.id) ?_).mpr
    LevelMapSanity.inducesOnHomology_id
  refine Eq.trans (congrArg (fun c => levelMap c f.levels) ?_)
    ((levelMap_clifford hι f s o 1 0).trans (one_smul ℤ _))
  classical
  funext x y n
  refine (finsum_eq_single _ (y.1 : (cliffordDiagram hι).Generator) fun x' hx' =>
    finsum_eq_if.trans (if_neg fun h => hx' (Subtype.ext h))).trans ?_
  exact finsum_eq_if.trans (if_pos rfl)

end Clifford

section SamePath

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}

/-- Value in every genus: the change from a generic path to itself has the identity and its
negative as maps. -/
theorem isSignedContinuation_self (hJ : J ∈ GenericPaths D) (o : D.Orientations) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (u : ℤˣ) :
    IsSignedContinuation o o f s J J ((u : ℤ) • LinearMap.id) :=
  FurtherNotions.SignedEdges.isSignedContinuation_smul_id hJ o f s u

/-- Value in every genus, for any number of generators: a change of the analytic data that leaves
the diagram and a generic path as they are has the identity and its negative as maps. -/
theorem isSignedDeformation_self (hJ : J ∈ GenericPaths D) (o : D.Orientations) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (u : ℤˣ) :
    IsSignedDeformation o o f s J J ((u : ℤ) • LinearMap.id) :=
  FurtherNotions.SignedEdges.isSignedDeformation_smul_id hJ o f s u

/-- So the edges from a vertex to itself of these two kinds have the identity and its negative as
maps over the integers. -/
theorem isSignedEdgeMap_self {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (n : FloerVertex X f s) (o : n.diagram.Orientations) (u : ℤˣ) :
    IsSignedEdgeMap (ElementaryMove.continuation n n.path n.mem_generic) o o
        ((u : ℤ) • LinearMap.id) ∧
      ∀ h, IsSignedEdgeMap (ElementaryMove.deformation n n h) o o ((u : ℤ) • LinearMap.id) :=
  ⟨isSignedContinuation_self n.mem_generic o f s u,
    fun _ => isSignedDeformation_self n.mem_generic o f s u⟩

end SamePath

section TwoGenerators

open FurtherNotions.SignedEdges
open StatementNotions.SphereCircle (complexPath_mem_genericPaths)

/-- Value with two generators: at a generic path of a diagram of genus one of `S² × S¹`, whose two
generators are joined by two bigons, the maps of the change of path to itself are the identity and
its negative alone, for each system of orientations. -/
theorem exists_isSignedContinuation_iff_of_two (f : Flavour) :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation)
      (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (J : D.StructurePath),
      J ∈ GenericPaths D ∧ Nat.card (D.spinGenerators s) = 2 ∧ ∀ o m,
        IsSignedContinuation o o f s J J m ↔ ∃ u : ℤˣ, m = (u : ℤ) • LinearMap.id := by
  obtain ⟨s, -, h2⟩ := exists_card_spinGenerators_eq_two
  refine ⟨_, _, s, _, complexPath_mem_genericPaths, h2, fun o m => ⟨fun h =>
    exists_eq_units_smul_id
      (isMatching_of_isSignedContinuation isLowDiagram complexPath_mem_genericPaths.1 h), ?_⟩⟩
  rintro ⟨u, rfl⟩
  exact isSignedContinuation_self complexPath_mem_genericPaths o f s u

/-- The same value for the changes of the analytic data from the diagram to itself. -/
theorem exists_isSignedDeformation_iff_of_two (f : Flavour) :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation)
      (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (J : D.StructurePath),
      J ∈ GenericPaths D ∧ Nat.card (D.spinGenerators s) = 2 ∧ ∀ o m,
        IsSignedDeformation o o f s J J m ↔ ∃ u : ℤˣ, m = (u : ℤ) • LinearMap.id := by
  obtain ⟨s, -, h2⟩ := exists_card_spinGenerators_eq_two
  refine ⟨_, _, s, _, complexPath_mem_genericPaths, h2, fun o m => ⟨fun h =>
    exists_eq_units_smul_id
      (isMatching_of_isSignedDeformation isLowDiagram complexPath_mem_genericPaths.1 h), ?_⟩⟩
  rintro ⟨u, rfl⟩
  exact isSignedDeformation_self complexPath_mem_genericPaths o f s u

/-- Non-example with two generators: for a system of orientations for which the two bigons cancel,
the matching of each generator with itself with the signs `ε` induces a map of hat homology that
belongs to no change of path and to no change of the data from the diagram to itself. -/
theorem exists_matching_not_isSignedDeformation :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation)
      (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (J : D.StructurePath) (o : D.Orientations)
      (ε : D.Generator → ℤˣ) (m : D.integralHomology o J .hat (D.spinGenerators s) →ₗ[ℤ[X]]
        D.integralHomology o J .hat (D.spinGenerators s)), J ∈ GenericPaths D ∧
      IsInducedBySignedRelation (· = ·) ε o o .hat J J (D.spinGenerators s) (D.spinGenerators s) m ∧
      ¬ IsSignedContinuation o o .hat s J J m ∧ ¬ IsSignedDeformation o o .hat s J J m := by
  obtain ⟨s, o, ε, m, hm, hne⟩ := exists_matching_ne
  have hJ := complexPath_mem_genericPaths
  exact ⟨_, _, s, _, o, ε, m, hJ, hm,
    fun h => (exists_eq_units_smul_id (isMatching_of_isSignedContinuation isLowDiagram hJ.1 h)).elim
      fun u => hne u,
    fun h => (exists_eq_units_smul_id (isMatching_of_isSignedDeformation isLowDiagram hJ.1 h)).elim
      fun u => hne u⟩

/-- Composition with two generators: on the same diagram the map of a change of path is, up to sign,
the composite of those of two changes through another generic path. -/
theorem exists_isSignedContinuation_comp (f : Flavour) :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation)
      (s : Manifold.VectorFieldClass (𝓡 3) X.carrier),
      (GenericPaths D).Nonempty ∧ Nat.card (D.spinGenerators s) = 2 ∧
      ∀ (J J' J'' : GenericPaths D) (o o' o'' : D.Orientations) m m' m'',
        IsSignedContinuation o o' f s J J' m → IsSignedContinuation o' o'' f s J' J'' m' →
        IsSignedContinuation o o'' f s J J'' m'' → m'' = m' ∘ₗ m ∨ m'' = -(m' ∘ₗ m) := by
  obtain ⟨s, -, h2⟩ := exists_card_spinGenerators_eq_two
  exact ⟨_, _, s, ⟨_, complexPath_mem_genericPaths⟩, h2, fun J J' J'' o o' o'' m m' m'' h h' h'' =>
    eq_comp_or_eq_neg_comp (isMatching_of_isSignedContinuation isLowDiagram J.2.1 h)
      (isMatching_of_isSignedContinuation isLowDiagram J'.2.1 h')
      (isMatching_of_isSignedContinuation isLowDiagram J.2.1 h'')⟩

/-- The same law for changes of the analytic data from the diagram to itself. -/
theorem exists_isSignedDeformation_comp (f : Flavour) :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation)
      (s : Manifold.VectorFieldClass (𝓡 3) X.carrier),
      (GenericPaths D).Nonempty ∧ Nat.card (D.spinGenerators s) = 2 ∧
      ∀ (J J' J'' : GenericPaths D) (o o' o'' : D.Orientations) m m' m'',
        IsSignedDeformation o o' f s J J' m → IsSignedDeformation o' o'' f s J' J'' m' →
        IsSignedDeformation o o'' f s J J'' m'' → m'' = m' ∘ₗ m ∨ m'' = -(m' ∘ₗ m) := by
  obtain ⟨s, -, h2⟩ := exists_card_spinGenerators_eq_two
  exact ⟨_, _, s, ⟨_, complexPath_mem_genericPaths⟩, h2, fun J J' J'' o o' o'' m m' m'' h h' h'' =>
    eq_comp_or_eq_neg_comp (isMatching_of_isSignedDeformation isLowDiagram J.2.1 h)
      (isMatching_of_isSignedDeformation isLowDiagram J'.2.1 h')
      (isMatching_of_isSignedDeformation isLowDiagram J.2.1 h'')⟩

end TwoGenerators

section System

variable {or : ∀ n : FloerVertex X f s, n.diagram.Orientations}
  {Ψ : ∀ n n' : FloerVertex X f s,
    n.diagram.integralHomology (or n) n.path f (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
      n'.diagram.integralHomology (or n') n'.path f (n'.diagram.spinGenerators s)}

/-- In a signed system the comparison of a vertex with itself is the identity. -/
theorem comparison_self (h : IsSignedSystem or Ψ) (n : FloerVertex X f s) (x) : Ψ n n x = x :=
  LinearEquiv.congr_fun (h.1.1 n) x

/-- In a signed system a round trip returns every element. -/
theorem comparison_round_trip (h : IsSignedSystem or Ψ) (n n' : FloerVertex X f s) (x) :
    Ψ n' n (Ψ n n' x) = x :=
  (LinearEquiv.congr_fun (h.1.2 n n' n) x).trans (comparison_self h n x)

/-- What is wrong with the notion: signs at the vertices make of a signed system another one, for
the same orientations. -/
theorem isSignedSystem_resign (h : IsSignedSystem or Ψ) (u : FloerVertex X f s → ℤˣ) :
    IsSignedSystem or fun n n' =>
      if u n = u n' then Ψ n n' else (Ψ n n').trans (LinearEquiv.neg ℤ[X]) := by
  refine ⟨⟨fun n => (if_pos rfl).trans (h.1.1 n), fun a b c => LinearEquiv.ext fun x => ?_⟩,
    fun a b μ => ?_⟩
  · have hx : Ψ b c (Ψ a b x) = Ψ a c x := LinearEquiv.congr_fun (h.1.2 a b c) x
    rcases Int.units_eq_one_or (u a) with ha | ha <;>
      rcases Int.units_eq_one_or (u b) with hb | hb <;>
      rcases Int.units_eq_one_or (u c) with hc | hc <;> simp [ha, hb, hc, hx]
  · have e : ((Ψ a b).trans (LinearEquiv.neg ℤ[X])).toLinearMap = -(Ψ a b).toLinearMap := rfl
    dsimp only
    split_ifs
    · exact h.2 a b μ
    · rw [e, neg_neg]
      exact (h.2 a b μ).symm

/-- In a signed system the comparisons along an edge with a map, and also their negatives, are
maps of the edge with signs. -/
theorem isSignedEdgeMap_comparison (h : IsSignedSystem or Ψ) {n n' : FloerVertex X f s}
    (μ : ElementaryMove n n') (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
    (hm : μ.IsMap m.toLinearMap) :
    IsSignedEdgeMap μ (or n) (or n') (Ψ n n').toLinearMap ∧
      IsSignedEdgeMap μ (or n) (or n') (-(Ψ n n').toLinearMap) := by
  rcases h.2 n n' ⟨μ, m, hm⟩ with h' | h'
  · exact ⟨h', isSignedEdgeMap_neg μ h'⟩
  · exact ⟨by simpa using isSignedEdgeMap_neg μ h', h'⟩

/-- Every element extends to exactly one compatible family: the groups at the vertices are one
group. -/
theorem exists_compatible_family (h : IsSignedSystem or Ψ) (n : FloerVertex X f s)
    (e : n.diagram.integralHomology (or n) n.path f (n.diagram.spinGenerators s)) :
    ∃! v : ∀ a : FloerVertex X f s,
        a.diagram.integralHomology (or a) a.path f (a.diagram.spinGenerators s),
      v n = e ∧ ∀ a b, Ψ a b (v a) = v b := by
  refine ⟨fun a => Ψ n a e, ⟨comparison_self h n e,
    fun a b => LinearEquiv.congr_fun (h.1.2 n a b) e⟩, fun w hw => funext fun a => ?_⟩
  rw [← hw.2 n a, hw.1]

/-- A map of a destabilisation inverts a map of the stabilisation. -/
theorem exists_inverse_of_destabilisation {n n' : FloerVertex X f s}
    {K : StabilisationDatum n.diagram n.path} {η : ℝ} {J' : n'.diagram.StructurePath}
    {h1 h2 h3 h4} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} {m}
    (h : IsSignedEdgeMap (ElementaryMove.destabilisation n n' K h1 h2 η J' h3 h4) o' o m) :
    ∃ e, IsSignedStabilisation K η J' o o' e ∧ (∀ x, m (e x) = x) ∧ ∀ y, e (m y) = y := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨_, he, e.symm_apply_apply, e.apply_symm_apply⟩

open DeformationSanity (sphere0) in
/-- Non-example: on the sphere, in the structure of the frame, comparisons that send the vertex of
genus zero of the hat group to itself by the negated identity form no signed system, for any
orientations; so the negatives of a signed system form none. -/
theorem exists_vertex_not_isSignedSystem_neg :
    ∃ (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier) (n : FloerVertex sphere0 Flavour.hat s),
      ∀ (or : ∀ a : FloerVertex sphere0 Flavour.hat s, a.diagram.Orientations)
        (Ψ : ∀ a b : FloerVertex sphere0 Flavour.hat s,
          a.diagram.integralHomology (or a) a.path Flavour.hat (a.diagram.spinGenerators s)
            ≃ₗ[ℤ[X]]
          b.diagram.integralHomology (or b) b.path Flavour.hat (b.diagram.spinGenerators s)),
        ((Ψ n n).toLinearMap = -LinearMap.id → ¬ IsSignedSystem or Ψ) ∧
          (IsSignedSystem or Ψ →
            ¬ IsSignedSystem or fun a b => (Ψ a b).trans (LinearEquiv.neg ℤ[X])) := by
  obtain ⟨x₀, hx₀⟩ := SphereDiagram.spinGenerators_nonempty
  obtain ⟨J, hJ⟩ := VertexSanity.nonempty_genericPaths_sphereDiagram
  suffices ∀ (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier)
      (x : SphereDiagram.analyticDiagram.spinGenerators s),
      ∃ n : FloerVertex sphere0 Flavour.hat s,
        ∀ (or : ∀ a : FloerVertex sphere0 Flavour.hat s, a.diagram.Orientations)
          (Ψ : ∀ a b : FloerVertex sphere0 Flavour.hat s,
            a.diagram.integralHomology (or a) a.path Flavour.hat (a.diagram.spinGenerators s)
              ≃ₗ[ℤ[X]]
            b.diagram.integralHomology (or b) b.path Flavour.hat (b.diagram.spinGenerators s)),
          ((Ψ n n).toLinearMap = -LinearMap.id → ¬ IsSignedSystem or Ψ) ∧
            (IsSignedSystem or Ψ →
              ¬ IsSignedSystem or fun a b => (Ψ a b).trans (LinearEquiv.neg ℤ[X])) from
    ⟨_, this _ ⟨x₀, hx₀⟩⟩
  intro s x
  let n : FloerVertex sphere0 Flavour.hat s := ⟨SphereDiagram.analyticDiagram, J, rfl,
    InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
      VertexSanity.periodicDomain_eq_zero_sphereDiagram Flavour.hat, hJ⟩
  refine ⟨n, fun or Ψ => ?_⟩
  have key : ∀ Φ, IsSignedSystem or Φ → (Φ n n).toLinearMap ≠ -LinearMap.id := fun Φ hΦ h => by
    rw [hΦ.1.1 n] at h
    have h1 : ((1 : ℤ) • LinearMap.id : _ →ₗ[ℤ[X]] _) = (-1 : ℤ) • LinearMap.id :=
      (one_smul ℤ _).trans (h.trans (neg_one_smul ℤ _).symm)
    exact absurd (smul_id_injective_sphere s (or n) J x h1) (by norm_num)
  refine ⟨fun h hΨ => key Ψ hΨ h, fun hΨ hneg => key _ hneg ?_⟩
  rw [hΨ.1.1 n]
  exact LinearMap.ext fun x => rfl

end System

section Model

/-- Example: between two copies of `ℤ` whose edges have the identity as their map, the signs `u`
at the vertices re-sign the identities to a system, as only the edges are up to sign. -/
theorem model_identities (u : Bool → ℤˣ) :
    IsSignedSystem.model (ι := Bool) (A := fun _ => ℤ) (fun _ _ => Unit)
      (fun _ _ _ m => m = LinearMap.id)
      (fun a b => if u a = u b then LinearEquiv.refl ℤ ℤ else LinearEquiv.neg ℤ) := by
  refine ⟨⟨fun a => if_pos rfl, fun a b c => LinearEquiv.ext fun x => ?_⟩, fun a b μ => ?_⟩
  · rcases Int.units_eq_one_or (u a) with ha | ha <;>
      rcases Int.units_eq_one_or (u b) with hb | hb <;>
      rcases Int.units_eq_one_or (u c) with hc | hc <;> simp [ha, hb, hc]
  · show _ = _ ∨ _ = _
    dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (LinearMap.ext fun h => by simp)

/-- Non-example: the negatives of the identities at every pair are transitive only up to sign and
are no system. -/
theorem not_model_neg_identities :
    ¬ IsSignedSystem.model (ι := Bool) (A := fun _ => ℤ) (fun _ _ => Unit)
      (fun _ _ _ m => m = LinearMap.id) (fun _ _ => LinearEquiv.neg ℤ) := fun h => by
  have := LinearEquiv.congr_fun (h.1.1 true) 1
  simp at this

/-- The exact laws cost nothing: comparisons that are transitive up to sign are, up to sign, a
transitive system, the composites through one index. -/
theorem exists_resigned {R : Type*} [CommRing R] {ι : Type*} [Nonempty ι] {A : ι → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] {Ψ : ∀ n n', A n ≃ₗ[R] A n'}
    (h : IsIntegralLift.IsTransitiveUpToSign Ψ) :
    ∃ Φ : ∀ n n', A n ≃ₗ[R] A n', IsTransitiveSystem Φ ∧
      ∀ n n', (∀ x, Φ n n' x = Ψ n n' x) ∨ ∀ x, Φ n n' x = -Ψ n n' x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨fun n n' => (Ψ i n).symm.trans (Ψ i n'),
    ⟨fun n => (Ψ i n).symm_trans_self, fun a b c => LinearEquiv.ext fun x => by simp⟩,
    fun n n' => ?_⟩
  rcases h i n n' with h' | h'
  · refine Or.inl fun x => ?_
    simpa using (h' ((Ψ i n).symm x)).symm
  · refine Or.inr fun x => ?_
    have := h' ((Ψ i n).symm x)
    simp only [LinearEquiv.apply_symm_apply] at this
    simp [this]

/-- An edge whose one map is twice the identity has no signed system of isomorphisms. -/
theorem not_model_double (Ψ : Bool → Bool → ℤ ≃ₗ[ℤ] ℤ) :
    ¬ IsSignedSystem.model (ι := Bool) (A := fun _ => ℤ) (fun _ _ => Unit)
      (fun _ _ _ m => m = (2 : ℤ) • LinearMap.id) Ψ := by
  rintro ⟨-, h⟩
  obtain ⟨x, hx⟩ := (Ψ true false).surjective 1
  rcases h true false () with h' | h' <;>
    have := LinearMap.congr_fun h' x <;> simp [hx] at this <;> omega

/-- Comparisons that do not compose form no system, even without edges. -/
theorem not_model_transitive (Ψ : Bool → Bool → (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ)
    (h : Ψ true true (1, 0) = (0, 1)) :
    ¬ IsSignedSystem.model (ι := Bool) (A := fun _ => ℤ × ℤ) (fun _ _ => Empty)
      (fun _ _ e _ => e.elim) Ψ := by
  rintro ⟨⟨hid, -⟩, -⟩
  rw [hid true] at h
  simp at h

end Model

end FarFloer.ContactIndependence.SignedSystemSanity

end
