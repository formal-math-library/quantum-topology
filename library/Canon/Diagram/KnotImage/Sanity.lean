/-
Tests for diagrams of a knot given by its image.
-/
import Canon.Diagram.KnotImage
import Canon.Knot.SphereUnknot
import Canon.Knot.HomCount.Sanity
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.Diagram.Realization.Main
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.HomCountDihedral
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilMirror

/-!
# Tests for `Diagram.PD.IsDiagramOfKnot`

* Examples: the trivial knot diagram and the diagram of a kink are diagrams of the great circle
  `Knot.sphereUnknot`; the standard diagram of the left-handed trefoil is a diagram of the image
  of the trefoil curve; every smooth knot of the sphere has a diagram.
* The knots with the trivial knot diagram are exactly the unknots
  (`isDiagramOfKnot_unlink_one_iff`), and the trefoil is not one of them
  (`not_isDiagramOfKnot_unlink_one_leftTrefoil`).
* The relation depends only on the class of the knot under ambient isotopy
  (`isDiagramOfKnot_iff_of_ambientIsotopic`) and a diagram of a parametrized knot, run through
  either way, is a diagram of its image (`isDiagramOfKnot_carrier`).
* All knots with one diagram with at most two crossings are ambient isotopic: they are unknots
  (`ambientIsotopic_of_isDiagramOfKnot_of_numCrossings_le_two`); the crossing measure of a diagram
  of a knot is its number of crossings (`crossingMeasure_of_isDiagramOfKnot`).
* The diagram determines the numbers of homomorphisms from the knot group to `S₃` and `D₅`,
  whatever the number of crossings: they are read from its colourings
  (`homCount_eq_of_isDiagramOfKnot`).  So the crossings matter: the code of the trefoil is no
  diagram of the great circle, and with one crossing changed it is no diagram of the trefoil
  (`not_isDiagramOfKnot_trefoilLeft_sphereUnknot`,
  `not_isDiagramOfKnot_crossingChange_trefoilLeft`).
* A code is a diagram of the image of an embedded closed curve exactly when, with one of its two
  directions, it is the oriented diagram of a smooth knot that is ambient isotopic to the curve as
  a directed knot (`isDiagramOfKnot_range_iff`): the ambient homeomorphism is isotopic to the
  identity, so it respects the orientation of the sphere.  The mirrored code of the trefoil is a
  diagram of the mirrored trefoil (`isDiagramOfKnot_trefoilRight_reflect`).
* The diagrams of knots are exactly the planar codes with one component
  (`exists_isDiagramOfKnot_iff`); a knot with a diagram has infinitely many points, so the empty
  set has no diagram; a code with two components is a diagram of no knot.
-/

namespace Diagram

namespace PD

namespace KnotImageSanity

open scoped Manifold EuclideanSpace

open Metric Example

/-! ### The notion on parametrized knots -/

/-- A diagram of a parametrized knot of the 3-sphere, in the sense of
`Diagram.PD.IsDiagramOfSphere` and for any direction of the code, is a diagram of its image. -/
theorem isDiagramOfKnot_carrier (P : PD) (o : P.Orientation)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : P.IsDiagramOfSphere o L) : P.IsDiagramOfKnot L.carrier :=
  ⟨o, L, Knot.AmbientIsotopic.refl _, h⟩

/-- The relation depends only on the class of the knot under ambient isotopy: ambient isotopic
subsets of the sphere have the same diagrams. -/
theorem isDiagramOfKnot_iff_of_ambientIsotopic (P : PD)
    {K K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : Knot.AmbientIsotopic K K') :
    P.IsDiagramOfKnot K ↔ P.IsDiagramOfKnot K' := by
  constructor
  · rintro ⟨o, L, hL, hP⟩
    exact ⟨o, L, h.symm.trans hL, hP⟩
  · rintro ⟨o, L, hL, hP⟩
    exact ⟨o, L, h.trans hL, hP⟩

/-- A diagram of a knot is a diagram of the image of every parametrized knot isotopic to one whose
image is the knot. -/
theorem isDiagramOfKnot_carrier_of_isotopic (P : PD)
    (L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : L.IsotopicB L')
    (hP : P.IsDiagramOfKnot L.carrier) : P.IsDiagramOfKnot L'.carrier :=
  (isDiagramOfKnot_iff_of_ambientIsotopic P h.ambientIsotopic_carrier_sphere).1 hP

/-- Every smooth knot of the 3-sphere has a diagram. -/
theorem exists_isDiagramOfKnot_carrier
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ P : PD, P.IsDiagramOfKnot L.carrier := by
  obtain ⟨P, o, h⟩ := PD.exists_isDiagramOfSphere_link L
  exact ⟨P, isDiagramOfKnot_carrier P o L h⟩

/-! ### The unknot -/

/-- The trivial knot diagram, a single loop without crossings, is a diagram of the great circle
`Knot.sphereUnknot`. -/
theorem isDiagramOfKnot_unlink_one_sphereUnknot : (unlink 1).IsDiagramOfKnot Knot.sphereUnknot := by
  have h := isDiagramOfKnot_carrier (unlink 1) (unlinkOrientation 1 fun _ => true) _
    (PresentsSanity.isDiagramOfSphere_unknot _)
  rwa [Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h

/-- The knots with the trivial knot diagram are exactly the unknots: the subsets of the sphere
that are ambient isotopic to the great circle `Knot.sphereUnknot`. -/
theorem isDiagramOfKnot_unlink_one_iff (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (unlink 1).IsDiagramOfKnot K ↔ Knot.AmbientIsotopic K Knot.sphereUnknot := by
  constructor
  · rintro ⟨o, L, hL, hP⟩
    have h := ((PresentsSanity.isDiagramOfSphere_unlink_one_iff o L).1 hP).ambientIsotopic_carrier_sphere
    rw [Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h
    exact hL.trans h
  · intro h
    exact (isDiagramOfKnot_iff_of_ambientIsotopic _ h).2 isDiagramOfKnot_unlink_one_sphereUnknot

/-- A diagram is not determined by the knot: the diagram of a kink, with one crossing, is also a
diagram of the great circle. -/
theorem isDiagramOfKnot_kink_sphereUnknot : kink.IsDiagramOfKnot Knot.sphereUnknot := by
  have h := isDiagramOfKnot_carrier kink Example.kinkOrientation _
    (PresentsSanity.isDiagramOfSphere_kink (unlinkOrientation 1 fun _ => true)).1
  rwa [Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h

/-! ### The trefoil -/

/-- The standard diagram of the left-handed trefoil, with three crossings, is a diagram of the
image in the 3-sphere of the trefoil curve. -/
theorem isDiagramOfKnot_trefoilLeft :
    trefoilLeft.IsDiagramOfKnot Knot.leftTrefoil.toSphere.carrier :=
  isDiagramOfKnot_carrier _ _ _ PresentsSanity.isDiagramOfSphere_leftTrefoil

/-- The image of the trefoil is not ambient isotopic to the great circle: the groups of the two
complements have twelve and six homomorphisms to the symmetric group on three letters. -/
theorem not_ambientIsotopic_leftTrefoil_sphereUnknot :
    ¬ Knot.AmbientIsotopic Knot.leftTrefoil.toSphere.carrier Knot.sphereUnknot := by
  rw [← Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]
  intro h
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Knot.leftTrefoil.toSphere.carrier := by
    obtain ⟨y, hy⟩ := Knot.exists_notMem_carrier_unknot_toSphere
    refine ⟨φ.symm y, fun hmem => hy ?_⟩
    rw [← hφ]
    exact ⟨φ.symm y, hmem, φ.apply_symm_apply y⟩
  obtain ⟨y, -, hy⟩ := Knot.Link.homCount_eq_of_homeomorph Knot.leftTrefoil.toSphere
    Knot.unknot.toSphere φ hφ ⟨x, hx⟩ (Equiv.Perm (Fin 3))
  exact Knot.Link.homCount_leftTrefoil_toSphere_ne_unknot_toSphere.1 _ _ hy

/-- The trivial knot diagram is not a diagram of the trefoil. -/
theorem not_isDiagramOfKnot_unlink_one_leftTrefoil :
    ¬ (unlink 1).IsDiagramOfKnot Knot.leftTrefoil.toSphere.carrier := fun h =>
  not_ambientIsotopic_leftTrefoil_sphereUnknot ((isDiagramOfKnot_unlink_one_iff _).1 h)

/-! ### Knots with the same diagram -/

/-- A knot with a diagram with at most two crossings is the unknot, whereas the standard diagram
of the trefoil has three crossings. -/
theorem ambientIsotopic_sphereUnknot_of_numCrossings_le_two (P : PD)
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h : P.IsDiagramOfKnot K)
    (hc : P.numCrossings ≤ 2) : Knot.AmbientIsotopic K Knot.sphereUnknot := by
  obtain ⟨o, L, hL, L', hiso, hP⟩ := h
  have h1 : L'.toSphere.IsotopicB Knot.unknot.toSphere :=
    Knot.Link.isotopic_toSphere_iff.2
      (PresentsSanity.isotopic_unknot_of_numCrossings_le_two P o L' hP hc)
  have h2 := (hiso.trans h1).ambientIsotopic_carrier_sphere
  rw [Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h2
  exact hL.trans h2

/-- All knots with the same diagram are isotopic, for a diagram with at most two crossings: two
subsets of the sphere with one such diagram are ambient isotopic. -/
theorem ambientIsotopic_of_isDiagramOfKnot_of_numCrossings_le_two (P : PD)
    (K K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h : P.IsDiagramOfKnot K)
    (h' : P.IsDiagramOfKnot K') (hc : P.numCrossings ≤ 2) : Knot.AmbientIsotopic K K' :=
  (ambientIsotopic_sphereUnknot_of_numCrossings_le_two P K h hc).trans
    (ambientIsotopic_sphereUnknot_of_numCrossings_le_two P K' h' hc).symm

/-- The crossing measure of a diagram of a knot is its number of crossings, and a diagram of a
knot with crossing measure zero is the trivial knot diagram, so that the knot is the unknot. -/
theorem crossingMeasure_of_isDiagramOfKnot (P : PD)
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h : P.IsDiagramOfKnot K) :
    P.crossingMeasure = P.numCrossings ∧
      (P.crossingMeasure = 0 →
        P.numCrossings = 0 ∧ P.loops = 1 ∧ Knot.AmbientIsotopic K Knot.sphereUnknot) := by
  have hK := h
  obtain ⟨o, L, -, L', -, hP⟩ := h
  obtain ⟨hm, -, h0⟩ := PresentsSanity.crossingMeasure_of_isDiagramOf_knot P o L' hP
  refine ⟨hm, fun hz => ?_⟩
  obtain ⟨hc, hl, -⟩ := h0 hz
  exact ⟨hc, hl, ambientIsotopic_sphereUnknot_of_numCrossings_le_two P K hK (by omega)⟩

/-! ### Knots with the same diagram, any number of crossings -/

/-- The diagram determines the groups of its knots as far as `S₃` and `D₅` see them: if `P` is a
diagram of the image of a smooth knot `L`, the numbers of homomorphisms from the group of `L` to
these two groups are the numbers of Fox colourings of `P` modulo `3` and `5`, plus `3` and `5`.
In particular two knots with one diagram have the same numbers. -/
theorem homCount_eq_of_isDiagramOfKnot (P : PD)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : P.IsDiagramOfKnot L.carrier) (x : ↥(L.carrierᶜ)) :
    L.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 ∧
      L.homCount x (DihedralGroup 5) = P.numFoxColourings 5 + 5 := by
  obtain ⟨o, L', hL, hP⟩ := h
  obtain ⟨φ, hφ⟩ := hL.exists_homeomorph
  obtain ⟨y, -, hy⟩ := Knot.Link.homCount_eq_of_homeomorph L L' φ hφ x (Equiv.Perm (Fin 3))
  obtain ⟨z, -, hz⟩ := Knot.Link.homCount_eq_of_homeomorph L L' φ hφ x (DihedralGroup 5)
  rw [hy, hz]
  exact ⟨Knot.Link.homCount_perm_three L' y hP, Knot.Link.homCount_dihedralGroup 5 L' z hP⟩

/-- The standard code of the trefoil is not a diagram of the great circle: it has nine colourings
modulo `3`, and the group of the unknot has six homomorphisms to `S₃`. -/
theorem not_isDiagramOfKnot_trefoilLeft_sphereUnknot :
    ¬ trefoilLeft.IsDiagramOfKnot Knot.sphereUnknot := by
  rw [← Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]
  intro h
  obtain ⟨x, hx⟩ := Knot.exists_notMem_carrier_unknot_toSphere
  have h1 := (homCount_eq_of_isDiagramOfKnot _ _ h ⟨x, hx⟩).1
  rw [Knot.Link.homCount_unknot_toSphere_perm, numFoxColourings_trefoilLeft_three] at h1
  omega

/-- A colouring of the trefoil code with its first crossing changed has one colour only. -/
theorem foxColouring_crossingChange_trefoilLeft_const {p : ℕ}
    (c : (trefoilLeft.crossingChange (0 : Fin 3)).FoxColouring p) (d : Fin 3 × ZMod 4) :
    c.dart d = c.dart ((0 : Fin 3), 0) := by
  have e00 : c.dart ((1 : Fin 3), 3) = c.dart ((0 : Fin 3), 0) := c.dart_edge ((0 : Fin 3), 0)
  have e01 : c.dart ((1 : Fin 3), 2) = c.dart ((0 : Fin 3), 1) := c.dart_edge ((0 : Fin 3), 1)
  have e02 : c.dart ((2 : Fin 3), 1) = c.dart ((0 : Fin 3), 2) := c.dart_edge ((0 : Fin 3), 2)
  have e03 : c.dart ((2 : Fin 3), 0) = c.dart ((0 : Fin 3), 3) := c.dart_edge ((0 : Fin 3), 3)
  have e10 : c.dart ((2 : Fin 3), 3) = c.dart ((1 : Fin 3), 0) := c.dart_edge ((1 : Fin 3), 0)
  have e11 : c.dart ((2 : Fin 3), 2) = c.dart ((1 : Fin 3), 1) := c.dart_edge ((1 : Fin 3), 1)
  have o00 : c.dart ((0 : Fin 3), 2) = c.dart ((0 : Fin 3), 0) := c.dart_opp ((0 : Fin 3), 0) rfl
  have o11 : c.dart ((1 : Fin 3), 3) = c.dart ((1 : Fin 3), 1) := c.dart_opp ((1 : Fin 3), 1) rfl
  have o21 : c.dart ((2 : Fin 3), 3) = c.dart ((2 : Fin 3), 1) := c.dart_opp ((2 : Fin 3), 1) rfl
  have a10 : c.dart ((1 : Fin 3), 0) + c.dart ((1 : Fin 3), 2) = 2 * c.dart ((1 : Fin 3), 1) :=
    c.dart_add ((1 : Fin 3), 0) rfl
  have a20 : c.dart ((2 : Fin 3), 0) + c.dart ((2 : Fin 3), 2) = 2 * c.dart ((2 : Fin 3), 1) :=
    c.dart_add ((2 : Fin 3), 0) rfl
  have h11 : c.dart ((1 : Fin 3), 1) = c.dart ((0 : Fin 3), 0) := o11.symm.trans e00
  have h21 : c.dart ((2 : Fin 3), 1) = c.dart ((0 : Fin 3), 0) := e02.trans o00
  have h10 : c.dart ((1 : Fin 3), 0) = c.dart ((0 : Fin 3), 0) :=
    e10.symm.trans (o21.trans h21)
  have h12 : c.dart ((1 : Fin 3), 2) = c.dart ((0 : Fin 3), 0) := by
    linear_combination a10 - h10 + 2 * h11
  have h22 : c.dart ((2 : Fin 3), 2) = c.dart ((0 : Fin 3), 0) := e11.trans h11
  have h20 : c.dart ((2 : Fin 3), 0) = c.dart ((0 : Fin 3), 0) := by
    linear_combination a20 - h22 + 2 * h21
  fin_cases d
  exacts [rfl, e01.symm.trans h12, o00, e03.symm.trans h20, h10, h11, h12, e00, h20, h21, h22,
    o21.trans h21]

/-- A crossing change is seen: the trefoil code with its first crossing changed is not a diagram of
the trefoil, whose group has twelve homomorphisms to `S₃`. -/
theorem not_isDiagramOfKnot_crossingChange_trefoilLeft :
    ¬ ((trefoilCode true).crossingChange (0 : Fin 3)).IsDiagramOfKnot
      Knot.leftTrefoil.toSphere.carrier := by
  intro h
  replace h : (trefoilLeft.crossingChange (0 : Fin 3)).IsDiagramOfKnot
      Knot.leftTrefoil.toSphere.carrier := h
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Knot.leftTrefoil.toSphere.carrier := by
    refine ⟨Knot.spherePole, fun hmem => ?_⟩
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hmem
    exact Knot.stereoInv_ne_spherePole _ ht
  have h1 := (homCount_eq_of_isDiagramOfKnot _ _ h ⟨x, hx⟩).1
  rw [Knot.Link.homCount_leftTrefoil_toSphere_perm] at h1
  have hi : Function.Injective
      fun c : (trefoilLeft.crossingChange (0 : Fin 3)).FoxColouring 3 =>
        c.dart ((0 : Fin 3), 0) := by
    intro c c' hcc
    refine FoxColouring.ext (funext fun d => ?_) (funext fun i => i.elim0)
    rw [foxColouring_crossingChange_trefoilLeft_const c d,
      foxColouring_crossingChange_trefoilLeft_const c' d]
    exact hcc
  have h2 := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_zmod] at h2
  change _ = Nat.card _ + 3 at h1
  omega

/-! ### Directed knots and mirror images -/

/-- A knot given by a parametrisation: for a continuous closed curve `γ` of period `2π` without
double points, `P` is a diagram of the image of `γ` exactly when some direction `o` makes `(P, o)`
the diagram of a smooth knot that is carried onto `γ`, direction included, by a homeomorphism of
the sphere isotopic to the identity.  Forgetting the direction of `γ` loses nothing, since `o` may
be reversed; the orientation of the sphere is kept. -/
theorem isDiagramOfKnot_range_iff (P : PD)
    {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi))
    (hi : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    P.IsDiagramOfKnot (Set.range γ) ↔
      ∃ (o : P.Orientation) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        P.IsDiagramOfSphere o L ∧
          Knot.OrientedLinkAmbientIsotopic (fun i t => L i t) fun (_ : Fin 1) => γ := by
  constructor
  · rintro ⟨o, L, hL, hP⟩
    have hu : Knot.AmbientIsotopic (⋃ i, Set.range fun t => L i t)
        (⋃ _ : Fin 1, Set.range γ) := by
      rw [Set.iUnion_const (Set.range γ)]
      exact hL.symm
    obtain ⟨ε, hε⟩ := (Knot.ambientIsotopic_iUnion_range_iff_exists_flip
      (fun i => (L.contMDiff i).continuous) (fun i => L.periodic i)
      (fun i j s t h => L.injective h) (fun _ => hc) (fun _ => hp)
      (fun i j s t h => ⟨Subsingleton.elim i j, hi s t h⟩)).1 hu
    cases hb : ε 0
    · refine ⟨o, L, hP, ?_⟩
      convert hε using 1
      funext i t
      rw [Subsingleton.elim i 0, hb, Knot.Link.flip_false]
    · refine ⟨⟨fun d => !o.out d, fun d => congrArg not (o.out_edge d),
        fun d => congrArg not (o.out_opp d), o.loopDir⟩, L.reverse,
        hP.reverse fun _ => rfl, ?_⟩
      convert hε using 1
      funext i t
      rw [Subsingleton.elim i 0, hb]
      rfl
  · rintro ⟨o, L, hP, h⟩
    have hu := h.ambientIsotopic
    rw [Set.iUnion_const (Set.range γ)] at hu
    exact ⟨o, L, hu.symm, hP⟩

/-- The mirrored code of the trefoil, with all crossings exchanged, is a diagram of the mirror
image of the trefoil under the reflection of the sphere that changes the sign of the height. -/
theorem isDiagramOfKnot_trefoilRight_reflect :
    trefoilRight.IsDiagramOfKnot (Knot.sphereReflect '' Knot.leftTrefoil.toSphere.carrier) := by
  rw [Knot.sphereReflect_image_carrier_toSphere_leftTrefoil]
  exact isDiagramOfKnot_carrier _ _ _ PresentsSanity.isDiagramOf_rightTrefoil.1.toSphere

/-! ### What a diagram of a knot must be -/

/-- A diagram of a knot is a knot diagram: a planar code with one component. -/
theorem isPlanar_and_numComponents_of_isDiagramOfKnot (P : PD)
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h : P.IsDiagramOfKnot K) :
    P.IsPlanar ∧ P.numComponentsB = 1 := by
  obtain ⟨o, L, -, hP⟩ := h
  exact ⟨hP.isPlanar, hP.numComponents_eq⟩

/-- **The diagrams of knots are exactly the planar codes with one component.**  Such a code is drawn
by a closed polygon, and rounding the corners of the polygon gives a smooth knot of which it is a
diagram. -/
theorem exists_isDiagramOfKnot_iff (P : PD) :
    (∃ K, P.IsDiagramOfKnot K) ↔ P.IsPlanar ∧ P.numComponentsB = 1 := by
  constructor
  · rintro ⟨K, hK⟩
    exact isPlanar_and_numComponents_of_isDiagramOfKnot P K hK
  · rintro ⟨hP, h1⟩
    obtain ⟨k, m, v, hv⟩ := hP.exists_isDiagramOfPolygons
    obtain ⟨o, L, hd, -⟩ := hv.exists_isDiagramOf_ambientIsotopic
    obtain rfl : k = 1 := hd.numComponents_eq.symm.trans h1
    exact ⟨_, isDiagramOfKnot_carrier P o _ hd.toSphere⟩

/-- A code with two loops is a diagram of no knot, and neither is the code of the Hopf link. -/
theorem not_isDiagramOfKnot_unlink_two (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ (unlink 2).IsDiagramOfKnot K ∧ ¬ hopf.IsDiagramOfKnot K :=
  ⟨fun h => absurd (isPlanar_and_numComponents_of_isDiagramOfKnot _ K h).2 (by decide),
    fun h => absurd (isPlanar_and_numComponents_of_isDiagramOfKnot _ K h).2 (by decide)⟩

/-- The empty code, without crossings and without loops, is a diagram of no knot. -/
theorem not_isDiagramOfKnot_unlink_zero (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ (unlink 0).IsDiagramOfKnot K := fun h =>
  absurd (isPlanar_and_numComponents_of_isDiagramOfKnot _ K h).2 (by decide)

/-- A knot that has a diagram has infinitely many points: it is the image of a circle under a
homeomorphism of the sphere. -/
theorem infinite_of_isDiagramOfKnot (P : PD) (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h : P.IsDiagramOfKnot K) : K.Infinite := by
  obtain ⟨o, L, hL, -⟩ := h
  have hinj : Set.InjOn (L 0) (Set.Ico 0 (2 * Real.pi)) := by
    intro s hs t ht hst
    obtain ⟨-, k, hk⟩ := L.injective' 0 0 s t hst
    have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2]
    have h2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2]
    have h3 : k < 1 := by exact_mod_cast h1
    have h4 : -1 < k := by exact_mod_cast h2
    have h5 : k = 0 := by omega
    rw [h5, Int.cast_zero, zero_mul] at hk
    linarith [hk]
  have hinf : L.carrier.Infinite :=
    ((Set.Ico_infinite (by positivity)).image hinj).mono (by
      rintro _ ⟨t, -, rfl⟩
      exact Set.mem_iUnion.2 ⟨0, Set.mem_range_self t⟩)
  rw [← Set.encard_eq_top_iff] at hinf ⊢
  rw [hL.encard_eq]
  exact hinf

/-- No code is a diagram of the empty set. -/
theorem not_isDiagramOfKnot_empty (P : PD) : ¬ P.IsDiagramOfKnot ∅ := fun h =>
  (infinite_of_isDiagramOfKnot P ∅ h) Set.finite_empty

end KnotImageSanity

end PD

end Diagram
