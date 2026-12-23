/-
Tests for Kirby diagrams.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Kirby.Dotted.Witnesses.ClosedBall
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.KirbyDiagram.BoundaryModel
import Canon.Lemmas.HandleCalculus.KirbyDiagram.CancellingPair
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Closedness
import Canon.Lemmas.HandleCalculus.KirbyDiagram.DottedHandlebody
import Canon.Lemmas.HandleCalculus.KirbyDiagram.GreatDisc
import Canon.Lemmas.HandleCalculus.KirbyDiagram.IsotopyLinking
import Canon.Lemmas.HandleCalculus.KirbyDiagram.PresentedBoundary
import Canon.Lemmas.HandleCalculus.KirbyDiagram.ProjectivePlaneChirality
import Canon.Lemmas.HandleCalculus.KirbyDiagram.RoundedPresentation
import Canon.Lemmas.HandleCalculus.KirbyDiagram.SplitDotPresents
import Canon.Lemmas.HandleCalculus.KirbyDiagram.UndottedGroup
import Canon.Lemmas.HandleCalculus.KirbyDiagram.UnlinkDisc
import Canon.Lemmas.HandleCalculus.KirbyMove.DottedSlide
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.Kirby.DottedCircle
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Lemmas.Kirby.DottedUnknot
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Knot.SphereCable
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold3.LensSpace.Sanity

/-!
# Tests for Kirby diagrams

* Examples: every framed link without dots; the unknot with a dot; three dotted circles lying
  apart.  Non-examples: two linked dotted circles, a dotted trefoil.  A dot carries no number:
  diagrams with the same circles, all dotted, are isotopic.
* The discs are those of `Kirby.IsSplitUnknot`.
* Isotopy matches the numbers of components, the framings and the dots, tells the Hopf link
  from the unlink, and does not see orientations.
* Presentations: a dot may sit on any great circle; the empty diagram gives the 4-ball and the
  4-sphere, the dotted unknot `S¹ × S³`, the unknot with framing `1` the projective plane and not
  the reversed one, with framing `-1` the reversed one, a cancelling pair of a dotted and a
  `0`-framed circle the 4-sphere, which the unknot with framing `1` does not present; ℝ⁴ is not
  presented; without dots `S¹ × S³` is not presented, and the unknot with framing `0` presents the
  4-sphere, with framing `2` no closed manifold; a dotted and a `0`-framed circle lying apart do
  not present the 4-sphere; presented manifolds are connected.
* Closed diagrams: the empty one, the dotted unknot and the unknot with framing `0` or `±1`, but
  not the unknot with another framing, whose boundary is a lens space; isotopy keeps closedness;
  the boundary does not depend on the handlebody that a framed knot presents.
-/

namespace HandleCalculus.KirbyDiagramSanity

open scoped Manifold ContDiff
open Metric KirbyDiagram

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The empty diagram. -/
def empty : KirbyDiagram :=
  ofUndotted ⟨(Knot.unlink 0).toSphere, fun _ => 0⟩

/-- The unknot with framing `f` and no dot. -/
def unknot (f : ℤ) : KirbyDiagram :=
  ofUndotted ⟨Knot.SphereTube.greatCircle, fun _ => f⟩

/-- The round unknot bounds a disc in the sphere. -/
theorem isSplitUnknot_greatCircle : Kirby.IsSplitUnknot Knot.SphereTube.greatCircle 0 :=
  let ⟨d, h1, h2, h3, h4⟩ := exists_disc_greatCircle
  ⟨d, h1, h2, h3, h4, fun j hj => absurd (Subsingleton.elim j 0) hj⟩

/-- The unknot with a dot. -/
def dottedUnknot : KirbyDiagram where
  numComponents := 1
  link := ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩
  dotted := Set.univ
  framing_dotted _ _ := rfl
  exists_discs := by
    obtain ⟨d, h1, h2, h3, h4, -⟩ := isSplitUnknot_greatCircle
    exact ⟨fun _ => d, fun i _ => by rw [Subsingleton.elim i 0]; exact ⟨h1, h2, h3, h4⟩,
      fun i _ j _ h => absurd (Subsingleton.elim i j) h⟩

/-- The great circle `{z = 0}` with a dot. -/
def dottedRotated : KirbyDiagram where
  numComponents := 1
  link := ⟨Knot.SphereTube.greatCircle.rotate Manifold.swapPairs, fun _ => 0⟩
  dotted := Set.univ
  framing_dotted _ _ := rfl
  exists_discs := by
    obtain ⟨d, h1, h2, h3, h4⟩ := exists_disc_rotate_greatCircle Manifold.swapPairs
    exact ⟨fun _ => d, fun i _ => by rw [Subsingleton.elim i 0]; exact ⟨h1, h2, h3, h4⟩,
      fun i _ j _ h => absurd (Subsingleton.elim i j) h⟩

/-- Link: a spanning disc missing the other components is that of `Kirby.IsSplitUnknot`. -/
theorem isSplitUnknot_iff {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (k : Fin n) :
    Kirby.IsSplitUnknot L k ↔
      ∃ Δ, IsSpanningDisc L k Δ ∧ ∀ j, j ≠ k → ∀ t, L j t ∉ Δ '' closedBall 0 1 :=
  ⟨fun ⟨d, h1, h2, h3, h4, h5⟩ => ⟨d, ⟨h1, h2, h3, h4⟩, h5⟩,
    fun ⟨d, ⟨h1, h2, h3, h4⟩, h5⟩ => ⟨d, h1, h2, h3, h4, h5⟩⟩

/-- Example: the dotted circles of a diagram may be crossed by framed circles, as in the complex
Hopf link with a dot on the first circle. -/
theorem exists_dotted_complexHopf :
    ∃ D : KirbyDiagram, D.numComponents = 2 ∧ ∃ i j : Fin D.numComponents,
      i ∈ D.dotted ∧ j ∉ D.dotted ∧ D.link.toLink.sphereLinkingNumber i j ≠ 0 := by
  obtain ⟨d, h1, h2, h3, h4, -⟩ := isSplitUnknot_greatCircle
  refine ⟨⟨2, ⟨Kirby.complexHopf, fun _ => 0⟩, {(0 : Fin 2)}, fun _ _ => rfl, fun _ => d,
    fun i (hi : i = 0) => hi ▸
      ⟨h1, h2, h3, fun t => (h4 t).trans (Kirby.complexHopf_zero t).symm⟩,
    fun i (hi : i = 0) j (hj : j = 0) h => absurd (hi.trans hj.symm) h⟩, rfl, (0 : Fin 2),
    (1 : Fin 2), rfl, fun h => absurd (Set.mem_singleton_iff.1 h) (by decide : (1 : Fin 2) ≠ 0), ?_⟩
  · show Kirby.complexHopf.sphereLinkingNumber 0 1 ≠ 0
    rw [Kirby.sphereLinkingNumber_complexHopf]
    decide

/-- Example: several circles may carry dots, as three circles in a plane lying apart. -/
theorem exists_three_dots : ∃ D : KirbyDiagram, D.numComponents = 3 ∧ D.dotted = Set.univ :=
  ⟨SlideWitness.start Set.univ, rfl, rfl⟩

/-- A dot carries no number: diagrams with the same circles, all of them dotted, are isotopic,
whatever else is recorded with the dots. -/
theorem isIsotopic_of_same_dots (D D' : KirbyDiagram) (e : Fin D'.numComponents ≃ Fin D.numComponents)
    (hd : D.dotted = Set.univ) (hd' : D'.dotted = Set.univ)
    (hL : ∀ j t, D.link.toLink (e j) t = D'.link.toLink j t) : D.IsIsotopic D' :=
  ⟨e, fun _ => false, Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => hL j t),
    fun j => (D'.framing_dotted j (hd' ▸ trivial)).trans (D.framing_dotted _ (hd ▸ trivial)).symm,
    fun _ => ⟨fun _ => hd ▸ trivial, fun _ => hd' ▸ trivial⟩⟩

/-- Non-example: no diagram has two linked dotted circles. -/
theorem not_linked_dots :
    ¬ ∃ (D : KirbyDiagram) (i j : Fin D.numComponents),
      i ∈ D.dotted ∧ j ∈ D.dotted ∧ D.link.toLink.sphereLinkingNumber i j ≠ 0 :=
  fun ⟨D, _, _, hi, hj, h⟩ => h (sphereLinkingNumber_eq_zero_of_mem_dotted D hi hj)

/-- Non-example: no diagram has a dotted trefoil, whatever else it contains. -/
theorem not_dotted_trefoil :
    ¬ ∃ (D : KirbyDiagram) (i : Fin D.numComponents),
      i ∈ D.dotted ∧ ∀ t, D.link.toLink i t = Knot.leftTrefoil.toSphere 0 t := by
  rintro ⟨D, i, hi, hL⟩
  obtain ⟨Δ, hΔ, -⟩ := D.exists_discs
  obtain ⟨h1, h2, h3, h4⟩ := hΔ i hi
  exact Kirby.not_isSplitUnknot_toSphere_leftTrefoil ((isSplitUnknot_iff _ 0).2
    ⟨Δ i, ⟨h1, h2, h3, fun t => (h4 t).trans (hL t)⟩,
      fun j hj => absurd (Subsingleton.elim j 0) hj⟩)

/-- Isotopic diagrams have as many components, as many dots and the same sum of framings. -/
theorem counts_of_isIsotopic {D D' : KirbyDiagram} (h : D.IsIsotopic D') :
    D'.numComponents = D.numComponents ∧ D'.dotted.ncard = D.dotted.ncard ∧
      ∑ j, D'.link.framing j = ∑ j, D.link.framing j := by
  obtain ⟨e, ε, -, hf, hd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa using Fintype.card_congr e
  · rw [show D'.dotted = e ⁻¹' D.dotted from Set.ext hd, ← Equiv.image_symm_eq_preimage]
    exact Set.ncard_image_of_injective _ e.symm.injective
  · simp_rw [hf]
    exact e.sum_comp D.link.framing

/-- Non-example: the dotted unknot is not isotopic to the unknot with framing `0`. -/
theorem not_isIsotopic_dotted : ¬ dottedUnknot.IsIsotopic (unknot 0) := fun h => by
  simpa [dottedUnknot, unknot, ofUndotted] using (counts_of_isIsotopic h).2.1

/-- Non-example: unknots with different framings are not isotopic. -/
theorem not_isIsotopic_framing : ¬ (unknot 1).IsIsotopic (unknot 2) := fun h => by
  have h' : ∑ _j : Fin 1, (2 : ℤ) = ∑ _j : Fin 1, (1 : ℤ) := (counts_of_isIsotopic h).2.2
  simp at h'

/-- Non-example: isotopy sees the link: the complex Hopf link is not isotopic to the unlink of two
circles, both with framing `0` and no dots. -/
theorem not_isIsotopic_hopf_unlink :
    ¬ (ofUndotted ⟨Kirby.complexHopf, fun _ => 0⟩).IsIsotopic
      (ofUndotted ⟨(Knot.unlink 2).toSphere, fun _ => 0⟩) :=
  not_isIsotopic_of_sphereLinkingNumber (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (by
      show Kirby.complexHopf.sphereLinkingNumber 0 1 ≠ 0
      rw [Kirby.sphereLinkingNumber_complexHopf]
      decide)
    fun a b => (Knot.Link.sphereLinkingNumber_toSphere _ a b).trans
      (Knot.Link.linkingNumber_unlink 2 a b)

/-- Example: reversing the orientation of a component is an isotopy of diagrams. -/
theorem isIsotopic_reorient {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) :
    (ofUndotted L).IsIsotopic (ofUndotted ⟨L.toLink.reorient ε, L.framing⟩) :=
  ⟨Equiv.refl _, ε, Knot.Link.IsotopicB.refl _, fun _ => rfl, fun _ => Iff.rfl⟩

/-- Example: numbering the components in another order, each with its framing, is an isotopy of
diagrams, also when the framings differ. -/
theorem isIsotopic_renumber {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (e : Fin n ≃ Fin n) :
    (ofUndotted L).IsIsotopic
      (ofUndotted ⟨L.toLink.sublink e.toEmbedding, fun j => L.framing (e j)⟩) :=
  ⟨e, fun _ => false, Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl), fun _ => rfl,
    fun _ => Iff.rfl⟩

/-- Isotopy of diagrams is an equivalence relation. -/
theorem isIsotopic_equivalence : Equivalence KirbyDiagram.IsIsotopic :=
  ⟨isIsotopic_refl, IsIsotopic.symm, IsIsotopic.trans⟩

/-- Isotopic diagrams present the same oriented manifolds. -/
theorem presents_iff_of_isIsotopic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (W : Type*) [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] (o : Manifold.Orientation I W) {D D' : KirbyDiagram}
    (h : D.IsIsotopic D') : D.Presents W o ↔ D'.Presents W o :=
  ⟨fun hD => hD.of_isIsotopic h.symm, fun hD => hD.of_isIsotopic h⟩

/-- Link: without dots, isotopy of diagrams is isotopy of framed links. -/
theorem isIsotopic_ofUndotted_iff {m n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (ofUndotted L).IsIsotopic (ofUndotted L') ↔ L.IsotopicB L' :=
  ⟨fun ⟨e, ε, h, hf, _⟩ => ⟨e, ε, h, hf⟩,
    fun ⟨e, ε, h, hf⟩ => ⟨e, ε, h, hf, fun _ => Iff.rfl⟩⟩

/-- Value: the empty diagram presents the 4-ball. -/
theorem presents_closedBall :
    empty.Presents (Manifold.ClosedBall 4) (Manifold.ClosedBall.orientation 4) :=
  presents_of_isDottedPresentation (Kirby.isDottedPresentation_closedBall _ _)

/-- Value: the empty diagram presents the 4-sphere, with both orientations. -/
theorem presents_sphere
    (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    empty.Presents (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o :=
  presents_of_isDottedPresentation (Kirby.isDottedPresentation_sphere_of_orientation _ _ o)

/-- Value: the dotted unknot presents `S¹ × S³`. -/
theorem presents_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    dottedUnknot.Presents (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o :=
  presents_of_isDottedPresentation (Kirby.isDottedPresentation_greatCircle o)

/-- Value: the unknot with framing `1` presents the projective plane, with framing `-1` the
reversed one. -/
theorem presents_projectivePlane :
    (unknot 1).Presents Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation ∧
      (unknot (-1)).Presents Kirby.ProjectivePlane (-Kirby.ProjectivePlane.orientation) := by
  refine ⟨presents_of_isDottedPresentation ?_, presents_of_isDottedPresentation ?_⟩
  · show Kirby.IsDottedPresentation ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ ∅ _ _
    rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    exact Kirby.isDottedPresentation_projectivePlane
  · show Kirby.IsDottedPresentation ⟨Knot.SphereTube.greatCircle, fun _ => -1⟩ ∅ _ _
    rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    exact Kirby.isDottedPresentation_projectivePlane_neg

/-- Value: the unknot with framing `0` presents the 4-sphere, with both orientations: a 3-handle
cancels its 2-handle. -/
theorem presents_sphere_unknot_zero
    (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    (unknot 0).Presents (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o :=
  presents_of_isDottedPresentation
    (Kirby.isDottedPresentation_sphere_of_greatCircle_of_orientation o)

/-- Non-example: a dotted circle and a circle with framing `0` lying apart do not present the
4-sphere, which the two present when linked once: presentation sees linking. -/
theorem exists_not_presents_sphere_split_pair
    (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    ∃ D : KirbyDiagram, D.numComponents = 2 ∧ D.dotted.ncard = 1 ∧ (∀ i, D.link.framing i = 0) ∧
      ¬ D.Presents (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o := by
  have hs : ∃ Δ, IsSpanningDiscFamily (Knot.unlink 2).toSphere ({(0 : Fin 2)} : Set (Fin 2)) Δ :=
    let ⟨d, h1, h2, h3, h4, _⟩ := exists_disc_unlink_toSphere 2 0
    ⟨fun _ => d, fun i (hi : i = 0) => hi ▸ ⟨h1, h2, h3, h4⟩,
      fun i (hi : i = 0) j (hj : j = 0) h => absurd (hi.trans hj.symm) h⟩
  refine ⟨⟨2, ⟨(Knot.unlink 2).toSphere, fun _ => 0⟩, {(0 : Fin 2)}, fun _ _ => rfl, hs⟩, rfl,
    Set.ncard_singleton _, fun _ => rfl, fun h => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 4) (by norm_num)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) _
  obtain ⟨d, hd, -, -, hb, hmiss⟩ := exists_disc_unlink_toSphere 2 1
  refine h.not_simplyConnectedSpace (i₀ := (0 : Fin 2)) rfl (fun j hj => ⟨⟨fun z => d z,
    hd.continuous.comp continuous_subtype_val⟩, fun θ => ?_, fun z t ht => ?_⟩) inferInstance
  · obtain rfl : j = (1 : Fin 2) :=
      ((Fin.exists_fin_two (p := fun k : Fin 2 => j = k)).1 ⟨j, rfl⟩).resolve_left hj
    exact (congrArg d (Circle.coe_exp θ)).trans (hb θ)
  · exact hmiss (0 : Fin 2) (by decide) t ⟨z, z.2, ht⟩

/-- Non-example: a diagram without dots does not present `S¹ × S³`. -/
theorem not_presents_circle_prod_sphere_undotted (D : KirbyDiagram) (hd : D.dotted = ∅)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ D.Presents (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o :=
  fun ⟨_, ⟨_, _, _, _, hdot⟩, hD⟩ => not_isDottedPresentation_circle_prod_sphere
    (Set.eq_empty_of_forall_notMem fun j hj => by simpa [hd] using (hdot j).1 hj) o hD

/-- Non-example: the unknot with framing `2` presents no manifold without boundary, since the
lens space on the boundary of its handlebody cannot be capped. -/
theorem not_presents_unknot_two_boundaryless {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] [BoundarylessManifold I W]
    {o : Manifold.Orientation I W} : ¬ (unknot 2).Presents W o :=
  not_presents_unknot_of_boundaryless (f := 2) (by decide)

/-- Property: a presented manifold is connected. -/
theorem connectedSpace_of_presents {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W} {D : KirbyDiagram}
    (h : D.Presents W o) : ConnectedSpace W :=
  h.connectedSpace

/-- Property: a diagram presents what is oriented diffeomorphic to what it presents. -/
theorem presents_of_diffeomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
    [IsManifold I' ∞ W'] {o' : Manifold.Orientation I' W'} {D : KirbyDiagram}
    (h : D.Presents W o) (hd : o.Diffeomorphic o') : D.Presents W' o' :=
  h.of_oriented_diffeomorphic hd

/-- Non-example: the unknot with framing `1` does not present the projective plane with the
orientation opposite to the complex one. -/
theorem not_presents_projectivePlane_reversed :
    ¬ (unknot 1).Presents Kirby.ProjectivePlane (-Kirby.ProjectivePlane.orientation) :=
  fun ⟨_, ⟨e, δ, hiso, hfr, hdot⟩, hD⟩ => not_isDottedPresentation_projectivePlane_reversed
    (Set.eq_empty_of_forall_notMem fun j hj => ((hdot j).1 hj).elim) ⟨e, δ, hiso, hfr⟩ hD

/-- Non-example: the unknot with framing `1` does not present the 4-sphere, with either
orientation: the Euler characteristic is `3`, not `2`. -/
theorem not_presents_sphere_unknot_one
    (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    ¬ (unknot 1).Presents (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o :=
  fun ⟨_, ⟨e, δ, hiso, hfr, hdot⟩, hD⟩ => not_isDottedPresentation_sphere
    (Set.eq_empty_of_forall_notMem fun j hj => ((hdot j).1 hj).elim) ⟨e, δ, hiso, hfr⟩ o hD

/-- Presentation does not depend on the position of the diagram: a reversed unknot with framing
`1` presents the projective plane too. -/
theorem presents_reversed :
    (ofUndotted ⟨Knot.SphereTube.greatCircle.reorient fun _ => true, fun _ => 1⟩).Presents
      Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation := by
  refine presents_projectivePlane.1.of_isIsotopic
    ⟨Equiv.refl _, fun _ => true, Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_),
      fun _ => rfl, fun _ => Iff.rfl⟩
  show Knot.SphereTube.greatCircle i (Knot.Link.flip true (Knot.Link.flip true t)) = _
  rw [Knot.Link.flip_flip]
  rfl

/-- Value: a dot on the great circle `{z = 0}`, which is not in standard position, presents
`S¹ × S³` too. -/
theorem presents_rotated (o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    dottedRotated.Presents (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o :=
  (presents_circle_prod_sphere o).of_isIsotopic
    ⟨Equiv.refl _, fun _ => false, (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl)).trans
      (Kirby.isotopic_rotate_swapPairs Knot.SphereTube.greatCircle).symm,
      fun _ => rfl, fun _ => Iff.rfl⟩

/-- Value: a dotted circle and a meridian with framing `0` are a cancelling pair of a 1-handle and
a 2-handle and present the 4-sphere. -/
theorem presents_cancellingPair :
    ∃ (D : KirbyDiagram) (i j : Fin D.numComponents)
      (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)),
      D.numComponents = 2 ∧ i ∈ D.dotted ∧ j ∉ D.dotted ∧ D.link.framing j = 0 ∧
        D.link.toLink.sphereLinkingNumber i j ≠ 0 ∧
        D.Presents (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o := by
  obtain ⟨d, h1, h2, h3, h4, -⟩ := isSplitUnknot_greatCircle
  obtain ⟨o, ho⟩ := exists_isDottedPresentation_complexHopf
  let D : KirbyDiagram := ⟨2, ⟨Kirby.complexHopf, fun _ => 0⟩, {(0 : Fin 2)}, fun _ _ => rfl,
    fun _ => d, fun i (hi : i = 0) => hi ▸
      ⟨h1, h2, h3, fun t => (h4 t).trans (Kirby.complexHopf_zero t).symm⟩,
    fun i (hi : i = 0) j (hj : j = 0) h => absurd (hi.trans hj.symm) h⟩
  refine ⟨D, (0 : Fin 2), (1 : Fin 2), o, rfl, rfl,
    fun h => absurd (Set.mem_singleton_iff.1 h) (by decide : (1 : Fin 2) ≠ 0), rfl, ?_,
    presents_of_isDottedPresentation ho⟩
  show Kirby.complexHopf.sphereLinkingNumber 0 1 ≠ 0
  rw [Kirby.sphereLinkingNumber_complexHopf]
  decide

/-- Non-example: no diagram presents ℝ⁴, which is not compact. -/
theorem not_presents_euclidean (D : KirbyDiagram)
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    ¬ D.Presents (EuclideanSpace ℝ (Fin 4)) o := fun h => by
  have := h.compactSpace
  exact noncompact_univ (EuclideanSpace ℝ (Fin 4)) isCompact_univ

/-- For no copies of `S¹ × S²` the boundary to compare with is the 3-sphere. -/
theorem frontier_model_zero :
    frontier (Trisection.model 0) = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [Model.frontier_model]
  ext q
  show Model.height 0 q = 0 ↔ _
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg q) two_ne_zero]
  simp [Model.height, Surface.StandardModel.profile, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  constructor <;> intro h <;> linarith

/-- Value: a framed knot presents a handlebody with boundary, and this boundary is the result of
surgery on it. -/
theorem exists_presents_of_isSurgery
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {o : Manifold.Orientation I M} (hM : Kirby.IsSurgery L M o) :
    ∃ W : Manifold.OrientedManifold.{0} (𝓡∂ 4),
      (ofUndotted L).Presents W.carrier W.orientation ∧
        Nonempty (M ≃ₜ (𝓡∂ 4).boundary W.carrier) :=
  let ⟨W, hW, he⟩ := exists_isDottedPresentation_trace hM
  ⟨W, presents_of_isDottedPresentation hW, he⟩

/-- Example: the unknot with framing `1` or `-1` is closed: its handlebody has the 3-sphere as
boundary. -/
theorem isClosed_unknot_one : (unknot 1).IsClosed ∧ (unknot (-1)).IsClosed := by
  refine ⟨?_, ?_⟩
  · obtain ⟨W, hW, ⟨e⟩⟩ := exists_presents_of_isSurgery Kirby.isSurgery_greatCircle_one
    exact ⟨W, hW, 0, ⟨e.symm.trans (Homeomorph.setCongr frontier_model_zero.symm)⟩⟩
  · obtain ⟨W, hW, ⟨e⟩⟩ := exists_presents_of_isSurgery Kirby.isSurgery_greatCircle_neg_one
    exact ⟨W, hW, 0, ⟨e.symm.trans (Homeomorph.setCongr frontier_model_zero.symm)⟩⟩

/-- Example: the empty diagram is closed. -/
theorem isClosed_empty : empty.IsClosed := by
  refine ⟨⟨Manifold.ClosedBall 4, Manifold.ClosedBall.orientation 4⟩, presents_closedBall, 0, ?_⟩
  have hb : Manifold.ClosedBall.val '' (𝓡∂ 4).boundary (Manifold.ClosedBall 4) =
      frontier (Trisection.model 0) := by
    rw [Manifold.ClosedBall.boundary_eq, Model.frontier_model]
    ext q
    have hq : Model.height 0 q = ‖q‖ ^ 2 - 1 := by
      simp [Model.height, Surface.StandardModel.profile, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_four]
      ring
    constructor
    · rintro ⟨x, hx, rfl⟩
      show Model.height 0 x.val = 0
      rw [hq, show ‖x.val‖ = 1 from hx]
      ring
    · intro h
      have h1 : ‖q‖ = 1 := (sq_eq_one_iff.1 (sub_eq_zero.1 (hq.symm.trans h))).resolve_right
        fun h' => by linarith [norm_nonneg q]
      exact ⟨Manifold.ClosedBall.mk q h1.le, h1, rfl⟩
  exact ⟨((Manifold.ClosedBall.isEmbedding_val.homeomorphImage _).trans (Homeomorph.setCongr hb))⟩

/-- Example: the unknot with framing `0` and no dot is closed too: the boundary of its handlebody
is `S¹ × S²`, so there may be more summands than dots. -/
theorem isClosed_unknot_zero : (unknot 0).IsClosed := by
  obtain ⟨W, hW, ⟨e⟩⟩ := exists_presents_of_isSurgery (Kirby.isSurgery_greatCircle_zero
    (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)))
  obtain ⟨e'⟩ := OneHandlebody.nonempty_homeomorph_frontier_model_one
  exact ⟨W, hW, 1, ⟨e.symm.trans e'⟩⟩

/-- Example: the dotted unknot presents `S¹ × B³`, as the model with one hole, and is closed: the
boundary is `S¹ × S²`. -/
theorem isClosed_dottedUnknot : dottedUnknot.IsClosed := by
  let := OneHandlebody.chartedSpace 1
  have := OneHandlebody.isManifold 1
  obtain ⟨o, ho⟩ := exists_isDottedPresentation_model_one
  exact ⟨⟨Trisection.model 1, o⟩, presents_of_isDottedPresentation ho, 1,
    OneHandlebody.nonempty_homeomorph_boundary 1⟩

/-- The boundary of a handlebody presented by the unknot with a framing `f ≠ 0`, in any
position, is the lens space `L(|f|, 1)`. -/
theorem nonempty_homeomorph_lensSpace {f : ℤ} (hf : f ≠ 0)
    (W : Manifold.OrientedManifold.{0} (𝓡∂ 4)) (h : (unknot f).Presents W.carrier W.orientation)
    (hne : ((𝓡∂ 4).boundary W.carrier).Nonempty) :
    Nonempty (Manifold3.LensSpace f.natAbs 1 ≃ₜ (𝓡∂ 4).boundary W.carrier) := by
  obtain ⟨D, ⟨e, δ, hiso, hfr, hdot⟩, hD⟩ := h
  obtain ⟨M, _, _, _, o, -, hM⟩ := Kirby.exists_isSurgery_of_intFramedLink
    (⟨Knot.SphereTube.greatCircle, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  obtain ⟨eL⟩ := Kirby.IsSurgery.nonempty_homeomorph_lensSpace_natAbs hf hM
  obtain ⟨eM⟩ := nonempty_homeomorph_boundary_of_isSurgery (L' := D.link) ⟨e, δ, hiso, hfr⟩
    (Set.eq_empty_of_forall_notMem fun j hj => ((hdot j).1 hj).elim) hD hne hM
  exact ⟨eL.trans eM⟩

/-- The choice of the handlebody in `IsClosed` does not matter: two handlebodies presented by one
framed knot without dots have homeomorphic boundaries. -/
theorem nonempty_homeomorph_boundary
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (W W' : Manifold.OrientedManifold.{0} (𝓡∂ 4))
    (h : (ofUndotted L).Presents W.carrier W.orientation)
    (h' : (ofUndotted L).Presents W'.carrier W'.orientation)
    (hne : ((𝓡∂ 4).boundary W.carrier).Nonempty) (hne' : ((𝓡∂ 4).boundary W'.carrier).Nonempty) :
    Nonempty ((𝓡∂ 4).boundary W.carrier ≃ₜ (𝓡∂ 4).boundary W'.carrier) := by
  obtain ⟨M, _, _, _, o, -, hM⟩ := Kirby.exists_isSurgery_of_intFramedLink L
  obtain ⟨D, ⟨e, δ, hiso, hfr, hdot⟩, hD⟩ := h
  obtain ⟨D', ⟨e', δ', hiso', hfr', hdot'⟩, hD'⟩ := h'
  obtain ⟨f⟩ := nonempty_homeomorph_boundary_of_isSurgery (L' := D.link) ⟨e, δ, hiso, hfr⟩
    (Set.eq_empty_of_forall_notMem fun j hj => ((hdot j).1 hj).elim) hD hne hM
  obtain ⟨f'⟩ := nonempty_homeomorph_boundary_of_isSurgery (L' := D'.link) ⟨e', δ', hiso', hfr'⟩
    (Set.eq_empty_of_forall_notMem fun j hj => ((hdot' j).1 hj).elim) hD' hne' hM
  exact ⟨f.symm.trans f'⟩

/-- Property: closedness is invariant under isotopy. -/
theorem isClosed_iff_of_isIsotopic {D D' : KirbyDiagram} (h : D.IsIsotopic D') :
    D.IsClosed ↔ D'.IsClosed :=
  KirbyDiagram.isClosed_iff_of_isIsotopic h

/-- Non-examples: no unknot with framing beyond `±1` is closed. -/
theorem not_isClosed_unknot_of_two_le {f : ℤ} (hf : 2 ≤ |f|) : ¬ (unknot f).IsClosed :=
  KirbyDiagram.not_isClosed_unknot hf

/-- Non-example: the unknot with framing `2` is not closed: the fundamental group of its
boundary has two elements, and that of a connected sum of copies of `S¹ × S²` one or infinitely
many. -/
theorem not_isClosed_unknot_two : ¬ (unknot 2).IsClosed := by
  rintro ⟨W, h, k, ⟨eB⟩⟩
  have hne : ((𝓡∂ 4).boundary W.carrier).Nonempty := by
    obtain ⟨x, hx⟩ := (Model.isPathConnected_frontier k).nonempty
    exact ⟨_, (eB.symm ⟨x, hx⟩).2⟩
  obtain ⟨e⟩ := nonempty_homeomorph_lensSpace (f := 2) (by decide) W h hne
  let E := e.trans eB
  have hcard : ∀ x, Nat.card (FundamentalGroup (frontier (Trisection.model k)) x) = 2 := fun x => by
    obtain ⟨P, rfl⟩ := E.surjective x
    rw [← Manifold3.LensSpace.Sanity.card_fundamentalGroup 2 (by norm_num) 1
      (isCoprime_one_right) P]
    exact (Nat.card_congr
        (FundamentalGroup.mulEquivOfHomotopyEquiv E.toHomotopyEquiv P).toEquiv).symm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 := frontier_model_zero
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    obtain ⟨x, hx⟩ := (Model.isPathConnected_frontier 0).nonempty
    have h2 := hcard ⟨x, hx⟩
    rw [Nat.card_congr (FundamentalGroup.mulEquivOfHomotopyEquiv
      (Homeomorph.setCongr h0).toHomotopyEquiv _).toEquiv, Nat.card_unique] at h2
    exact absurd h2 (by norm_num)
  · obtain ⟨x, hx⟩ := Model.infinite_fundamentalGroup_frontier hk
    have h2 := hcard x
    rw [Nat.card_eq_zero_of_infinite] at h2
    exact absurd h2 (by norm_num)

end

end HandleCalculus.KirbyDiagramSanity
