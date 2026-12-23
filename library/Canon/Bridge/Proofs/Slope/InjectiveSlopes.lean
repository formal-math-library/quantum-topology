import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Slope.BoundarySlope
import Canon.Bridge.Proofs.Slope.StateInjective
import Canon.Bridge.Proofs.Slope.StateSurface
import Canon.Other.Proofs.Lemmas.Knot.BoundarySlopeIsotopy
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Knot.Unknot.BoundarySlope
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CrossinglessSlope

/-!
# Boundary slopes of adequate diagrams

Boundary slopes of surfaces that are in addition boundary π₁-injective pass along isotopies and
mirror images and are boundary slopes in the sense of `Knot.IsBoundarySlope`. Those of the state
surfaces are of this kind, so an `A`-adequate diagram gives the slope `-2 c₋` and a `B`-adequate
one the slope `2 c₊`.

## Main definitions

* `Canon.injectiveBoundarySlopes K`: slopes of boundary π₁-injective essential surfaces.

## Main results

* `Canon.LinkDiagram.Represents.neg_two_numNegative_mem_injectiveBoundarySlopes`,
  `Canon.LinkDiagram.Represents.two_numPositive_mem_injectiveBoundarySlopes`.
* `Diagram.PD.IsDiagramOfSphere.isBoundarySlope_neg_two_mul`,
  `Diagram.PD.IsDiagramOfSphere.isBoundarySlope_two_mul`.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Canon

/-- The boundary slopes of the boundary π₁-injective essential surfaces in the exteriors of the
preferred tubes about a knot. -/
def injectiveBoundarySlopes (K : Set SphereThree) : Set (OnePoint ℚ) :=
  slopesInPreferredTubes K fun hτ s => ∃ S, HasBoundarySlope hτ S s ∧ IsBoundaryPi1Injective S

/-- An orientation preserving homeomorphism of the sphere carries these slopes along. -/
theorem injectiveBoundarySlopes_subset_of_homeomorph (K : Set SphereThree)
    (h : SphereThree ≃ₜ SphereThree)
    (hh : IsOrientationPreservingEmbedding fun q : (Set.univ : Set SphereThree) => h q) :
    injectiveBoundarySlopes K ⊆ injectiveBoundarySlopes (h '' K) := by
  rintro r ⟨τ, hτ, ho, hn, rfl, S, hS, hb⟩
  have hmem : ∀ x, x ∈ knotExterior τ ↔ h x ∈ knotExterior (h ∘ τ) := fun x => by
    simp only [tubeExterior, iUnion_const, image_comp, mem_compl_iff, h.injective.mem_set_image]
  exact ⟨h ∘ τ, hτ.homeomorph_comp h, ho.homeomorph_comp hh, hn.homeomorph_comp h,
    tubeCore_homeomorph_comp τ h, _, hS.image (hτ.homeomorph_comp h) (h.subtype hmem)
      (ψ := Homeomorph.refl Torus) (fun C hC => by simpa using hC) fun t => Subtype.ext rfl,
    hb.image _⟩

/-- Isotopic knots have the same such slopes. -/
theorem injectiveBoundarySlopes_eq_of_isIsotopic {L L' : Link} (h : L.IsIsotopic L') :
    injectiveBoundarySlopes L.sphereImage = injectiveBoundarySlopes L'.sphereImage := by
  have key : ∀ {L L' : Link}, L.IsIsotopic L' →
      injectiveBoundarySlopes L.sphereImage ⊆ injectiveBoundarySlopes L'.sphereImage := by
    rintro L L' ⟨e, ψ, g, H⟩
    have himg : ψ.sphereHomeomorph '' L.sphereImage = L'.sphereImage := by
      rw [Link.sphereImage, Link.sphereImage, ← Link.image_eq_of_isotopy e ψ g H, Set.image_image,
        Set.image_image]
      simp [AmbientIsotopy.sphereHomeomorph_toSphereThree]
    exact himg ▸ injectiveBoundarySlopes_subset_of_homeomorph _ ψ.sphereHomeomorph
      ψ.isOrientationPreservingEmbedding_sphereHomeomorph
  exact (key h).antisymm (key h.symm)

/-- Ambient isotopic images have the same such slopes. -/
theorem injectiveBoundarySlopes_eq_of_areAmbientIsotopic {A B : Set SphereThree}
    (h : AreAmbientIsotopic A B) : injectiveBoundarySlopes A = injectiveBoundarySlopes B := by
  have key : ∀ {A B : Set SphereThree}, AreAmbientIsotopic A B →
      injectiveBoundarySlopes A ⊆ injectiveBoundarySlopes B := by
    rintro A _ ⟨g, hg, rfl⟩
    exact injectiveBoundarySlopes_subset_of_homeomorph A g hg.isOrientationPreservingEmbedding
  exact (key h).antisymm (key h.symm)

/-- Mirroring negates these slopes. -/
theorem neg_mem_injectiveBoundarySlopes_mirror {L : Link} {r : ℚ}
    (h : (r : OnePoint ℚ) ∈ injectiveBoundarySlopes L.sphereImage) :
    ((-r : ℚ) : OnePoint ℚ) ∈ injectiveBoundarySlopes L.mirror.sphereImage := by
  obtain ⟨τ, hτ, ho, hn, hK, S, hS, hb⟩ := h
  have hτ' := isTube_mirrorTube hτ
  exact ⟨_, hτ', isOrientationPreservingTube_mirrorTube ho, isSeifertFramed_mirrorTube hn,
    by rw [tubeCore_mirrorTube, hK, Link.sphereImage_mirror],
    mirrorExterior τ '' S, hS.image hτ' (mirrorExterior τ) (ψ := meridianFlip)
      (fun C hC => hC.meridianFlip) (boundaryTorus_mirrorTube hτ), hb.image _⟩

/-- The meridian disc of the exterior of the standard tube is boundary π₁-injective, as it is
simply connected and its rim is path connected. -/
theorem isBoundaryPi1Injective_exteriorMeridianDisc :
    IsBoundaryPi1Injective exteriorMeridianDisc := by
  intro a b ha hb α _
  let h := ((standardExteriorHomeomorph.image {p | p.1 = 1}).symm).trans (meridianLevelHomeomorph 1)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace exteriorMeridianDisc := h.contractibleSpace
  have hbd : ∀ x : exteriorMeridianDisc, x ∈ manifoldBoundary 2 exteriorMeridianDisc ↔
      (h x : EuclideanSpace ℝ (Fin 2)) ∈ sphere 0 1 := fun x =>
    ((OpenPartialHomeomorph.mem_manifoldBoundary_iff h.toOpenPartialHomeomorph
      (mem_univ x)).trans mem_manifoldBoundary_closedBall_iff).trans
      mem_sphere_zero_iff_norm.symm
  obtain ⟨γ, hγ⟩ := (isPathConnected_sphere (E := EuclideanSpace ℝ (Fin 2))
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
    zero_le_one).joinedIn _ ((hbd a).1 ha) _ ((hbd b).1 hb)
  let γ' : C(unitInterval, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun t => ⟨γ t, sphere_subset_closedBall (hγ t)⟩, γ.continuous.subtype_mk _⟩
  let β : Path a b :=
    { toFun := fun t => h.symm (γ' t)
      continuous_toFun := h.symm.continuous.comp γ'.continuous
      source' := h.symm_apply_eq.2 (Subtype.ext γ.source)
      target' := h.symm_apply_eq.2 (Subtype.ext γ.target) }
  refine ⟨β, fun t => (hbd _).2 ?_, SimplyConnectedSpace.paths_homotopic _ _⟩
  show (h (h.symm (γ' t)) : EuclideanSpace ℝ (Fin 2)) ∈ sphere 0 1
  rw [h.apply_symm_apply]
  exact hγ t

/-- The unknot has the slope `0` among these. -/
theorem Link.IsUnknot.zero_mem_injectiveBoundarySlopes {L : Link} (h : L.IsUnknot) :
    ((0 : ℚ) : OnePoint ℚ) ∈ injectiveBoundarySlopes L.sphereImage := by
  obtain ⟨r, hr⟩ := h
  rw [← Link.sphereImage_reverseComponents L r, injectiveBoundarySlopes_eq_of_isIsotopic hr,
    show (Link.unlink 1).sphereImage = standardCircle from Knot.sphereImage_unknot]
  exact ⟨standardTube, isTube_standardTube,
    UnknotPeriphery.isOrientationPreservingTube_standardTube,
    UnknotPeriphery.isSeifertFramed_standardTube, tubeCore_standardTube, exteriorMeridianDisc,
    hasBoundarySlope_exteriorMeridianDisc, isBoundaryPi1Injective_exteriorMeridianDisc⟩

namespace LinkDiagram.Represents

variable {D : LinkDiagram} {K : Knot}

/-- An `A`-adequate diagram of a knot gives the slope `-2 c₋`. -/
theorem neg_two_numNegative_mem_injectiveBoundarySlopes (hD : D.Represents K.1)
    (hA : D.IsAAdequate) :
    (((-2 * (D.numNegative : ℤ) : ℤ) : ℚ) : OnePoint ℚ) ∈
      injectiveBoundarySlopes K.1.sphereImage := by
  rcases Nat.eq_zero_or_pos D.numCrossings with h | h
  · have hn : D.numNegative = 0 := by
      have := D.numPositive_add_numNegative
      omega
    have hK : K.1.IsUnknot := by
      by_contra hK
      have := hD.numCrossings_pos K.2 hK
      omega
    simpa [hn] using hK.zero_mem_injectiveBoundarySlopes
  · have : Nonempty (Fin D.numCrossings) := ⟨⟨0, h⟩⟩
    obtain ⟨K', hiso, ⟨X⟩⟩ := StateSurface.exists_crossings K hD
    rw [injectiveBoundarySlopes_eq_of_isIsotopic hiso]
    obtain ⟨τ, F, hτ, ho, hsf, hK, -, -, -, hS, hb⟩ := X.exists_rayTube
      hD.choose_spec.2.isPlanar hA (hD.isKnotDiagram_iff.2 K.2).isConnected
    exact ⟨τ, hτ, ho, hsf, hK, _, hS, hb⟩

/-- A `B`-adequate diagram of a knot gives the slope `2 c₊`. -/
theorem two_numPositive_mem_injectiveBoundarySlopes (hD : D.Represents K.1) (hB : D.IsBAdequate) :
    (((2 * (D.numPositive : ℤ) : ℤ) : ℚ) : OnePoint ℚ) ∈
      injectiveBoundarySlopes K.1.sphereImage := by
  have h := neg_mem_injectiveBoundarySlopes_mirror
    (neg_two_numNegative_mem_injectiveBoundarySlopes (K := ⟨K.1.mirror, K.2⟩) hD.mirror
      (isAAdequate_mirror_iff.2 hB))
  simpa [Link.mirror_mirror, numNegative_mirror] using h

end LinkDiagram.Represents

end Canon

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- An integral slope of a boundary π₁-injective essential surface is a boundary slope. -/
theorem isBoundarySlope_of_mem_injectiveBoundarySlopes {a : ℤ}
    (h : ((a : ℚ) : OnePoint ℚ) ∈ Canon.injectiveBoundarySlopes K.carrier) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K a 1 := by
  obtain ⟨τ, hτ, ho, hn, hK, S, hS, hb⟩ := h
  exact isBoundarySlope_of_ofRat ho hn hK hS hb one_ne_zero (by simp)

end Knot

namespace Diagram.PD

variable {P : PD} {o : P.Orientation}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The surface of the all-`A` state of an `A`-adequate diagram with `c₋` negative crossings gives
the knot the boundary slope `-2 c₋`. -/
theorem IsDiagramOfSphere.isBoundarySlope_neg_two_mul (h : P.IsDiagramOfSphere o K)
    (hA : P.IsAAdequate) :
    Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K
      (-2 * ((Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = -1).card : ℤ)) 1 := by
  obtain ⟨L, hL, hrep⟩ := isDiagramOfSphere_iff_represents.1 h
  refine Knot.isBoundarySlope_of_mem_injectiveBoundarySlopes ?_
  rw [Canon.injectiveBoundarySlopes_eq_of_areAmbientIsotopic hL.areAmbientIsotopic_carrier,
    ← Knot.Link.sphereImage_toPeriodOne, ← numNegative_toLinkDiagram]
  exact Canon.LinkDiagram.Represents.neg_two_numNegative_mem_injectiveBoundarySlopes
    (K := L.toPeriodOneKnot) hrep ((isAAdequate_toLinkDiagram_iff P o).2 hA)

/-- The surface of the all-`B` state of a `B`-adequate diagram with `c₊` positive crossings gives
the knot the boundary slope `2 c₊`. -/
theorem IsDiagramOfSphere.isBoundarySlope_two_mul (h : P.IsDiagramOfSphere o K)
    (hB : P.IsBAdequate) :
    Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K
      (2 * ((Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = 1).card : ℤ)) 1 := by
  obtain ⟨L, hL, hrep⟩ := isDiagramOfSphere_iff_represents.1 h
  refine Knot.isBoundarySlope_of_mem_injectiveBoundarySlopes ?_
  rw [Canon.injectiveBoundarySlopes_eq_of_areAmbientIsotopic hL.areAmbientIsotopic_carrier,
    ← Knot.Link.sphereImage_toPeriodOne, ← numPositive_toLinkDiagram]
  exact Canon.LinkDiagram.Represents.two_numPositive_mem_injectiveBoundarySlopes
    (K := L.toPeriodOneKnot) hrep ((isBAdequate_toLinkDiagram_iff P o).2 hB)

end Diagram.PD

end
