/-
Jones slopes and boundary slopes of connected sums of knots of the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.ConnectedSum
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.Slope.BoundarySlope
import Canon.Bridge.Proofs.Slope.DiagramColoredJones
import Canon.Bridge.Proofs.Slope.OrientableSlope
import Canon.Knot.SphereConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Main
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateSlopes
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConnectedSumColoredJones
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Slope.JonesSlope

/-!
# Jones slopes and boundary slopes of connected sums

The Jones slopes of a diagram of a knot of the 3-sphere are the degree slopes of any code of the
other part of the library of a knot of space isotopic to it, so those of a connected sum are sums of Jones
slopes of the summands.  The slopes of connected two-sided surfaces depend only on the image up to
ambient isotopy, are boundary slopes, and add under connected sum.

## Main results

* `Diagram.PD.IsDiagramOfSphere.jonesSlopes_eq_degreeSlopes`,
  `Diagram.PD.IsDiagramOfSphere.lowerJonesSlopes_eq_degreeSlopes`.
* `Knot.IsSphereConnectedSum.exists_add_of_mem_jonesSlopes`.
* `Knot.IsSphereConnectedSum.add_isBoundarySlope`.
-/

open Filter Set Topology
open scoped Manifold

noncomputable section

namespace Canon

/-- An orientation preserving homeomorphism of the sphere carries orientable slopes along. -/
theorem orientableBoundarySlopes_subset_of_homeomorph (K : Set SphereThree)
    (h : SphereThree ≃ₜ SphereThree)
    (hh : IsOrientationPreservingEmbedding fun q : (Set.univ : Set SphereThree) => h q) :
    orientableBoundarySlopes K ⊆ orientableBoundarySlopes (h '' K) := by
  rintro r ⟨τ, hτ, ho, hn, rfl, S, ⟨hc, h2, hb⟩, hS⟩
  have hmem : ∀ x, x ∈ knotExterior τ ↔ h x ∈ knotExterior (h ∘ τ) := fun x => by
    simp only [tubeExterior, iUnion_const, image_comp, mem_compl_iff, h.injective.mem_set_image]
  exact ⟨h ∘ τ, hτ.homeomorph_comp h, ho.homeomorph_comp hh, hn.homeomorph_comp h,
    tubeCore_homeomorph_comp τ h, h.subtype hmem '' S,
    ⟨hc.image _ (h.subtype hmem).continuous.continuousOn, h2.image _, hb.image _⟩,
    hS.image (hτ.homeomorph_comp h) (h.subtype hmem)
      (ψ := Homeomorph.refl Torus) (fun C hC => by simpa using hC) fun t => Subtype.ext rfl⟩

/-- Ambient isotopic images have the same orientable slopes. -/
theorem orientableBoundarySlopes_eq_of_areAmbientIsotopic {A B : Set SphereThree}
    (h : AreAmbientIsotopic A B) : orientableBoundarySlopes A = orientableBoundarySlopes B := by
  have key : ∀ {A B : Set SphereThree}, AreAmbientIsotopic A B →
      orientableBoundarySlopes A ⊆ orientableBoundarySlopes B := by
    rintro A _ ⟨g, hg, rfl⟩
    exact orientableBoundarySlopes_subset_of_homeomorph A g hg.isOrientationPreservingEmbedding
  exact (key h).antisymm (key h.symm)

end Canon

namespace Diagram.PD.IsDiagramOfSphere

open LinkPoly

variable {P : PD} {o : P.Orientation}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The Jones slopes of a diagram of a knot are the slopes of the highest degree of any code of a
knot of space isotopic to it. -/
theorem jonesSlopes_eq_degreeSlopes (h : P.IsDiagramOfSphere o K) (hL : K.IsotopicB L.toSphere)
    {E : Canon.LinkDiagram} (hE : E.Represents L.toPeriodOne) :
    Slope.jonesSlopes P o = Canon.degreeSlopes fun n => Canon.maxQDegree (E.coloredJones n) := by
  have hfun : (fun n : ℕ => Canon.maxQDegree (E.coloredJones n)) =
      fun n : ℕ => Canon.maxQDegree ((P.toLinkDiagram o).coloredJones n) := funext fun n => by
    rw [coloredJones_toLinkDiagram P o h.card_component, ← h.coloredJones_eq hL hE]
  rw [hfun, ← (P.toLinkDiagram o).degreeSlopes_reducedMax]
  refine Set.ext fun x => ?_
  simp only [Slope.jonesSlopes, Canon.degreeSlopes, mem_ofPred_eq,
    (cableBracketsAgree_toLinkDiagram P o).maxQDegree_coloredJonesRatio_eq
      (P.writhe_toLinkDiagram o).symm h.card_component]
  push_cast
  rfl

/-- The lower Jones slopes of a diagram of a knot are the slopes of the lowest degree of any code
of a knot of space isotopic to it. -/
theorem lowerJonesSlopes_eq_degreeSlopes (h : P.IsDiagramOfSphere o K)
    (hL : K.IsotopicB L.toSphere) {E : Canon.LinkDiagram} (hE : E.Represents L.toPeriodOne) :
    Slope.lowerJonesSlopes P o =
      Canon.degreeSlopes fun n => Canon.minQDegree (E.coloredJones n) := by
  have hfun : (fun n : ℕ => Canon.minQDegree (E.coloredJones n)) =
      fun n : ℕ => Canon.minQDegree ((P.toLinkDiagram o).coloredJones n) := funext fun n => by
    rw [coloredJones_toLinkDiagram P o h.card_component, ← h.coloredJones_eq hL hE]
  rw [hfun, ← (P.toLinkDiagram o).degreeSlopes_reducedMin]
  refine Set.ext fun x => ?_
  simp only [Slope.lowerJonesSlopes, Canon.degreeSlopes, mem_ofPred_eq,
    (cableBracketsAgree_toLinkDiagram P o).minQDegree_coloredJonesRatio_eq
      (P.writhe_toLinkDiagram o).symm h.card_component]
  push_cast
  rfl

end Diagram.PD.IsDiagramOfSphere

namespace Knot

variable {K₁ K₂ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A Jones slope of a connected sum, from the highest or from the lowest degree, is the sum of
Jones slopes of the same kind of the summands. -/
theorem IsSphereConnectedSum.exists_add_of_mem_jonesSlopes (hK : IsSphereConnectedSum K₁ K₂ K)
    {D₁ D₂ D : Diagram.PD} {o₁ : D₁.Orientation} {o₂ : D₂.Orientation} {o : D.Orientation}
    (h₁ : D₁.IsDiagramOfSphere o₁ K₁) (h₂ : D₂.IsDiagramOfSphere o₂ K₂)
    (h : D.IsDiagramOfSphere o K) :
    (∀ x ∈ Slope.jonesSlopes D o,
      ∃ a ∈ Slope.jonesSlopes D₁ o₁, ∃ b ∈ Slope.jonesSlopes D₂ o₂, x = a + b) ∧
    ∀ x ∈ Slope.lowerJonesSlopes D o,
      ∃ a ∈ Slope.lowerJonesSlopes D₁ o₁, ∃ b ∈ Slope.lowerJonesSlopes D₂ o₂, x = a + b := by
  obtain ⟨k₁, k₂, k, hk₁, hk₂, hk, hsum⟩ := hK
  obtain ⟨E, E₁, E₂, hE₁, hE₂, hE, -⟩ :=
    Canon.Knot.exists_diagrams_of_isConnectedSum hsum.toPeriodOneKnot
  rw [h₁.jonesSlopes_eq_degreeSlopes hk₁ hE₁, h₂.jonesSlopes_eq_degreeSlopes hk₂ hE₂,
    h.jonesSlopes_eq_degreeSlopes hk hE, h₁.lowerJonesSlopes_eq_degreeSlopes hk₁ hE₁,
    h₂.lowerJonesSlopes_eq_degreeSlopes hk₂ hE₂, h.lowerJonesSlopes_eq_degreeSlopes hk hE]
  exact hsum.toPeriodOneKnot.exists_add_of_mem_degreeSlopes hE₁ hE₂ hE

/-- Boundary slopes other than the meridian add under connected sum. -/
theorem IsSphereConnectedSum.add_isBoundarySlope (hK : IsSphereConnectedSum K₁ K₂ K)
    {a₁ b₁ a₂ b₂ : ℤ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h₁ : IsBoundarySlope (Manifold.sphereOrientation 3) K₁ a₁ b₁)
    (h₂ : IsBoundarySlope (Manifold.sphereOrientation 3) K₂ a₂ b₂) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K (a₁ / b₁ + a₂ / b₂ : ℚ).num
      (a₁ / b₁ + a₂ / b₂ : ℚ).den := by
  obtain ⟨k₁, k₂, k, hk₁, hk₂, hk, hsum⟩ := hK
  have key : ∀ {A : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}, A.IsotopicB B.toSphere →
      Canon.orientableBoundarySlopes A.carrier =
        Canon.orientableBoundarySlopes B.toPeriodOneKnot.1.sphereImage := fun {A B} hAB => by
    rw [Canon.orientableBoundarySlopes_eq_of_areAmbientIsotopic hAB.areAmbientIsotopic_carrier]
    exact congrArg _ (Link.sphereImage_toPeriodOne B).symm
  have hmem := hsum.toPeriodOneKnot.add_mem_orientableBoundarySlopes
    (key hk₁ ▸ h₁.mem_orientableBoundarySlopes hb₁) (key hk₂ ▸ h₂.mem_orientableBoundarySlopes hb₂)
  rw [← key hk] at hmem
  obtain ⟨τ, hτ, ho, hn, hcore, S, hS, hslope⟩ := hmem
  exact isBoundarySlope_of_ofRat ho hn hcore hslope hS.2.2 (by exact_mod_cast Rat.den_nz _)
    (by rw [Int.cast_natCast, Rat.num_div_den])

end Knot
