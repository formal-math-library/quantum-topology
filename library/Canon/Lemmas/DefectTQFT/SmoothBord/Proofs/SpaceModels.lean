/-
Complexes that triangulate three-manifolds with smooth strata are modelled on defect data.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SphereRest
import Canon.Lemmas.DefectTQFT.SmoothBord.LinkOrientation
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.HomeomorphicSpheres
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.LabelledLinks
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SurfaceModels
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.EquivalentOfHomeomorph

/-!
# Triangulated three-manifolds are modelled on defect data

Two complexes of dimension three with a common open part have homeomorphic links at a common vertex
there.  So a complex that triangulates a three-manifold is modelled on defect data where the
manifold has the neighbourhoods that the adjacency maps allow.

## Main results

* `DefectTQFT.StratifiedComplex.isModelledAt_of_isOpenPart_space`
-/

open Set EndProduct OrientedStratified
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

/-- **Space near a vertex.**  If two complexes have a common open part of dimension three, and one
is modelled on defect data at a vertex there, then so is the other. -/
theorem IsModelledAt.of_isOpenPart_zero {D : DefectData.{u} 3}
    {F : (adjacencyLevel.{u} 3).Maps D.Label} (hF : D.IsTriangulationOf F)
    {K Q : StratifiedComplex D.Label 0} {Z : Type} [TopologicalSpace Z]
    {R : Stratification fullSpace 3 Z} {l : Z → Σ i, D.Label i} {f : Z → K.Space} {f' : Z → Q.Space}
    (hf : K.IsOpenPart R l f) (hf' : Q.IsOpenPart R l f') {z : Z} {v w : ℕ}
    (hz : (f z).1 = Pi.single v 1) (hz' : (f' z).1 = Pi.single w 1)
    (hQ : IsModelledAt D.adjacency Q w) : IsModelledAt D.adjacency K v := by
  have hl (z) : K.labelAt (f z) = Q.labelAt (f' z) :=
    (hf.labelAt_eq z).trans (hf'.labelAt_eq z).symm
  have hX := isLabelledSphere_link hf hf' hz hz' hQ
  have hY := isDefectSphere_link_zero hQ
  obtain ⟨k, hk⟩ := exists_isLinkEmbedding hf.isOpenEmbedding hf'.isOpenEmbedding hl hz hz'
  obtain ⟨Φ, hΦ, hΦl⟩ := hX.exists_isProductAbove_of_isEndEmbedding hY.isLabelledSphere
    hk.isOpenEmbedding hk.isEndEmbedding fun q => by rw [pointIndex, pointIndex, hk.labelAt_eq]
  obtain ⟨θ, hθ⟩ := hΦ.exists_homeomorph hk.isEndEmbedding
  have h := hk.isTopIso hf hf' hΦ hΦl θ hθ
  obtain ⟨hlab, hor⟩ := hf.label_eq_and_orient_eq hf' hz hz'
  exact hQ.of_equivalent hlab hor <| SmoothSphere.equivalent_of_homeomorph
    ⟨fun _ => h.isModelledAt hF (isModelledAt_of_isOpenPart_surface hF.1) hY.1,
      hf.exists_equivalent_underlying_link_of_eq hz⟩ hY θ h.labelAt_eq h.orientation

/-- **Triangulated three-manifolds are modelled on the defect data.**  A complex of which a
neighbourhood that adjacency maps allow is an open part is modelled at the vertices there on the
defect data that triangulate these maps. -/
theorem isModelledAt_of_isOpenPart_space {D : DefectData.{u} 3}
    {F : (adjacencyLevel.{u} 3).Maps D.Label} (hF : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 0} {T : Decorated fullSpace D.Label (Euc 3)}
    (hT : T ∈ (adjacencyLevel 3).models F) {f : Euc 3 → P.Space}
    (hf : P.IsOpenPart T.toStratification T.label f) {y : Euc 3} {v : ℕ}
    (hv : (f y).1 = Pi.single v 1) : IsModelledAt D.adjacency P v := by
  obtain ⟨Q, w, q, hQ, hq, Z, _, R, φ, g, z, hφ, hR, rfl, rfl, hg⟩ := exists_hasGerm hF hT y
  exact .of_isOpenPart_zero hF (hf.comp hφ hR) hg hv hq hQ

end DefectTQFT.StratifiedComplex
