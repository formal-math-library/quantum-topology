/-
The links of the vertices in open parts of complexes are labelled spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SphereProduct
import Canon.Lemmas.DefectTQFT.SmoothBord.LinkFrontier
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.LinkOrders
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.OpenPartLinks
import Canon.Lemmas.FurtherNotions.DefectData.SphereSpace

/-!
# The links of the vertices in an open part are labelled spheres

Let two labelled complexes of dimension three have a common open part.  If the one is modelled on
defect data at a vertex there, then the link of the corresponding vertex of the other is a
triangulated sphere with labels.

## Main result

* `DefectTQFT.StratifiedComplex.isLabelledSphere_link`
-/

open OrientedStratified

universe u

namespace DefectTQFT.StratifiedComplex

/-- **The links of the vertices in an open part are labelled spheres**, if another complex with the
same open part is modelled on defect data there. -/
theorem isLabelledSphere_link {Z : Type} [TopologicalSpace Z] {R : Stratification fullSpace 3 Z}
    {D : DefectData.{u} 3} {K Q : StratifiedComplex D.Label 0} {l : Z → Σ i, D.Label i}
    {f : Z → K.Space} {f' : Z → Q.Space} (hf : K.IsOpenPart R l f) (hf' : Q.IsOpenPart R l f')
    {z : Z} {v w : ℕ} (hz : (f z).1 = Pi.single v 1) (hz' : (f' z).1 = Pi.single w 1)
    (hQ : IsModelledAt D.adjacency Q w) : (K.link v).IsLabelledSphere := by
  obtain ⟨o, h⟩ := hf.exists_equivalent_underlying_link_of_eq hz
  have hF := frontier_link hf hf' hz hz' hQ
  refine ⟨?_, fun b hb => nonempty_cyclicOrder_link_of_equivalent h hb, hF,
    hf.isClosedFacets_link hz hF⟩
  obtain ⟨e⟩ := h
  obtain ⟨g⟩ := FurtherNotions.DefectData.nonempty_homeomorph_joinSphere (L := bulkLabels.{u} 3)
    (o := o) (y := ⟨⟨⟩, rfl⟩) (Nat.le_add_left 1 3)
  exact ⟨(Homeomorph.setCongr (FurtherNotions.DefectData.points_underlying _).symm).trans
    (e.toHomeomorph.trans g)⟩

end DefectTQFT.StratifiedComplex
