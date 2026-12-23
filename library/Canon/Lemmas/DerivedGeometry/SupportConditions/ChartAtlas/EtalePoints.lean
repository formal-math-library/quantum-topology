import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Étale coverings of points over ordinary algebras

A point over an ordinary algebra has étale coverings by points over animated algebras.  These may be
taken over ordinary algebras, by a further map to the ring of path components.

## Main result

* `DerivedGeometry.DiscretePoint.exists_etale`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry

/-- **An étale covering of a point over an ordinary algebra** is refined by one over an ordinary
algebra. -/
theorem DiscretePoint.exists_etale {k : Type u} [Field k] [CharZero k] {E : SSet.{u + 1}}
    {p : E ⟶ animatedAlgebras k} (hp : leftFibrations p) {x : DiscretePoint p} {z : E _⦋0⦌}
    (e : Edge x.pt z) (he : p.app _ e.edge ∈ etaleCoverings k) :
    ∃ (w : DiscretePoint p) (v : Edge x.pt w.pt), (DiscretePoint.hom v).hom.toRingHom.Etale ∧
      (DiscretePoint.hom v).hom.toRingHom.FaithfullyFlat ∧ Nonempty (Edge z w.pt) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  let π := animatedAlgebras.piZero k
  obtain ⟨w, hw, a, ha⟩ := exists_edge_discretePoint hp z (𝟙 (pointRing π p z))
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj E) e.toTruncated ≫
      Truncated.HomotopyCategory.homMk a.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e a v).2 hv.symm
  have h : DiscretePoint.hom (y := ⟨w, _, hw⟩) v = x.ringIso.inv ≫ pointMap π p e := by
    rw [DiscretePoint.hom, ← show pointMap π p e ≫ pointMap π p a = pointMap π p v from
      nerve.homEquiv_comp (t.map (p ≫ π)), Category.assoc, ha, Category.comp_id]
  have key {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
      (hP : RingHom.RespectsIso P) (h' : P (animatedAlgebras.piZeroMap (e.map p).edge)) :
      P (DiscretePoint.hom (y := ⟨w, _, hw⟩) v).hom.toRingHom := by
    rw [h]
    exact hP.2 _ (CommAlgCat.algEquivOfIso x.ringIso.symm).toRingEquiv
      ((animatedAlgebras.homEquiv_map_piZero_iff hP (e.map p)).2 h')
  exact ⟨⟨w, _, hw⟩, v, key RingHom.Etale.respectsIso he.1.2,
    key RingHom.FaithfullyFlat.respectsIso he.2.2, ⟨a⟩⟩

end DerivedGeometry
