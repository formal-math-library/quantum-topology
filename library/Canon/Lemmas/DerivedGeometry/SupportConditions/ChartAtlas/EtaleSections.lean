import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.EtalePoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Sections of étale coverings of closed points

## Main result

* `DerivedGeometry.DiscretePoint.nonempty_edge_of_covering`: a point over an algebraically closed
  field lies under each of its étale coverings.
-/

noncomputable section

universe u

open Simplicial SSet

namespace DerivedGeometry

/-- A faithfully flat algebra of finite type over an algebraically closed field has a point. -/
theorem exists_algHom_comp_eq_id {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (hA : Function.Bijective (algebraMap k A))
    (f : A →ₐ[k] B) (hf : f.toRingHom.FiniteType) (hf' : f.toRingHom.FaithfullyFlat) :
    ∃ g : B →ₐ[k] A, g.comp f = AlgHom.id k A := by
  let i := AlgEquiv.ofBijective (Algebra.ofId k A) hA
  have h₀ : (algebraMap k A).FiniteType := .of_surjective _ hA.2
  have : Algebra.FiniteType k B :=
    RingHom.finiteType_algebraMap.1 (f.comp_algebraMap ▸ hf.comp h₀)
  have : Nontrivial A := i.toEquiv.symm.nontrivial
  have : Nontrivial B := (RingHom.FaithfullyFlat.injective hf').nontrivial
  obtain ⟨φ⟩ := exists_algHom_of_isAlgClosed (k := k) (R := B)
  refine ⟨(Algebra.ofId k A).comp φ, AlgHom.ext fun a => ?_⟩
  obtain ⟨r, rfl⟩ := hA.2 a
  simp

/-- **Étale coverings of points over an algebraically closed field** have sections. -/
theorem DiscretePoint.nonempty_edge_of_covering {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {E : SSet.{u + 1}} {p : E ⟶ animatedAlgebras k} (hp : leftFibrations p) {x : DiscretePoint p}
    (hx : Function.Bijective (algebraMap k x.R)) {z : E _⦋0⦌} (e : Edge x.pt z)
    (he : p.app _ e.edge ∈ etaleCoverings k) : Nonempty (Edge z x.pt) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨w, v, hv, hv', ⟨a⟩⟩ := DiscretePoint.exists_etale hp e he
  obtain ⟨φ, hφ⟩ := exists_algHom_comp_eq_id hx (DiscretePoint.hom v).hom
    (.of_finitePresentation hv.finitePresentation) hv'
  obtain ⟨f, -, -⟩ := DiscretePoint.exists_factor hp v (Edge.id x.pt) (φ := CommAlgCat.ofHom φ)
    ((CommAlgCat.hom_ext hφ).trans (DiscretePoint.hom_id x).symm)
  exact ⟨(InfinityCat.exists_compStruct a f).choose⟩

end DerivedGeometry

end
