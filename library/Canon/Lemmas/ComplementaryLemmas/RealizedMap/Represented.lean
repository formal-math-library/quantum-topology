import Canon.Lemmas.ComplementaryLemmas.RealizedMap.CWLift
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SingularWeakEquivalence
import Canon.Lemmas.FurtherNotions.OverLink.ManifoldSection
import Canon.Lemmas.SSet.ClassesTransport

/-!
# Maps to a space whose singular complex is given up to weak equivalence

Let `u` be a weak equivalence from the singular complex of a space `T` to a Kan complex `K`. For a
space `X` of the homotopy type of a CW complex, sending a map `g : X → T` to the composite of its
map of singular complexes with `u` is a bijection from the homotopy classes of maps `X → T` to the
homotopy classes of maps from the singular complex of `X` to `K`.

## Main results

* `ComplementaryLemmas.RealizedMap.exists_section_counit`: the evaluation of singular simplices has a
  section up to homotopy.
* `ComplementaryLemmas.RealizedMap.exists_mk_comp_eq`: every class comes from a map.
* `ComplementaryLemmas.RealizedMap.homotopic_of_mk_comp_eq`: maps with the same class are homotopic.
-/

open CategoryTheory HigherCat CobordismProgram.Realization

namespace ComplementaryLemmas.RealizedMap

variable {X T : TopCat.{0}} (hX : Topology.HasCWHomotopyType X)
include hX

/-- For a space of the homotopy type of a CW complex, the evaluation of the points of the realised
singular complex has a section up to homotopy. -/
theorem exists_section_counit :
    ∃ q : X ⟶ SSet.toTop.obj (TopCat.toSSet.obj X),
      (q ≫ sSetTopAdj.counit.app X).hom.Homotopic (ContinuousMap.id X) := by
  obtain ⟨c, hc⟩ := exists_comp_homotopic hX
    (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit X) (ContinuousMap.id X)
  exact ⟨TopCat.ofHom c, hc⟩

/-- Maps with homotopic maps of singular complexes are homotopic. -/
theorem homotopic_of_mk_toSSet_map_eq {f g : X ⟶ T}
    (h : HomotopyClass.mk (TopCat.toSSet.map f) = HomotopyClass.mk (TopCat.toSSet.map g)) :
    f.hom.Homotopic g.hom := by
  obtain ⟨q, hq⟩ := exists_section_counit hX
  have key : ∀ k : X ⟶ T, sSetTopAdj.homEquiv _ _ (sSetTopAdj.counit.app X ≫ k) =
      TopCat.toSSet.map k := fun k => by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, Adjunction.right_triangle_components_assoc]
  rw [← key f, ← key g, mk_homEquiv_eq_iff] at h
  have h₁ : ∀ k : X ⟶ T, (k.hom.comp ((q ≫ sSetTopAdj.counit.app X).hom)).Homotopic k.hom :=
    fun k => (ContinuousMap.Homotopic.refl k.hom).comp hq
  exact ((h₁ f).symm.trans (h.comp (ContinuousMap.Homotopic.refl q.hom))).trans (h₁ g)

variable {K : SSet.{0}} [SSet.KanComplex K] {u : TopCat.toSSet.obj T ⟶ K}
  (hu : IsWeakEquivalence u)
include hu

/-- Every homotopy class of maps from the singular complex of `X` to `K` comes from a map of
spaces. -/
theorem exists_mk_comp_eq (s : TopCat.toSSet.obj X ⟶ K) :
    ∃ g : X ⟶ T, HomotopyClass.mk (TopCat.toSSet.map g ≫ u) = HomotopyClass.mk s := by
  obtain ⟨q, hq⟩ := exists_section_counit hX
  obtain ⟨c, hc⟩ := (SSet.bijective_postcomp_of_isWeakEquivalence hu).2 (HomotopyClass.mk s)
  obtain ⟨s', rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨g, hg⟩ := FurtherNotions.exists_mk_toSSet_map_eq hq s'
  exact ⟨g, (HomotopyClass.mk_comp_congr_left hg u).trans hc⟩

/-- Maps of spaces with the same homotopy class of maps from the singular complex of `X` to `K` are
homotopic. -/
theorem homotopic_of_mk_comp_eq {f g : X ⟶ T}
    (h : HomotopyClass.mk (TopCat.toSSet.map f ≫ u) =
      HomotopyClass.mk (TopCat.toSSet.map g ≫ u)) : f.hom.Homotopic g.hom :=
  homotopic_of_mk_toSSet_map_eq hX ((SSet.bijective_postcomp_of_isWeakEquivalence hu).1 h)

end ComplementaryLemmas.RealizedMap
