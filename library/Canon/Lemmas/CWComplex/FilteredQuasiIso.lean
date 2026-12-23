/-
Filtered maps that are bijective on singular homology are quasi-isomorphisms of cellular chains.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.FilteredMap

/-!
# Filtered maps and the comparison with singular homology

A continuous map between spaces over two CW complexes that carries the preimages of the skeleta
of the first into those of the second induces a chain map of the cellular chain complexes
(`Topology.RelCWComplex.filteredChainComplexMap`).  When the cellular homology of each space is
its singular homology, the map induced on cellular homology is the map induced on singular
homology; so the chain map is a quasi-isomorphism as soon as the map is bijective on singular
homology.  This applies to the identity of a space with a CW structure and a subdivision of it.

## Main results

* `Topology.RelCWComplex.bijective_homologyMap_filteredChainComplexMap`: the chain map is
  bijective on homology.
* `Topology.RelCWComplex.IsCellularRepresentative.homologyMap_filtered_id`: for the identity of
  a space with two filtrations, the image of a cellular class corresponds to the same singular
  class.
* `Topology.RelCWComplex.bijective_homologyMap_filteredChainComplexMap_id_id`: the case of a
  cellular map of finite-dimensional CW complexes.
-/

open CategoryTheory Limits AlgebraicTopology Set

universe u v

namespace Topology.RelCWComplex

section Filtered

variable (R : Type v) [CommRing R] {E E' X Y : Type u} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)] {p : E → X} {p' : E' → Y}

/-- A filtered map between spaces whose cellular homology is their singular homology: the
comparison with singular homology carries the map induced on cellular homology to the map
induced on singular homology. -/
theorem homologyMap_filteredChainComplexMap_apply (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT p' (univ : Set Y) n)) (n : ℕ)
    (e : (cellularChainComplexB R p (univ : Set X)).homology n ≃ₗ[R]
      (singularChainComplexB R E).homology n)
    (he : ∀ a ξ, IsCellularRepresentative R p n a ξ ↔ e a = ξ)
    (e' : (cellularChainComplexB R p' (univ : Set Y)).homology n ≃ₗ[R]
      (singularChainComplexB R E').homology n)
    (he' : ∀ a ξ, IsCellularRepresentative R p' n a ξ ↔ e' a = ξ)
    (a : (cellularChainComplexB R p (univ : Set X)).homology n) :
    e' ((HomologicalComplex.homologyMap
      (filteredChainComplexMap R p p' (univ : Set X) (univ : Set Y) θ hθ) n).hom a) =
      (HomologicalComplex.homologyMap (singularChainMap R θ) n).hom (e a) :=
  (he' _ _).1 (((he a (e a)).2 rfl).homologyMap_filtered R θ hθ)

/-- **A filtered map that is bijective on singular homology is a quasi-isomorphism of cellular
chain complexes.**  Let `E` and `E'` lie over two CW complexes, let the cellular homology of
each be its singular homology, and let `θ : E → E'` carry the preimages of the skeleta of the
first into the preimages of the skeleta of the second.  If `θ` is bijective on singular
homology in degree `n`, then the chain map induced by `θ` on cellular chains is bijective on
homology in degree `n`. -/
theorem bijective_homologyMap_filteredChainComplexMap (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT p' (univ : Set Y) n)) (n : ℕ)
    (e : (cellularChainComplexB R p (univ : Set X)).homology n ≃ₗ[R]
      (singularChainComplexB R E).homology n)
    (he : ∀ a ξ, IsCellularRepresentative R p n a ξ ↔ e a = ξ)
    (e' : (cellularChainComplexB R p' (univ : Set Y)).homology n ≃ₗ[R]
      (singularChainComplexB R E').homology n)
    (he' : ∀ a ξ, IsCellularRepresentative R p' n a ξ ↔ e' a = ξ)
    (hθH : Function.Bijective (HomologicalComplex.homologyMap (singularChainMap R θ) n).hom) :
    Function.Bijective (HomologicalComplex.homologyMap
      (filteredChainComplexMap R p p' (univ : Set X) (univ : Set Y) θ hθ) n).hom := by
  have h : ⇑(HomologicalComplex.homologyMap
      (filteredChainComplexMap R p p' (univ : Set X) (univ : Set Y) θ hθ) n).hom =
      ⇑e'.symm ∘ ⇑(HomologicalComplex.homologyMap (singularChainMap R θ) n).hom ∘ ⇑e := by
    funext a
    rw [Function.comp_apply, Function.comp_apply,
      ← homologyMap_filteredChainComplexMap_apply R θ hθ n e he e' he' a,
      LinearEquiv.symm_apply_apply]
  rw [h]
  exact e'.symm.bijective.comp (hθH.comp e.bijective)

/-- The identity of a space with two filtrations: if a class `a` of the cellular homology of
the first filtration corresponds to the singular class `ξ`, then so does its image in the
cellular homology of the second filtration. -/
theorem IsCellularRepresentative.homologyMap_filtered_id {p' : E → Y}
    (hθ : ∀ n, MapsTo (ContinuousMap.id E) (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT p' (univ : Set Y) n)) {n : ℕ}
    {a : (cellularChainComplexB R p (univ : Set X)).homology n}
    {ξ : (singularChainComplexB R E).homology n} (h : IsCellularRepresentative R p n a ξ) :
    IsCellularRepresentative R p' n
      ((HomologicalComplex.homologyMap
        (filteredChainComplexMap R p p' (univ : Set X) (univ : Set Y) (ContinuousMap.id E) hθ)
          n).hom a) ξ := by
  have h1 := h.homologyMap_filtered R (ContinuousMap.id E) hθ
  have h2 : (HomologicalComplex.homologyMap (singularChainMap R (ContinuousMap.id E)) n).hom ξ
      = ξ := by
    rw [singularChainMap_id, HomologicalComplex.homologyMap_id]
    rfl
  rwa [h2] at h1

end Filtered

section Cellular

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]
  [FiniteDimensional (univ : Set X)] [FiniteDimensional (univ : Set Y)]

/-- **A cellular map that is bijective on singular homology is a quasi-isomorphism of cellular
chain complexes.**  A continuous map `q` between finite-dimensional CW complexes that carries
each skeleton into the skeleton of the same dimension, and is bijective on singular homology,
induces a chain map of the cellular chain complexes that is bijective on homology.  For `q`
the identity of a space with a CW structure and a subdivision of it, this compares the two
cellular chain complexes. -/
theorem bijective_homologyMap_filteredChainComplexMap_id_id (q : C(X, Y))
    (hsk : ∀ n : ℕ, MapsTo q (skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n))
    (hqH : ∀ n, Function.Bijective (HomologicalComplex.homologyMap (singularChainMap R q) n).hom)
    (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (filteredChainComplexMap R (id : X → X) (id : Y → Y) (univ : Set X) (univ : Set Y) q hsk)
        n).hom := by
  obtain ⟨e, he⟩ := exists_linearEquiv_isCellularRepresentative_id R (X := X) n
  obtain ⟨e', he'⟩ := exists_linearEquiv_isCellularRepresentative_id R (X := Y) n
  exact bijective_homologyMap_filteredChainComplexMap R q hsk n e he e' he' (hqH n)

end Cellular

end Topology.RelCWComplex
