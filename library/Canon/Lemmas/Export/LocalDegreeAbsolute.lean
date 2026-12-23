/-
Absolute homology of a space as homology along the whole space.
-/
import Canon.Export.Manifold.Orientation
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularHomology.DetectionBoundary

/-!
# Absolute homology along the whole space

The singular homology of `M` is `H_n(M | M)`, naturally in `M`, compatibly with the restrictions
to points; so a fundamental class is a class along `M` with the orientation as restrictions.

## Main results

* `Export.bijective_toAlong`, `Export.toAlong_natural`.
* `Export.isFundamentalClass_iff_restrict`.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

universe u

namespace Export

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- A space into its subspace of all points. -/
def intoUniv (M : Type u) [TopologicalSpace M] : C(M, ↥(univ : Set M)) :=
  ⟨fun y => ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩

/-- The natural map from the singular homology of `M` to the homology along all of `M`. -/
noncomputable def toAlong (n : ℕ) (M : Type u) [TopologicalSpace M] :
    (singularChainComplexB ℤ M).homology n ⟶ homologyAlong ℤ (univ : Set M) n :=
  HomologicalComplex.homologyMap (singularChainMap ℤ (intoUniv M)) n ≫
    relativeHomology.fromAbsolute ℤ (univ : Set M) (univ : Set M)ᶜ (subset_univ _) n

/-- Nothing lies off the whole space, so this map is bijective. -/
theorem bijective_toAlong (n : ℕ) (M : Type u) [TopologicalSpace M] :
    Function.Bijective (toAlong n M).hom := by
  have : IsEmpty ↥(univ : Set M)ᶜ := ⟨fun y => y.2 (mem_univ _)⟩
  have e : IsIso (TopCat.ofHom (intoUniv M)) :=
    (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of ↥(univ : Set M))
      (Homeomorph.Set.univ M).symm).isIso_hom
  have : IsIso (singularChainMap ℤ (intoUniv M)) := Functor.map_isIso _ _
  have : IsIso (toAlong n M) := by
    have h := relativeHomology.isIso_fromAbsolute_of_isEmpty (R := ℤ) (A := (univ : Set M))
      (subset_univ (univ : Set M)ᶜ) n
    unfold toAlong
    infer_instance
  exact ConcreteCategory.bijective_of_isIso (toAlong n M)

/-- A fundamental class is a class along `M` with the orientation as its restrictions. -/
theorem isFundamentalClass_iff_restrict (o : ROrientation ℤ n M)
    (z : (singularChainComplexB ℤ M).homology n) :
    Manifold.IsFundamentalClass o z ↔ ∀ x : M,
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom
        ((toAlong n M).hom z) = (o.toFun x).val := by
  refine forall_congr' fun x => iff_of_eq (congrArg (· = (o.toFun x).val) ?_)
  exact (congrArg (fun φ => φ.hom
      ((HomologicalComplex.homologyMap (singularChainMap ℤ (intoUniv M)) n).hom z))
    (relativeHomology.fromAbsolute_comp_map_id ℤ (subset_univ (univ : Set M)ᶜ)
      (subset_univ ({x}ᶜ : Set M)) (mapsTo_univ _ _)
      (fun _ hy => compl_subset_compl.2 (singleton_subset_iff.2 (mem_univ x)) hy) n)).symm

/-- The map to the homology along the whole space is natural. -/
theorem toAlong_natural (f : C(M, N)) (hm : MapsTo f (univ : Set M)ᶜ (univ : Set N)ᶜ)
    (z : (singularChainComplexB ℤ M).homology n) :
    (relativeHomology.map ℤ f (subset_univ (univ : Set M)ᶜ) (subset_univ (univ : Set N)ᶜ)
      (mapsTo_univ f univ) hm n).hom ((toAlong n M).hom z) =
    (toAlong n N).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ f) n).hom z) := by
  have h1 := relativeHomology.fromAbsolute_naturality (R := ℤ) f (subset_univ (univ : Set M)ᶜ)
    (subset_univ (univ : Set N)ᶜ) (mapsTo_univ f univ) hm n
  have h2 : HomologicalComplex.homologyMap (singularChainMap ℤ (intoUniv M)) n ≫
      HomologicalComplex.homologyMap
        (singularChainMap ℤ (restrictPair f (mapsTo_univ f univ))) n =
      HomologicalComplex.homologyMap (singularChainMap ℤ f) n ≫
        HomologicalComplex.homologyMap (singularChainMap ℤ (intoUniv N)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    simp only [singularChainMap, ← Functor.map_comp]
    rfl
  have h3 : toAlong n M ≫ relativeHomology.map ℤ f (subset_univ (univ : Set M)ᶜ)
      (subset_univ (univ : Set N)ᶜ) (mapsTo_univ f univ) hm n =
      HomologicalComplex.homologyMap (singularChainMap ℤ f) n ≫ toAlong n N := by
    unfold toAlong
    rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
  exact congrArg (fun φ => φ.hom z) h3

end Export
