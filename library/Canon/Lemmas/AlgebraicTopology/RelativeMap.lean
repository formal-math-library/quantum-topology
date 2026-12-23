/-
Functoriality of the pull-back of relative singular cohomology classes.
-/
import Canon.AlgebraicTopology.RelativePath

/-!
# Functoriality of the pull-back of relative cohomology classes

The pull-back `AlgebraicTopology.relativeCohomology.map` of relative singular cohomology classes
along continuous maps of pairs is functorial.

## Main results

* `AlgebraicTopology.relativeCohomology.map_id`: the pull-back along the identity is the
  identity.
* `AlgebraicTopology.relativeCohomology.map_comp`: the pull-back along a composite is the
  composite of the pull-backs, in the opposite order.
* `AlgebraicTopology.relativeCohomology.map_congr`: the pull-back depends only on the map.
-/

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] (A : Type v) [AddCommGroup A] [Module R A]

/-- The pull-back of relative classes depends only on the map. -/
theorem relativeCohomology.map_congr {S : Set X} {T : Set Y} (n : ℕ) {f g : C(X, Y)}
    (hf : Set.MapsTo f S T) (hg : Set.MapsTo g S T) (h : f = g) :
    relativeCohomology.map R A n f hf = relativeCohomology.map R A n g hg := by
  subst h
  rfl

/-- The pull-back of the class of a relative cocycle is the class of its pull-back. -/
theorem relativeCohomology.map_mk {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : Set.MapsTo f S T) (φ : relativeCocycles R Y A T n) :
    relativeCohomology.map R A n f hf (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (relativeCocycleMap R A n f hf φ) :=
  rfl

/-- The pull-back of relative classes along the identity is the identity. -/
theorem relativeCohomology.map_id (S : Set X) (n : ℕ)
    (h : Set.MapsTo (ContinuousMap.id X) S S) :
    relativeCohomology.map R A n (ContinuousMap.id X) h = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, LinearMap.id_apply]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R A n (ContinuousMap.id X) (φ : singularCochain X A n) = φ
  rw [singularCochainMap_id, LinearMap.id_apply]

/-- The pull-back of relative classes along a composite is the composite of the pull-backs, in
the opposite order. -/
theorem relativeCohomology.map_comp {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ) (g : C(Y, Z))
    (f : C(X, Y)) (hg : Set.MapsTo g T U) (hf : Set.MapsTo f S T)
    (hgf : Set.MapsTo (g.comp f) S U) :
    relativeCohomology.map R A n (g.comp f) hgf =
      (relativeCohomology.map R A n f hf).comp (relativeCohomology.map R A n g hg) := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [LinearMap.comp_apply, relativeCohomology.map_mk, relativeCohomology.map_mk,
    relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R A n (g.comp f) (φ : singularCochain Z A n) =
    singularCochainMap R A n f (singularCochainMap R A n g (φ : singularCochain Z A n))
  rw [singularCochainMap_comp, LinearMap.comp_apply]

/-- The pull-back along a composite, applied to a class. -/
theorem relativeCohomology.map_map {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ) (g : C(Y, Z))
    (f : C(X, Y)) (hg : Set.MapsTo g T U) (hf : Set.MapsTo f S T)
    (c : relativeCohomology R Z A U n) (hgf : Set.MapsTo (g.comp f) S U) :
    relativeCohomology.map R A n f hf (relativeCohomology.map R A n g hg c) =
      relativeCohomology.map R A n (g.comp f) hgf c := by
  rw [relativeCohomology.map_comp R A n g f hg hf hgf, LinearMap.comp_apply]

end AlgebraicTopology
