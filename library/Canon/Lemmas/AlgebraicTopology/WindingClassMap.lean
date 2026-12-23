/-
Naturality of the relative class of a map to the circle.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.AlgebraicTopology.WindingClass

/-!
# Naturality of the class of a map to the circle

* `AlgebraicTopology.relativeCohomology.map_windingClass`: the pull-back along a map `j` of the
  class of a map `ℓ` to the circle is the class of `ℓ ∘ j`.
-/

open Set

namespace AlgebraicTopology

universe v w

/-- The class of a map to the circle is natural: its pull-back along `j` is the class of the
composite map. -/
theorem relativeCohomology.map_windingClass (R : Type w) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Type v} [AddCommGroup A] [Module R A]
    (j : C(X, Y)) {S : Set X} {T : Set Y} (hj : MapsTo j S T) (ℓ : C(Y, Circle))
    (hT : T.Subsingleton) (hS : S.Subsingleton) (a : A) :
    relativeCohomology.map R A 1 j hj (windingClass R ℓ T hT a) =
      windingClass R (ℓ.comp j) S hS a := by
  rw [windingClass, relativeCohomology.map_mk, windingClass]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R A 1 j (singularCochainMap R A 1 ℓ (circleCochain A a)) =
    singularCochainMap R A 1 (ℓ.comp j) (circleCochain A a)
  rw [singularCochainMap_comp, LinearMap.comp_apply]

end AlgebraicTopology
