/-
The first real cohomology of the torus is not zero.
-/
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.SingularCohomology.One

/-!
# The first cohomology of the torus is not zero

A space that is homeomorphic to a product `X × S¹`, with `X` not empty, retracts onto a circle,
so its first cohomology contains that of the circle.  This applies to the torus charted over the
plane.

## Main results

* `AlgebraicTopology.singularCohomologyB.map_injective_of_comp_eq_id`: the pull-back of cohomology
  classes along a map with a section is injective.
* `AlgebraicTopology.nontrivial_singularCohomology_one_of_homeomorph_prod_circle`: the first
  cohomology of a space homeomorphic to `X × S¹`, with `X` not empty, is not zero.
* `Manifold.nontrivial_singularCohomology_one_torusOverEuclidean`: the case of the torus charted
  over the plane.
-/

open scoped Manifold ContDiff

universe u v w

namespace AlgebraicTopology

/-- If the continuous map `f : Y → X` has a continuous section `j`, the pull-back of cohomology
classes along `f` is injective. -/
theorem singularCohomologyB.map_injective_of_comp_eq_id {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (n : ℕ) {f : C(Y, X)} {j : C(X, Y)} (h : f.comp j = ContinuousMap.id X) :
    Function.Injective (singularCohomologyB.map R A n f) := by
  refine Function.LeftInverse.injective (g := singularCohomologyB.map R A n j) fun b => ?_
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h, singularCohomologyB.map_id,
    LinearMap.id_apply]

/-- The first cohomology, with coefficients in a module that is not zero, of a space homeomorphic
to a product `X × S¹` with `X` not empty is not zero. -/
theorem nontrivial_singularCohomology_one_of_homeomorph_prod_circle {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] (φ : Y ≃ₜ X × Circle) (R : Type w)
    [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] [Nontrivial A] :
    Nontrivial (singularCohomologyB R Y A 1) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let f : C(Y, Circle) := ⟨fun y => (φ y).2, continuous_snd.comp φ.continuous⟩
  let j : C(Circle, Y) := ⟨fun z => φ.symm (x₀, z),
    φ.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h : f.comp j = ContinuousMap.id Circle := by
    ext z
    change ((φ (φ.symm (x₀, z))).2 : ℂ) = z
    rw [φ.apply_symm_apply]
  have hinj := singularCohomologyB.map_injective_of_comp_eq_id R A 1 h
  have : Nontrivial (singularCohomologyB R Circle A 1) :=
    (singularCohomologyOneCircle R A).toEquiv.nontrivial
  exact hinj.nontrivial

end AlgebraicTopology

namespace Manifold

open AlgebraicTopology

/-- The first real cohomology of the torus charted over the plane is not zero. -/
theorem nontrivial_singularCohomology_one_torusOverEuclidean :
    Nontrivial (singularCohomologyB ℝ (OverEuclidean 2 TorusOverHalfSpace) ℝ 1) :=
  nontrivial_singularCohomology_one_of_homeomorph_prod_circle
    ((OverEuclidean.diffeomorph 2 TorusOverHalfSpace ∞).symm.trans
      TorusOverHalfSpace.ofProd.symm).toHomeomorph ℝ ℝ

end Manifold
