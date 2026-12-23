/-
Maps to the circle on spaces whose first Betti number vanishes.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# Spaces with vanishing first Betti number

On a path connected, locally path connected space with vanishing first Betti number every map to
the circle has a logarithm, so a Heegaard diagram with one basepoint of such a manifold is
admissible.  A space with the rational homology of the three-sphere has vanishing first Betti
number.

## Main results

* `FloerAnalysis.INV.bettiNumber_one_eq_zero_of_hasHomologyOfSphere`
* `FloerAnalysis.INV.isNull_of_bettiNumber_one_eq_zero`
-/

open Bruschlinsky
open scoped TensorProduct

noncomputable section

namespace FloerAnalysis.INV

universe u

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]

/-- The first Betti number is the rank of the abelianised fundamental group. -/
theorem bettiNumber_one_eq_rank_abelianization (x : X) :
    AlgebraicTopology.bettiNumber 1 X =
      Module.rank ℤ (Additive (Abelianization (FundamentalGroup X x))) :=
  AlgebraicTopology.bettiNumber_eq_rank_of_linearEquiv
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
      x).symm.toIntLinearEquiv

/-- A space with the rational homology of the three-sphere has vanishing first Betti number. -/
theorem bettiNumber_one_eq_zero_of_hasHomologyOfSphere
    (h : AlgebraicTopology.HasHomologyOfSphere ℚ 3 X) :
    AlgebraicTopology.bettiNumber 1 X = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := h 1
  have : Subsingleton (AlgebraicTopology.singularHomology ℚ 1
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    AlgebraicTopology.subsingleton_singularHomology_sphere one_ne_zero (by norm_num)
  have : Subsingleton (ℚ ⊗[ℤ] Additive (Abelianization (FundamentalGroup X x))) :=
    ((Hurewicz.hurewiczLinearEquiv (A₀ := ModuleCat.of ℚ (ULift.{u} ℚ)) ULift.moduleEquiv x).trans
      e).toEquiv.subsingleton
  rw [bettiNumber_one_eq_rank_abelianization x,
    ← (TensorProduct.isBaseChange ℤ (Additive (Abelianization (FundamentalGroup X x)))
      ℚ).rank_eq]
  exact rank_subsingleton' ℚ _

/-- On a space with vanishing first Betti number every map to the circle has a logarithm. -/
theorem isNull_of_bettiNumber_one_eq_zero [LocallyPathConnectedSpace X]
    (h : AlgebraicTopology.bettiNumber 1 X = 0) (u : C(X, Circle)) : IsNull u := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rw [bettiNumber_one_eq_rank_abelianization x] at h
  refine isNull_of_loopDegree_eq_one x (MonoidHom.ext fun γ => Multiplicative.toAdd.injective ?_)
  obtain ⟨n, hn, hγ⟩ := rank_eq_zero_iff.1 h (Additive.ofMul (Abelianization.of γ))
  have ha : n • loopDegreeAb x u (Additive.ofMul (Abelianization.of γ)) = 0 := by
    rw [← map_zsmul, hγ, map_zero]
  rw [loopDegreeAb_of, smul_eq_zero] at ha
  simpa using ha.resolve_left hn

end FloerAnalysis.INV
