/-
A knot of the 3-sphere with a parallel of finite order is the unknot.
-/
import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Slope.Realized.InjectiveTorus
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Straightening

/-!
# Knots with a parallel of finite order

If a non-zero power of the parallel of a tube is trivial in the group of a knot of the 3-sphere,
pushing the null homotopy into the exterior gives an essential curve of the boundary torus that is
null-homotopic in the exterior, so by the loop theorem the knot is the unknot.

## Main results

* `Knot.Tube.isotopicB_unknot_toSphere_of_parallelClass_zpow_eq_one`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold unitInterval Real

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A knot with a parallel of finite order is the unknot.** -/
theorem Tube.isotopicB_unknot_toSphere_of_parallelClass_zpow_eq_one (T : Tube K) {k : ℤ}
    (hk : k ≠ 0) (h : T.parallelClass 0 ^ k = 1) : K.IsotopicB unknot.toSphere := by
  have hclass : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 0 k)) =
      T.meridianClass 0 ^ (0 : ℤ) * T.parallelClass 0 ^ k :=
    T.torus_eq_zpow_mul_zpow 0 (T.torusLoop 0) (fun _ _ _ => rfl) 0 k
  rw [h, zpow_zero, one_mul] at hclass
  have hloop : (T.torusLoop 0 0 k).Homotopic (Path.refl (T.basePoint 0)) :=
    Path.Homotopic.Quotient.eq.1 hclass
  -- the curve on the boundary torus
  let γ : C(_root_.Circle, Canon.Torus) := Canon.torusCurve 0 k
  have hmem : ∀ z, T.solidTorus (Canon.SolidTorus.boundaryMap (γ z)) ∈ K.complement := fun z => by
    rw [T.solidTorus_boundaryMap]
    exact T.mem_complement 0 _ (_root_.Circle.coe_ne_zero _)
  let ι : C(_root_.Circle, K.complement) :=
    ⟨fun z => ⟨_, hmem z⟩, (T.isTube_solidTorus.isEmbedding.continuous.comp
      (Canon.SolidTorus.continuous_boundaryMap.comp γ.continuous)).subtype_mk _⟩
  have hι : ι.Nullhomotopic := Canon.nullhomotopic_of_circle_loop hloop fun t => Subtype.ext (by
    show T.solidTorus (Canon.SolidTorus.boundaryMap (γ (_root_.Circle.exp (2 * π * t)))) =
      T 0 ((k : ℝ) * (2 * π * t), Complex.exp (((0 : ℤ) : ℂ) * (2 * π * t) * Complex.I))
    rw [T.solidTorus_boundaryMap]
    simp only [γ, Canon.torusCurve, ContinuousMap.coe_mk, zpow_zero, Circle.coe_one,
      Int.cast_zero, zero_mul, Complex.exp_zero, ← Circle.exp_intCast_mul]
    exact T.apply_arg_exp 0 _ 1)
  -- pushed into the exterior
  have hRmem : ∀ x, (T.exteriorRetraction x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      Canon.knotExterior T.solidTorus := fun x => by
    rw [T.knotExterior_solidTorus]
    exact (T.exteriorRetraction x).2
  let R : C(K.complement, Canon.knotExterior T.solidTorus) :=
    ⟨fun x => ⟨T.exteriorRetraction x, hRmem x⟩,
      (continuous_subtype_val.comp T.exteriorRetraction.continuous).subtype_mk hRmem⟩
  have hR : ∀ z, ((R.comp ι) z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T.solidTorus (Canon.SolidTorus.boundaryMap (γ z)) := fun z => by
    have hext : T.solidTorus (Canon.SolidTorus.boundaryMap (γ z)) ∈ T.exterior := by
      rw [T.solidTorus_boundaryMap, T.apply_mem_exterior_iff, Circle.norm_coe]
    exact congrArg Subtype.val (T.exteriorRetraction_exteriorInclusion ⟨_, hext⟩)
  have hu := T.isTube_solidTorus.isUnknotInSphere_of_nullhomotopic
    Canon.Smoothing.handleStraightens (γ := γ) (Canon.not_nullhomotopic_torusCurve hk)
    (R.comp ι) hR (hι.comp_right R)
  rw [T.tubeCore_solidTorus] at hu
  exact Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2 hu

end Knot
