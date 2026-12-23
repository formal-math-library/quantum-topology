/-
The loop running once around the circle is not a boundary.
-/
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.Triangulation.TriangulatedCircle

/-!
# The loop running once around the circle

On the flat torus of dimension one, the circle `ℝ / ℤ`, the path of angles from `0` to `1` is a
singular 1-cycle which is not a boundary: its image in Mathlib's circle `UnitAddCircle` has
winding number one.
-/

open CategoryTheory AlgebraicTopology

namespace Manifold.FlatTorus

/-- The loop running once around the circle, in the direction of increasing angles, is a
singular 1-cycle which is not a boundary. -/
theorem exists_cycles_notMem_range_d :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 1))).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 1))).iCycles 1).hom z ∉
          LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 1))).d 2 1).hom := by
  let a : C(ℝ, FlatTorus 1) := ⟨angle, continuous_angle⟩
  let e : C(FlatTorus 1, UnitAddCircle) := ⟨fun q => q 0, continuous_apply 0⟩
  have hc : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 1))).d 1 0).hom
        (simplexChain (a.comp (UnitAddCircle.segment 0 1))) = 0 := by
    rw [d_simplexChain_one]
    simp only [ContinuousMap.comp_apply, UnitAddCircle.segment_vertex_zero,
      UnitAddCircle.segment_vertex_one]
    have h01 : a 1 = a 0 := by
      show angle 1 = angle 0
      have := angle_add_intCast 0 1
      simpa using this
    rw [h01, sub_self]
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ hc
  refine ⟨z, ?_⟩
  rintro ⟨w, hw⟩
  rw [hz] at hw
  have h1 := congrArg ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e)).f 1).hom hw
  rw [map_simplexChain] at h1
  have hcomm := (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e)).comm 2 1
  have h2 := congrArg (fun f => f.hom w) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have h3 := UnitAddCircle.mul_eq_zero_of_d_eq_zsmul (UnitAddCircle.segment 0 1) 1
    (by rw [UnitAddCircle.segment_vertex_zero, UnitAddCircle.segment_vertex_one]; simp) 1 _
    (by rw [h2, h1, one_zsmul]; rfl)
  norm_num at h3

end Manifold.FlatTorus
