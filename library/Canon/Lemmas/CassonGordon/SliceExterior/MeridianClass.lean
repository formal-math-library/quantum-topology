/-
The meridian of a conical tube generates the first homology of the complement of its plane.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.ConicalPlane
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The meridian of the plane of a slice disc

A punctured box of the tube carries the homology of the complement of the plane and deforms onto
the meridian circle, which therefore induces an isomorphism on first homology.

## Main results

* `Knot.ConicalTube.bijective_map_meridian`.
-/

open Set Metric Function Filter CategoryTheory AlgebraicTopology TopManifold SingularHomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.ConicalTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : ConicalTube K)

/-- The tube on the product of two real planes. -/
def realChart :
    OpenPartialHomeomorph ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 4)) :=
  (Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).transOpenPartialHomeomorph
      T.openPartialHomeomorph

theorem realChart_spec {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)} (hp : p ∈ T.realChart.source) :
    (T.realChart p ∈ range T.plane ↔ p.2 = 0) ∧ (p.2 = 0 → T.realChart p = T.plane p.1) := by
  have hw : ‖Complex.orthonormalBasisOneI.repr.symm p.2‖ < 1 := mem_ball_zero_iff.1 hp.2
  refine ⟨(T.apply_mem_range_plane_iff hw).trans
    Complex.orthonormalBasisOneI.repr.symm.map_eq_zero_iff, fun h => ?_⟩
  show T.toFun (_, Complex.orthonormalBasisOneI.repr.symm p.2) = _
  rw [h, map_zero]
  rfl

theorem box_subset_realChart_source :
    ball (0 : ℝ × ℝ) (1 / 2) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      T.realChart.source :=
  fun p hp => by
  refine ⟨mem_univ _, ?_⟩
  show Complex.orthonormalBasisOneI.repr.symm p.2 ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  exact (mem_ball_zero_iff.1 hp.2).trans (by norm_num)

/-- **The meridian generates the first homology of the complement of the plane.** -/
theorem bijective_map_meridian : Bijective (integralH1.map T.meridian) := by
  set κ := Complex.orthonormalBasisOneI.repr
  have hr : (0 : ℝ) < 1 / 2 := one_half_pos
  set S := ball (0 : ℝ × ℝ) (1 / 2)
  set V := ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) \ {0}
  let Φ := _root_.CassonGordon.puncturedTubeHomeomorph (f := T.plane)
    (fun p hp => T.realChart_spec hp) T.box_subset_realChart_source
  let toS : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    κ.toHomeomorph.subtype fun z => by
      rw [mem_sphere_zero_iff_norm]
      exact mem_sphere_zero_iff_norm.trans (iff_of_eq (congrArg (· = 1) (κ.norm_map z).symm))
  let h₀ : ↥V → S × V := fun x => (⟨0, mem_ball_self hr⟩, x)
  let a : ContinuousMap.HomotopyEquiv ↥V (S × V) :=
    { toFun := ⟨h₀, by fun_prop⟩
      invFun := ⟨Prod.snd, continuous_snd⟩
      left_inv := .refl _
      right_inv := ⟨
        { toFun := fun p => (⟨(p.1 : ℝ) • (p.2.1 : ℝ × ℝ), mem_ball_zero_iff.2 (by
              rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
              exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt
                (mem_ball_zero_iff.1 p.2.1.2))⟩, p.2.2)
          continuous_toFun := by fun_prop
          map_zero_left := fun q => Prod.ext (Subtype.ext (by simp [h₀])) rfl
          map_one_left := fun q => Prod.ext (Subtype.ext (by simp)) rfl }⟩ }
  let b := toS.toHomotopyEquiv.trans ((FoxMilnor.puncturedHomotopyEquiv (r := 1 / 2)
    hr).symm.trans (a.trans Φ.toHomotopyEquiv))
  have hb : Bijective (integralH1.map b.toFun) :=
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 b).bijective
  have hincl := _root_.CassonGordon.bijective_incl_puncturedTube (ModuleCat.of ℤ (ULift.{0} ℤ))
    T.isClosedEmbedding_plane T.hasFlatChartAt_plane (haveI := (Homeomorph.Set.univ
      (EuclideanSpace ℝ (Fin 4))).contractibleSpace; isAcyclic_of_contractibleSpace _ _)
    (fun p hp => T.realChart_spec hp) hr T.box_subset_realChart_source 1
  let ι : C(↥(T.realChart '' (S ×ˢ ball 0 (1 / 2)) \ range T.plane), ↥((range T.plane)ᶜ)) :=
    ⟨Set.inclusion (sdiff_subset_compl _ _), continuous_inclusion _⟩
  have hι : Bijective (integralH1.map ι) := hincl
  have heq : T.meridian = ι.comp b.toFun := by
    ext1 v
    refine Subtype.ext ?_
    show T.toFun (0, (v : ℂ) / 4) = T.toFun (Complex.equivRealProdCLM.symm (0 : ℝ × ℝ),
      κ.symm (((1 : ℝ) / 2 / 2) • κ v))
    rw [map_zero, map_smul, LinearIsometryEquiv.symm_apply_apply, Complex.real_smul]
    congr 2
    push_cast
    ring
  rw [heq, integralH1.map_comp, LinearMap.coe_comp]
  exact hι.comp hb

end Knot.ConicalTube
