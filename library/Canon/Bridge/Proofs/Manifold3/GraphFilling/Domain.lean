/-
Orientable domains with flat frontier, and fibred tori whose fibres do not wind around the core.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeAtlas
import Canon.Lemmas.NormalSurfaces.TorusFamily.OrientableInterior
import Canon.Lemmas.TopManifold.FlatSide
import Canon.Lemmas.Topology.TorusExponential
import Canon.Topology.ThreeManifold.Moise.Proofs

/-!
# Domains and fibres on tori

A set with flat frontier in an orientable 3-manifold without boundary is an orientable 3-manifold
with boundary. If a homeomorphism of the torus carries the circles `{u} × S¹` to curves of degree
zero on the second factor, then its inverse has as first component a monomial `w ^ k * exp L` in
the second coordinate alone, with `k ≠ 0`.

## Main results

* `Manifold3.GraphFilling.isOrientableManifold_of_charted`
* `Manifold3.GraphFilling.isOrientableManifold_of_flatSide`
* `Manifold3.GraphFilling.exists_monomial_of_degree_eq_zero`
-/

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold3.GraphFilling

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- An orientable manifold without boundary is an orientable 3-manifold. -/
theorem isOrientableManifold_of_charted [IsManifold (𝓡 3) 1 X]
    (hor : Manifold.IsOrientableB (𝓡 3) X) : Manifold3.IsOrientableManifold X := by
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := 3) (X := X))
  let := cs
  have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  exact .of_isOrientable (Bridge.isOrientableB_halfSpace_of_isOrientableManifold
    (Bridge.isOrientableManifold_of_isOrientableB hor))

/-- A set with flat frontier in an orientable manifold without boundary is an orientable manifold
with boundary. -/
theorem isOrientableManifold_of_flatSide {Y : Set X}
    (h : ∀ x ∈ frontier Y, TopManifold.IsFlatSideAt 2 Y x)
    (hX : Manifold3.IsOrientableManifold X) : Manifold3.IsOrientableManifold Y := by
  have hN : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.isTopologicalManifold_of_flatSide (n := 2) hN h)
  let := cs
  have : IsManifold (𝓡∂ 3) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  let U : Opens Y := ⟨Subtype.val ⁻¹' interior Y, isOpen_interior.preimage continuous_subtype_val⟩
  have himg : Subtype.val '' (U : Set Y) = interior Y := by
    simp [U, Subtype.image_preimage_coe, inter_eq_right.2 interior_subset]
  have hopen : IsOpen (Subtype.val '' (U : Set Y)) := himg ▸ isOpen_interior
  have hU : Manifold3.IsOrientableManifold ↥U :=
    (hX.of_isOpen hopen).of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage (U : Set Y)).symm
  refine .of_isOrientable
    (NormalSurfaces.TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem (fun z hz => ?_)
      hU.isOrientable)
  have hnb : z ∉ TopManifold.boundary 3 Y := by
    rw [TopManifold.boundary_eq_modelBoundary]
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hz
  by_contra hzi
  refine hnb ?_
  rw [TopManifold.boundary_of_flatSide (n := 2) hN h]
  exact ⟨subset_closure z.2, hzi⟩

/-- If the images of the circles `{u} × S¹` under a homeomorphism of the torus have degree zero
on the second factor, the first component of the inverse is a monomial in the second coordinate
times an exponential. -/
theorem exists_monomial_of_degree_eq_zero (φ : Circle × Circle ≃ₜ Circle × Circle)
    (h : Circle.degree (ContinuousMap.snd.comp
      ((φ : C(Circle × Circle, Circle × Circle)).comp Torus.loopSnd)) = 0) :
    ∃ (k : ℤ) (L : C(Circle × Circle, ℝ)), k ≠ 0 ∧
      ∀ a, (φ.symm a).1 = a.2 ^ k * Circle.exp (L a) := by
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap
    (φ : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap
    (φ.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hA.comp hB
    rw [show (φ : C(Circle × Circle, Circle × Circle)).comp
      (φ.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ from
        ContinuousMap.ext φ.apply_symm_apply] at h
    exact h.symm)
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  have h11 : A 1 1 = 0 := by
    have e := congrFun (Torus.loopClass_comp_of_homotopic hA Torus.loopSnd) 1
    rw [Torus.loopClass_loopSnd, Torus.loopClass_one, h] at e
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e.symm
  have e1 := congrFun (congrFun hAB 1) 1
  have e2 := congrFun (congrFun hBA 1) 1
  have e3 := congrFun (congrFun hBA 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, h11, zero_mul, mul_zero,
    add_zero] at e1 e2
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, mul_zero, add_zero,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at e3
  have hB01 : B 0 1 ≠ 0 := right_ne_zero_of_mul_eq_one e1
  have hB00 : B 0 0 = 0 :=
    (mul_eq_zero.1 e3).resolve_right (right_ne_zero_of_mul_eq_one e2)
  set f : C(Circle × Circle, Circle) :=
    ContinuousMap.fst.comp (φ.symm : C(Circle × Circle, Circle × Circle)) with hf
  obtain ⟨L, hL⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp f
  have hfst : Circle.degree (f.comp Torus.loopFst) = B 0 0 := by
    have e := congrFun (Torus.loopClass_comp_of_homotopic hB Torus.loopFst) 0
    rw [Torus.loopClass_loopFst, Torus.loopClass_zero] at e
    exact e.trans (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hsnd : Circle.degree (f.comp Torus.loopSnd) = B 0 1 := by
    have e := congrFun (Torus.loopClass_comp_of_homotopic hB Torus.loopSnd) 0
    rw [Torus.loopClass_loopSnd, Torus.loopClass_zero] at e
    exact e.trans (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  refine ⟨B 0 1, L, hB01, fun a => ?_⟩
  have := hL a
  rwa [hfst, hsnd, hB00, zpow_zero, one_mul] at this

end Manifold3.GraphFilling
