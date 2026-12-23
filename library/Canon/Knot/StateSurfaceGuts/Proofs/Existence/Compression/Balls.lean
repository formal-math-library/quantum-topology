/-
Balls in a 3-manifold: which of their points are on the sphere.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.BallCuts
import Canon.Lemmas.Topology.BallGluing

/-!
# Embedded balls

An embedded ball of full dimension in a 3-manifold has as its sphere the points that are on the
boundary of the manifold or not interior to the ball.  So the sphere does not depend on the
parametrisation.

## Main results

* `SkeinStructure.Guts.norm_eq_one_iff_of_homeomorph`.
* `SkeinStructure.Guts.isBallPair_of_homeomorph`.
-/

open Set Metric Topology TopManifold BallCut

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X]

/-- The boundary of the cylinder is its sphere. -/
theorem boundary_cylinder (p : closedBall (0 : ℂ × ℝ) 1) :
    p ∈ boundary 3 (closedBall (0 : ℂ × ℝ) 1) ↔ ‖(p : ℂ × ℝ)‖ = 1 := by
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := ℂ × ℝ) (F := EuclideanSpace ℝ (Fin 3)) (by simp [Complex.finrank_real_complex])
    (convex_closedBall (0 : ℂ × ℝ) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero])
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at he
  rw [← preimage_boundary e, mem_preimage, boundary_closedBall, mem_ofPred_eq, ← he]

/-- A point inside an embedded ball is interior to it and is no boundary point of the
manifold. -/
theorem mem_interior_of_norm_lt (hX : IsTopologicalManifold 3 X) {B : Set X}
    (a : B ≃ₜ closedBall (0 : ℂ × ℝ) 1) (x : B) (hx : ‖(a x : ℂ × ℝ)‖ < 1) :
    (x : X) ∈ interior B ∧ (x : X) ∉ boundary 3 X := by
  let f : closedBall (0 : ℂ × ℝ) 1 → X := fun p => a.symm p
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp a.symm.isEmbedding
  let W : Set (closedBall (0 : ℂ × ℝ) 1) := {p | ‖(p : ℂ × ℝ)‖ < 1}
  have hW : IsOpen W := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hopen : IsOpen (f '' W) :=
    Brouwer.isOpen_image_ball_of_continuous_of_injective (F := EuclideanSpace ℝ (Fin 3))
      (by simp [Complex.finrank_real_complex]) (ι := Subtype.val) continuous_subtype_val
      Subtype.val_injective hX.exists_halfSpace_chart hf.continuous hf.injective
  have hfx : f (a x) = x := congrArg Subtype.val (a.symm_apply_apply x)
  refine ⟨mem_interior.2 ⟨f '' W, ?_, hopen, a x, hx, hfx⟩, fun hb => hx.ne ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (a.symm p).2
  have hemb : IsOpenEmbedding fun p : W => f p :=
    ⟨hf.comp IsEmbedding.subtypeVal, by
      rw [show (fun p : W => f p) = f ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]
      exact hopen⟩
  refine (boundary_cylinder (a x)).1 ?_
  rw [← hfx] at hb
  exact (mem_boundary_iff_of_isOpenEmbedding hW.isOpenEmbedding_subtypeVal ⟨a x, hx⟩).2
    ((mem_boundary_iff_of_isOpenEmbedding hemb ⟨a x, hx⟩).1 hb)

/-- The sphere of an embedded ball is the set of its points that are on the boundary of the
manifold or not interior to the ball. -/
theorem norm_eq_one_iff_of_homeomorph (hX : IsTopologicalManifold 3 X) {B : Set X}
    (a : B ≃ₜ closedBall (0 : ℂ × ℝ) 1) (x : B) :
    ‖(a x : ℂ × ℝ)‖ = 1 ↔ (x : X) ∈ boundary 3 X ∨ (x : X) ∉ interior B := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hc
    let V : Set B := Subtype.val ⁻¹' interior B
    have hV : IsOpen V := isOpen_interior.preimage continuous_subtype_val
    have h1 : IsOpenEmbedding fun p : V => (p.1 : X) :=
      ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, by
        rw [show (fun p : V => (p.1 : X)) = Subtype.val ∘ Subtype.val from rfl, range_comp,
          Subtype.range_coe, Subtype.image_preimage_coe,
          inter_eq_right.2 interior_subset]
        exact isOpen_interior⟩
    have h2 : IsOpenEmbedding fun p : V => a p.1 :=
      a.isOpenEmbedding.comp hV.isOpenEmbedding_subtypeVal
    exact hc.1 ((mem_boundary_iff_of_isOpenEmbedding h1 ⟨x, hc.2⟩).2
      ((mem_boundary_iff_of_isOpenEmbedding h2 ⟨x, hc.2⟩).1 ((boundary_cylinder (a x)).2 h)))
  · refine le_antisymm (mem_closedBall_zero_iff.1 (a x).2) (not_lt.1 fun hlt => ?_)
    exact h.elim (mem_interior_of_norm_lt hX a x hlt).2
      fun hi => hi (mem_interior_of_norm_lt hX a x hlt).1

/-- An embedded ball is a ball pair with the points on the boundary of the manifold or not
interior to the ball as its sphere. -/
theorem isBallPair_of_homeomorph (hX : IsTopologicalManifold 3 X) {B : Set X}
    (h : Nonempty (B ≃ₜ closedBall (0 : ℂ × ℝ) 1)) :
    IsBallPair (ℂ × ℝ) B (boundary 3 X ∪ (interior B)ᶜ) :=
  h.elim fun a => ⟨a, fun x => (norm_eq_one_iff_of_homeomorph hX a x).symm⟩

/-- The sphere of a ball pair of full dimension holds the points on the boundary and those that
are not interior, and no others. -/
theorem isBallPair_sphere (hX : IsTopologicalManifold 3 X) {B T : Set X}
    (hB : IsBallPair (ℂ × ℝ) B T) {x : X} (hx : x ∈ B) :
    x ∈ T ↔ x ∈ boundary 3 X ∨ x ∉ interior B := by
  obtain ⟨a, ha⟩ := hB
  exact (ha ⟨x, hx⟩).trans (norm_eq_one_iff_of_homeomorph hX a ⟨x, hx⟩)

/-- The Euclidean ball and the cylinder are homeomorphic. -/
theorem nonempty_homeomorph_cylinder {B : Set X}
    (h : Nonempty (B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nonempty (B ≃ₜ closedBall (0 : ℂ × ℝ) 1) := by
  obtain ⟨a⟩ := h
  obtain ⟨e, -⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ × ℝ) (by simp [Complex.finrank_real_complex])
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero])
    (convex_closedBall (0 : ℂ × ℝ) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero])
  exact ⟨a.trans e⟩

end SkeinStructure.Guts

end
