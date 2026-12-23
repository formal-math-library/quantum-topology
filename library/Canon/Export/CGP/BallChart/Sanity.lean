/-
Tests for ball charts.
-/
import Canon.Export.CGP.BallChart
import Canon.Lemmas.Export.CGP.BallChartWitness
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The round unknot read as a line, a coupon at its corner, and charts that are none
-/

namespace Export.BallChartTest

open CategoryTheory MonoidalCategory RibbonGraphB Set Metric
open scoped Manifold ContDiff

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round unknot has a ball chart that reads it as a line. -/
theorem exists_ballChart (X : C) (d : Bool) :
    ∃ φ, IsBallChart (roundGraph X d) φ ∧
      ∀ v, φ v ∈ (roundGraph X d).support ↔ v 1 = 0 ∧ v 2 = 0 :=
  ⟨lineChart, isBallChart_roundGraph X d, fun v => by
    rw [roundGraph_support]; exact lineChart_mem_greatCircle_iff v⟩

/-- A chart at a point of the unknot that sees a round circle is none. -/
theorem not_ballChart_circle (X : C) (d : Bool) :
    ¬ IsBallChart (roundGraph X d)
      fun v => Knot.stereoInv (v + EuclideanSpace.single 0 (1 : ℝ)) :=
  not_isBallChart_roundGraph X d

/-- A coupon has a ball chart at a corner, where the graph is a sector of a plane: it contains a
radius of the ball without the opposite one. -/
theorem exists_ballChart_corner (f : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ (T : InManifold C (Manifold.Orientation.euclidean 3))
      (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsBallChart T φ ∧ φ (EuclideanSpace.single 1 1) ∈ T.support ∧
        φ (EuclideanSpace.single 1 (-1)) ∉ T.support :=
  exists_isBallChart_coupon_corner f

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T : InManifold C o}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The empty graph has no ball chart. -/
theorem not_ballChart_void : ¬ IsBallChart (InManifold.void (C := C) o) φ :=
  not_isBallChart_void o φ

/-- A ball chart has open range, keeps orientation, and has no two preimages of a point. -/
theorem ballChart_props (h : IsBallChart T φ) :
    IsOpen (range φ) ∧ φ 0 ∈ T.support ∧ (∀ v w, φ v = φ w → v = w) :=
  ⟨h.1.isOpen_range, h.center_mem, fun _ _ e => h.2.1 e⟩

/-- In the ball of radius four the graph runs straight into the centre. -/
theorem ballChart_segment (h : IsBallChart T φ) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 4)
    (hT : φ v ∈ T.support) : segment ℝ 0 v ⊆ φ ⁻¹' T.support := by
  rw [segment_eq_image]
  rintro _ ⟨t, ht, rfl⟩
  suffices h' : t • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4 by
    simpa using h.2.2.2.2 v (by simpa using hv) hT t ht.1 h'
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv

/-- The graph does not stop inside the ball: with a point off the centre it contains the point of
the boundary sphere on the same radius. -/
theorem ballChart_radius (h : IsBallChart T φ) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 4)
    (h0 : v ≠ 0) (hT : φ v ∈ T.support) : φ ((4 / ‖v‖) • v) ∈ T.support := by
  refine h.2.2.2.2 v (by simpa using hv) hT _ (by positivity) ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]

/-- The mirror image of a ball chart is none, although it sees the same cone: ball charts keep
orientation. -/
theorem not_ballChart_mirror (h : IsBallChart T φ) : ¬ IsBallChart T fun v => φ (-v) := by
  intro h'
  obtain ⟨A, hA, hAo⟩ := h.2.2.1 (-0)
  obtain ⟨B, hB, hBo⟩ := h'.2.2.1 0
  have hφd : MDifferentiableAt (𝓡 3) (𝓡 3) φ (-0) :=
    (h.1 (-0)).contMDiffAt.mdifferentiableAt (by simp)
  have hnd : HasMFDerivAt (𝓡 3) (𝓡 3) (fun v : EuclideanSpace ℝ (Fin 3) => -v) 0
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3))).neg.hasMFDerivAt
  have hneg : B = (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _).trans A := by
    refine LinearEquiv.ext fun v => (hB v).trans ?_
    erw [(hφd.hasMFDerivAt.comp 0 hnd).mfderiv]
    exact (hA (-v)).symm
  subst hneg
  have key : ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
      (n : ℕ) (hn : n = 3)
      (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] V) (e : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin n)),
      Orientation.map (Fin n) ((LinearEquiv.neg ℝ).trans A) e ≠ Orientation.map (Fin n) A e := by
    intro V _ _ n hn A e he
    subst hn
    have hd : LinearMap.det ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
      rw [show ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • LinearMap.id from by
          ext v; simp, LinearMap.det_smul]
      norm_num
    have h1 := (Orientation.map_eq_neg_iff_det_neg e (LinearEquiv.neg ℝ)
      (by simp)).2 hd
    have h2 : Orientation.map (Fin 3) ((LinearEquiv.neg ℝ).trans A) e =
        Orientation.map (Fin 3) A (Orientation.map (Fin 3) (LinearEquiv.neg ℝ) e) := by
      induction e using Module.Ray.ind with
      | h v hv => rfl
    rw [h2, h1] at he
    exact Module.Ray.ne_neg_self e ((Orientation.map (Fin 3) A).injective he).symm
  exact key (TangentSpace (𝓡 3) (φ (-0))) _ finrank_euclideanSpace_fin A _
    ((Equiv.injective _) (hBo.trans hAo.symm))

/-- A ball chart of a graph in space has positive Jacobian at its centre: it follows the
right-hand rule of space. -/
theorem ballChart_det_pos {T : InManifold C (Manifold.Orientation.euclidean 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsBallChart T φ) :
    0 < (fderiv ℝ φ 0).det := by
  obtain ⟨A, hA, hAo⟩ := h.2.2.1 0
  let A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  have e : (A' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (fderiv ℝ φ 0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ext fun v => (hA v).trans (by rw [mfderiv_eq_fderiv]; rfl)
  have key : ∀ (n : ℕ) (q : n = n) (x : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin n)),
      Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr q) x = x := fun n q x => by simp
  have h1 : Orientation.map _ A' ((Manifold.Orientation.euclidean 3).toFun 0) =
      (Manifold.Orientation.euclidean 3).toFun 0 := (key _ _ _).symm.trans hAo
  have h2 := (Orientation.map_eq_iff_det_pos _ A' (by simp)).1 h1
  rw [e] at h2
  exact h2

end Export.BallChartTest
