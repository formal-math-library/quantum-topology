import Canon.Lemmas.ComplementaryLemmas.LinkSphere.RoundSphere

/-!
# Signs of the points of an oriented 0-manifold

Over the oriented line a point of an object of the bordism category has a sign: the frame of the
orientation points along the arrow of time or against it.

The example is the pair of points `1` and `-1` of the line without the origin, with the arrow of time
away from the origin and the orientation away from the origin on both sides: both points are
positive.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold Bundle Set Bordism
open scoped HnManifold

noncomputable section

universe u

namespace ComplementaryLemmas.LinkSphere

/-- A frame of a line, turned by a matrix with one entry. -/
theorem smul_frame_zero {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    (b : OrthonormalFrameBundle I X) (A : Matrix.orthogonalGroup (Fin 1) ℝ) :
    (b.smul A).frame 0 = (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • b.frame 0 := by
  change (OrthonormalBasis.ofRepr
    (b.frame.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv 1 A).symm)) 0 = _
  rw [← OrthonormalBasis.repr_symm_single]
  change b.frame.repr.symm (Matrix.orthogonalGroup.toLinearIsometryEquiv 1 A
    (EuclideanSpace.single 0 1)) = _
  have h : Matrix.orthogonalGroup.toLinearIsometryEquiv 1 A (EuclideanSpace.single 0 1) =
      (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    refine (FlatFrame.toEuclideanCLM_single_apply (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0).trans ?_
    simp
  rw [h, map_smul, b.frame.repr_symm_single]

/-- The entry of an orthogonal matrix with one entry is `1` or `-1`. -/
theorem entry_eq_or (A : Matrix.orthogonalGroup (Fin 1) ℝ) :
    (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 ∨ (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
  have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).1 A.2) 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h
  exact mul_self_eq_one_iff.1 h

/-- The coordinate of a point of the unit sphere of the line is `1` or `-1`. -/
theorem apply_zero_eq_or {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ Metric.sphere 0 1) :
    x 0 = 1 ∨ x 0 = -1 := by
  have h := mem_sphere_zero_iff_norm.1 hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at h
  exact eq_or_eq_neg_of_abs_eq h

/-- The only rotation of the line is the identity. -/
theorem specialOrthogonalInclusion_one_apply (g : Matrix.specialOrthogonalGroup (Fin 1) ℝ) :
    FlatFrame.specialOrthogonalInclusion 1 g = 1 := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have h : (g : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).2
  rw [Matrix.det_fin_one] at h
  exact h

section Signs

variable {G : Type u} [Group G] [TopologicalSpace G] {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

/-- The matrix of a class, when the group acts trivially. -/
def classMatrix (hρ : ∀ g, ρ g = 1) {X : Type*} [TopologicalSpace X] {P : PrincipalBundle.{u} G X} :
    P.extendGroup ρ → Matrix.orthogonalGroup (Fin 1) ℝ :=
  Quot.lift Prod.snd fun x y ⟨h, hy⟩ ↦ by rw [hy, hρ, one_mul]

/-- The frame of a point of the bundle, compared with a frame which belongs to the point up to the
matrix `k`. -/
theorem frame_zero_eq (hρ : ∀ g, ρ g = 1) {X : HnManifold.{u} (𝓡 1) ρ} {x : X.carrier}
    {b b' : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) x)} {p p' : X.hnStructure.bundle.E}
    {k : Matrix.orthogonalGroup (Fin 1) ℝ}
    (h : X.hnStructure.θ ⟨x, b⟩ = PrincipalBundle.extendGroup.mk ρ (p, k))
    (h' : X.hnStructure.θ ⟨x, b'⟩ = PrincipalBundle.extendGroup.mk ρ (p', 1)) :
    b' 0 = (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • b 0 := by
  let A : Matrix.orthogonalGroup (Fin 1) ℝ :=
    ⟨b.toBasis.toMatrix b', b.toMatrix_orthonormalBasis_mem_orthogonal b'⟩
  have hA : b' 0 = (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • b 0 :=
    (b.toBasis.sum_toMatrix_smul_self b' 0).symm.trans (by
      rw [Fin.sum_univ_one, OrthonormalBasis.coe_toBasis])
  have hb : (⟨x, b⟩ : OrthonormalFrameBundle (𝓡 1) X.carrier).smul A = ⟨x, b'⟩ := by
    refine congrArg (OrthonormalFrameBundle.mk x) (DFunLike.ext _ _ fun j ↦ ?_)
    rw [Subsingleton.elim j 0, hA]
    exact smul_frame_zero ⟨x, b⟩ A
  have hk : k * A = 1 := by
    have h₁ := congrArg (classMatrix hρ) ((X.hnStructure.θ_smul ⟨x, b⟩ A).symm.trans
      ((congrArg _ hb).trans h'))
    rw [h] at h₁
    exact h₁
  have hk' : (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix.orthogonalGroup (Fin 1) ℝ ↦
      (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0) hk
  rw [hA]
  congr 1
  rcases entry_eq_or k with h₁ | h₁ <;> rw [h₁] at hk' ⊢ <;> linarith

/-- The sign of a point at the end of an interval: it is positive exactly if the direction `x` of the
end has the sign of the matrix `k` which compares the frame with that of the interval. -/
theorem pointsForward_frame_iff (hρ : ∀ g, ρ g = 1) {Y : HnObject.{u} ρ}
    {e : EuclideanSpace ℝ (Fin 1) → Y.germ.carrier} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.sphere 0 1) {hy : e x ∈ Y.time ⁻¹' {0}}
    (ht : Y.PointsForward ⟨e x, hy⟩ (mfderiv (𝓡 1) (𝓡 1) e x x))
    {k : Matrix.orthogonalGroup (Fin 1) ℝ}
    (hb : ∃ (b : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) (e x)))
      (p : Y.germ.hnStructure.bundle.E),
      (b.toBasis.toMatrix fun j =>
        mfderiv (𝓡 1) (𝓡 1) e x (EuclideanSpace.single j (1 : ℝ))).PosDef ∧
      Y.germ.hnStructure.θ ⟨e x, b⟩ = PrincipalBundle.extendGroup.mk ρ (p, k))
    {b' : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) (e x))} {p' : Y.germ.hnStructure.bundle.E}
    (hb' : Y.germ.hnStructure.θ ⟨e x, b'⟩ = PrincipalBundle.extendGroup.mk ρ (p', 1)) :
    Y.PointsForward ⟨e x, hy⟩ (b' 0) ↔ (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = x 0 := by
  obtain ⟨b, p, hv, hθ⟩ := hb
  have hbb := frame_zero_eq hρ hθ hb'
  let dt : TangentSpace (𝓡 1) (e x) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) Y.time (e x)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] TangentSpace (𝓡 1) (e x) := mfderiv (𝓡 1) (𝓡 1) e x
  obtain ⟨c, hc, hL⟩ : ∃ c : ℝ, 0 < c ∧ L (EuclideanSpace.single 0 (1 : ℝ)) = c • b 0 :=
    ⟨_, hv.diag_pos, (b.toBasis.sum_toMatrix_smul_self (fun j =>
      mfderiv (𝓡 1) (𝓡 1) e x (EuclideanSpace.single j (1 : ℝ))) 0).symm.trans (by
        rw [Fin.sum_univ_one, OrthonormalBasis.coe_toBasis])⟩
  have hx₁ : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i
    simp
  have hδ : dt (b 0) ≠ 0 := fun h ↦ Y.mfderiv_time_ne_zero (e x) hy (by
    show dt = 0
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [← b.sum_repr w, Fin.sum_univ_one, map_smul, h, smul_zero, zero_apply])
  have hd : dt (L x) = x 0 * (c * dt (b 0)) := by
    rw [(congrArg L hx₁).trans ((map_smul L _ _).trans (congrArg _ hL)), map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  change Y.arrow.orientation _ = _ ↔ 0 < dt (L x) at ht
  unfold HnObject.PointsForward
  rw [ht, hd, hbb, map_smul]
  change (0 < x 0 * (c * dt (b 0)) ↔ 0 < (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * dt (b 0)) ↔ _
  generalize dt (b 0) = δ at hδ
  have hp : 0 < c * δ ↔ 0 < δ := mul_pos_iff_of_pos_left hc
  have hn : c * δ < 0 ↔ δ < 0 := ⟨fun h ↦ neg_of_mul_neg_right h hc.le, mul_neg_of_pos_of_neg hc⟩
  have h₁ : (1 : ℝ) ≠ -1 := by norm_num
  rcases hδ.lt_or_gt with h | h <;> rcases apply_zero_eq_or hx with h₂ | h₂ <;>
    rcases entry_eq_or k with h₃ | h₃ <;> rw [h₂, h₃] <;> simp [hp, hn, h, h.not_gt, h₁, h₁.symm]

end Signs

/-- A point of the line without the origin has a nonzero coordinate. -/
theorem apply_zero_ne_zero (x : punctured 1) : (x : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0 := fun h ↦
  x.2 (PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)

open Classical in
/-- The matrix `1` on the right of the origin and `-1` on the left: it takes the frame which points
away from the origin to the standard frame. -/
def outward : C(punctured 1, Matrix.orthogonalGroup (Fin 1) ℝ) where
  toFun x := if 0 < (x : EuclideanSpace ℝ (Fin 1)) 0 then 1 else -1
  continuous_toFun := by
    have hc : Continuous fun x : punctured 1 ↦ (x : EuclideanSpace ℝ (Fin 1)) 0 := by fun_prop
    have h : IsClopen {x : punctured 1 | 0 < (x : EuclideanSpace ℝ (Fin 1)) 0} := by
      refine ⟨?_, isOpen_lt continuous_const hc⟩
      rw [show {x : punctured 1 | 0 < (x : EuclideanSpace ℝ (Fin 1)) 0} =
        {x : punctured 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 1)) 0} from
          Set.ext fun x ↦ (apply_zero_ne_zero x).symm.le_iff_lt.symm]
      exact isClosed_le continuous_const hc
    exact continuous_const.if (fun x hx ↦ by rw [h.frontier_eq] at hx; exact hx.elim)
      continuous_const

/-- The frame given by this matrix points away from the origin. -/
theorem inner_outward_pos (x : punctured 1) {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v = WithLp.toLp 2 fun i ↦ (outward x : Matrix (Fin 1) (Fin 1) ℝ) i 0) :
    0 < inner ℝ (x : EuclideanSpace ℝ (Fin 1)) v := by
  rw [hv, PiLp.inner_apply, Fin.sum_univ_one]
  have h₀ := apply_zero_ne_zero x
  change 0 < ((if 0 < (x : EuclideanSpace ℝ (Fin 1)) 0 then 1 else -1 :
    Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
      (x : EuclideanSpace ℝ (Fin 1)) 0
  split_ifs with h
  · simpa using h
  · change 0 < (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (x : EuclideanSpace ℝ (Fin 1)) 0
    simpa using lt_of_le_of_ne (not_lt.1 h) h₀

/-- The points `1` and `-1` of the oriented line without the origin, with the orientation and the
arrow of time away from the origin. -/
def outwardPair : HnObject.{0} (FlatFrame.specialOrthogonalInclusion 1) :=
  roundSphere (FlatFrame.specialOrthogonalInclusion 1) outward

/-- Both points of this pair are positive. -/
theorem exists_pointsForward_outwardPair (y : outwardPair.time ⁻¹' {0}) :
    ∃ (b : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) y.1))
      (p : outwardPair.germ.hnStructure.bundle.E),
      outwardPair.germ.hnStructure.θ ⟨y, b⟩ = PrincipalBundle.extendGroup.mk _ (p, 1) ∧
      outwardPair.PointsForward y (b 0) := by
  refine ⟨(inclusion 1).frameOf y.1 (outward y.1), (y.1, 1), ?_, ?_⟩
  · refine (HnManifold.ofFrames_θ_eq_iff (h₂ := frames_smul outward)).2 ⟨rfl, ?_⟩
    refine (frames_frameOf outward _ _).trans ?_
    rw [map_one, mul_one]
    change (if _ then _ else _) * (if _ then _ else _) = _
    split_ifs <;> simp
  · exact iff_of_true rfl ((mfderiv_time_apply y.1 _).symm ▸
      mul_pos two_pos (inner_outward_pos y.1 (frameOf_apply y.1 (outward y.1) 0)))

end ComplementaryLemmas.LinkSphere
