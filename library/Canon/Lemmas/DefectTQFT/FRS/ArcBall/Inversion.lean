/-
The outside of the unit ball, read in a model of the ball turned over.
-/
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The outside of the unit ball

The inversion in the unit sphere carries the outside of the unit ball into the ball.  After it, the
inverse of a model of the ball reads the outside in the model read backwards, with the orientation
of space.

## Main definitions

* `DefectTQFT.ArcBall.invert`: the inversion.
* `DefectTQFT.ArcBall.outerPoint`: the outside in a model read backwards.
-/

open BordismB RibbonGraphB Set Filter CGP.UnitBall
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.ArcBall

/-- The square of the distance to the centre. -/
def radSq (v : ℝ × ℝ × ℝ) : ℝ :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

/-- The inversion in the unit sphere. -/
def invert (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (radSq v)⁻¹ • v

theorem radSq_invert (v : ℝ × ℝ × ℝ) : radSq (invert v) = (radSq v)⁻¹ := by
  rcases eq_or_ne (radSq v) 0 with h | h
  · simp [invert, h]
    simp [radSq]
  · simp only [invert, radSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    field_simp

theorem invert_invert (v : ℝ × ℝ × ℝ) : invert (invert v) = v := by
  rcases eq_or_ne (radSq v) 0 with h | h
  · have h1 : v.1 = 0 := by simp only [radSq] at h; nlinarith
    have h2 : v.2.1 = 0 := by simp only [radSq] at h; nlinarith
    have h3 : v.2.2 = 0 := by simp only [radSq] at h; nlinarith
    obtain rfl : v = 0 := Prod.ext h1 (Prod.ext h2 h3)
    simp [invert]
  · rw [invert, radSq_invert, inv_inv, invert, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem invert_injective : Function.Injective invert := fun v w h => by
  rw [← invert_invert v, h, invert_invert]

theorem contDiff_radSq : ContDiff ℝ ∞ radSq := by
  unfold radSq
  fun_prop

theorem contDiffAt_invert {v : ℝ × ℝ × ℝ} (hv : radSq v ≠ 0) : ContDiffAt ℝ ∞ invert v :=
  (contDiff_radSq.contDiffAt.inv hv).smul contDiffAt_id

theorem fderiv_invert {v : ℝ × ℝ × ℝ} (hv : radSq v ≠ 0) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ invert v w = (radSq v)⁻¹ • w -
      (2 * (v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2) * ((radSq v) ^ 2)⁻¹) • v := by
  rw [← ((contDiffAt_invert hv).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  have hl : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hr : HasDerivAt (fun t : ℝ => radSq (v + t • w))
      (2 * (v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2)) 0 := by
    have e : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => (x + t * y) ^ 2) (2 * (x * y)) 0 := fun x y => by
      simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x).fun_pow 2
    have h := ((e v.1 w.1).add (e v.2.1 w.2.1)).add (e v.2.2 w.2.2)
    rw [show 2 * (v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2) =
      2 * (v.1 * w.1) + 2 * (v.2.1 * w.2.1) + 2 * (v.2.2 * w.2.2) by ring]
    exact h
  have h0 : radSq (v + (0 : ℝ) • w) = radSq v := by simp
  have h := (hr.inv (by rwa [h0])).smul hl
  refine h.deriv.trans ?_
  rw [h0]
  simp [sub_eq_add_neg, ← neg_smul, div_eq_mul_inv]

theorem det3_fderiv_invert {v : ℝ × ℝ × ℝ} (hv : radSq v ≠ 0) :
    det3 (fderiv ℝ invert v (1, 0, 0)) (fderiv ℝ invert v (0, 1, 0))
      (fderiv ℝ invert v (0, 0, 1)) = -((radSq v) ^ 3)⁻¹ := by
  rw [fderiv_invert hv, fderiv_invert hv, fderiv_invert hv]
  simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
    mul_zero, add_zero, zero_add, zero_sub]
  field_simp
  simp only [radSq]
  ring

theorem preservesAt_neg_invert {v : ℝ × ℝ × ℝ} (hv : radSq v ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-(Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)) invert v := by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) invert v
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ invert v ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have h' := det_spaceCoord_eq_det3 fun i =>
    fderiv ℝ invert v ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2, det3_fderiv_invert hv] at h'
  refine lt_of_eq_of_lt ((congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun).trans h') ?_
  have : 0 < radSq v := lt_of_le_of_ne (by unfold radSq; positivity) (Ne.symm hv)
  simp only [neg_lt_zero]
  positivity

/-! ### The outside in a model read backwards -/

variable (M : CGP.UnitBall.Model)

/-- The map `ι` undoes `σ` on the closed ball. -/
private theorem ι_σ {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) :
    M.ι (M.σ p) = p := by
  have hσ : ∀ w, M.σ (M.ι w) = w := by
    obtain ⟨W, ι, σ, h1, h2, h3, h4, h5⟩ := M
    exact h3
  obtain ⟨-, -, hrange, -⟩ := M.isSpaceModel
  have hp' : p ∈ range M.ι := by
    rw [hrange]
    exact hp
  obtain ⟨w, rfl⟩ := hp'
  exact congrArg M.ι (hσ w)

/-- The open unit ball of space is open. -/
private theorem isOpen_openBall :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The point of the model read backwards at a point outside the ball. -/
def outerPoint (v : ℝ × ℝ × ℝ) : M.W.reverse.carrier :=
  M.σ (invert v)

theorem ι_outerPoint {v : ℝ × ℝ × ℝ} (hv : 1 ≤ radSq v) : M.ι (outerPoint M v) = invert v :=
  ι_σ M (by
    show radSq (invert v) ≤ 1
    rw [radSq_invert]
    exact inv_le_one_of_one_le₀ hv)

theorem invert_mem_ball {v : ℝ × ℝ × ℝ} (hv : 1 < radSq v) :
    invert v ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} := by
  show radSq (invert v) < 1
  rw [radSq_invert]
  exact inv_lt_one_of_one_lt₀ hv

theorem isOpen_outside : IsOpen {v : ℝ × ℝ × ℝ | 1 < radSq v} :=
  isOpen_lt continuous_const contDiff_radSq.continuous

theorem contMDiffOn_outerPoint :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (outerPoint M) {v | 1 < radSq v} :=
  M.contMDiffOn_σ.comp
    (contMDiffOn_iff_contDiffOn.2 fun _ hv =>
      (contDiffAt_invert (zero_lt_one.trans hv).ne').contDiffWithinAt)
    fun _ hv => invert_mem_ball hv

theorem mdifferentiableAt_outerPoint {v : ℝ × ℝ × ℝ} (hv : 1 < radSq v) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) v :=
  ((contMDiffOn_outerPoint M).contMDiffAt (isOpen_outside.mem_nhds hv)).mdifferentiableAt (by simp)

theorem outerPoint_injOn : InjOn (outerPoint M) {v | 1 ≤ radSq v} := fun v hv w hw h => by
  have h' := congrArg M.ι h
  rw [ι_outerPoint M hv, ι_outerPoint M hw] at h'
  exact invert_injective h'

theorem preservesAt_outerPoint {v : ℝ × ℝ × ℝ} (hv : 1 < radSq v) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.W.reverse.orientation (outerPoint M) v := by
  show (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
    (-M.W.orientation) (M.σ ∘ invert : ℝ × ℝ × ℝ → M.W.carrier) v
  exact Manifold.Orientation.PreservesAt.comp (g := M.σ) (f := invert)
    (M.preservesAt_σ (invert v) (invert_mem_ball hv)).neg
    (preservesAt_neg_invert (zero_lt_one.trans hv).ne')
    ((M.contMDiffOn_σ.contMDiffAt (isOpen_openBall.mem_nhds
      (invert_mem_ball hv))).mdifferentiableAt (by simp))
    ((contDiffAt_invert (zero_lt_one.trans hv).ne').differentiableAt (by simp)).mdifferentiableAt

theorem mfderiv_ι_outerPoint {v : ℝ × ℝ × ℝ} (hv : 1 < radSq v) (w : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι (outerPoint M v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) v w) : ℝ × ℝ × ℝ) =
      fderiv ℝ invert v w := by
  refine (mfderiv_comp_apply v (M.isSpaceModel.1.mdifferentiable (by simp) _)
    (mdifferentiableAt_outerPoint M hv) w).symm.trans ?_
  have he : M.ι ∘ outerPoint M =ᶠ[𝓝 v] invert :=
    (isOpen_outside.eventually_mem hv).mono fun p hp => ι_outerPoint M (le_of_lt hp)
  rw [he.mfderiv_eq, mfderiv_eq_fderiv]
  rfl

theorem bijective_mfderiv_ι (w : M.W.carrier) :
    Function.Bijective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι w) := by
  obtain ⟨L, hL, -⟩ := M.isSpaceModel.2.2.2 w
  have e : ⇑L = ⇑(mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι w) := funext hL
  exact e ▸ L.bijective

/-- A point of a model that is not on the sphere is an interior point. -/
theorem isInteriorPoint_of_radSq_lt {w : M.W.carrier} (hw : radSq (M.ι w) < 1) :
    (𝓡∂ (2 + 1)).IsInteriorPoint w := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : w ∈ (𝓡∂ (2 + 1)).boundary M.W.carrier := h
  rw [M.W.boundary_eq] at h'
  rcases h' with ⟨z, -, -⟩ | ⟨⟨t, x⟩, ht, rfl⟩
  · exact isEmptyElim z.2
  · have h0 : t.1 0 = 0 := ht
    have hx := EuclideanSpace.real_norm_sq_eq (n := Fin 3) x.1
    rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_three] at hx
    rw [M.ι_outCollar t (by rw [h0]; norm_num) x, h0] at hw
    simp only [radSq] at hw
    linarith

theorem outerPoint_interior {v : ℝ × ℝ × ℝ} (hv : 1 < radSq v) :
    outerPoint M v ∈ (𝓡∂ (2 + 1)).interior M.W.reverse.carrier := by
  refine isInteriorPoint_of_radSq_lt M (w := outerPoint M v) ?_
  rw [ι_outerPoint M hv.le]
  exact invert_mem_ball hv

end DefectTQFT.ArcBall

end
