/-
The three-sphere as two closed three-balls glued along their boundaries.
-/
import Canon.BorderedFloer.Models.BallModel
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.Models.ClosedBallDouble
import Canon.Manifold.Orientation.Sphere
import Mathlib.Tactic

/-!
# The three-sphere as the double of the ball

The upper half of the three-sphere and the lower half, the latter composed with a reflection of the
ball, are orientation-preserving inclusions of the three-ball.  They cover the sphere and meet in
the boundary sphere, where they differ by the reflection; conjugation of the parametrising disc
is this reflection.

## Main results

* `BorderedFloer.BallModel.upperHalf_eq_lowerHalf_iff`: where the two halves meet.
* `BorderedFloer.BallModel.upperHalf_interior`, `lowerHalf_interior`: smoothness and orientation.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace BorderedFloer.BallModel

/-- The reflection of three-space in the plane of the first two coordinates. -/
def reflect (v : E3) : E3 := vec (v 0) (v 1) (-v 2)

/-- The reflection keeps the norm. -/
theorem norm_reflect (v : E3) : ‖reflect v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
  simp [reflect]

/-- The reflection is an involution. -/
theorem reflect_reflect (v : E3) : reflect (reflect v) = v := by
  ext i; fin_cases i <;> simp [reflect, vec]

/-- The reflection is smooth. -/
theorem contDiff_reflect : ContDiff ℝ ∞ reflect := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))
  · exact contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))
  · exact (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).neg

/-- Conjugation of the disc is the reflection of the sphere. -/
theorem capVec_conj (z : ℂ) : capVec ((starRingEnd ℂ) z) = reflect (capVec z) := by
  ext i
  fin_cases i <;> (simp [capVec, reflect, den, vec]; try ring)

/-- The reflection of the ball. -/
def reflectBall (x : ClosedBall 3) : ClosedBall 3 :=
  ClosedBall.mk (reflect x.val) ((norm_reflect _).le.trans (ClosedBall.norm_val_le x))

/-- The upper half of the sphere. -/
noncomputable def upperHalf (x : ClosedBall 3) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ClosedBall.hemisphere 1 x

/-- The lower half of the sphere, the ball reflected. -/
noncomputable def lowerHalf (x : ClosedBall 3) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ClosedBall.hemisphere (-1) (reflectBall x)

/-- A smooth graph map over the open ball, followed by an isometry of its base, preserves
orientation when the sign and the determinant of the isometry agree. -/
theorem half_preserves (ε : ℤˣ) (D : E3 → E3) (hD : ContDiff ℝ ∞ D) (hn : ∀ v, ‖D v‖ = ‖v‖)
    (hlin : ∀ (c : ℝ) (v : E3), D (c • v) = c • D v)
    (hval : ∀ v, D v = vec (v 0) (v 1) ((ε : ℤ) * v 2))
    {a : ClosedBall 3} (ha : ‖a.val‖ < 1) {j : ClosedBall 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hj : ∀ x, j x = ClosedBall.hemisphere ε (ClosedBall.mk (D x.val)
      ((hn _).le.trans (ClosedBall.norm_val_le x)))) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ j a ∧
      (ClosedBall.orientation 3).PreservesAt (Manifold.sphereOrientation 3) j a := by
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have hε2 : ((ε : ℤ) : ℝ) ^ 2 = 1 := (sq _).trans hε
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let P : E3 → EuclideanSpace ℝ (Fin 4) := fun w =>
    (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • ClosedBall.cons ((ε : ℤ) : ℝ) (D w)
  have hPmem : ∀ w, P w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun w => by
    have hp : 0 < 1 + ‖w‖ ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_smul, mul_pow,
      ClosedBall.norm_cons_sq, hn, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp.le, hε2, one_pow,
      inv_mul_cancel₀ hp.ne']
  have hPs : ContDiff ℝ ∞ P := by
    change ContDiff ℝ ∞ fun w : E3 =>
      (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • ClosedBall.cons ((ε : ℤ) : ℝ) (D w)
    have h1 : ContDiff ℝ ∞ fun w : E3 => Real.sqrt (1 + ‖w‖ ^ 2) :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity
    refine (h1.inv fun w => by positivity).smul ?_
    · refine contDiff_euclidean.2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · exact contDiff_const
      · exact (contDiff_piLp_apply (p := 2) (i := i)).comp hD
  let grow : E3 → E3 := fun v => (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • v
  have hpos : 0 < 1 - ‖a.val‖ ^ 2 := by nlinarith [norm_nonneg a.val]
  have hg : ContDiffAt ℝ ∞ grow a.val := by
    change ContDiffAt ℝ ∞ (fun v : E3 => (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • v) a.val
    have h1 : ContDiffAt ℝ ∞ (fun v : E3 => Real.sqrt (1 - ‖v‖ ^ 2)) a.val :=
      (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hpos.ne'
    exact (h1.inv (by positivity)).smul contDiffAt_id
  let h : E3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => ⟨P (grow v), hPmem _⟩
  have hmd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ h a.val :=
    ((hPs.contMDiff.codRestrict_sphere hPmem) (grow a.val)).comp a.val hg.contMDiffAt
  have hform : ∀ v : E3, ‖v‖ < 1 →
      P (grow v) = ClosedBall.cons (((ε : ℤ) : ℝ) * Real.sqrt (1 - ‖v‖ ^ 2)) (D v) := fun v hv => by
    have hp : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hs := Real.sqrt_pos.2 hp
    have e : 1 + ‖grow v‖ ^ 2 = (1 - ‖v‖ ^ 2)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hp.le]
      field_simp
      ring
    simp only [P, e, grow, hlin, Real.sqrt_inv, inv_inv]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mul_comm]
    · simp [hs.ne']
  have hev : j =ᶠ[nhds a] h ∘ ClosedBall.val := by
    filter_upwards [(isOpen_lt (continuous_norm.comp ClosedBall.continuous_val)
      continuous_const).mem_nhds (show ‖a.val‖ < 1 from ha)] with x hx
    refine Subtype.ext ?_
    rw [hj]
    change _ = P (grow x.val)
    rw [hform _ hx]
    change ClosedBall.cons _ _ = _
    simp only [ClosedBall.val_mk, hn]
  have hor : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3) h a.val := by
    rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 (hmd.mdifferentiableAt (by simp))]
    have hfd : ∀ u, fderiv ℝ (fun y => (h y : EuclideanSpace ℝ (Fin 4))) a.val u =
        ClosedBall.cons (((ε : ℤ) : ℝ) * (-(inner ℝ a.val u) / Real.sqrt (1 - ‖a.val‖ ^ 2))) (D u) := by
      let L : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
        { toFun := D
          map_add' := fun v w => by
            rw [hval, hval, hval]; ext i; fin_cases i <;> simp [vec, mul_add]
          map_smul' := hlin }
      have h1 := (((hasFDerivAt_id (𝕜 := ℝ) a.val).norm_sq).const_sub 1).sqrt hpos.ne'
      have h2 := h1.const_mul ((ε : ℤ) : ℝ)
      have h3 : HasFDerivAt (fun y => ClosedBall.cons (((ε : ℤ) : ℝ) * Real.sqrt (1 - ‖y‖ ^ 2)) (D y))
          ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi (Fin.cons
              (((ε : ℤ) : ℝ) • ((1 / (2 * Real.sqrt (1 - ‖a.val‖ ^ 2))) •
                -(2 • (innerSL ℝ a.val).comp (ContinuousLinearMap.id ℝ E3))))
              fun i => (EuclideanSpace.proj i).comp L))) a.val := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp a.val
          (hasFDerivAt_pi.2 fun i => ?_)
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using h2
        · simpa [L, Function.comp_def] using
            (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp a.val L.hasFDerivAt
      intro u
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun y => (h y : EuclideanSpace ℝ (Fin 4)))
        (f := fun y => ClosedBall.cons (((ε : ℤ) : ℝ) * Real.sqrt (1 - ‖y‖ ^ 2)) (D y)), h3.fderiv]
      · ext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
          ring
        · simp [L]
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds ha] with v hv
        exact hform v hv
    have hs := Real.sqrt_pos.2 hpos
    have hval' : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (Fin.cons (h a.val : EuclideanSpace ℝ (Fin 4)) fun i : Fin 3 =>
          fderiv ℝ (fun y => (h y : EuclideanSpace ℝ (Fin 4))) a.val
            (EuclideanSpace.single i (1 : ℝ))) =
        1 / Real.sqrt (1 - ‖a.val‖ ^ 2) := by
      rw [show (h a.val : EuclideanSpace ℝ (Fin 4)) = _ from hform _ ha]
      have hM : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
          (Fin.cons (ClosedBall.cons (((ε : ℤ) : ℝ) * Real.sqrt (1 - ‖a.val‖ ^ 2)) (D a.val))
            fun i : Fin 3 => fderiv ℝ (fun y => (h y : EuclideanSpace ℝ (Fin 4))) a.val
              (EuclideanSpace.single i (1 : ℝ))) =
          !![((ε : ℤ) : ℝ) * Real.sqrt (1 - ‖a.val‖ ^ 2),
              -(((ε : ℤ) : ℝ) * (a.val 0 / Real.sqrt (1 - ‖a.val‖ ^ 2))),
              -(((ε : ℤ) : ℝ) * (a.val 1 / Real.sqrt (1 - ‖a.val‖ ^ 2))),
              -(((ε : ℤ) : ℝ) * (a.val 2 / Real.sqrt (1 - ‖a.val‖ ^ 2)));
            a.val 0, 1, 0, 0;
            a.val 1, 0, 1, 0;
            ((ε : ℤ) : ℝ) * a.val 2, 0, 0, ((ε : ℤ) : ℝ)] := by
        ext i l
        rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
        refine Fin.cases ?_ (fun l => ?_) l
        · rw [Fin.cons_zero]
          fin_cases i <;> simp [ClosedBall.cons, hval, vec]
        · rw [Fin.cons_succ, hfd]
          fin_cases i <;> fin_cases l <;>
            simp [ClosedBall.cons, hval, vec, EuclideanSpace.inner_single_right] <;> ring
      rw [Basis.det_apply, hM, Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
      have hn2 := norm_sq_eq a.val
      have hsq := Real.sq_sqrt hpos.le
      field_simp
      linear_combination (((ε : ℤ) : ℝ) ^ 2) * hsq - (((ε : ℤ) : ℝ) ^ 2) * hn2 +
        (1 + (a.val 2) ^ 2 * ((ε : ℤ) : ℝ) ^ 2 - (a.val 2) ^ 2 * ((ε : ℤ) : ℝ) ^ 2) * hε2
    rw [hval']
    positivity
  have hvd : MDifferentiableAt (𝓡∂ 3) (𝓡 3) (ClosedBall.val : ClosedBall 3 → E3) a :=
    (ClosedBall.contMDiff_val a).mdifferentiableAt (by simp)
  have hjs : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ j a :=
    (hmd.comp a (ClosedBall.contMDiff_val a)).congr_of_eventuallyEq hev
  refine ⟨hjs, ?_⟩
  obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.PreservesAt.comp hor (ClosedBall.preserves_val a)
    (hmd.mdifferentiableAt (by simp)) hvd
  have e : j a = (h ∘ ClosedBall.val) a := hev.self_of_nhds
  refine ⟨A.trans (LinearEquiv.refl ℝ E3), fun v => ?_, ?_⟩
  · rw [hev.mfderiv_eq]
    exact hA v
  · rw [e]
    exact hAo

/-- The two halves cover the sphere. -/
theorem range_upperHalf_union : range upperHalf ∪ range lowerHalf = univ := by
  rw [← ClosedBall.range_hemisphere_union (n := 3)]
  congr 1
  have hR : Function.Involutive reflectBall := fun x => ClosedBall.ext (reflect_reflect _)
  exact hR.surjective.range_comp (ClosedBall.hemisphere (-1))

/-- Both halves are embeddings. -/
theorem isEmbedding_halves : Topology.IsEmbedding upperHalf ∧ Topology.IsEmbedding lowerHalf := by
  have hR : Function.Involutive reflectBall := fun x => ClosedBall.ext (reflect_reflect _)
  have hRc : Continuous reflectBall :=
    (contDiff_reflect.continuous.comp ClosedBall.continuous_val).subtype_mk _
  exact ⟨(ClosedBall.isClosedEmbedding_hemisphere 1).isEmbedding,
    (ClosedBall.isClosedEmbedding_hemisphere (-1)).isEmbedding.comp
      ((hRc.isClosedEmbedding hR.injective).isEmbedding)⟩

/-- The halves meet in the boundary sphere, identified by conjugation of the disc. -/
theorem upperHalf_eq_lowerHalf_iff (a b : ClosedBall 3) :
    upperHalf a = lowerHalf b ↔ ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      a = capPoint ((starRingEnd ℂ) z) ∧ b = capPoint z := by
  rw [upperHalf, lowerHalf, ClosedBall.hemisphere_eq_iff]
  constructor
  · rintro ⟨rfl, h | h⟩
    · exact absurd h (by decide)
    · have hb : ‖b.val‖ = 1 := (norm_reflect _).symm.trans h
      obtain ⟨z, hz, e⟩ := exists_capVec_eq hb
      refine ⟨z, hz, ClosedBall.ext ?_, ClosedBall.ext e.symm⟩
      change reflect b.val = capVec ((starRingEnd ℂ) z)
      rw [capVec_conj, e]
  · rintro ⟨z, -, rfl, rfl⟩
    exact ⟨ClosedBall.ext (capVec_conj z), Or.inr (norm_capVec _)⟩

/-- The upper half is smooth and preserves orientation inside. -/
theorem upperHalf_interior {a : ClosedBall 3} (ha : (𝓡∂ 3).IsInteriorPoint a) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ upperHalf a ∧
      (ClosedBall.orientation 3).PreservesAt (Manifold.sphereOrientation 3) upperHalf a :=
  half_preserves 1 id contDiff_id (fun _ => rfl) (fun _ _ => rfl)
    (fun v => by ext i; fin_cases i <;> simp [vec]) ((ClosedBall.isInteriorPoint_iff a).1 ha)
    fun _ => rfl

/-- The lower half is smooth and preserves orientation inside. -/
theorem lowerHalf_interior {a : ClosedBall 3} (ha : (𝓡∂ 3).IsInteriorPoint a) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ lowerHalf a ∧
      (ClosedBall.orientation 3).PreservesAt (Manifold.sphereOrientation 3) lowerHalf a :=
  half_preserves (-1) reflect contDiff_reflect norm_reflect
    (fun c v => by ext i; fin_cases i <;> simp [reflect, vec])
    (fun v => by ext i; fin_cases i <;> simp [reflect, vec])
    ((ClosedBall.isInteriorPoint_iff a).1 ha) fun _ => rfl

end BorderedFloer.BallModel

end
