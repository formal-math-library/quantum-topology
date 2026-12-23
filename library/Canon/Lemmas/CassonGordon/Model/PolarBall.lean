/-
Polar coordinates on a punctured ball.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.LinearCombination

/-!
# Polar coordinates on a punctured ball

The punctured ball of radius `r` in `ℝ⁴` is `S³ × ℝ` by `(u, t) ↦ (r σ t) u`, `σ` the logistic
function; so it is the punctured space `{e^t u}` by `w ↦ (r - ‖w‖)⁻¹ w`.  A group of linear
isometries acts on the sphere, and all these maps commute with it.

## Main definitions

* `CassonGordon.RotSphere`, `CassonGordon.polarPoint`: the sphere with the action, `e^t u`.
* `CassonGordon.puncturedBall`, `CassonGordon.polarBall`: the punctured ball and its coordinates.
-/

open Set Metric Real
open scoped ContDiff

noncomputable section

namespace CassonGordon

variable {Γ : Type} [CommGroup Γ]

/-- The unit sphere of `ℝ⁴` with the action of `Γ` by the linear isometries `R`. -/
def RotSphere (_R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace RotSphere

variable {R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}

instance : TopologicalSpace (RotSphere R) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

instance : T2Space (RotSphere R) :=
  inferInstanceAs (T2Space (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

instance : CompactSpace (RotSphere R) :=
  inferInstanceAs (CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

instance : Nonempty (RotSphere R) :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

/-- The point of `ℝ⁴`. -/
def vec (u : RotSphere R) : EuclideanSpace ℝ (Fin 4) := Subtype.val u

/-- The point has norm one. -/
@[simp]
theorem norm_vec (u : RotSphere R) : ‖vec u‖ = 1 := mem_sphere_zero_iff_norm.1 u.2

/-- The point of the sphere with a given vector. -/
def ofVec (v : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ = 1) : RotSphere R :=
  ⟨v, mem_sphere_zero_iff_norm.2 hv⟩

/-- The vector determines the point. -/
theorem ext {u u' : RotSphere R} (h : vec u = vec u') : u = u' := Subtype.ext h

/-- The vector is continuous. -/
theorem continuous_vec : Continuous (vec : RotSphere R → EuclideanSpace ℝ (Fin 4)) :=
  continuous_subtype_val

instance : MulAction Γ (RotSphere R) where
  smul h u := ofVec (R h (vec u)) (by rw [LinearIsometryEquiv.norm_map, norm_vec])
  one_smul u := ext (by
    show R 1 (vec u) = vec u
    rw [map_one]
    rfl)
  mul_smul h h' u := ext (by
    show R (h * h') (vec u) = R h (R h' (vec u))
    rw [map_mul]
    rfl)

/-- The action. -/
theorem vec_smul (h : Γ) (u : RotSphere R) : vec (h • u) = R h (vec u) := rfl

instance : ContinuousConstSMul Γ (RotSphere R) :=
  ⟨fun h => ((R h).continuous.comp continuous_vec).subtype_mk _⟩

/-- The sphere is connected. -/
theorem isPreconnected_univ : IsPreconnected (univ : Set (RotSphere R)) :=
  (Subtype.preconnectedSpace (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
    (0 : EuclideanSpace ℝ (Fin 4)) 1)).isPreconnected_univ

end RotSphere

variable {R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}

/-- The point `e^t u`. -/
def polarPoint (p : RotSphere R × ℝ) : EuclideanSpace ℝ (Fin 4) := exp p.2 • p.1.vec

/-- The punctured open ball of radius `r`. -/
def puncturedBall (r : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨ball 0 r \ {0}, isOpen_ball.sdiff isClosed_singleton⟩

/-- The points of the punctured ball. -/
theorem mem_puncturedBall {r : ℝ} {w : EuclideanSpace ℝ (Fin 4)} :
    w ∈ puncturedBall r ↔ ‖w‖ < r ∧ w ≠ 0 := by
  show w ∈ ball 0 r \ {0} ↔ _
  simp

/-- The norm of a point of the punctured ball. -/
theorem norm_mem_Ioo {r : ℝ} (w : puncturedBall r) :
    ‖(w : EuclideanSpace ℝ (Fin 4))‖ ∈ Ioo 0 r :=
  ⟨norm_pos_iff.2 (mem_puncturedBall.1 w.2).2, (mem_puncturedBall.1 w.2).1⟩

/-- The radius at a time. -/
def radiusAt (r t : ℝ) : ℝ := r * sigmoid t

/-- The radius at a time lies below `r`. -/
theorem radiusAt_mem_Ioo {r : ℝ} (hr : 0 < r) (t : ℝ) : radiusAt r t ∈ Ioo 0 r :=
  ⟨mul_pos hr (sigmoid_pos t), mul_lt_of_lt_one_right hr (sigmoid_lt_one t)⟩

/-- The radius increases. -/
theorem strictMono_radiusAt {r : ℝ} (hr : 0 < r) : StrictMono (radiusAt r) :=
  fun _ _ h => mul_lt_mul_of_pos_left (sigmoid_lt h) hr

/-- The time of a radius. -/
theorem log_radiusAt {r : ℝ} (hr : 0 < r) (t : ℝ) :
    log (radiusAt r t / (r - radiusAt r t)) = t := by
  rw [radiusAt, sigmoid_def, show r * (1 + exp (-t))⁻¹ / (r - r * (1 + exp (-t))⁻¹) = exp t by
    rw [exp_neg]
    field_simp
    ring, log_exp]

/-- The radius of the time of a radius. -/
theorem radiusAt_log {r ρ : ℝ} (hρ : ρ ∈ Ioo 0 r) : radiusAt r (log (ρ / (r - ρ))) = ρ := by
  have h : 0 < r - ρ := sub_pos.2 hρ.2
  have hρ0 : ρ ≠ 0 := hρ.1.ne'
  have hr : r ≠ 0 := (hρ.1.trans hρ.2).ne'
  rw [radiusAt, sigmoid_def, exp_neg, exp_log (div_pos hρ.1 h), inv_div,
    show 1 + (r - ρ) / ρ = r / ρ by field_simp; ring, inv_div]
  field_simp

/-- The norm of the point with given polar coordinates. -/
theorem norm_radiusAt_smul {r : ℝ} (hr : 0 < r) (p : RotSphere R × ℝ) :
    ‖radiusAt r p.2 • p.1.vec‖ = radiusAt r p.2 := by
  rw [norm_smul, Real.norm_of_nonneg (radiusAt_mem_Ioo hr p.2).1.le, RotSphere.norm_vec, mul_one]

/-- It lies in the punctured ball. -/
theorem radiusAt_smul_mem {r : ℝ} (hr : 0 < r) (p : RotSphere R × ℝ) :
    radiusAt r p.2 • p.1.vec ∈ puncturedBall r :=
  mem_puncturedBall.2 ⟨(norm_radiusAt_smul hr p).trans_lt (radiusAt_mem_Ioo hr p.2).2,
    norm_pos_iff.1 ((radiusAt_mem_Ioo hr p.2).1.trans_eq (norm_radiusAt_smul hr p).symm)⟩

/-- The unit vector of a point of the punctured ball. -/
theorem norm_unit {r : ℝ} (w : puncturedBall r) :
    ‖‖(w : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
  norm_smul_inv_norm (mem_puncturedBall.1 w.2).2

/-- **Polar coordinates on the punctured ball.** -/
def polarBall {r : ℝ} (hr : 0 < r) : RotSphere R × ℝ ≃ₜ puncturedBall r where
  toFun p := ⟨radiusAt r p.2 • p.1.vec, radiusAt_smul_mem hr p⟩
  invFun w := (RotSphere.ofVec (‖(w : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 4)))
      (norm_unit w),
    log (‖(w : EuclideanSpace ℝ (Fin 4))‖ / (r - ‖(w : EuclideanSpace ℝ (Fin 4))‖)))
  left_inv p := by
    have h := radiusAt_mem_Ioo hr p.2
    have hn := norm_radiusAt_smul hr p
    refine Prod.ext (RotSphere.ext ?_) ?_
    · show ‖radiusAt r p.2 • p.1.vec‖⁻¹ • radiusAt r p.2 • p.1.vec = p.1.vec
      rw [hn, inv_smul_smul₀ h.1.ne']
    · show log (‖radiusAt r p.2 • p.1.vec‖ / (r - ‖radiusAt r p.2 • p.1.vec‖)) = p.2
      rw [hn, log_radiusAt hr]
  right_inv w := Subtype.ext <| by
    show radiusAt r (log (‖(w : EuclideanSpace ℝ (Fin 4))‖ /
        (r - ‖(w : EuclideanSpace ℝ (Fin 4))‖))) •
      (‖(w : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 4))) =
      (w : EuclideanSpace ℝ (Fin 4))
    rw [radiusAt_log (norm_mem_Ioo w)]
    exact smul_inv_smul₀ (norm_mem_Ioo w).1.ne' (w : EuclideanSpace ℝ (Fin 4))
  continuous_toFun := Continuous.subtype_mk
    ((show Continuous fun p : RotSphere R × ℝ => r * sigmoid p.2 from
      continuous_const.mul (continuous_sigmoid.comp continuous_snd)).smul
      (RotSphere.continuous_vec.comp continuous_fst)) _
  continuous_invFun := by
    have hn : Continuous fun w : puncturedBall r => ‖(w : EuclideanSpace ℝ (Fin 4))‖ :=
      continuous_norm.comp continuous_subtype_val
    exact (Continuous.subtype_mk
      ((hn.inv₀ fun w => (norm_mem_Ioo w).1.ne').smul continuous_subtype_val) _).prodMk
      ((hn.div (continuous_const.sub hn) fun w => (sub_pos.2 (norm_mem_Ioo w).2).ne').log
        fun w => (div_pos (norm_mem_Ioo w).1 (sub_pos.2 (norm_mem_Ioo w).2)).ne')

variable {r : ℝ} (hr : 0 < r)

/-- The point with given polar coordinates. -/
theorem coe_polarBall (p : RotSphere R × ℝ) :
    (polarBall hr p : EuclideanSpace ℝ (Fin 4)) = radiusAt r p.2 • p.1.vec := rfl

/-- Its norm. -/
theorem norm_polarBall (p : RotSphere R × ℝ) :
    ‖(polarBall hr p : EuclideanSpace ℝ (Fin 4))‖ = radiusAt r p.2 :=
  norm_radiusAt_smul hr p

/-- The polar coordinates commute with the isometries. -/
theorem polarBall_smul (h : Γ) (u : RotSphere R) (t : ℝ) :
    (polarBall hr (h • u, t) : EuclideanSpace ℝ (Fin 4)) = R h (polarBall hr (u, t)) := by
  rw [coe_polarBall, coe_polarBall, map_smul, RotSphere.vec_smul]

/-- The punctured ball stretched to the punctured space. -/
def stretch (r : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (r - ‖w‖)⁻¹ • w

/-- The punctured space shrunk to the punctured ball. -/
def shrink (r : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (r / (1 + ‖v‖)) • v

/-- Stretching gives the point `e^t u`. -/
theorem stretch_polarBall (p : RotSphere R × ℝ) : stretch r (polarBall hr p) = polarPoint p := by
  have h := radiusAt_mem_Ioo hr p.2
  rw [stretch, norm_polarBall, coe_polarBall, smul_smul, polarPoint, inv_mul_eq_div]
  congr 1
  conv_rhs => rw [← log_radiusAt hr p.2, exp_log (div_pos h.1 (sub_pos.2 h.2))]

/-- Shrinking gives the point of the punctured ball. -/
theorem shrink_polarPoint (p : RotSphere R × ℝ) : shrink r (polarPoint p) = polarBall hr p := by
  rw [shrink, coe_polarBall, polarPoint, smul_smul, radiusAt, sigmoid_def, norm_smul,
    Real.norm_of_nonneg (exp_pos _).le, RotSphere.norm_vec, mul_one]
  congr 1
  rw [exp_neg]
  field_simp
  ring

/-- Stretching is smooth on the punctured ball. -/
theorem contDiffAt_stretch {r : ℝ} (w : puncturedBall r) :
    ContDiffAt ℝ ∞ (stretch r) (w : EuclideanSpace ℝ (Fin 4)) :=
  ((contDiffAt_const.sub (contDiffAt_norm ℝ (mem_puncturedBall.1 w.2).2)).inv
    (sub_pos.2 (norm_mem_Ioo w).2).ne').smul contDiffAt_id

/-- Shrinking is smooth off the origin. -/
theorem contDiffAt_shrink (r : ℝ) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (shrink r) v :=
  (contDiffAt_const.div (contDiffAt_const.add (contDiffAt_norm ℝ hv))
    (by positivity : (0 : ℝ) < 1 + ‖v‖).ne').smul contDiffAt_id

/-- The time of a point `e^t u`. -/
theorem norm_polarPoint (p : RotSphere R × ℝ) : ‖polarPoint p‖ = exp p.2 := by
  rw [polarPoint, norm_smul, Real.norm_of_nonneg (exp_pos _).le, RotSphere.norm_vec, mul_one]

/-- Every nonzero vector is some `e^t u`. -/
theorem exists_polarPoint_eq {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    ∃ p : RotSphere R × ℝ, polarPoint p = v :=
  ⟨(RotSphere.ofVec (‖v‖⁻¹ • v) (norm_smul_inv_norm hv), log ‖v‖), by
    show exp (log ‖v‖) • (‖v‖⁻¹ • v) = v
    rw [exp_log (norm_pos_iff.2 hv), smul_inv_smul₀ (norm_ne_zero_iff.2 hv)]⟩

end CassonGordon
