/-
A cylinder that approaches the axis of the solid tube from one side.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.EmbeddedContact.StandardTube

/-!
# A cylinder beside the axis of the solid tube

The cylinder over the axis is moved in the direction of `x` by `exp (-h²)` at height `h`.  It
misses the axis and both of its ends still converge to it.  The field
`x (∂/∂x + (y / 2) ∂/∂z)` lies in the contact planes and vanishes exactly where `x = 0`, so it
has no zero on this cylinder and is no frame over the axis.  A sphere without punctures sits at
a point that the cylinder misses.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm EmbeddedContact.StandardTube

noncomputable section

namespace EmbeddedContact.ShiftedCylinder

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The distance from the axis at height `h`. -/
def shift (h : ℝ) : ℝ := Real.exp (-h ^ 2)

/-- The map of the shifted cylinder. -/
def shiftedMap (x : OnePoint ℂ) : ℝ × SolidTube :=
  ((cylinderMap 1 x).1, ((shift (cylinderMap 1 x).1, 0), (cylinderMap 1 x).2.2))

open Classical in
/-- The shifted cylinder. -/
def curve : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  map := shiftedMap

/-- The sphere without punctures at one point off the axis. -/
def farPoint : Parametrisation SolidTube where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := ∅
  map _ := (0, SolidTube.proj !₂[2, 0, 0])

/-- The field `x (∂/∂x + (y / 2) ∂/∂z)`. -/
def field : (q : SolidTube) → TangentSpace (𝓡 3) q := fun q =>
  (!₂[q.1.1, 0, q.1.1 * (q.1.2 / 2)] : Space3)

/-- The field lies in the contact planes. -/
theorem saddleForm_field (q : SolidTube) :
    SaddleTube.saddleForm 0 q (fun _ => field q) = 0 := by
  refine (SaddleTube.saddleForm_apply 0 q _).trans ?_
  simp [field]
  ring

/-- The field has no zero on the shifted cylinder. -/
theorem field_ne_zero (x : OnePoint ℂ) : field (shiftedMap x).2 ≠ 0 := fun h => by
  have h' : (!₂[(shiftedMap x).2.1.1, 0, (shiftedMap x).2.1.1 * ((shiftedMap x).2.1.2 / 2)] :
      Space3) = 0 := h
  simpa [shiftedMap, shift] using congrArg (fun v : Space3 => v 0) h'

/-- The shifted cylinder is smooth off the punctures. -/
theorem contMDiffAt_shiftedMap {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ shiftedMap (w₀ : OnePoint ℂ) := by
  refine contMDiffAt_of_coe ?_
  have hb := contDiffAt_branch 1 h₀
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w => (branch 1 w₀ w).1) w₀ := hb.fst.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞
      (fun w => SolidTube.proj ((branch 1 w₀ w).2 + shift (branch 1 w₀ w).1 • basisVec 0)) w₀ :=
    (SolidTube.contMDiff_proj ∞ _).comp w₀
      (hb.snd.add ((Real.contDiff_exp.contDiffAt.comp w₀ (hb.fst.pow 2).neg).smul
        contDiffAt_const)).contMDiffAt
  refine (h1.prodMk h2).congr_of_eventuallyEq ((eventually_map_coe 1 h₀).mono fun w hw => ?_)
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · have h := congrArg Prod.fst hw
    exact h
  · simp [shiftedMap, congrArg Prod.fst hw, SolidTube.proj, branch, basisVec]
  · simp [shiftedMap, SolidTube.proj, branch, basisVec]
  · simp [shiftedMap, congrArg Prod.snd hw, SolidTube.proj, basisVec]

open Classical in
/-- The punctured sphere is the plane less the origin. -/
theorem exists_of_mem_interior {x : OnePoint ℂ} (hx : x ∈ curve.interior) :
    ∃ w : ℂ, w ≠ 0 ∧ (w : OnePoint ℂ) = x := by
  change x ∈ ((({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ)) :
    Set (OnePoint ℂ))ᶜ) at hx
  induction x using OnePoint.rec with
  | infty => simp at hx
  | coe w => exact ⟨w, by simpa using hx, rfl⟩

open Classical in
/-- Membership in the punctured sphere of the shifted cylinder. -/
theorem mem_interior_iff {x : OnePoint ℂ} :
    x ∈ curve.interior ↔ ∃ w : ℂ, w ≠ 0 ∧ (w : OnePoint ℂ) = x := by
  refine ⟨exists_of_mem_interior, ?_⟩
  rintro ⟨w, hw, rfl⟩
  show (w : OnePoint ℂ) ∈ ((({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ)) :
    Set (OnePoint ℂ))ᶜ)
  simpa using hw

/-- The shifted cylinder tends to the axis at its negative puncture. -/
theorem tendsto_shiftedMap :
    Tendsto (fun r : ℝ => (shiftedMap ((r : ℂ) : OnePoint ℂ)).2) (𝓝[>] 0)
      (𝓝 (SaddleTube.axis 0)) := by
  have hh : Tendsto (fun r : ℝ => 1 / (2 * Real.pi) * Real.log r) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot (by positivity)
  have hsq : Tendsto (fun h : ℝ => h ^ 2) atBot atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_abs_atBot_atTop).congr fun h => sq_abs h
  have hs : Tendsto shift atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
  refine (((hs.comp hh).prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have e : cylinderMap 1 ((r : ℂ) : OnePoint ℂ) =
      (1 / (2 * Real.pi) * Real.log r, SaddleTube.axis 0) := by
    simpa [polar] using map_polar 1 hr 0
  simp [shiftedMap, e, SaddleTube.axis]

end EmbeddedContact.ShiftedCylinder

end
