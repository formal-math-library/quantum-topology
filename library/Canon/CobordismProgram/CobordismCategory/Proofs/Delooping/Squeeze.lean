import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.CobordismProgram.Submanifolds.Proofs.Pullback
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Squeezing horizontal coordinates into a ball

Let the space `E` project to an inner product space `Y` with a section.  The maps which send the
`Y`-coordinate `y` to `y / √(1 + t² ‖y‖²)` and keep the rest form a family of open embeddings of
`E` from the identity at `t = 0` to one into the open unit cylinder at `t = 1`, and they never
increase the norm of the coordinate.  Pulling members back along them deforms every family to one
determined by the parts over the unit ball.

## Main definitions

* `CobordismProgram.Delooping.squeeze`: the embeddings.
* `CobordismProgram.Delooping.squeezeMember`: the pulled back members.

## Main results

* `CobordismProgram.Delooping.isFamily_squeezeMember`: squeezed families are families.
* `CobordismProgram.Delooping.norm_squeeze_le`, `norm_squeeze_one_lt`.
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Delooping

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y]

/-- The factor by which the horizontal coordinate shrinks. -/
def squeezeFactor (t : ℝ) (y : Y) : ℝ := (Real.sqrt (1 + t ^ 2 * ‖y‖ ^ 2))⁻¹

/-- The factor of the squeeze is positive. -/
theorem squeezeFactor_pos (t : ℝ) (y : Y) : 0 < squeezeFactor t y :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The factor of the squeeze is at most one. -/
theorem squeezeFactor_le_one (t : ℝ) (y : Y) : squeezeFactor t y ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity)))

variable [InnerProductSpace ℝ Y] (π : E →L[ℝ] Y) (j : Y →L[ℝ] E)

/-- The factor of the squeeze is smooth. -/
theorem contDiff_squeezeFactor : ContDiff ℝ ∞ fun q : Y × ℝ => squeezeFactor q.2 q.1 := by
  have h : ContDiff ℝ ∞ fun q : Y × ℝ => 1 + q.2 ^ 2 * ‖q.1‖ ^ 2 :=
    contDiff_const.add ((contDiff_snd.pow 2).mul (contDiff_fst.norm_sq ℝ))
  exact (h.sqrt fun q => by positivity).inv fun q => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The embedding at time `t`. -/
def squeeze (t : ℝ) (e : E) : E := e + j ((squeezeFactor t (π e) - 1) • π e)

/-- The squeeze is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ fun q : E × ℝ => squeeze π j q.2 q.1 := by
  have hπ : ContDiff ℝ ∞ fun q : E × ℝ => π q.1 := π.contDiff.comp contDiff_fst
  exact contDiff_fst.add (j.contDiff.comp
    (((contDiff_squeezeFactor.comp (hπ.prodMk contDiff_snd)).sub contDiff_const).smul hπ))

/-- At the start the squeeze is the identity. -/
@[simp]
theorem squeeze_zero (e : E) : squeeze π j 0 e = e := by
  simp [squeeze, squeezeFactor]

variable {π j} (hπj : ∀ y, π (j y) = y)

include hπj in
/-- The squeeze scales the projection by the factor. -/
theorem proj_squeeze (t : ℝ) (e : E) :
    π (squeeze π j t e) = squeezeFactor t (π e) • π e := by
  rw [squeeze, map_add, hπj, sub_smul, one_smul, add_sub_cancel]

include hπj in
/-- Squeezing never increases the norm of the horizontal coordinate. -/
theorem norm_squeeze_le (t : ℝ) (e : E) : ‖π (squeeze π j t e)‖ ≤ ‖π e‖ := by
  rw [proj_squeeze hπj, norm_smul, Real.norm_of_nonneg (squeezeFactor_pos t _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (squeezeFactor_le_one _ _)

include hπj in
/-- At time one the image lies over the open unit ball. -/
theorem norm_squeeze_one_lt (e : E) : ‖π (squeeze π j 1 e)‖ < 1 := by
  rw [proj_squeeze hπj, norm_smul, Real.norm_of_nonneg (squeezeFactor_pos 1 _).le, squeezeFactor,
    inv_mul_lt_iff₀ (Real.sqrt_pos.2 (by positivity)), mul_one]
  refine Real.lt_sqrt_of_sq_lt ?_
  simp

include hπj in
/-- The derivative along the fibres is bijective, as squeezing has a smooth left inverse. -/
theorem bijective_fderiv_squeeze [FiniteDimensional ℝ E] (t : ℝ) (e : E) :
    Function.Bijective (fderiv ℝ (squeeze π j t) e) := by
  -- the inverse multiplies the coordinate by `1 / √(1 - t² ‖y‖²)`
  let h : E → E := fun z => z + j (((Real.sqrt (1 - t ^ 2 * ‖π z‖ ^ 2))⁻¹ - 1) • π z)
  have hpos : 0 < 1 + t ^ 2 * ‖π e‖ ^ 2 := by positivity
  have hsq : ∀ x, 1 - t ^ 2 * ‖π (squeeze π j t x)‖ ^ 2 = squeezeFactor t (π x) ^ 2 := fun x => by
    have hx : 0 < 1 + t ^ 2 * ‖π x‖ ^ 2 := by positivity
    rw [proj_squeeze hπj, norm_smul, Real.norm_of_nonneg (squeezeFactor_pos t _).le, mul_pow,
      squeezeFactor, inv_pow, Real.sq_sqrt hx.le]
    field_simp
    ring
  have hinv : ∀ x, h (squeeze π j t x) = x := fun x => by
    change squeeze π j t x + _ = x
    rw [hsq, Real.sqrt_sq (squeezeFactor_pos t _).le, proj_squeeze hπj]
    rw [squeeze, add_assoc, ← map_add, add_eq_left]
    convert map_zero j
    rw [smul_smul, sub_mul, inv_mul_cancel₀ (squeezeFactor_pos t _).ne', ← add_smul]
    simp
  have hne : 1 - t ^ 2 * ‖π (squeeze π j t e)‖ ^ 2 ≠ 0 := by
    rw [hsq]
    exact (pow_pos (squeezeFactor_pos _ _) 2).ne'
  have hh : DifferentiableAt ℝ h (squeeze π j t e) := by
    refine differentiableAt_id.add (j.differentiableAt.comp _ ?_)
    refine DifferentiableAt.smul ?_ π.differentiableAt
    refine (((((differentiableAt_const _).sub ((differentiableAt_const _).mul
      (π.differentiableAt.norm_sq ℝ))).sqrt hne).inv ?_)).sub (differentiableAt_const _)
    change Real.sqrt (1 - t ^ 2 * ‖π (squeeze π j t e)‖ ^ 2) ≠ 0
    rw [hsq, Real.sqrt_sq (squeezeFactor_pos t _).le]
    exact (squeezeFactor_pos _ _).ne'
  have hs : DifferentiableAt ℝ (squeeze π j t) e :=
    ((contDiff_squeeze π j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) e
  have hcomp : fderiv ℝ (h ∘ squeeze π j t) e = ContinuousLinearMap.id ℝ E := by
    rw [show h ∘ squeeze π j t = id from funext hinv, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (squeeze π j t) e) := by
    intro v w hvw
    have := congrArg (fun L : E →L[ℝ] E => L v - L w) hcomp
    rw [fderiv_comp _ hh hs] at this
    simpa [hvw, sub_eq_zero, eq_comm] using this
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (fderiv ℝ (squeeze π j t) e).toLinearMap)
    |>.1 hinj⟩

variable (π j) {D : FieldKind E}

/-- The member squeezed at time `t`. -/
def squeezeMember (t : ℝ) : Member D → Member D := pullMember univ (squeeze π j t)

/-- The points of a squeezed member. -/
theorem mem_carrier_squeezeMember {t : ℝ} {μ : Member D} {e : E} :
    e ∈ carrier (squeezeMember π j t μ) ↔ squeeze π j t e ∈ carrier μ := by
  rw [squeezeMember, carrier_pullMember, univ_inter]
  rfl

/-- At the start squeezing changes nothing. -/
@[simp]
theorem squeezeMember_zero (μ : Member D) : squeezeMember π j 0 μ = μ := by
  funext e
  simp only [squeezeMember, pullMember, mem_univ, if_true, squeeze_zero]
  rw [show squeeze π j 0 = id from funext (squeeze_zero π j), fderiv_id,
    ContinuousLinearMap.inverse_id]
  cases μ e with
  | none => rfl
  | some y => simp [D.map_id]

variable {π j} [FiniteDimensional ℝ E]

include hπj in
/-- Squeezing by a continuous time carries families to families. -/
theorem isFamily_squeezeMember {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {d : ℕ}
    {v : P → Member D} (hv : IsFamily D d univ v) {f : P' → P} (hf : Continuous f) {τ : P' → ℝ}
    (hτ : Continuous τ) :
    IsFamily D d univ fun s => squeezeMember π j (τ s) (v (f s)) := by
  let σ : E × ℝ → E := fun q => squeeze π j q.2 q.1
  let g : E × P' → E := fun q => σ (q.1, τ q.2)
  have hg : IsSmoothAlongFibres g (univ ×ˢ univ) :=
    (HigherBord.isSmoothAlongFibres_of_contDiff_prod (E := E) (g := σ) (contDiff_squeeze π j)
      hτ).mono (subset_univ _)
  have hb : ∀ q ∈ (univ : Set E) ×ˢ (univ : Set P'), Function.Bijective (fibreDeriv g q) :=
    fun q _ => bijective_fderiv_squeeze hπj (τ q.2) q.1
  exact hv.pullback (U' := univ) (g := g) isOpen_univ isOpen_univ hf hg hb fun _ _ _ => trivial

end CobordismProgram.Delooping
