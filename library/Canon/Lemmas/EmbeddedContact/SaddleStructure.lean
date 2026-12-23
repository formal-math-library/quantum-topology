/-
A compatible structure on the saddle tube and a frame of its contact planes.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.EmbeddedContact.StandardTube

/-!
# The structure of the saddle tube

With `R` the Reeb field of the saddle form of parameter `s`, the vectors `∂x + (y / 2) R` and
`∂y - (x / 2) R` span the contact planes, and the structure turning the first to the second and
killing `R` is compatible.  For non-zero `s` the axis is then a nondegenerate orbit.  Over the axis
the form, its differential and the structure do not depend on `s`, so that the ends and the
holomorphic equations of maps to the line times the axis do not either.

## Main definitions and results

* `EmbeddedContact.SaddleStructure.structureMap s`, `field s`, `push s`.
* `isCompatibleStructure_structureMap`, `isEnd_iff_standard`, `isHolomorphicAt_iff_standard`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3

noncomputable section

namespace EmbeddedContact.SaddleStructure

open RadialForm (Space3)

/-- The vector `∂x + (y / 2) R` at a point upstairs. -/
def fieldUpstairs (s : ℝ) (p : Space3) : Space3 :=
  !₂[1 + s * (p 0 * p 1) / 2, -(s * p 1 ^ 2 / 2), p 1 / 2]

/-- The vector `∂y - (x / 2) R` at a point upstairs. -/
def turnedUpstairs (s : ℝ) (p : Space3) : Space3 :=
  !₂[-(s * p 0 ^ 2 / 2), 1 + s * (p 0 * p 1) / 2, -(p 0 / 2)]

/-- The structure at a point upstairs. -/
def structureUpstairs (s : ℝ) (p : Space3) : Space3 →L[ℝ] Space3 :=
  (-((EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) +
      (s * p 1) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ))).smulRight
        (fieldUpstairs s p) +
    ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) -
      (s * p 0) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ)).smulRight (turnedUpstairs s p)

/-- The field `∂x + (y / 2) R` of the contact planes of the saddle tube. -/
def field (s : ℝ) : (q : SolidTube) → TangentSpace (𝓡 3) q := fun q =>
  fieldUpstairs s !₂[q.1.1, q.1.2, 0]

/-- The structure of the saddle tube. -/
def structureMap (s : ℝ) (q : SolidTube) : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q :=
  show Space3 →L[ℝ] Space3 from structureUpstairs s !₂[q.1.1, q.1.2, 0]

theorem structureUpstairs_apply (s : ℝ) (p v : Space3) :
    structureUpstairs s p v =
      (-(v 1 + s * p 1 * v 2)) • fieldUpstairs s p +
        (v 0 - s * p 0 * v 2) • turnedUpstairs s p := by
  simp [structureUpstairs]

/-- The image of a vector of the model space. -/
theorem structureMap_apply (s : ℝ) (q : SolidTube) (v : Space3) :
    (structureMap s q v : Space3) =
      (-(v 1 + s * q.1.2 * v 2)) • (!₂[1 + s * (q.1.1 * q.1.2) / 2, -(s * q.1.2 ^ 2 / 2), q.1.2 / 2]
          : Space3) +
        (v 0 - s * q.1.1 * v 2) •
          (!₂[-(s * q.1.1 ^ 2 / 2), 1 + s * (q.1.1 * q.1.2) / 2, -(q.1.1 / 2)] : Space3) :=
  (structureUpstairs_apply s _ v).trans (by simp [fieldUpstairs, turnedUpstairs])

theorem contDiff_fieldUpstairs (s : ℝ) : ContDiff ℝ ∞ (fieldUpstairs s) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [fieldUpstairs] <;> fun_prop

theorem contDiff_turnedUpstairs (s : ℝ) : ContDiff ℝ ∞ (turnedUpstairs s) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [turnedUpstairs] <;> fun_prop

theorem contDiff_structureUpstairs (s : ℝ) : ContDiff ℝ ∞ (structureUpstairs s) := by
  have h := contDiff_fieldUpstairs s
  have h' := contDiff_turnedUpstairs s
  unfold structureUpstairs
  fun_prop

/-- Reading a point in a chart and projecting gives the point back. -/
theorem proj_extChartAt (q₀ q : SolidTube) (h : q ∈ (extChartAt (𝓡 3) q₀).source) :
    SolidTube.proj (extChartAt (𝓡 3) q₀ q) = q :=
  (SolidTube.extChartAt_symm_apply q₀ _).symm.trans ((extChartAt (𝓡 3) q₀).left_inv h)

theorem fieldUpstairs_congr (s : ℝ) (p : Space3) :
    fieldUpstairs s !₂[(SolidTube.proj p).1.1, (SolidTube.proj p).1.2, 0] = fieldUpstairs s p := by
  simp [fieldUpstairs, SolidTube.proj]

theorem structureUpstairs_congr (s : ℝ) (p : Space3) :
    structureUpstairs s !₂[(SolidTube.proj p).1.1, (SolidTube.proj p).1.2, 0] =
      structureUpstairs s p := by
  simp [structureUpstairs, fieldUpstairs, turnedUpstairs, SolidTube.proj]

/-- A field that is smooth upstairs is smooth. -/
theorem contMDiff_section {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F)
    (G : (q : SolidTube) → TangentSpace (𝓡 3) q)
    (hG : ∀ p, (show Space3 from G (SolidTube.proj p)) = F p) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, G q⟩ : TangentBundle (𝓡 3) SolidTube)) := fun q₀ => by
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  refine (hF.contMDiff.contMDiffAt.comp q₀ contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) q₀] with q hq
  show tangentCoordChange (𝓡 3) q q₀ q (G q) = F (extChartAt (𝓡 3) q₀ q)
  rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source q) hq, ← hG,
    proj_extChartAt q₀ q hq]
  rfl

/-- The field is smooth. -/
theorem contMDiff_field (s : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, field s q⟩ : TangentBundle (𝓡 3) SolidTube)) :=
  contMDiff_section (contDiff_fieldUpstairs s) (field s) (fieldUpstairs_congr s)

/-- The structure turns the field to a smooth field. -/
theorem contMDiff_turnedField (s : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, structureMap s q (field s q)⟩ : TangentBundle (𝓡 3) SolidTube)) :=
  contMDiff_section (F := fun p => structureUpstairs s p (fieldUpstairs s p))
    ((contDiff_structureUpstairs s).clm_apply (contDiff_fieldUpstairs s))
    (fun q => structureMap s q (field s q)) fun p =>
      congrArg₂ (fun (L : Space3 →L[ℝ] Space3) v => L v) (structureUpstairs_congr s p)
        (fieldUpstairs_congr s p)

/-- The field lies in the contact planes. -/
theorem saddleForm_field (s : ℝ) (q : SolidTube) :
    SaddleTube.saddleForm s q (fun _ => field s q) = 0 := by
  refine (SaddleTube.saddleForm_apply s q _).trans ?_
  simp [field, fieldUpstairs]
  ring

/-- The field has no zero: its first two coordinates do not vanish together. -/
theorem field_ne_zero (s : ℝ) (q : SolidTube) : field s q ≠ 0 := fun h => by
  have h' : fieldUpstairs s !₂[q.1.1, q.1.2, 0] = 0 := h
  have h0 := congrArg (fun v : Space3 => v 0) h'
  have h2 := congrArg (fun v : Space3 => v 2) h'
  simp [fieldUpstairs] at h0 h2
  simp [h2] at h0

/-- The structure kills the vectors without plane coordinates. -/
theorem structureMap_eq_zero (s : ℝ) (q : SolidTube) (v : Space3)
    (hv : IsReebVector (SaddleTube.saddleForm s) q v) : (structureMap s q v : Space3) = 0 := by
  have h0 := (SaddleTube.extDeriv_saddleForm s q v (!₂[0, 1, 0] : Space3)).symm.trans (hv.2 _)
  have h1 := (SaddleTube.extDeriv_saddleForm s q v (!₂[1, 0, 0] : Space3)).symm.trans (hv.2 _)
  simp at h0 h1
  refine (structureMap_apply s q v).trans ?_
  rw [show v 1 + s * q.1.2 * v 2 = 0 by linarith,
    show v 0 - s * q.1.1 * v 2 = 0 by linarith, neg_zero, zero_smul, zero_smul, add_zero]
  rfl

/-- The structure has values in the contact planes. -/
theorem saddleForm_structureMap (s : ℝ) (q : SolidTube) (v : Space3) :
    SaddleTube.saddleForm s q (fun _ => structureMap s q v) = 0 := by
  refine (SaddleTube.saddleForm_apply s q _).trans ?_
  erw [structureMap_apply]
  simp
  ring

/-- The structure squares to minus one on the contact planes. -/
theorem structureMap_structureMap (s : ℝ) (q : SolidTube) (v : Space3)
    (hv : SaddleTube.saddleForm s q (fun _ => v) = 0) :
    (structureMap s q (structureMap s q v) : Space3) = -v := by
  have h := (SaddleTube.saddleForm_apply s q v).symm.trans hv
  simp at h
  refine (structureMap_apply s q _).trans ?_
  erw [structureMap_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp
  · linear_combination (s * q.1.1) * h
  · linear_combination -(s * q.1.2) * h
  · linear_combination h

/-- The structure is positive on the contact planes. -/
theorem extDeriv_structureMap_pos (s : ℝ) (q : SolidTube) (v : Space3)
    (hv : SaddleTube.saddleForm s q (fun _ => v) = 0) (hne : v ≠ 0) :
    0 < Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm s) q ![v, structureMap s q v] := by
  have h := (SaddleTube.saddleForm_apply s q v).symm.trans hv
  simp at h
  refine lt_of_lt_of_eq ?_ (SaddleTube.extDeriv_saddleForm s q v _).symm
  erw [structureMap_apply]
  have key : 0 < (v 0 - s * q.1.1 * v 2) ^ 2 + (v 1 + s * q.1.2 * v 2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : v 0 = s * q.1.1 * v 2 := by
      nlinarith [sq_nonneg (v 0 - s * q.1.1 * v 2), sq_nonneg (v 1 + s * q.1.2 * v 2)]
    have h1 : v 1 = -(s * q.1.2 * v 2) := by
      nlinarith [sq_nonneg (v 0 - s * q.1.1 * v 2), sq_nonneg (v 1 + s * q.1.2 * v 2)]
    have h2 : v 2 = 0 := by rw [h0, h1] at h; linarith
    refine hne ?_
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  refine key.trans_eq ?_
  simp
  ring

/-- The structure is compatible with the saddle form. -/
theorem isCompatibleStructure_structureMap (s : ℝ) :
    IsCompatibleStructure (SaddleTube.saddleForm s) (structureMap s) := by
  refine ⟨fun x₀ => ?_, structureMap_eq_zero s, saddleForm_structureMap s, fun q v hv =>
    ⟨structureMap_structureMap s q v hv, extDeriv_structureMap_pos s q v hv⟩⟩
  refine (contDiff_structureUpstairs s).contDiffOn.congr fun z hz => ?_
  have hq := (extChartAt (𝓡 3) x₀).map_target hz
  have h2 : ∀ w : SolidTube, w = SolidTube.proj z → w ∈ (extChartAt (𝓡 3) x₀).source →
      (tangentCoordChange (𝓡 3) w x₀ w).comp
        ((show Space3 →L[ℝ] Space3 from structureMap s w).comp
          (tangentCoordChange (𝓡 3) x₀ w w)) = structureUpstairs s z := by
    rintro w rfl h
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) h,
      SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
    exact ContinuousLinearMap.ext fun u =>
      congrArg (fun L : Space3 →L[ℝ] Space3 => L u) (structureUpstairs_congr s z)
  exact h2 _ (SolidTube.extChartAt_symm_apply x₀ z) hq

/-- The motion along the field. -/
def push (s t : ℝ) (q : SolidTube) : SolidTube :=
  SolidTube.proj (SolidTube.lift q + t • fieldUpstairs s !₂[q.1.1, q.1.2, 0])

theorem push_proj (s t : ℝ) (p : Space3) :
    push s t (SolidTube.proj p) = SolidTube.proj (p + t • fieldUpstairs s p) := by
  rw [push, fieldUpstairs_congr]
  refine Eq.trans ?_ (SolidTube.proj_add_sub (SolidTube.proj_lift (SolidTube.proj p)).symm _)
  congr 1
  abel

/-- At time `0` nothing moves. -/
theorem push_zero (s : ℝ) (q : SolidTube) : push s 0 q = q := by
  rw [push, zero_smul, add_zero, SolidTube.proj_lift]

/-- The motion is smooth in time and point together. -/
theorem contMDiff_push (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun r : ℝ × SolidTube => push s r.1 r.2) := by
  intro r
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space3) ∞
      (fun w : ℝ × SolidTube => (w.1, extChartAt (𝓡 3) r.2 w.2)) r :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp r contMDiffAt_snd)
  have hF : ContDiff ℝ ∞ fun w : ℝ × Space3 => w.2 + w.1 • fieldUpstairs s w.2 :=
    contDiff_snd.add (contDiff_fst.smul ((contDiff_fieldUpstairs s).comp contDiff_snd))
  refine
    (((SolidTube.contMDiff_proj ∞).comp hF.contMDiff).contMDiffAt.comp r hc).congr_of_eventuallyEq
      ?_
  filter_upwards [(continuous_snd.tendsto r).eventually
    (extChartAt_source_mem_nhds (I := 𝓡 3) r.2)] with w hw
  exact (congrArg (push s w.1) (proj_extChartAt r.2 w.2 hw)).symm.trans (push_proj s _ _)

/-- The velocity at time `0` is the field. -/
theorem hasMFDerivAt_push (s : ℝ) (q : SolidTube) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => push s t q) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show Space3 from field s q)) := by
  obtain ⟨p, rfl⟩ := SolidTube.proj_surjective q
  have e : (show Space3 from field s (SolidTube.proj p)) = fieldUpstairs s p :=
    fieldUpstairs_congr s p
  rw [e]
  have hd : HasFDerivAt (fun t : ℝ => p + t • fieldUpstairs s p)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (fieldUpstairs s p)) 0 :=
    (((hasFDerivAt_id (0 : ℝ)).smul_const (fieldUpstairs s p)).const_add p)
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (p + (0 : ℝ) • fieldUpstairs s p)).hasMFDerivAt
  rw [SolidTube.mfderiv_proj] at hp
  exact (hp.comp (f := fun t : ℝ => p + t • fieldUpstairs s p) 0
    hd.hasMFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => push_proj s t p)

/-- Over the axis the field moves along the first coordinate. -/
theorem push_axis (s t c : ℝ) : (push s t (SaddleTube.axis c)).1.1 = t := by
  simp [push, SolidTube.proj, SolidTube.lift, SaddleTube.axis, fieldUpstairs]

/-- Over the axis the structure turns `∂x` to `∂y`, like the standard one. -/
theorem structureMap_axis (s c : ℝ) :
    structureMap s (SaddleTube.axis c) = StandardTube.structureMap (SaddleTube.axis c) := by
  refine ContinuousLinearMap.ext fun v => (structureMap_apply s _ v).trans ?_
  refine Eq.trans ?_ (StandardTube.structureMap_apply _ v).symm
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [SaddleTube.axis]

/-- Over the axis the form does not depend on `s`. -/
theorem saddleForm_axis (s c : ℝ) (v : Space3) :
    SaddleTube.saddleForm s (SaddleTube.axis c) (fun _ => v) =
      SaddleTube.saddleForm 0 (SaddleTube.axis c) (fun _ => v) := by
  erw [SaddleTube.saddleForm_apply, SaddleTube.saddleForm_apply]
  simp [SaddleTube.axis]

/-- Over the axis the differential of the form does not depend on `s`. -/
theorem extDeriv_axis (s c : ℝ) (u v : Space3) :
    Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm s) (SaddleTube.axis c) ![u, v] =
      Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) (SaddleTube.axis c) ![u, v] := by
  erw [SaddleTube.extDeriv_saddleForm, SaddleTube.extDeriv_saddleForm]
  simp [SaddleTube.axis]

/-- Curves in the axis are orbits for every `s` or for none. -/
theorem isReebOrbit_iff_standard (s : ℝ) {γ : ℝ → SolidTube} {T : ℝ}
    (hγ : range γ = range SaddleTube.axis) :
    IsReebOrbit (SaddleTube.saddleForm s) γ T ↔ IsReebOrbit (SaddleTube.saddleForm 0) γ T := by
  have key : ∀ t (v : Space3), IsReebVector (SaddleTube.saddleForm s) (γ t) v ↔
      IsReebVector (SaddleTube.saddleForm 0) (γ t) v := fun t v => by
    obtain ⟨c, hc⟩ : γ t ∈ range SaddleTube.axis := hγ ▸ mem_range_self t
    rw [← hc]
    unfold IsReebVector
    erw [saddleForm_axis s c v]
    exact and_congr Iff.rfl
      (forall_congr' fun w => by erw [extDeriv_axis s c v w])
  exact and_congr Iff.rfl (and_congr (and_congr Iff.rfl (forall_congr' fun t => key t _)) Iff.rfl)

/-- An end at the axis is one for every `s`. -/
theorem isEnd_iff_standard (s : ℝ) {u : Parametrisation SolidTube} {p : u.Domain} {σ : ℤˣ}
    {m : ℕ} :
    u.IsEnd (SaddleTube.saddleForm s) p σ (range SaddleTube.axis) m ↔
      u.IsEnd (SaddleTube.saddleForm 0) p σ (range SaddleTube.axis) m :=
  and_congr Iff.rfl <| exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h, hr, h'⟩ => ⟨(isReebOrbit_iff_standard s hr).1 h, hr, h'⟩,
      fun ⟨h, hr, h'⟩ => ⟨(isReebOrbit_iff_standard s hr).2 h, hr, h'⟩⟩

/-- A map into the line times the axis is holomorphic for every `s` or for none. -/
theorem isHolomorphicAt_iff_standard (s : ℝ) {u : Parametrisation SolidTube} {z : u.Domain}
    (hz : (u.map z).2 ∈ range SaddleTube.axis) :
    u.IsHolomorphicAt (SaddleTube.saddleForm s) (structureMap s) z ↔
      u.IsHolomorphicAt (SaddleTube.saddleForm 0) StandardTube.structureMap z := by
  obtain ⟨c, hc⟩ := hz
  unfold Parametrisation.IsHolomorphicAt
  rw [← hc]
  refine forall_congr' fun h => ?_
  erw [saddleForm_axis s c, structureMap_axis s c]
  exact and_congr Iff.rfl (forall_congr' fun w => by erw [extDeriv_axis s c])

end EmbeddedContact.SaddleStructure

end
