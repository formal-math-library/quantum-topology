import Canon.CobordismGeneral.Generation.Proofs.Analysis.InclDeriv
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthNear
import Canon.CobordismGeneral.Generation.Proofs.Star.Chart
import Canon.CobordismGeneral.Sites.Proofs.Patches.Change
import Canon.CobordismGeneral.Sites.Proofs.Patches.Transition
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Window

/-!
# The data along the axis of a star

At each point of the axis of a chart of a star the Hessian across the axis, the third derivative
of the profile, the differential of the times and the label, read in the frame, with a number for
the second derivative along the axis, are a jet.  It is continuous in the point and the number,
and as the time before the last is the coordinate of the axis it does not depend on the chart,
also where the point is not critical, and it passes to pullbacks.

## Main definitions

* `CobordismGeneral.Generation.BirthChart.axisData`: the jet.

## Main results

* `CobordismGeneral.Generation.BirthChart.continuousOn_axisData`.
* `CobordismGeneral.Generation.BirthChart.axisData_congr`: independence of the chart.
* `CobordismGeneral.Generation.BirthChart.axisData_reindex`: naturality.
* `CobordismGeneral.Generation.BirthChart.mem_axisData`: the condition of the form.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.Sites (continuous_iteratedDeriv_slice)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateValue)
open scoped Topology ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

/-- A change of coordinates keeping one coordinate which takes a function to another whose
differential at the point is a multiple of that coordinate takes the second derivatives to each
other. -/
theorem fderiv_fderiv_eq_of_coord_change {N : ℕ} {p : Fin N} {f f' : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') {ψ : (Fin N → ℝ) → Fin N → ℝ}
    {u : Fin N → ℝ} (hψ : ContDiffAt ℝ ∞ ψ u) (hψu : ψ u = u) {g₁ : ℝ}
    (hd : ∀ v, fderiv ℝ f' u v = g₁ * v p)
    (hev : ∀ᶠ x in 𝓝 u, ψ x p = x p ∧ f' (ψ x) = f x) (v w : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ f') u (fderiv ℝ ψ u v) (fderiv ℝ ψ u w) =
      fderiv ℝ (fderiv ℝ f) u v w := by
  let π : (Fin N → ℝ) →L[ℝ] ℝ :=
    g₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p
  have hzero : fderiv ℝ (fun y ↦ f' y - π y) (ψ u) = 0 := by
    rw [hψu]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [fderiv_fun_sub (hf'.differentiable (by simp) _) π.differentiableAt, π.fderiv, sub_apply,
      hd]
    simp [π]
  have hcomp : (fun y ↦ f' y - π y) ∘ ψ =ᶠ[𝓝 u] fun x ↦ f x - π x := by
    filter_upwards [hev] with x hx
    simp [π, hx.1, hx.2]
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hlin : ∀ {g : (Fin N → ℝ) → ℝ} (_ : ContDiff ℝ ∞ g) (x : Fin N → ℝ),
      fderiv ℝ (fderiv ℝ fun y ↦ g y - π y) x = fderiv ℝ (fderiv ℝ g) x := fun {g} hg x ↦ by
    rw [show fderiv ℝ (fun y ↦ g y - π y) = fun y ↦ fderiv ℝ g y - π from funext fun y ↦ by
      rw [fderiv_fun_sub (hg.differentiable (by simp) _) π.differentiableAt, π.fderiv],
      fderiv_sub_const]
  rw [← hlin hf, ← hcomp.fderiv.fderiv_eq,
    DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero
      ((hf'.sub π.contDiff).contDiffAt.of_le h3) (hψ.of_le h3) hzero, hψu, hlin hf']

namespace BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ)

/-- The jet at a point of the axis with a number for the second derivative along it. -/
def axisData (z : ℝ × Canon.TopologicalSimplex a.len) (c : ℝ) : CriticalJet (j + 2) :=
  axisJet (fun y ↦ C.func (y, z.2)) p z.1
    ((ContinuousLinearMap.snd ℝ (Fin C.size → ℝ) (Fin (j + 2) → ℝ)).comp
      (fibreDeriv C.map (axisLine p z, z.2)))
    (coordinateFrame σ C.map (axisLine p z, z.2)) (coordinateValue σ C.map (axisLine p z, z.2)).2 c

/-- The second derivative of the profile. -/
def profileSecond (z : ℝ × Canon.TopologicalSimplex a.len) : ℝ :=
  deriv (deriv fun x ↦ C.profile (x, z.2)) z.1

/-- The last time on a member is smooth. -/
theorem contDiff_func (s : Canon.TopologicalSimplex a.len) :
    ContDiff ℝ ∞ fun x ↦ C.func (x, s) :=
  contDiff_member C.smooth s

/-- The jet has a symmetric Hessian. -/
theorem axisData_symm (z : ℝ × Canon.TopologicalSimplex a.len) (c : ℝ) (v w : Coord (j + 2)) :
    (C.axisData z c).1 v w = (C.axisData z c).1 w v := by
  rw [axisData, axisJet_hessian, axisJet_hessian,
    (((C.contDiff_func z.2).of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      (x := Pi.single p z.1)).isSymmSndFDerivAt (by simp) (frameMap _ v) (frameMap _ w)]
  ring

/-- The second derivative of the profile is continuous. -/
theorem continuous_profileSecond : Continuous C.profileSecond := by
  refine (continuous_iteratedDeriv_slice C.smooth_profile 2 continuous_fst continuous_snd).congr
    fun z ↦ ?_
  simp only [profileSecond, iteratedDeriv_succ, iteratedDeriv_zero]

/-- **The jet is continuous** in the point of the axis and the number. -/
theorem continuousOn_axisData :
    ContinuousOn (fun w : (ℝ × Canon.TopologicalSimplex a.len) × ℝ ↦ C.axisData w.1 w.2)
      {w | w.1 ∈ axisSet C.dom (axisLine p)} := by
  have hc : Continuous fun w : (ℝ × Canon.TopologicalSimplex a.len) × ℝ ↦
      ((axisLine p w.1, w.1.2), w.2) :=
    (((continuous_axisLine p).comp continuous_fst).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  refine ((continuousOn_axisJet (p := p) C.isPatch C.smooth).comp hc.continuousOn
    fun w hw ↦ ⟨hw, trivial⟩).congr fun w _ ↦ ?_
  change _ = axisJet _ p (axisLine p w.1 p) _ _ _ w.2
  rw [show axisLine p w.1 p = w.1.1 from Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p w.1.1]
  rfl

/-- The data at a number between zero and the second derivative are in the condition. -/
theorem mem_axisData {z : ℝ × Canon.TopologicalSimplex a.len}
    (hz : z ∈ axisSet C.dom (axisLine p)) {c : ℝ} (hc : c ∈ uIcc 0 (C.profileSecond z)) :
    Q (ofJet (C.axisData z c)) := by
  obtain ⟨X, s⟩ := z
  have hp : axisLine p (X, s) p = X := Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p X
  have hax : axisLine p (X, s) = Pi.single p (axisLine p (X, s) p) := by rw [hp]; rfl
  have h := C.form.data (axisLine p (X, s), s) hz hax ⟨_, (C.isPatch.mem_inter hz).2⟩ rfl _
    (C.isPatch.fibreDeriv_frame hz) c (by
      change c ∈ uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ C.func (y, s)) p))
        (axisLine p (X, s) p))
      rw [hp]
      exact hc)
  change Q (ofJet (axisJet _ p X _ _ (coordinateValue σ C.map (axisLine p (X, s), s)).2 c))
  rw [C.isPatch.coordinateValue_eq hz]
  simpa only [hp] using h

/-- The derivative of the time before the last is the coordinate of the axis. -/
theorem fibreDeriv_time_axis {q : (Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ C.dom) (v : Fin (j + 2) → ℝ) :
    (fibreDeriv C.map q v).2 (Fin.last j).castSucc = v p :=
  (C.isPatch.fibreDeriv_lastTwo C.smooth C.time_axis C.time_last hq v).1

/-- **The jet does not depend on the chart.** -/
theorem axisData_congr (C' : BirthChart p Q σ) {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ C.foldSet s) (c : ℝ) : C'.axisData (X, s) c = C.axisData (X, s) c := by
  obtain ⟨hX', he, -⟩ := C.fold_congr C' hX
  set u := axisLine p (X, s) with hu
  have hq : (u, s) ∈ C.dom := hX
  have hq' : (u, s) ∈ C'.dom := hX'
  have he' : inclPoint C'.size (C'.map (u, s), s) = inclPoint C.size (C.map (u, s), s) := by
    refine Prod.ext he ?_
    simp [inclPoint_eq]
  obtain ⟨ψ, hψ, hψu, hev⟩ := C'.isPatch.exists_transition C.isPatch hq hq' he'
  set D := fderiv ℝ ψ u
  have hψd : HasFDerivAt ψ D u := (hψ.differentiableAt (by simp)).hasFDerivAt
  -- the differential of one patch is that of the other composed with the transition
  have hD : ∀ v, inclLinear (j + 2) C'.size (fibreDeriv C'.map (u, s) (D v)) =
      inclLinear (j + 2) C.size (fibreDeriv C.map (u, s) v) := fun v ↦ by
    have h₁ : HasFDerivAt (fun x ↦ C'.map (ψ x, s)) ((fibreDeriv C'.map (u, s)).comp D) u := by
      refine HasFDerivAt.comp (g := fun e ↦ C'.map (e, s)) u ?_ hψd
      rw [hψu]
      exact C'.isPatch.smooth.hasFDerivAt (q := (u, s)) hq'
    have h₂ : HasFDerivAt (fun x ↦ C.map (x, s)) (fibreDeriv C.map (u, s)) u :=
      C.isPatch.smooth.hasFDerivAt (q := (u, s)) hq
    refine inclLinear_congr_of_hasFDerivAt h₁ h₂ ?_ v
    filter_upwards [hev] with x hx
    have := congrArg Prod.fst hx.2
    simpa only [inclPoint_eq] using this
  have hsnd : ∀ v, (fibreDeriv C'.map (u, s) (D v)).2 = (fibreDeriv C.map (u, s) v).2 := fun v ↦ by
    simpa [inclLinear] using congrArg Prod.snd (hD v)
  -- the frames correspond
  have hval : coordinateValue σ C'.map (u, s) = coordinateValue σ C.map (u, s) := by
    rw [C'.isPatch.coordinateValue_eq hq', C.isPatch.coordinateValue_eq hq]
    exact congrArg (value σ) (Subtype.ext he')
  set M := coordinateFrame σ C.map (u, s)
  set M' := coordinateFrame σ C'.map (u, s)
  have hMD : ∀ x, frameMap M' x = D (frameMap M x) := fun x ↦ by
    simp only [frameMap_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) ?_
    refine C'.isPatch.injective_fibreDeriv _ hq' (LeftInverse.injective projLinear_inclLinear ?_)
    rw [hD, C'.isPatch.fibreDeriv_frame hq', C.isPatch.fibreDeriv_frame hq]
    exact congrFun (congrArg Prod.fst (congrArg (value σ) (Subtype.ext he'))) i
  have hp : ∀ v, D v p = v p := fun v ↦ by
    rw [← C'.fibreDeriv_time_axis hq' (D v), hsnd, C.fibreDeriv_time_axis hq]
  -- the second derivatives differ by a multiple of a vanishing one
  let f : (Fin (j + 2) → ℝ) → ℝ := fun y ↦ C.func (y, s)
  let f' : (Fin (j + 2) → ℝ) → ℝ := fun y ↦ C'.func (y, s)
  have hf' : ContDiff ℝ ∞ f' := C'.contDiff_func s
  have hd : ∀ v, fderiv ℝ f' u v = deriv (axisRestriction f p) X * v p := fun v ↦ by
    have h := C.fold_eq C' hX 1
    simp only [iteratedDeriv_one] at h
    rw [hu, axisLine, (C'.axis s).fderiv_single (hf'.differentiable (by simp)) X v,
      show deriv (axisRestriction f' p) X = deriv (axisRestriction f p) X from h, mul_comm]
  have hpψ : ∀ᶠ x in 𝓝 u, ψ x p = x p ∧ f' (ψ x) = f x := by
    filter_upwards [hev, (Continuous.prodMk_left s).continuousAt.eventually
      (C.isPatch.isOpen.mem_nhds hq)] with x hx hxd
    have := congrArg (fun z : Point (j + 2) a.len ↦ z.1.2) hx.2
    simp only [inclPoint_eq] at this
    refine ⟨?_, ?_⟩
    · have := congrFun this (Fin.last j).castSucc
      exact (C'.time_axis (ψ x, s) hx.1).symm.trans (this.trans (C.time_axis (x, s) hxd))
    · have := congrFun this (Fin.last (j + 1))
      exact (C'.time_last (ψ x, s) hx.1).symm.trans (this.trans (C.time_last (x, s) hxd))
  have hHess := fderiv_fderiv_eq_of_coord_change (C.contDiff_func s) hf' hψ hψu hd hpψ
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (congrArg (fun v ↦ v.2) hval :)))
  · refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    have hsecond : deriv (deriv (axisRestriction f' p)) X =
        deriv (deriv (axisRestriction f p)) X := by
      have h := C.fold_eq C' hX 2
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
      exact h
    simp only [axisData, axisJet_hessian]
    change fderiv ℝ (fderiv ℝ f') u (frameMap M' v) (frameMap M' w) +
      (c - deriv (deriv (axisRestriction f' p)) X) * (frameMap M' v p * frameMap M' w p) =
      fderiv ℝ (fderiv ℝ f) u (frameMap M v) (frameMap M w) +
      (c - deriv (deriv (axisRestriction f p)) X) * (frameMap M v p * frameMap M w p)
    rw [hsecond, hMD, hMD, hHess, hp, hp]
  · have hπM : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) p).comp
        (frameMap M') = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) p).comp
          (frameMap M) :=
      ContinuousLinearMap.ext fun v ↦ by simp [hMD, hp]
    have hthird : iteratedDeriv 3 (axisRestriction f' p) X =
        iteratedDeriv 3 (axisRestriction f p) X :=
      C.fold_eq C' hX 3
    simp only [axisData, axisJet]
    change iteratedDeriv 3 (axisRestriction f' p) X • _ =
      iteratedDeriv 3 (axisRestriction f p) X • _
    rw [hthird]
    simp only [M, M', hu] at hπM
    simp only [hπM]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    change (fibreDeriv C'.map (u, s) (frameMap M' v)).2 = (fibreDeriv C.map (u, s) (frameMap M v)).2
    rw [hMD, hsnd]

/-- **The jets of a pullback.** -/
theorem axisData_reindex (f : b ⟶ a) {s : Canon.TopologicalSimplex b.len} {X : ℝ}
    (hX : X ∈ (C.reindex f).foldSet s) (c : ℝ) :
    (C.reindex f).axisData (X, s) c = C.axisData (X, Canon.TopologicalSimplex.map f s) c := by
  obtain ⟨e₁, e₂⟩ := C.isPatch.coordinateFrame_piece
    (Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f) (q := (axisLine p (X, s), s)) hX.1 hX.2
  simp only [axisData]
  rw [show coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) (C.reindex f).map
      (axisLine p (X, s), s) = coordinateFrame σ C.map
        (axisLine p (X, Canon.TopologicalSimplex.map f s), Canon.TopologicalSimplex.map f s)
      from e₁,
    show (coordinateValue (σ.reindex some (fun _ ↦ OrderHom.id) f) (C.reindex f).map
      (axisLine p (X, s), s)).2 = (coordinateValue σ C.map
        (axisLine p (X, Canon.TopologicalSimplex.map f s), Canon.TopologicalSimplex.map f s)).2
      from e₂]
  rfl

/-- The second derivative of the profile does not depend on the chart. -/
theorem profileSecond_congr (C' : BirthChart p Q σ) {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ C.foldSet s) : C'.profileSecond (X, s) = C.profileSecond (X, s) := by
  have h := C.fold_eq C' hX 2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
  exact h

end BirthChart

end CobordismGeneral.Generation
