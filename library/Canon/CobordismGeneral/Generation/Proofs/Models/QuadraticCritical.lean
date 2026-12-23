import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Models.Quadratic
import Canon.CobordismGeneral.Generation.Proofs.Steps.StepParts

/-!
# The critical point of a quadratic model

The members of the family of admissible quadratic data have one critical point of the last time,
the image of the origin, with the times of the centre and so its slots.  A condition which reads
the cubic term only on the kernel holds in all critical charts there as soon as it holds for the
data of the model: twice the form, no cubic term, the rows and the labels.

## Main definitions

* `CobordismGeneral.Generation.QuadraticData.centreData`, `centrePoint`.

## Main results

* `QuadraticData.IsAdmissible.isCentre_iff`, `slot_centrePoint`.
* `QuadraticData.IsAdmissible.exists_chart_centre`, `isCriticalIn_centre`,
  `hasCriticalPointsIn`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation.QuadraticData

variable {n m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (n + 1) → ℕ} (X : QuadraticData n P k)

/-- The data of the origin: twice the form, no cubic term, the rows and the labels. -/
def centreData (p : P) : CriticalData (n + 1) where
  hessian u v := X.form p u v + X.form p v u
  cubic _ := 0
  slope u := Fin.snoc (X.rows p u) 0
  label := X.label p

/-- The point of the origin in the member of a parameter. -/
def centrePoint (p : P) : Ambient (n + 1) :=
  inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 0, X.centre p)

/-- The coordinates of a point read from its marks. -/
def markCoord (e : Ambient (n + 1)) : Coord (n + 1) :=
  fun r ↦ Real.tan ((projLinear (n + 1) (n + 1 + 1) e).1 r.succ)

/-- The marks of a point give back its coordinates. -/
theorem markCoord_inclLinear (u : Coord (n + 1)) (t : Coord (n + 1)) :
    markCoord (inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 u, t)) = u :=
  funext fun r ↦ by simp [markCoord, projLinear_inclLinear, Patches.markPoint]

variable {X} {θ : ∀ r, Fin (k r + 1) →o Fin 2} (h : X.IsAdmissible θ) [T2Space P] (β : Fin m)
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
  (s : Canon.TopologicalSimplex a.len)

omit [T2Space P] in
/-- Read through the marks a chart at the origin with the frame of the model is the identity to
first order. -/
theorem contDiffAt_markCoord_frameChart {S : Set (Ambient (n + 1))}
    {c : Coord (n + 1) → Ambient (n + 1)} {p : P}
    (hc : IsFrameChart S (X.centrePoint p) (fun j ↦ inclLinear (n + 1) (n + 1 + 1)
      ((X.patches β).deriv (0 : Fin 1) (0, p) (Pi.single j 1))) c) :
    ContDiffAt ℝ ∞ (fun ξ ↦ markCoord (c ξ)) 0 ∧
      HasFDerivAt (fun ξ ↦ markCoord (c ξ))
        (frameMap fun j ↦ (Pi.single j 1 : Coord (n + 1))) 0 := by
  have hframe : frameMap (fun j ↦ (Pi.single j 1 : Coord (n + 1))) =
      ContinuousLinearMap.id ℝ (Coord (n + 1)) :=
    ContinuousLinearMap.ext fun ξ ↦ by simp [frameMap_apply, ← pi_eq_sum_univ']
  have hproj : ∀ r : Fin (n + 1), HasFDerivAt
      (fun ξ ↦ (projLinear (n + 1) (n + 1 + 1) (c ξ)).1 r.succ)
      (ContinuousLinearMap.proj r : Coord (n + 1) →L[ℝ] ℝ) 0 := fun r ↦ by
    refine ((hasFDerivAt_pi'.1 (hc.hasFDerivAt_projLinear (n + 1 + 1)).fst) r.succ).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    have hm : HasFDerivAt (fun x : Coord (n + 1) ↦ Patches.markPoint 0 x r.succ)
        (ContinuousLinearMap.proj r : Coord (n + 1) →L[ℝ] ℝ) 0 := by
      simp only [Patches.markPoint, Fin.cons_succ]
      refine ((Real.hasDerivAt_arctan 0).comp_hasFDerivAt_of_eq (0 : Coord (n + 1))
        (hasFDerivAt_apply r (0 : Coord (n + 1))) (by simp)).congr_fderiv ?_
      simp
    have hmark : ∀ v, fderiv ℝ (Patches.markPoint 0) (0 : Coord (n + 1)) v r.succ = v r := fun v ↦
      DFunLike.congr_fun ((hasFDerivAt_pi'.1
        (((Patches.contDiff_markPoint 0).differentiable (by simp)) 0).hasFDerivAt r.succ).unique hm)
          v
    simp [frameMap_apply, projLinear_inclLinear, deriv_patches, hmark, Pi.single_apply]
  refine ⟨contDiffAt_pi.2 fun r ↦ ContDiffAt.comp 0 ?_
    (contDiffAt_pi.1 (hc.contDiffAt_projLinear (n + 1 + 1)).fst r.succ), ?_⟩
  · rw [hc.apply_zero, centrePoint, projLinear_inclLinear]
    exact Real.contDiffAt_tan.2 (by simp [Patches.markPoint])
  rw [hframe]
  refine hasFDerivAt_pi'.2 fun r ↦ ?_
  have ht : HasDerivAt Real.tan 1 ((projLinear (n + 1) (n + 1 + 1) (c 0)).1 r.succ) := by
    rw [hc.apply_zero, centrePoint, projLinear_inclLinear]
    have := Real.hasDerivAt_tan (x := Real.arctan ((0 : Coord (n + 1)) r)) (by simp)
    simpa [Patches.markPoint] using this
  exact (ht.comp_hasFDerivAt (0 : Coord (n + 1)) (hproj r)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ by simp)

namespace IsAdmissible

include h

/-- The point of the origin is in the family. -/
theorem centrePoint_mem : (X.centrePoint (g s), s) ∈ (h.family β g).family.total :=
  (h.mem_total_iff β g _).2 ⟨0, h.toHasSlots.zero_mem (g s), by rw [times_zero]; rfl⟩

/-- **The origin is the only critical point** of the last time on each member. -/
theorem isCentre_iff (e : Ambient (n + 1)) :
    IsCentre (h.family β g) e s ↔ e = X.centrePoint (g s) := by
  have hpatch := Sites.isPatchOf_labelled (h.isPlaced β)
    (IsAdmissible.continuousOn_tag (X := X) β) g (0 : Fin 1) fun j ↦ Subsingleton.elim j _
  have key : ∀ u : Coord (n + 1), X.times (u, g s) ∈ X.grid.span (g s) →
      (IsCentre (h.family β g)
        (inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 u, X.times (u, g s))) s ↔ u = 0) := by
    intro u hu
    have hd : HasFDerivAt (fun x ↦ X.centre (g s) (Fin.last n) + X.form (g s) x x)
        (X.form (g s) u + (X.form (g s)).flip u) u :=
      ((X.form (g s)).hasFDerivAt.clm_apply (hasFDerivAt_id u)).const_add _ |>.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hns := hpatch.not_surjects_last_iff (q := (u, s)) hu
      (fun x _ ↦ X.times_last (x, g s)) hd
    simp only [inclPoint_eq] at hns
    refine ⟨fun hc ↦ h.nondegenerate (g s) u fun v ↦ ?_, fun h0 ↦ ⟨?_, hns.2 ?_⟩⟩
    · simpa using DFunLike.congr_fun (hns.1 hc.2) v
    · exact (h.mem_total_iff β g _).2 ⟨u, hu, rfl⟩
    · subst h0
      simp
  have h0 := key 0 (h.toHasSlots.zero_mem (g s))
  rw [times_zero] at h0
  refine ⟨fun hc ↦ ?_, fun he ↦ he ▸ h0.2 rfl⟩
  obtain ⟨u, hu, he⟩ := (h.mem_total_iff β g (e, s)).1 hc.1
  simp only at hu he
  subst he
  obtain rfl := (key u hu).1 hc
  rw [times_zero]
  rfl

omit [T2Space P] in
/-- The origin has the slots of the centre. -/
theorem slot_centrePoint (r : Fin (n + 1)) :
    CobordismLow.Sites.slot (X.grid.grid g r) ((X.centrePoint (g s)).2 r) s = θ r := by
  refine OrderHom.ext _ _ (funext fun j ↦ ?_)
  change (if X.centre (g s) r < X.grid.lo r j (g s) then (1 : Fin 2) else 0) = θ r j
  rcases Fin.exists_fin_two.1 ⟨θ r j, rfl⟩ with e | e
  · rw [e, if_neg ((X.grid.lo_lt_hi r j _).trans (h.hi_lt _ r j e)).not_gt]
  · rw [e, if_pos (h.lt_lo _ r j e)]

/-- The origin has a critical frame chart whose data are those of the model. -/
theorem exists_chart_centre :
    ∃ c, IsFrameChart (fibre (h.family β g).family.total s) (X.centrePoint (g s))
        (value (h.family β g) ⟨_, h.centrePoint_mem β g s⟩).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
      criticalData c (value (h.family β g) ⟨_, h.centrePoint_mem β g s⟩).2 =
        X.centreData (g s) ∧
      ∀ c', IsFrameChart (fibre (h.family β g).family.total s) (X.centrePoint (g s))
          (value (h.family β g) ⟨_, h.centrePoint_mem β g s⟩).1 c' →
        fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0 → ∀ {Q : CriticalData (n + 1) → Prop},
          IsKernelDetermined Q → Q (X.centreData (g s)) →
            Q (criticalData c' (value (h.family β g) ⟨_, h.centrePoint_mem β g s⟩).2) := by
  let A := X.patches β
  let sec : Coord (n + 1) × Canon.TopologicalSimplex a.len →
      (Fin (n + 1 + 1) → ℝ) × Coord (n + 1) := fun q ↦ A.param (0 : Fin 1) (q.1, g q.2)
  let O : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len) :=
    {q | (q.1, g q.2) ∈ A.dom (0 : Fin 1)}
  let E : Fin (n + 1) → Coord (n + 1) := fun j ↦ Pi.single j 1
  let y : Coord (n + 1) × Canon.TopologicalSimplex a.len := (0, s)
  have hy : y ∈ O := h.toHasSlots.zero_mem (g s)
  have hO : IsOpen O := ((h.isPlaced β).isOpen _).preimage
    (f := fun q : Coord (n + 1) × Canon.TopologicalSimplex a.len ↦ (q.1, g q.2)) (by fun_prop)
  have hsec : IsSmoothAlongFibres sec O :=
    (((h.isPlaced β).smooth (0 : Fin 1)).pullback g.continuous).mono fun _ hq ↦ hq
  have hy₀ : A.point (0 : Fin 1) (0, g s) = X.centrePoint (g s) := by
    change inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 0, X.times (0, g s)) = _
    rw [times_zero]
    rfl
  have hval : value (h.family β g) ⟨_, h.centrePoint_mem β g s⟩ =
      ((fun j ↦ inclLinear (n + 1) (n + 1 + 1) (A.deriv (0 : Fin 1) (0, g s) (E j))),
        X.label (g s)) :=
    Sites.value_labelled (h.isPlaced β) (IsAdmissible.continuousOn_tag (X := X) β) g
      ⟨_, h.centrePoint_mem β g s⟩ (i := (0 : Fin 1)) hy hy₀
  rw [hval]
  have hframe : frameMap E = ContinuousLinearMap.id ℝ (Coord (n + 1)) :=
    ContinuousLinearMap.ext fun ξ ↦ by simp [frameMap_apply, E, ← pi_eq_sum_univ']
  have hderiv : ∀ v, fibreDeriv sec y v = A.deriv (0 : Fin 1) (0, g s) v := fun _ ↦ rfl
  have hc := isFrameChart_planeChart hsec hO hy (u := E)
    (S := fibre (h.family β g).family.total s) (v := fun j ↦
      inclLinear (n + 1) (n + 1 + 1) (A.deriv (0 : Fin 1) (0, g s) (E j)))
    (fun e he ↦ (h.mem_total_iff β g (_, s)).2 ⟨e, he, rfl⟩) fun j ↦ by rw [hderiv]
  rw [show inclLinear (n + 1) (n + 1 + 1) (sec y) = X.centrePoint (g s) from hy₀] at hc
  have htimes : ∀ ξ, (planeChart sec y E ξ).2 = X.times (ξ, g s) := fun ξ ↦ by
    change X.times (0 + frameMap E ξ, g s) = _
    rw [hframe, zero_add, ContinuousLinearMap.id_apply]
  have hlast : (fun ξ ↦ (planeChart sec y E ξ).2 (Fin.last n)) =
      fun ξ ↦ X.centre (g s) (Fin.last n) + X.form (g s) ξ ξ :=
    funext fun ξ ↦ by rw [htimes, times_last]
  have hd : ∀ ξ, HasFDerivAt (fun x ↦ X.centre (g s) (Fin.last n) + X.form (g s) x x)
      (X.form (g s) ξ + (X.form (g s)).flip ξ) ξ := fun ξ ↦
    ((X.form (g s)).hasFDerivAt.clm_apply (hasFDerivAt_id ξ)).const_add _ |>.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hcrit : fderiv ℝ (fun ξ ↦ (planeChart sec y E ξ).2 (Fin.last n)) 0 = 0 := by
    rw [hlast, (hd 0).fderiv]
    simp
  have hdata : criticalData (planeChart sec y E) (X.label (g s)) = X.centreData (g s) := by
    unfold criticalData centreData
    congr 1
    · funext v w
      rw [hlast, funext fun ξ ↦ congrArg (fun L ↦ L w) (hd ξ).fderiv]
      exact DFunLike.congr_fun
        (((X.form (g s)).flip w + X.form (g s) w).hasFDerivAt (x := (0 : Coord (n + 1)))).fderiv v
    · funext v
      have e : (fun r : ℝ ↦ (planeChart sec y E (r • v)).2 (Fin.last n)) =
          fun r ↦ X.centre (g s) (Fin.last n) + r ^ 2 * X.form (g s) v v := funext fun r ↦ by
        rw [congrFun hlast (r • v)]
        simp [sq, mul_assoc]
      rw [e]
      simp [iteratedDeriv_succ]
    · funext v
      rw [funext htimes,
        ((X.hasFDerivAt_param β (0 : Fin 1) ((0 : Coord (n + 1)), g s)).snd).fderiv]
      refine funext fun r ↦ ?_
      induction r using Fin.lastCases with
      | last => simpa using X.profileDeriv_zero_last ((0 : Coord (n + 1)), g s) v
      | cast i => simp
  refine ⟨planeChart sec y E, hc, hcrit, hdata, fun c' hc' hcrit' Q hQ hQd ↦ ?_⟩
  rw [← hdata] at hQd
  have hnear : ∀ᶠ ξ in 𝓝 0, (c' ξ).2 = (sec (markCoord (c' ξ), s)).2 := by
    filter_upwards [hc'.eventually_mem] with ξ hξ
    obtain ⟨u, -, hu⟩ := (h.mem_total_iff β g (c' ξ, s)).1 hξ
    simp only at hu
    rw [← hu, markCoord_inclLinear]
    rfl
  have hψ₀ : markCoord (c' 0) = 0 := by
    rw [hc'.apply_zero, centrePoint, markCoord_inclLinear]
  obtain ⟨hψ, hψd⟩ := contDiffAt_markCoord_frameChart β hc'
  exact (mem_of_planeChart hsec hy (u := E) (by rw [hframe]; exact surjective_id)
    hc'.contDiffAt_snd hψ hψ₀ hψd hnear hcrit' hQ _).2 hQd

/-- **A condition on the data of the model holds at the origin.** -/
theorem isCriticalIn_centre {Q : CriticalData (n + 1) → Prop} (hQ : IsKernelDetermined Q)
    (hd : Q (X.centreData (g s))) :
    IsCriticalIn Q (h.family β g) ⟨_, h.centrePoint_mem β g s⟩ := fun c hc hcrit ↦
  let ⟨_, _, _, _, hall⟩ := h.exists_chart_centre β g s
  hall c hc hcrit hQ hd

/-- **The critical data of the family are those of the model.** -/
theorem hasCriticalPointsIn {Q : CriticalData (n + 1) → Prop} (hQ : IsKernelDetermined Q)
    (hd : ∀ p, Q (X.centreData p)) : HasCriticalPointsIn Q (h.family β g) := by
  intro p c hc hcrit
  obtain ⟨⟨e, s⟩, hp⟩ := p
  obtain rfl := (h.isCentre_iff β g s e).1
    ((isCentre_iff_exists_frameChart _ ⟨(e, s), hp⟩).2 ⟨c, hc, hcrit⟩)
  exact h.isCriticalIn_centre β g s hQ (hd _) c hc hcrit

end IsAdmissible

end CobordismGeneral.Generation.QuadraticData
