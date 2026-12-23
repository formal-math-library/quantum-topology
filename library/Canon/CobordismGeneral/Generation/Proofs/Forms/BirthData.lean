import Canon.CobordismGeneral.Generation.Proofs.Forms.PatchCharts
import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction

/-!
# Critical data of a patch with a fold along an axis

When the last time along a patch has a fold along an axis the critical points lie on the axis, at
those of the restriction. The data there are, for every condition which reads the cubic term only
on the kernel, those of one jet: the Hessian across the axis, the second and third derivatives of
the restriction, the differential of the times and the label, read through the frame. With the
second derivative replaced by a number this jet is the one of the data that the form of a birth
asks to be allowed.

## Main definitions

* `CobordismGeneral.Generation.axisJet`: the jet on the axis with a given second derivative.

## Main results

* `CobordismGeneral.Generation.axisJet_iff_planeChart`: the data in a plane chart, any frame.
* `CobordismGeneral.Sites.IsPatchOf.axis_criticalData`: the data at a critical point.
* `CobordismGeneral.Generation.not_isAllowed_axisJet`: where the restriction is not convex the
  index is not the lower one.
-/

open CategoryTheory Set Filter Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open CobordismLow.Opens (value)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

variable {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  {W : Set (Point (n + 1) a.len)}
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin (n + 1) → ℝ)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ} {p : Fin (n + 1)}

/-- The jet of a function with a fold along the axis of `p` at the point `X` of it, read through a
frame `M`, with `c` for the second derivative of the restriction, the differential `A` of the
times and the label `L`. -/
def axisJet {Lab : Type} (f : Coord (n + 1) → ℝ) (p : Fin (n + 1)) (X : ℝ)
    (A : Coord (n + 1) →L[ℝ] Coord (n + 1)) (M : Fin (n + 1) → Coord (n + 1))
    (L : Lab) (c : ℝ) : CriticalJet (n + 1) Lab :=
  let π : Coord (n + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp (frameMap M)
  ((fderiv ℝ (fderiv ℝ f) (Pi.single p X)).bilinearComp (frameMap M) (frameMap M) +
      (c - deriv (deriv (axisRestriction f p)) X) • π.smulRight π,
    iteratedDeriv 3 (axisRestriction f p) X • π.smulRight (π.smulRight π), A.comp (frameMap M), L)

/-- The Hessian of the jet on the axis. -/
theorem axisJet_hessian {Lab : Type} {L : Lab} {f : Coord (n + 1) → ℝ} {X c : ℝ}
    {A : Coord (n + 1) →L[ℝ] Coord (n + 1)} {M : Fin (n + 1) → Coord (n + 1)}
    (u w : Coord (n + 1)) :
    (axisJet f p X A M L c).1 u w =
      fderiv ℝ (fderiv ℝ f) (Pi.single p X) (frameMap M u) (frameMap M w) +
        (c - deriv (deriv (axisRestriction f p)) X) * (frameMap M u p * frameMap M w p) := by
  simp [axisJet]

/-- The cubic term of the jet on the axis. -/
theorem axisJet_cubic {Lab : Type} {L : Lab} {f : Coord (n + 1) → ℝ} {X c : ℝ}
    {A : Coord (n + 1) →L[ℝ] Coord (n + 1)} {M : Fin (n + 1) → Coord (n + 1)}
    (u : Coord (n + 1)) :
    (axisJet f p X A M L c).2.1 u u u =
      iteratedDeriv 3 (axisRestriction f p) X * frameMap M u p ^ 3 := by
  simp [axisJet]
  ring_nf
  simp

/-- A function which near the origin is a function read through a frame at a point of the axis has,
along a vector which the frame takes into the axis, the third derivative of the restriction times
the cube of the coordinate. -/
theorem iteratedDeriv_three_line_axis {f : Coord (n + 1) → ℝ} (hf : ContDiff ℝ 3 f)
    {M : Fin (n + 1) → Coord (n + 1)} {X z : ℝ} {v : Coord (n + 1)}
    (hv : frameMap M v = z • Pi.single p (1 : ℝ)) {τ : Coord (n + 1) → ℝ}
    (hev : τ =ᶠ[𝓝 0] f ∘ fun ξ ↦ Pi.single p X + frameMap M ξ) :
    iteratedDeriv 3 (fun r : ℝ ↦ τ (r • v)) 0 =
      iteratedDeriv 3 (axisRestriction f p) X * z ^ 3 := by
  have hline : ∀ r : ℝ, Pi.single p X + frameMap M (r • v) = Pi.single p (z * r + X) := fun r ↦ by
    rw [map_smul, hv, smul_smul, single_eq_smul p X, single_eq_smul p (z * r + X),
      ← add_smul]
    ring_nf
  have hevr : (fun r : ℝ ↦ τ (r • v)) =ᶠ[𝓝 0] fun r ↦ axisRestriction f p (z * r + X) := by
    have ht0 : Tendsto (fun r : ℝ ↦ r • v) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ v)
    filter_upwards [hev.comp_tendsto ht0] with r hr
    rw [axisRestriction, ← hline]
    exact hr
  refine (hevr.iteratedDeriv_eq 3).trans ?_
  have hg3 : ContDiff ℝ 3 fun r ↦ axisRestriction f p (r + X) :=
    (contDiff_axisRestriction hf).comp (contDiff_id.add contDiff_const)
  rw [show (fun r ↦ axisRestriction f p (z * r + X)) =
    fun r ↦ (fun r ↦ axisRestriction f p (r + X)) (z * r) from rfl,
    iteratedDeriv_comp_const_mul hg3 z, iteratedDeriv_comp_add_const]
  simp [mul_comm]

/-- A vector killed by the Hessian of a function with a fold along an axis at a point of the axis
lies along it. -/
theorem eq_smul_single_of_hessian_eq_zero {f : Coord (n + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfold : IsAxisFunction f p) (X : ℝ) {v : Coord (n + 1)}
    (hker : ∀ w, fderiv ℝ (fderiv ℝ f) (Pi.single p X) v w = 0) :
    v = v p • Pi.single p (1 : ℝ) := by
  have hu : Function.update v p 0 = 0 := by
    refine hfold.eq_zero_of_hessian hf X (by simp) fun w hw ↦ ?_
    have e := hker w
    rw [hfold.hessian_eq hf, hw, mul_zero, zero_mul, add_zero,
      show Function.update w p 0 = w from Function.update_eq_self_iff.2 hw.symm] at e
    exact e
  conv_lhs => rw [← update_add_single p v, hu, zero_add]

/-- The differential of the times along the plane chart. -/
theorem hasFDerivAt_planeChart_snd (hφ : IsPatchOf σ.family.total W dom φ)
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
    (M : Fin (n + 1) → Coord (n + 1)) :
    HasFDerivAt (fun ξ ↦ (planeChart φ q M ξ).2)
      (((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).comp (fibreDeriv φ q)).comp
        (frameMap M)) 0 := by
  have h0 : (fun ξ : Coord (n + 1) ↦ q.1 + frameMap M ξ) 0 = q.1 := by simp
  have h := HasFDerivAt.comp (g := fun e ↦ φ (e, q.2)) (0 : Coord (n + 1))
    (h0.symm ▸ hφ.smooth.hasFDerivAt hq) (hasFDerivAt_add_frameMap q M)
  exact (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).hasFDerivAt.comp
    (0 : Coord (n + 1)) h

/-- Along the plane chart at a critical point of the function of the patch the last time is that
function on the plane, critical at the origin, with the Hessian read through the frame. -/
theorem planeChart_last_at_critical (hφ : IsPatchOf σ.family.total W dom φ)
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q)
    (hf : ContDiff ℝ 3 fun y ↦ F (y, q.2)) (hd : fderiv ℝ (fun y ↦ F (y, q.2)) q.1 = 0)
    (M : Fin (n + 1) → Coord (n + 1)) :
    ((fun ξ ↦ (planeChart φ q M ξ).2 (Fin.last n)) =ᶠ[𝓝 0]
        fun ξ ↦ F (q.1 + frameMap M ξ, q.2)) ∧
      fderiv ℝ (fun ξ ↦ (planeChart φ q M ξ).2 (Fin.last n)) 0 = 0 ∧
      ∀ u w, fderiv ℝ (fderiv ℝ fun ξ ↦ (planeChart φ q M ξ).2 (Fin.last n)) 0 u w =
        fderiv ℝ (fderiv ℝ fun y ↦ F (y, q.2)) q.1 (frameMap M u) (frameMap M w) := by
  have hev : (fun ξ ↦ (planeChart φ q M ξ).2 (Fin.last n)) =ᶠ[𝓝 0]
      (fun y ↦ F (y, q.2)) ∘ fun ξ ↦ q.1 + frameMap M ξ := by
    filter_upwards [((hasFDerivAt_add_frameMap q M).continuousAt.prodMk
      continuousAt_const).eventually (hφ.isOpen.mem_nhds (show (q.1 + frameMap M 0, q.2) ∈ dom by
        simpa using hq))] with ξ hξ
    exact ht _ hξ
  have hlin : ContDiffAt ℝ 3 (fun ξ ↦ q.1 + frameMap M ξ) (0 : Coord (n + 1)) :=
    (contDiff_const.add (frameMap M).contDiff).contDiffAt
  refine ⟨hev, ?_, fun u w ↦ ?_⟩
  · rw [hev.fderiv_eq, fderiv_comp 0 ((hf.differentiable (by simp)) _)
      (hlin.differentiableAt (by simp))]
    simp [hd]
  · have := DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero
      (t := fun y ↦ F (y, q.2)) (ψ := fun ξ ↦ q.1 + frameMap M ξ) hf.contDiffAt hlin
      (by simpa using hd) (v := u) (w := w)
    rw [map_zero, add_zero, (hasFDerivAt_add_frameMap q M).fderiv] at this
    exact (DFunLike.congr_fun (DFunLike.congr_fun hev.fderiv.fderiv_eq u) w).trans this

/-- **The data in a plane chart.** Along a patch on which the last time has a fold along the axis
of `p`, at a critical point the data in the plane chart of any frame of the coordinates, with any
label, are those of the jet on the axis, for conditions which read the cubic term only on the
kernel. -/
theorem axisJet_iff_planeChart (hφ : IsPatchOf σ.family.total W dom φ)
    (hF : IsSmoothAlongFibres F univ) (hfold : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q)
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
    (hd : fderiv ℝ (fun y ↦ F (y, q.2)) q.1 = 0) {M : Fin (n + 1) → Coord (n + 1)}
    (hMli : LinearIndependent ℝ M) {S : Set (Ambient (n + 1))} {z : Ambient (n + 1)}
    {v : Fin (n + 1) → Ambient (n + 1)} (hplane : IsFrameChart S z v (planeChart φ q M))
    {Lab : Type} (L : Lab) {Q : CriticalData (n + 1) Lab → Prop} (hQ : IsKernelDetermined Q) :
    Q (criticalData (planeChart φ q M) L) ↔
      Q (ofJet (axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).comp (fibreDeriv φ q)) M L
        (deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)))) := by
  set f : Coord (n + 1) → ℝ := fun y ↦ F (y, q.2)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, q.2) trivial
  have hf3 : ContDiff ℝ 3 f := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have hf2 : ContDiff ℝ 2 f := hf3.of_le (by norm_num)
  obtain ⟨hax, -⟩ := ((hfold q.2).fderiv_eq_zero_iff hf2).1 hd
  obtain ⟨X, hX⟩ : ∃ X, q.1 p = X := ⟨_, rfl⟩
  rw [hX] at hax ⊢
  obtain ⟨hev, -, hH'⟩ := planeChart_last_at_critical hφ hq ht hf3 hd M
  rw [criticalData_eq_ofJet hplane.contDiffAt_snd]
  have hH : ∀ u w, (chartJet (planeChart φ q M) L).1 u w =
      fderiv ℝ (fderiv ℝ f) q.1 (frameMap M u) (frameMap M w) := hH'
  have hsymm : ∀ u w, fderiv ℝ (fderiv ℝ f) q.1 u w = fderiv ℝ (fderiv ℝ f) q.1 w u :=
    (hf2.contDiffAt.isSymmSndFDerivAt (by simp))
  have hA := hasFDerivAt_planeChart_snd hφ hq M
  have e1 : (axisJet f p X
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).comp (fibreDeriv φ q)) M
      L (deriv (deriv (axisRestriction f p)) X)).1 =
      (chartJet (planeChart φ q M) L).1 :=
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [hH, axisJet_hessian, sub_self, zero_mul, add_zero, hax]
  have hcubic : ∀ v, (chartJet (planeChart φ q M) L).1 v = 0 →
      (chartJet (planeChart φ q M) L).2.1 v v v =
        iteratedDeriv 3 (axisRestriction f p) X * frameMap M v p ^ 3 := fun v hv ↦ by
    have hker : ∀ y, fderiv ℝ (fderiv ℝ f) q.1 (frameMap M v) y = 0 := fun y ↦ by
      obtain ⟨w, rfl⟩ := (bijective_frameMap hMli).2 y
      rw [← hH]
      exact DFunLike.congr_fun hv w
    set z := frameMap M v p
    have hv' : frameMap M v = z • Pi.single p (1 : ℝ) :=
      eq_smul_single_of_hessian_eq_zero hf2 (hfold q.2) X (hax ▸ hker)
    refine ((congrArg (fun J : CriticalData (n + 1) Lab ↦ J.cubic v)
      (criticalData_eq_ofJet hplane.contDiffAt_snd L)).symm.trans ?_)
    change iteratedDeriv 3 (fun r : ℝ ↦ (planeChart φ q M (r • v)).2 (Fin.last n)) 0 = _
    have hev' : (fun ξ ↦ (planeChart φ q M ξ).2 (Fin.last n)) =ᶠ[𝓝 0]
        f ∘ fun ξ ↦ Pi.single p X + frameMap M ξ := by rw [← hax]; exact hev
    exact iteratedDeriv_three_line_axis (τ := fun ξ ↦ (planeChart φ q M ξ).2 (Fin.last n))
      hf3 hv' hev'
  have e2 : (axisJet f p X
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).comp (fibreDeriv φ q)) M
      L (deriv (deriv (axisRestriction f p)) X)).2.2 =
      (chartJet (planeChart φ q M) L).2.2 := by
    refine Prod.ext ?_ rfl
    exact hA.fderiv.symm
  constructor
  · exact hQ _ _ (fun u w ↦ by rw [hH, hH]; exact hsymm _ _) e1 e2 fun v hv ↦
      (axisJet_cubic v).trans (hcubic v hv).symm
  · exact hQ _ _ (fun u w ↦ by rw [e1, hH, hH]; exact hsymm _ _) e1.symm e2.symm fun v hv ↦
      (hcubic v (e1 ▸ hv)).trans (axisJet_cubic v).symm

/-- **The data at a critical point.** Along a patch on which the last time has a fold along the
axis of `p`, a critical point lies on the axis at a critical point of the restriction, and its
data are those of the jet on the axis, for conditions which read the cubic term only on the
kernel. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.axis_criticalData
    (hφ : IsPatchOf σ.family.total W dom φ)
    (hF : IsSmoothAlongFibres F univ) (hfold : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
    (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q)
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
    {x : σ.family.total} (hx : inclPoint N (φ q, q.2) = x.1) {M : Fin (n + 1) → Coord (n + 1)}
    (hM : ∀ i, inclLinear (n + 1) N (fibreDeriv φ q (M i)) = (value σ x).1 i)
    {c : Coord (n + 1) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total x.1.2) x.1.1 (value σ x).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    q.1 = Pi.single p (q.1 p) ∧
      deriv (axisRestriction (fun y ↦ F (y, q.2)) p) (q.1 p) = 0 ∧
      ∀ {Q : CriticalData (n + 1) → Prop}, IsKernelDetermined Q →
        (Q (criticalData c (value σ x).2) ↔
          Q (ofJet (axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
            ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).comp (fibreDeriv φ q))
            M (value σ x).2
            (deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p))))) := by
  set f : Coord (n + 1) → ℝ := fun y ↦ F (y, q.2)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, q.2) trivial
  have hf3 : ContDiff ℝ 3 f := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have hf2 : ContDiff ℝ 2 f := hf3.of_le (by norm_num)
  have hd : fderiv ℝ f q.1 = 0 := by
    refine (hφ.not_surjects_last_iff hq (fun y hy ↦ ht (y, q.2) hy)
      ((hf.differentiable (by simp)) q.1).hasFDerivAt).1 ?_
    rw [hx]
    exact fun hs ↦ (forall_frameChart_iff_surjects σ x).2 hs c hc hcrit
  obtain ⟨hax, hg⟩ := ((hfold q.2).fderiv_eq_zero_iff hf2).1 hd
  refine ⟨hax, hg, fun {Q} hQ ↦ ?_⟩
  obtain ⟨hplane, hMli⟩ := hφ.isFrameChart_planeChart hq hx hM
  rw [criticalData_congr hQ x hc hplane hcrit
    (planeChart_last_at_critical hφ hq ht hf3 hd M).2.1]
  exact axisJet_iff_planeChart hφ hF hfold ht hq hd hMli hplane _ hQ

/-- Where the second derivative on the axis is not positive the data are not of index at most
that of the coordinates before the axis. -/
theorem not_isAllowed_axisJet {f : Coord (n + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfold : IsAxisFunction f p) {X c : ℝ} (hc : c ≤ 0)
    {A : Coord (n + 1) →L[ℝ] Coord (n + 1)} {M L : Fin (n + 1) → Coord (n + 1)} :
    ¬ (ofJet (axisJet f p X A M L c)).IsAllowed p := by
  set J := ofJet (axisJet f p X A M L c)
  -- the preimage of the coordinates up to the axis
  let S : Submodule ℝ (Coord (n + 1)) :=
    ⨅ i : {i : Fin (n + 1) // p < i},
      LinearMap.ker ((LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.1).comp
        (frameMap M : Coord (n + 1) →ₗ[ℝ] Coord (n + 1)))
  have hS : ∀ v ∈ S, ∀ i, p < i → frameMap M v i = 0 := fun v hv i hi ↦
    (Submodule.mem_iInf _).1 hv ⟨i, hi⟩
  have hJ : ∀ v ∈ S, J.hessian v v ≤ 0 ∧
      (Function.update (frameMap M v) p 0 ≠ 0 → J.hessian v v < 0) := by
    intro v hv
    have h := hfold.hessian_eq hf X (frameMap M v) (frameMap M v)
    have e : J.hessian v v =
        fderiv ℝ (fderiv ℝ f) (Pi.single p X) (Function.update (frameMap M v) p 0)
          (Function.update (frameMap M v) p 0) + c * (frameMap M v p * frameMap M v p) := by
      change (axisJet f p X A M L c).1 v v = _
      rw [axisJet_hessian, h]
      ring
    have hneg : Function.update (frameMap M v) p 0 ≠ 0 →
        fderiv ℝ (fderiv ℝ f) (Pi.single p X) (Function.update (frameMap M v) p 0)
          (Function.update (frameMap M v) p 0) < 0 := fun hne ↦
      hfold.neg _ _ hne fun i hi ↦ by
        rcases hi.eq_or_lt with rfl | hi
        · simp
        · simp [hi.ne', hS v hv i hi]
    have hsq : c * (frameMap M v p * frameMap M v p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (mul_self_nonneg _)
    rw [e]
    refine ⟨?_, fun hne ↦ by linarith [hneg hne]⟩
    rcases eq_or_ne (Function.update (frameMap M v) p 0) 0 with h0 | h0
    · simp [h0, hsq]
    · linarith [hneg h0]
  have hdim : p.val + 1 ≤ Module.finrank ℝ S := by
    let T : Coord (n + 1) →ₗ[ℝ] ({i : Fin (n + 1) // p < i} → ℝ) :=
      LinearMap.pi fun i ↦ (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.1).comp
        (frameMap M : Coord (n + 1) →ₗ[ℝ] Coord (n + 1))
    have e : LinearMap.ker T = S := by rw [LinearMap.ker_pi]
    have h₁ := T.finrank_range_add_finrank_ker
    have h₂ : Module.finrank ℝ (LinearMap.range T) ≤ n - p.val :=
      (Submodule.finrank_le _).trans (by
        rw [Module.finrank_pi, Fintype.card_subtype, show (Finset.univ.filter fun i ↦ p < i) =
          Finset.Ioi p from Finset.ext fun i ↦ by simp, Fin.card_Ioi]
        omega)
    rw [e, Module.finrank_fin_fun] at h₁
    omega
  -- a vector of the subspace killed by linear forms
  have meet : ∀ {r : ℕ} (P : Coord (n + 1) →ₗ[ℝ] Coord (n + 1)),
      Module.finrank ℝ (LinearMap.range P) = r →
      Module.finrank ℝ S ≤ r + Module.finrank ℝ (LinearMap.ker P ⊓ S : Submodule ℝ _) := by
    intro r P hr
    have h₁ := P.finrank_range_add_finrank_ker
    have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker P) S
    have h₃ := Submodule.finrank_le (LinearMap.ker P ⊔ S)
    rw [Module.finrank_fin_fun] at h₁ h₃
    omega
  rintro (⟨i, hi, -, P, hP, hpos, -⟩ | ⟨i, hi, -, P, v, z, hP, hPv, hv, hker, hpos, -⟩)
  · have h := meet P hP.finrank_range
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (fun e : LinearMap.ker P ⊓ S = ⊥ ↦ by
      rw [e, finrank_bot] at h
      omega)
    exact (hpos u hu.1 hu0).not_ge (hJ u hu.2).1
  · have h := meet P hP.finrank_range
    let L' : Coord (n + 1) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u ⬝ᵥ v
        map_add' := fun u w ↦ add_dotProduct u w v
        map_smul' := fun r u ↦ smul_dotProduct r u v }
    obtain ⟨u, hu, hu0⟩ :=
      (Submodule.ne_bot_iff _).1 (fun e : LinearMap.ker L' ⊓ (LinearMap.ker P ⊓ S) = ⊥ ↦ by
        have h₁ := L'.finrank_range_add_finrank_ker
        have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L') (LinearMap.ker P ⊓ S)
        have h₃ := Submodule.finrank_le (LinearMap.ker L' ⊔ (LinearMap.ker P ⊓ S))
        have h₄ := Submodule.finrank_le (LinearMap.range L')
        rw [e, finrank_bot] at h₂
        rw [Module.finrank_fin_fun] at h₁ h₃
        rw [Module.finrank_self] at h₄
        omega)
    exact (hpos u hu.2.1 hu.1 hu0).not_ge (hJ u hu.2.2).1

end CobordismGeneral.Generation
