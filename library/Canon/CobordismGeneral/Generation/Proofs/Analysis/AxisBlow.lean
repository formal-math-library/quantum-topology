import Canon.CobordismGeneral.Generation.Proofs.Analysis.AxisZoom

/-!
# Blowing up across an axis

The difference of a map at a point and at the point of the axis under it, with the coordinates
across the axis multiplied by a scale, is divided by the scale.  The quotient extends over scale
zero by the derivative at the axis in the direction across it, smoothly along fibres, as soon as
the two points lie in the open domain of the map: near scale zero the segment between them does.

## Main definitions

* `CobordismGeneral.Generation.blowDom`, `axisBlow`: the quotient and where it is defined.

## Main results

* `CobordismGeneral.Generation.isSmoothAlongFibres_axisBlow`.
* `CobordismGeneral.Generation.fibreDeriv_axisBlow_of_ne`, `fibreDeriv_axisBlow_zero`.
-/

open Canon.Bordism Set Filter MeasureTheory
open CobordismLow.DimensionTwo (isSmoothAlongFibres_unitIntegral_of_mem)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {N : ℕ} (p : Fin N) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type} (φ : Coord N × P → E) (dom : Set (Coord N × P))

/-- Where the quotient is defined: over the axis and over the scaled point. -/
def blowDom : Set (Coord N × P × ℝ) :=
  {q | (Pi.single p (q.1 p), q.2.1) ∈ dom ∧ (axisScale p q.2.2 q.1, q.2.1) ∈ dom}

/-- The map less its value on the axis at scaled coordinates, divided by the scale, and at scale
zero its derivative at the axis across it. -/
def axisBlow (q : Coord N × P × ℝ) : E :=
  if q.2.2 = 0 then fibreDeriv φ (Pi.single p (q.1 p), q.2.1) (axisCross p q.1)
  else q.2.2⁻¹ • (φ (axisScale p q.2.2 q.1, q.2.1) - φ (Pi.single p (q.1 p), q.2.1))

variable {φ dom} {u v : Coord N} {s : P} {r : ℝ}

/-- The quotient away from scale zero. -/
theorem axisBlow_of_ne (hr : r ≠ 0) :
    axisBlow p φ (u, s, r) = r⁻¹ • (φ (axisScale p r u, s) - φ (Pi.single p (u p), s)) :=
  if_neg hr

/-- The quotient at scale zero. -/
@[simp]
theorem axisBlow_zero :
    axisBlow p φ (u, s, 0) = fibreDeriv φ (Pi.single p (u p), s) (axisCross p u) :=
  if_pos rfl

/-- At scale one it is the difference. -/
theorem axisBlow_one : axisBlow p φ (u, s, 1) = φ (u, s) - φ (Pi.single p (u p), s) := by
  rw [axisBlow_of_ne p one_ne_zero, inv_one, one_smul, axisScale_one]

/-- The value at the scaled point is recovered. -/
theorem smul_axisBlow : r • axisBlow p φ (u, s, r) + φ (Pi.single p (u p), s) =
    φ (axisScale p r u, s) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [axisBlow_of_ne p hr, smul_inv_smul₀ hr, sub_add_cancel]

variable [TopologicalSpace P] (hdom : IsOpen dom) (hφ : IsSmoothAlongFibres φ dom)
include hdom hφ

/-- Where the segment to the axis lies in the domain the quotient is an integral. -/
theorem axisBlow_eq_integral [CompleteSpace E]
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (axisScale p (r * t) u, s) ∈ dom) :
    axisBlow p φ (u, s, r) =
      ∫ t in (0 : ℝ)..1, fibreDeriv φ (axisScale p (r * t) u, s) (axisCross p u) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have h₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ φ (axisScale p (r * t) u, s))
      (r • fibreDeriv φ (axisScale p (r * t) u, s) (axisCross p u)) t := fun t ht ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ axisScale p (r * t) u) (r • axisCross p u) t := by
      simp only [axisScale_apply]
      simpa using (((hasDerivAt_id t).const_mul r).smul_const (axisCross p u)).const_add
        (Pi.single p (u p) : Coord N)
    have h := HasFDerivAt.comp_hasDerivAt (l := fun e ↦ φ (e, s)) t (hφ.hasFDerivAt (hseg t ht)) hd
    rwa [map_smul] at h
  have hc : ContinuousOn
      (fun t : ℝ ↦ r • fibreDeriv φ (axisScale p (r * t) u, s) (axisCross p u)) (Icc 0 1) :=
    continuousOn_const.smul (((hφ.fibreDeriv hdom).continuousOn.comp
      (Continuous.continuousOn (by simp only [axisScale_apply]; fun_prop)) hseg).clm_apply
        continuousOn_const)
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ h₁ t (hI ▸ ht)) ((hI.symm ▸ hc).intervalIntegrable)
  rw [intervalIntegral.integral_smul, mul_one, mul_zero, axisScale_zero] at h
  rw [axisBlow_of_ne p hr, ← h, inv_smul_smul₀ hr]

omit hφ in
/-- The domain of the quotient is open. -/
theorem isOpen_blowDom : IsOpen (blowDom p dom) :=
  (hdom.preimage (((continuous_single p).comp ((continuous_apply p).comp continuous_fst)).prodMk
    (continuous_fst.comp continuous_snd))).inter (hdom.preimage (by
      refine Continuous.prodMk ?_ (continuous_fst.comp continuous_snd)
      change Continuous fun q : Coord N × P × ℝ ↦ axisPart p q.1 + q.2.2 • axisCross p q.1
      fun_prop))

/-- **The quotient is smooth along fibres**, through scale zero. -/
theorem isSmoothAlongFibres_axisBlow [CompleteSpace E] :
    IsSmoothAlongFibres (axisBlow p φ) (blowDom p dom) := by
  have hB := isOpen_blowDom p hdom
  refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
  rcases eq_or_ne q.2.2 0 with h0 | h0
  · -- near scale zero the segments lie in the domain
    set V : Set (Coord N × ((P × ℝ) × ℝ)) :=
      {z | (axisScale p (z.2.1.2 * z.2.2) z.1, z.2.1.1) ∈ dom}
    have hV : IsOpen V := hdom.preimage (by
      change Continuous fun z : Coord N × ((P × ℝ) × ℝ) ↦
        (axisPart p z.1 + (z.2.1.2 * z.2.2) • axisCross p z.1, z.2.1.1)
      fun_prop)
    set W : Set (Coord N × P × ℝ) := {z | ∀ t ∈ Icc (0 : ℝ) 1, (z.1, (z.2.1, z.2.2), t) ∈ V}
    have hW : IsOpen W := isOpen_iff_eventually.2 fun z hz ↦
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦
        (by fun_prop : Continuous fun x : (Coord N × P × ℝ) × ℝ ↦
          ((x.1.1, (x.1.2.1, x.1.2.2), x.2) : Coord N × ((P × ℝ) × ℝ))).continuousAt.eventually
            (hV.mem_nhds (hz t ht))
    have hqW : q ∈ W := fun t _ ↦ by
      change (axisScale p (q.2.2 * t) q.1, q.2.1) ∈ dom
      rw [h0, zero_mul, axisScale_zero]
      exact hq.1
    refine ⟨W ∩ blowDom p dom, hW.inter hB, ⟨hqW, hq⟩, IsSmoothAlongFibres.congr
      (IsSmoothAlongFibres.mono ?_ inter_subset_left) (hW.inter hB)
      fun z hz ↦ axisBlow_eq_integral p hdom hφ hz.1⟩
    have hS : IsSmoothAlongFibres
        (fun z : Coord N × ((P × ℝ) × ℝ) ↦ axisScale p (z.2.1.2 * z.2.2) z.1) univ :=
      IsSmoothAlongFibres.of_contDiff_param
        (g := fun z : Coord N × ℝ ↦ axisPart p z.1 + z.2 • axisCross p z.1)
        (((axisPart p).contDiff.comp contDiff_fst).add
          (contDiff_snd.smul ((axisCross p).contDiff.comp contDiff_fst)))
        (by fun_prop : Continuous fun r : (P × ℝ) × ℝ ↦ r.1.2 * r.2) univ
    have hD : IsSmoothAlongFibres (fun z : Coord N × ((P × ℝ) × ℝ) ↦
        fibreDeriv φ (axisScale p (z.2.1.2 * z.2.2) z.1, z.2.1.1)) V :=
      ((hφ.fibreDeriv hdom).pullback (continuous_fst.comp continuous_fst)).comp
        (hS.mono (subset_univ _)) hV (hdom.preimage (by fun_prop)) fun z hz ↦ hz
    exact isSmoothAlongFibres_unitIntegral_of_mem (P := P × ℝ)
      (f := fun z : Coord N × ((P × ℝ) × ℝ) ↦
        fibreDeriv φ (axisScale p (z.2.1.2 * z.2.2) z.1, z.2.1.1) (axisCross p z.1))
      hV (IsSmoothAlongFibres.comp_contDiff (g := fun z : (Coord N →L[ℝ] E) × Coord N ↦ z.1 z.2)
        (contDiff_fst.clm_apply contDiff_snd)
        (hD.prodMk (IsSmoothAlongFibres.of_contDiff (axisCross p).contDiff)) hV) hW fun z hz ↦ hz
  · -- away from it the quotient is the difference divided
    set W := blowDom p dom ∩ {z : Coord N × P × ℝ | z.2.2 ≠ 0}
    have hW : IsOpen W := hB.inter (isOpen_ne_fun (by fun_prop) continuous_const)
    refine ⟨W, hW, ⟨hq, h0⟩, IsSmoothAlongFibres.congr ?_ hW
      fun z hz ↦ axisBlow_of_ne p hz.2⟩
    have h₁ : IsSmoothAlongFibres
        (fun z : Coord N × P × ℝ ↦ φ (axisScale p z.2.2 z.1, z.2.1)) W :=
      (hφ.pullback (continuous_fst : Continuous fun w : P × ℝ ↦ w.1)).comp
        (IsSmoothAlongFibres.of_contDiff_param
          (g := fun z : Coord N × ℝ ↦ axisPart p z.1 + z.2 • axisCross p z.1)
          (((axisPart p).contDiff.comp contDiff_fst).add
            (contDiff_snd.smul ((axisCross p).contDiff.comp contDiff_fst)))
          (continuous_snd : Continuous fun w : P × ℝ ↦ w.2) W) hW (hdom.preimage (by fun_prop))
        fun z hz ↦ hz.1.2
    have h₂ : IsSmoothAlongFibres
        (fun z : Coord N × P × ℝ ↦ φ (Pi.single p (z.1 p), z.2.1)) W :=
      (hφ.pullback (continuous_fst : Continuous fun w : P × ℝ ↦ w.1)).comp
        ((IsSmoothAlongFibres.of_contDiff (g := fun u : Coord N ↦ axisPart p u)
          (axisPart p).contDiff (U := W)).congr hW fun z _ ↦ (axisPart_apply p z.1).symm)
        hW (hdom.preimage (by fun_prop)) fun z hz ↦ hz.1.1
    have hinv : IsSmoothAlongFibres (fun z : Coord N × P × ℝ ↦ z.2.2⁻¹) W := by
      refine ⟨fun z _ ↦ (contDiffAt_const (c := z.2.2⁻¹)), fun i ↦ ?_⟩
      rcases i with _ | i
      · refine ((continuousMultilinearCurryFin0 ℝ (Coord N) ℝ).symm.continuous.comp_continuousOn
          (ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun z : Coord N × P × ℝ ↦ z.2.2) W)
            fun z hz ↦ hz.2)).congr fun z _ ↦ ?_
        rfl
      · simpa [iteratedFDeriv_succ_const] using continuousOn_const
    exact IsSmoothAlongFibres.comp_contDiff (g := fun z : ℝ × E × E ↦ z.1 • (z.2.1 - z.2.2))
      (contDiff_fst.smul ((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)))
      (hinv.prodMk (h₁.prodMk h₂)) hW

/-- The derivative of the quotient away from scale zero. -/
theorem fibreDeriv_axisBlow_of_ne [CompleteSpace E] (hq : (u, s, r) ∈ blowDom p dom) (hr : r ≠ 0)
    (v : Coord N) :
    fibreDeriv (axisBlow p φ) (u, s, r) v = r⁻¹ • (fibreDeriv φ (axisScale p r u, s)
      (axisScale p r v) - fibreDeriv φ (Pi.single p (u p), s) (Pi.single p (v p))) := by
  have hd := (isSmoothAlongFibres_axisBlow p hdom hφ).hasFDerivAt hq
  have h₁ : HasFDerivAt (fun e ↦ φ (axisScale p r e, s))
      ((fibreDeriv φ (axisScale p r u, s)).comp (axisScale p r)) u :=
    HasFDerivAt.comp (g := fun e ↦ φ (e, s)) u
      (hφ.hasFDerivAt (q := (axisScale p r u, s)) hq.2) (axisScale p r).hasFDerivAt
  have h₂ : HasFDerivAt (fun e ↦ φ (axisPart p e, s))
      ((fibreDeriv φ (axisPart p u, s)).comp (axisPart p)) u :=
    HasFDerivAt.comp (g := fun e ↦ φ (e, s)) u
      (hφ.hasFDerivAt (q := (axisPart p u, s)) (by rw [axisPart_apply]; exact hq.1))
      (axisPart p).hasFDerivAt
  have he := ((h₁.sub h₂).const_smul r⁻¹).congr_of_eventuallyEq
    (f₁ := fun e ↦ axisBlow p φ (e, s, r)) (.of_forall fun e ↦ by
      change axisBlow p φ (e, s, r) = r⁻¹ • (φ (axisScale p r e, s) - φ (axisPart p e, s))
      rw [axisBlow_of_ne p hr, axisPart_apply])
  refine (DFunLike.congr_fun (hd.unique he) v).trans ?_
  simp [axisPart_apply]

/-- At scale zero the derivative across the axis is that of the map there. -/
theorem fibreDeriv_axisBlow_zero [CompleteSpace E] (hq : (u, s, 0) ∈ blowDom p dom)
    (hv : v p = 0) :
    fibreDeriv (axisBlow p φ) (u, s, 0) v = fibreDeriv φ (Pi.single p (u p), s) v := by
  have hl : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  have hd := ((isSmoothAlongFibres_axisBlow p hdom hφ).hasFDerivAt hq).comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  have he : ((fun e ↦ axisBlow p φ (e, s, 0)) ∘ fun t : ℝ ↦ u + t • v) = fun t : ℝ ↦
      fibreDeriv φ (Pi.single p (u p), s) (axisCross p u) +
        t • fibreDeriv φ (Pi.single p (u p), s) v := funext fun t ↦ by
    simp [hv, axisCross_eq_self p hv]
  rw [he] at hd
  refine hd.unique ?_
  exact Sites.hasDerivAt_add_smul _ _ _

end CobordismGeneral.Generation
