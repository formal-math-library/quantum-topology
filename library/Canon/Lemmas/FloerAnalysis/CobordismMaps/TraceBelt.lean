/-
The belt sphere of a dual tube and the trace of the surgery along the framed sphere of a tube.
-/
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceBordism
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceSphere
import Canon.Manifold.SurgeryTrace

/-!
# The trace of a tube is the trace of its framed sphere

In the manifold of a dual tube the handle `D² × S¹` is the dual tube: its point `(z, v)` is the
point of angle `v` and disc coordinate `z v`.  Off the dual knot, the belt sphere, the
identification of the two manifolds makes the bordism the trace of the surgery.

## Main results

* `FloerAnalysis.isBeltSphere_dualKnot`.
* `FloerAnalysis.isTraceWith_traceBordism`.
-/

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

open Knot.Tube

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  (D : DualTube X X' T)

/-- The exponential of given logarithm of the radius and angle. -/
theorem exp_mk_log {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    Complex.exp ⟨Real.log θ, s⟩ = (θ : ℂ) * Complex.exp (s * Complex.I) := by
  have h : (⟨Real.log θ, s⟩ : ℂ) = (Real.log θ : ℂ) + (s : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hθ]

/-- The point of the handle at the angles `φ`, `t` and the radius `θ`, in the dual tube, and
where it goes. -/
theorem toBase_belt {θ : ℝ} (hθ : 0 < θ) (φ t : ℝ) :
    D.toBase (D.tube 0 (t, (θ : ℂ) * (Complex.exp (φ * Complex.I) *
        Complex.exp (t * Complex.I)))) =
      T 0 (φ, (θ : ℂ) * Complex.exp ((-t : ℝ) * Complex.I)) := by
  have h : dualPolarMap (t, (⟨Real.log θ, φ + t⟩ : ℂ)) =
      (t, (θ : ℂ) * (Complex.exp (φ * Complex.I) * Complex.exp (t * Complex.I))) := by
    rw [dualPolarMap, exp_mk_log hθ, ← Complex.exp_add, ← add_mul, Complex.ofReal_add]
  have h' : dualPolarMap (dualTurn (t, (⟨Real.log θ, φ + t⟩ : ℂ))) =
      (φ, (θ : ℂ) * Complex.exp ((-t : ℝ) * Complex.I)) := by
    rw [dualTurn_apply, dualPolarMap, exp_mk_log hθ]
    exact Prod.ext (add_sub_cancel_right φ t) rfl
  rw [← h, D.toBase_dualPolarMap, h']

/-- The handle `D² × S¹` in the manifold of the dual tube. -/
def beltMap (q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    X'.carrier :=
  attach D.tube (planeIso q.2, conj (planeIso q.1 * planeIso (q.2 : EuclideanSpace ℝ (Fin 2))))

/-- The circle coordinate has length one. -/
theorem norm_planeIso_sphere (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖planeIso (u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]

/-- Every point of the circle is an exponential. -/
theorem exists_planeIso_eq_exp (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ t : ℝ, planeIso (u : EuclideanSpace ℝ (Fin 2)) = Complex.exp (t * Complex.I) := by
  refine ⟨Complex.arg (planeIso (u : EuclideanSpace ℝ (Fin 2))), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (planeIso (u : EuclideanSpace ℝ (Fin 2)))
  rw [norm_planeIso_sphere, Complex.ofReal_one, one_mul] at h
  exact h.symm

/-- The handle is injective. -/
theorem injective_beltMap : Injective (beltMap D) := by
  intro q q' h
  have h1 := eq_of_attach_eq D.tube (norm_planeIso_sphere q.2) (norm_planeIso_sphere q'.2) h
  have h2 : planeIso (q.2 : EuclideanSpace ℝ (Fin 2)) = planeIso (q'.2 : EuclideanSpace ℝ (Fin 2)) :=
    congrArg Prod.fst h1
  have h3 := Complex.conjCLE.injective (congrArg Prod.snd h1)
  rw [h2] at h3
  have hne : planeIso (q'.2 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_planeIso_sphere]
    exact one_ne_zero
  exact Prod.ext (planeIso.injective (mul_right_cancel₀ hne h3))
    (Subtype.ext (planeIso.injective h2))

/-- The handle is smooth with bijective differential. -/
theorem contMDiffAt_beltMap (q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (beltMap D) q ∧
      Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (beltMap D) q) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hI : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ planeIso :=
    planeIso.toContinuousLinearEquiv.contDiff.contMDiff
  have hu : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        planeIso (q.2 : EuclideanSpace ℝ (Fin 2)) :=
    hI.comp ((contMDiff_coe_sphere (n := 1)).comp contMDiff_snd)
  have hm : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.1, conj (p.2 * p.1)) :=
    contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp (contDiff_snd.mul contDiff_fst))
  have hpair := hm.contMDiff.comp (hu.prodMk_space (hI.comp contMDiff_fst))
  have hne : planeIso (q.2 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_planeIso_sphere]
    exact one_ne_zero
  have hs : ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (beltMap D) q :=
    (contMDiffAt_attach D.tube (q := (planeIso q.2, _)) hne).comp q hpair.contMDiffAt
  refine ⟨hs, ?_⟩
  let P : X'.carrier → ℂ × ℂ := fun y =>
    ((handleCoord D.tube y).1, conj (handleCoord D.tube y).2 * (handleCoord D.tube y).1⁻¹)
  let Φ : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ × ℂ :=
    fun q => (planeIso q.2, planeIso q.1)
  have hval : ∀ q, handleCoord D.tube (beltMap D q) =
      (planeIso q.2, conj (planeIso q.1 * planeIso (q.2 : EuclideanSpace ℝ (Fin 2)))) := by
    intro q
    obtain ⟨t, ht⟩ := exists_planeIso_eq_exp q.2
    rw [beltMap, ht, attach_exp, handleCoord_apply, Complex.conj_conj]
  have hPΦ : P ∘ beltMap D = Φ := funext fun q => by
    have hne' : planeIso (q.2 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_planeIso_sphere]
      exact one_ne_zero
    show (_, _) = (_, _)
    rw [hval, Complex.conj_conj, mul_inv_cancel_right₀ hne']
  have hP : MDifferentiableAt (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) P (beltMap D q) := by
    have hb : beltMap D q ∈ range (D.tube 0) := attach_mem_range _ _
    have hh := contMDiffAt_handleCoord D.tube hb
    have hne' : (handleCoord D.tube (beltMap D q)).1 ≠ 0 := by
      rw [hval]
      exact hne
    have hP₁ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1) (handleCoord D.tube (beltMap D q)) :=
      contDiffAt_fst
    have hP₂ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => conj p.2 * p.1⁻¹)
        (handleCoord D.tube (beltMap D q)) :=
      (Complex.conjCLE.contDiff.contDiffAt.comp _ contDiffAt_snd).mul (contDiffAt_fst.inv hne')
    exact ((hP₁.contMDiffAt.comp _ hh).prodMk (hP₂.contMDiffAt.comp _ hh)).mdifferentiableAt
      (by simp)
  have hΦ : Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Φ q) := by
    have hI' : ∀ x : EuclideanSpace ℝ (Fin 2), HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ)
        planeIso x (planeIso.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
      fun x => planeIso.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
    have hv : MDifferentiableAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) q.2 :=
      (contMDiff_coe_sphere (n := 1) (m := 1) q.2).mdifferentiableAt one_ne_zero
    have h1 := (hI' (q.2 : EuclideanSpace ℝ (Fin 2))).comp q
      (hv.hasMFDerivAt.comp q (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓡 1) q))
    have h2 := (hI' q.1).comp q (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓡 1) q)
    have h := h1.prodMk h2
    have h' : HasMFDerivAt ((𝓡 2).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Φ q _ := h
    rw [h'.mfderiv]
    intro v w hvw
    refine Prod.ext (planeIso.injective (Prod.mk.inj hvw).2) ?_
    exact injective_mvfderiv_subtypeVal_sphere q.2 (planeIso.injective (Prod.mk.inj hvw).1)
  have hi : Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (beltMap D) q) :=
    Manifold.injective_mfderiv_of_comp_eventuallyEq (hs.mdifferentiableAt (by simp)) hP
      (Eventually.of_forall fun z => congrFun hPΦ z) hΦ
  let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (beltMap D) q
  refine ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).1 hi⟩
  simp

/-- The dual knot is the middle of the handle. -/
theorem image_beltMap_zero : beltMap D '' ({0} ×ˢ univ) = range (D.knot 0) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, v⟩, ⟨rfl, -⟩, rfl⟩
    obtain ⟨t, ht⟩ := exists_planeIso_eq_exp v
    refine ⟨t, ?_⟩
    rw [beltMap, ht, map_zero, zero_mul, map_zero, attach_exp, map_zero, D.tube.core]
  · rintro _ ⟨t, rfl⟩
    have hu : planeIso.symm (Complex.exp (t * Complex.I)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Complex.norm_exp_ofReal_mul_I]
    refine ⟨(0, ⟨_, hu⟩), ⟨rfl, mem_univ _⟩, ?_⟩
    rw [beltMap, LinearIsometryEquiv.apply_symm_apply, map_zero, zero_mul, map_zero, attach_exp,
      map_zero, D.tube.core]

variable (hT : T.PreservesOrientation X.orientation)

/-- On the punctured handle the identification is the framed sphere, and the outgoing end is the
handle. -/
theorem beltMap_spec (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hw : (w : EuclideanSpace ℝ (Fin 2)) = θ • (v : EuclideanSpace ℝ (Fin 2))) :
    D.toBase (beltMap D (θ • (u : EuclideanSpace ℝ (Fin 2)), v)) =
        (traceSphere T hT).toFun (u, w) ∧
      traceOut T D (beltMap D (θ • (u : EuclideanSpace ℝ (Fin 2)), v)) =
        traceHandlePair T (θ • (u : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨φ, hφ⟩ := exists_planeIso_eq_exp u
  obtain ⟨t, ht⟩ := exists_planeIso_eq_exp v
  have hbelt : beltMap D (θ • (u : EuclideanSpace ℝ (Fin 2)), v) =
      D.tube 0 (t, (θ : ℂ) * (Complex.exp (φ * Complex.I) * Complex.exp (t * Complex.I))) := by
    rw [beltMap, map_smul, hφ, ht, attach_exp, Complex.conj_conj, Complex.real_smul, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hbelt, toBase_belt D hθ]
    show _ = attach T (planeIso (u : EuclideanSpace ℝ (Fin 2)), planeIso _)
    rw [hw, map_smul, hφ, ht, attach_exp, Complex.real_smul, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  · have hp : D.tube 0 (t, (θ : ℂ) * (Complex.exp (φ * Complex.I) * Complex.exp (t * Complex.I))) =
        D.tube 0 (dualPolarMap (t, (⟨Real.log θ, φ + t⟩ : ℂ))) := by
      rw [dualPolarMap, exp_mk_log hθ, ← Complex.exp_add, ← add_mul, Complex.ofReal_add]
    rw [hbelt, hp, traceOut_dualPolarMap, traceHandlePair]
    refine congrArg (traceHandle T) ?_
    show (min (Real.exp (Real.log θ)) 1 • _, max (Real.exp (Real.log θ)) 1 • _) = _
    rw [Real.exp_log hθ, min_eq_left hθ1, max_eq_right hθ1, one_smul, map_smul, hφ, ht,
      add_sub_cancel_right]

/-- The dual knot is the belt sphere of the framed sphere of the tube. -/
theorem isBeltSphere_dualKnot :
    (traceSphere T hT).IsBeltSphere D.toBase (range (D.knot 0)) :=
  ⟨beltMap D, (injective_beltMap D).injOn,
    fun q _ => (contMDiffAt_beltMap D q).1.contMDiffWithinAt,
    fun q _ => (contMDiffAt_beltMap D q).2, (image_beltMap_zero D).symm,
    fun u v w _ hθ hw => (beltMap_spec D hT u v w hθ.1 hθ.2 hw).1⟩

/-- The bordism of a dual tube is the trace of the framed sphere of the tube. -/
theorem isTraceWith_traceBordism :
    (traceSphere T hT).IsTraceWith X'.orientation (traceBordism T D).orientation
      (Sum.elim (traceBordism T D).inEnd (traceBordism T D).outEnd) (traceCylinder T)
      (traceHandlePair T) := by
  refine ⟨isClosedEmbedding_traceCylinder T, continuousOn_traceHandlePair T,
    injOn_traceHandlePair T, ?_, fun p => ?_, fun z q hq hz => ?_, fun z hz => ?_,
    fun q hq hc => contMDiffWithinAt_traceHandlePair T hq hc, fun x => ?_,
    (traceBordism T D).contMDiff_sumElim_ends, (traceBordism T D).isBoundary_sumElim_ends,
    by simp, D.toBase, range (D.knot 0), isBeltSphere_dualKnot D hT, ?_, D.toBase.injective.injOn,
    fun y hy => D.preservesAt_toBase y hy, ?_, fun y _ hy => ?_, fun y hy p hp => ?_⟩
  · refine eq_univ_of_forall fun w => ?_
    rcases (range_traceCylinder_union T).symm ▸ mem_univ w with hw | ⟨q, hq, rfl⟩
    · exact Or.inl hw
    · refine Or.inr ⟨(planeIso.symm q.1, planeIso.symm q.2), ⟨?_, ?_⟩, ?_⟩
      · simpa using hq.1
      · simpa using hq.2
      · rw [traceHandlePair, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
  · exact traceHandle_eq_traceCylinder T (norm_planeIso_sphere p.1)
  · have h := norm_fst_eq_one_of_traceCylinder_eq T (norm_planeIso_le hq).1 (norm_planeIso_le hq).2
      hz
    rwa [LinearIsometryEquiv.norm_map] at h
  · refine contMDiffAt_traceCylinder T fun h => hz ⟨Subtype.ext h.1, ?_⟩
    have hu : planeIso.symm (handleCoord T z.1).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_handleCoord_fst T h.2.1]
    have hv : planeIso.symm (handleCoord T z.1).2 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, h.2.2]
    refine ⟨(⟨_, hu⟩, ⟨_, hv⟩), (LinearIsometryEquiv.norm_map _ _).trans h.2.2, ?_⟩
    show attach T (planeIso (planeIso.symm _), planeIso (planeIso.symm _)) = _
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    have h1 := attach_smul_handleCoord T h.2.1 one_pos
    rwa [one_smul] at h1
  · exact traceBordism_inEnd T D x
  · exact fun y hy => (D.contMDiffAt_toBase y hy).contMDiffWithinAt
  · rw [core_traceSphere]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fun h => hy ((D.toBase_mem_core_iff y).1 h)
    · intro hx
      exact ⟨D.toBase.symm x, fun h => hx (by
        have h' := (D.toBase_mem_core_iff _).2 h
        rwa [Equiv.apply_symm_apply] at h'), D.toBase.apply_symm_apply x⟩
  · rw [range_traceSphere, D.toBase_mem_closedTube_iff] at hy
    exact (traceBordism_outEnd T D y).trans (traceOut_of_notMem_closedTube T D hy)
  · obtain ⟨u, w⟩ := p
    have hw0 : (w : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => hy <| by
      rw [← D.toBase_mem_core_iff, ← hp, ← core_traceSphere T hT]
      exact ⟨u, congrArg (fun w => (traceSphere T hT).toFun (u, w)) (Subtype.ext h.symm)⟩
    set θ := ‖(w : EuclideanSpace ℝ (Fin 2))‖ with hθ
    have hθ0 : 0 < θ := norm_pos_iff.2 hw0
    have hv : θ⁻¹ • (w : EuclideanSpace ℝ (Fin 2)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hθ0.le,
        inv_mul_cancel₀ hθ0.ne']
    obtain ⟨h1, h2⟩ := beltMap_spec D hT u ⟨_, hv⟩ w hθ0 (mem_closedBall_zero_iff.1 w.2)
      (by rw [smul_inv_smul₀ hθ0.ne'])
    rw [hp] at h1
    rw [D.toBase.injective h1] at h2
    exact (traceBordism_outEnd T D y).trans h2

end FloerAnalysis

end
