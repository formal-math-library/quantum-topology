/-
Readings on the moduli space of trajectories of index two.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.InstantonFloer.Closed.Proofs.Gluing.ReadingForm
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectorySwitch
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FreeLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PlaneSign
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay

/-!
# Readings on the moduli space of trajectories of index two

Along a trajectory a kernel vector which is at some time a multiple of the velocity and a
covariant derivative has there a stationary quotient by the velocity.  So a kernel vector which
is no multiple of the velocity is read at some time by a form orthogonal to the orbit and to the
velocity.  Two positive tangents differ by a multiple of the velocity and a positive factor, so
one such form reads all of them, and rescaled curves with these readings are as the square of
the differential asks.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_velocityCoeff`: the stationary quotient.
* `FarTopology.InstantonClosed.exists_normalForm_pos`: the form at one kernel vector.
* `FarTopology.InstantonClosed.exists_eq_smul_add_smul_of_planeDet`: two positive vectors.
* `FarTopology.InstantonClosed.exists_eq_smul_add_smul_of_isPositiveTangent`: two positive
  tangents.
* `FarTopology.InstantonClosed.exists_readingForm_trajectory`: the form at each point.
* `FarTopology.InstantonClosed.exists_trajectoryReading`: curves and readings.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Borders

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- **Two positive vectors.**  On the kernel of a framing by two equations, two vectors which
after `v` have positive determinants differ by a multiple of `v` and a positive factor. -/
theorem exists_eq_smul_add_smul_of_planeDet (hD : IsLinearMap ℝ fun u : U0 => D u)
    {b : Border U T} (hm : b.m = 0) (hn : b.n = 2) (hb : b.IsFraming D U0 T0 Q0) {v k k' : U}
    (hv : v ∈ U0) (hk : k ∈ U0) (hk' : k' ∈ U0) (hDv : D v = 0) (hDk : D k = 0)
    (hDk' : D k' = 0) (hpos : 0 < planeDet b hn v k) (hpos' : 0 < planeDet b hn v k') :
    ∃ r s : ℝ, 0 < s ∧ k' = r • v + s • k := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  change m = 0 at hm
  change n = 2 at hn
  subst hm hn
  simp only [planeDet, Border.Q, Fin.cast_eq_self] at hpos hpos'
  set Δ := Q v 0 * Q k 1 - Q v 1 * Q k 0 with hΔ
  set r := (Q k' 0 * Q k 1 - Q k' 1 * Q k 0) / Δ
  set s := (Q v 0 * Q k' 1 - Q v 1 * Q k' 0) / Δ
  refine ⟨r, s, div_pos hpos' hpos, ?_⟩
  have hr := U0.smul_mem r hv
  have hs := U0.smul_mem s hk
  have hDs : D (r • v + s • k) = 0 := by
    have h := hD.map_add (r • ⟨v, hv⟩) (s • ⟨k, hk⟩)
    rw [hD.map_smul, hD.map_smul] at h
    simpa [hDv, hDk] using h
  have hQs : Q (r • v + s • k) = Q k' := by
    have ha : Q _ = _ := hb.2.2.1 _ hr _ hs
    have hs0 : Q _ = _ := hb.2.2.2.1 r _ hv
    have hs1 : Q _ = _ := hb.2.2.2.1 s _ hk
    simp only [Border.Q] at ha hs0 hs1
    rw [ha, hs0, hs1]
    funext i
    fin_cases i <;> simp [r, s] <;> field_simp <;> rw [hΔ] <;> ring
  exact (Prod.mk.inj ((hb.2.2.2.2 0 T0.zero_mem (Q k')).unique
    (y₁ := (k', 0)) (y₂ := (r • v + s • k, 0))
    ⟨hk', by simp [Border.extend, Border.Q, Border.ψ, hDk']⟩
    ⟨U0.add_mem hr hs, by simp [Border.extend, Border.Q, Border.ψ, hDs, hQs]⟩)).1

/-- Vectors on which two equations have a determinant other than zero are independent. -/
theorem linearIndependent_of_planeDet_ne_zero {b : Border U T} {hn : b.n = 2}
    (hb : b.IsFraming D U0 T0 Q0) {v k : U} (hv : v ∈ U0) (hk : k ∈ U0)
    (h : planeDet b hn v k ≠ 0) : LinearIndependent ℝ ![v, k] := by
  refine LinearIndependent.pair_iff.2 fun r s h0 => ?_
  have he : r • b.Q v + s • b.Q k = 0 := by
    rw [← hb.2.2.2.1 r v hv, ← hb.2.2.2.1 s k hk,
      ← hb.2.2.1 _ (U0.smul_mem r hv) _ (U0.smul_mem s hk), h0]
    exact hb.Q_zero U0.zero_mem
  have h1 := congrFun he (Fin.cast hn.symm 0)
  have h2 := congrFun he (Fin.cast hn.symm 1)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
  simp only [planeDet] at h
  constructor <;> apply mul_right_cancel₀ h <;> rw [zero_mul]
  · linear_combination b.Q k (Fin.cast hn.symm 1) * h1 - b.Q k (Fin.cast hn.symm 0) * h2
  · linear_combination b.Q v (Fin.cast hn.symm 0) * h2 - b.Q v (Fin.cast hn.symm 1) * h1

end Borders

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {α β : Form M} {A : ℝ → Form M} {k : PairPath M}

/-- **A kernel vector which is a multiple of the velocity up to a covariant derivative has a
stationary quotient by the velocity.** -/
theorem hasDerivAt_velocityCoeff (h : InstantonFloer.Closed.IsFlowLine P π α β A)
    (hk : k ∈ sections e) (hL : linearizedOperator P π A k = 0) {t c : ℝ}
    (hv : formVelocity A t ≠ 0) {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ x, (ξ x).re = 0) (hkt : (k t).2 = c • formVelocity A t + covDeriv e (A t) ξ) :
    HasDerivAt (fun s => l2Inner e (k s).2 (formVelocity A s) /
      l2Inner e (formVelocity A s) (formVelocity A s)) 0 t := by
  have hA := isSmoothPath_of_isFlowLine h
  set v := formVelocity A
  set w := formVelocity v t
  have hvs : IsSmoothPath v := isSmoothPath_formVelocity hA
  have hvc : ∀ s, IsConnection (v s) := fun s => isConnection_formVelocity hA h.1 s
  have hk2 : IsSmoothPath fun s => (k s).2 := hk.2.1
  have hvec : v t = vectorField P π (A t) := formVelocity_of_isFlowLine h t
  have hsk : IsSmoothPair (k t) := ⟨contMDiff_slice (F := fun s x => (k s).1 x) hk.1 t,
    fun x => (hk.2.2.1 t x).1, fun a =>
      ⟨contMDiff_slice (F := fun s x => (k s).2 a x) (hk.2.1 a) t, fun x => (hk.2.2.1 t x).2 a⟩⟩
  have hξc : IsConnection (covDeriv e (A t) ξ) := by
    have h1 := hsk.2.2.sub ((hvc t).smul c)
    rwa [hkt, add_sub_cancel_left] at h1
  have hsv : IsSmoothPair ((0 : M → ℍ[ℝ]), v t) := isSmoothPair_zero_form (hvc t)
  have hHv : hessian P π (A t) (0, v t) = (0, w) := hessian_velocity hA h.1
    (Eventually.of_forall fun s => formVelocity_of_isFlowLine h s)
  have hHk : (hessian P π (A t) (k t)).2 = formVelocity (fun s => (k s).2) t := by
    funext a x
    exact (sub_eq_zero.1 (congrFun (congrFun (congrArg Prod.snd (congrFun hL t)) a) x)).symm
  have hsym : l2Inner e (formVelocity (fun s => (k s).2) t) (v t) = l2Inner e (k t).2 w := by
    have h1 := integral_pairInner_hessian_comm P π (h.1 t) hsk hsv
    rw [hHv] at h1
    simpa [pairInner, l2Inner, ← hHk] using h1
  have horth : l2Inner e (covDeriv e (A t) ξ) (v t) = 0 :=
    l2Inner_covDeriv_eq_zero e (h.1 t) (hvc t)
      (by rw [hvec]; exact covAdjoint_vectorField P π (h.1 t)) hξ
  have horth' : l2Inner e (covDeriv e (A t) ξ) w = 0 := by
    have h1 := integral_pairInner_hessian_comm P π (h.1 t)
      (isSmoothPair_zero_form hξc) hsv
    rw [hHv] at h1
    have hz : ∀ x, ∑ a, ⟪(hessian P π (A t) (0, covDeriv e (A t) ξ)).2 a x, v t a x⟫ = 0 :=
      fun x => Finset.sum_eq_zero fun a _ => by
        have hc : covDeriv e (A t) 0 a x = 0 := by
          simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
            Ring.lie_def]
          exact add_zero _
        change ⟪covDeriv e (A t) 0 a x + starCovCurl e (A t) (covDeriv e (A t) ξ) a x +
          P.gradientDeriv π (A t) (covDeriv e (A t) ξ) a x, v t a x⟫ = 0
        rw [hc, zero_add, starCovCurl_add_gradientDeriv_covDeriv P π (h.1 t) hξ hre, hvec]
        simp [Quaternion.inner_def, Ring.lie_def]
        ring
    simpa [pairInner, l2Inner, hz] using h1.symm
  have hcont : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (b a) :=
    fun hb a => (hb a).1.continuous
  have hne : l2Inner e (v t) (v t) ≠ 0 := fun h0 =>
    hv (eq_zero_of_l2Inner_self_eq_zero (hcont (hvc t)) h0)
  have hcombo : ∀ u : Form M, IsConnection u →
      l2Inner e (k t).2 u =
        c * l2Inner e (v t) u + l2Inner e (covDeriv e (A t) ξ) u := fun u hu => by
    have h1 := l2Inner_add_smul_left e (hcont (hvc t))
      (hcont hξc) (hcont hu) c 1
    rw [one_smul, one_mul] at h1
    rw [hkt, h1]
  have hwc : IsConnection w := isConnection_formVelocity hvs hvc t
  refine ((hasDerivAt_l2Inner e hk2 hvs t).fun_div (hasDerivAt_l2Inner e hvs hvs t)
    hne).congr_deriv ?_
  rw [hsym, l2Inner_comm e w (v t), hcombo _ (hvc t), hcombo _ hwc, horth, horth']
  field_simp
  ring

variable [ConnectedSpace M]

/-- **A kernel vector which is no multiple of the velocity is read** at some time by a form
orthogonal to the orbit and to the velocity there. -/
theorem exists_normalForm_pos (h : InstantonFloer.Closed.IsFlowLine P π α β A)
    (hα : IsConnection α) (hβ : IsConnection β) (hirr : IsIrreducible e α) (hk : k ∈ sections e)
    (hL : linearizedOperator P π A k = 0) (hv : velocity A ≠ 0)
    (hne : ∀ c : ℝ, k ≠ c • velocity A) :
    ∃ (t : ℝ) (b : Form M), IsConnection b ∧ (∀ ψ : M → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner e (covDeriv e (A t) ψ) b = 0) ∧
      l2Inner e (vectorField P π (A t)) b = 0 ∧ 0 < l2Inner e (k t).2 b := by
  have hA := isSmoothPath_of_isFlowLine h
  set v := formVelocity A
  have hvc : ∀ s, IsConnection (v s) := fun s => isConnection_formVelocity hA h.1 s
  have hvec : ∀ s, v s = vectorField P π (A s) := formVelocity_of_isFlowLine h
  have hv0 : ∀ s, v s ≠ 0 := fun s h0 => hv <| by
    have hconst : ∀ r, formVelocity (fun _ : ℝ => A s) r = vectorField P π (A s) := fun r => by
      rw [← hvec s, h0]
      funext a x
      exact deriv_const _ _
    have hAs : A = fun _ => A s := eq_of_flow_of_eq hA h.1 hvec
      (fun a => (h.1 s a).1.comp contMDiff_snd) (fun _ => h.1 s) hconst (c := s) rfl
    funext r
    refine Prod.ext rfl (funext fun a => funext fun x => ?_)
    change deriv (fun q => A q a x) r = 0
    rw [hAs]
    exact deriv_const _ _
  have hcont : ∀ {b : Form M}, IsConnection b → ∀ a, Continuous (b a) :=
    fun hb a => (hb a).1.continuous
  have hkc : ∀ s, IsConnection (k s).2 := fun s a =>
    ⟨contMDiff_slice (F := fun r x => (k r).2 a x) (hk.2.1 a) s, fun x => (hk.2.2.1 s x).2 a⟩
  set q : ℝ → ℝ := fun s => l2Inner e (k s).2 (v s) / l2Inner e (v s) (v s)
  obtain ⟨t, ht⟩ : ∃ t, ¬∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧
      (∀ x, (ξ x).re = 0) ∧ (k t).2 - q t • v t = covDeriv e (A t) ξ := by
    by_contra hall
    push Not at hall
    have hd : ∀ s, HasDerivAt q 0 s := fun s => by
      obtain ⟨ξ, hξ, hre, heq⟩ := hall s
      exact hasDerivAt_velocityCoeff h hk hL (hv0 s) hξ hre (c := q s)
        (by rw [← heq, add_sub_cancel])
    have hq : ∀ s, q s = q 0 := fun s => is_const_of_deriv_eq_zero
      (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0
    have hmem : velocity A ∈ sectionsSubmodule e := by
      rw [← SetLike.mem_coe, coe_sectionsSubmodule]
      exact velocity_mem_sections h
    set w := k - q 0 • velocity A
    have hws : w ∈ sections e := by
      rw [← coe_sectionsSubmodule, SetLike.mem_coe]
      exact sub_mem (by rw [← SetLike.mem_coe, coe_sectionsSubmodule]; exact hk)
        ((sectionsSubmodule e).smul_mem _ hmem)
    obtain ⟨H, hf, hc⟩ := exists_constantData P π
    have hlin : linearizedOperator P π A w = 0 := by
      have hlm := isLinearMap_linearizedOperator (P := P) (π := π) h.1
        (sectionsSubmodule_le_smoothPaths (e := e))
      have h1 := (hlm.mk' _).map_sub
        ⟨k, by rw [← SetLike.mem_coe, coe_sectionsSubmodule]; exact hk⟩
        (q 0 • ⟨velocity A, hmem⟩)
      rw [map_smul] at h1
      simpa [hL, linearizedOperator_velocity h] using h1
    obtain ⟨t, b, hb, horth, hpos⟩ := exists_readingForm
      ((isFlowLine_constantData_iff hf hc α β A).2 h) hα hβ hirr hws
      (by rw [linearizedOperator_constantData hf hc, hlin]) (sub_ne_zero.2 (hne _))
    obtain ⟨ξ, hξ, -, heq⟩ := hall t
    rw [hf] at horth
    refine hpos.ne' ?_
    rw [show (w t).2 = covDeriv e (A t) ξ from (by rw [← heq, hq t]; rfl)]
    exact horth ξ hξ
  obtain ⟨b, hb, hco, hpos⟩ := exists_coclosed_pos e (h.1 t)
    ((hkc t).sub ((hvc t).smul _)) ht
  set r := l2Inner e b (v t) / l2Inner e (v t) (v t) with hr
  have hvv : l2Inner e (v t) (v t) ≠ 0 := fun h0 =>
    hv0 t (eq_zero_of_l2Inner_self_eq_zero (hcont (hvc t)) h0)
  have hpair : ∀ u : Form M, IsConnection u →
      l2Inner e u (b - r • v t) = l2Inner e u b - r * l2Inner e u (v t) := fun u hu => by
    have h1 := l2Inner_add_smul_left e (hcont hb) (hcont (hvc t)) (hcont hu) 1 (-r)
    rw [l2Inner_comm e u, show b - r • v t = (1 : ℝ) • b + (-r) • v t by module, h1,
      l2Inner_comm e b, l2Inner_comm e (v t)]
    ring
  refine ⟨t, b - r • v t, hb.sub ((hvc t).smul _), fun ψ hψ => ?_, ?_, ?_⟩
  · have hψv := l2Inner_covDeriv_eq_zero e (h.1 t) (hvc t)
      (by rw [hvec]; exact covAdjoint_vectorField P π (h.1 t)) hψ
    have h1 := l2Inner_add_smul_left e (hcont hb) (hcont (hvc t))
      (fun a => (contMDiff_covDeriv e (h.1 t) hψ a).continuous) 1 (-r)
    rw [l2Inner_comm, show b - r • v t = (1 : ℝ) • b + (-r) • v t by module, h1,
      l2Inner_comm e b, l2Inner_comm e (v t), l2Inner_covDeriv_eq_zero e (h.1 t) hb hco hψ, hψv]
    ring
  · rw [← hvec, hpair _ (hvc t), l2Inner_comm e (v t) b, hr, div_mul_cancel₀ _ hvv, sub_self]
  · refine hpos.trans_eq ?_
    have h1 := l2Inner_add_smul_left e (hcont (hkc t)) (hcont (hvc t)) (hcont hb) 1 (-q t)
    rw [hpair _ (hkc t), show (k t).2 - q t • v t = (1 : ℝ) • (k t).2 + (-q t) • v t by module,
      h1, l2Inner_comm e (v t) b, hr]
    simp only [q]
    field_simp
    ring

variable {d : OrientationData P π} {η : ℝ} {a c : IrreducibleCriticalClass P π}

omit [ConnectedSpace M] in
/-- **Two positive tangents at a point** differ by a multiple of the velocity and a positive
factor. -/
theorem exists_eq_smul_add_smul_of_isPositiveTangent (hS : HasSwitchTheory P π)
    {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} {k k' : PairPath M} (hk : IsPositiveTangent d a c F k)
    (hk' : IsPositiveTangent d a c F k') :
    ∃ r s : ℝ, 0 < s ∧ k' = r • velocity (pathForm F) + s • k := by
  obtain ⟨B, g, hg, hB, hFB, hks, hkL, b, hbn, hbm, hbf, hbs, hbd⟩ := hk
  obtain ⟨B', g', hg', hB', hFB', hks', hkL', b', hbn', hbm', hbf', hbs', hbd'⟩ := hk'
  have hxB : pathForm F = B := funext fun t => funext fun i => funext fun y => hFB t y i
  obtain rfl : B' = B := by
    rw [← hxB]
    exact funext fun t => funext fun i => funext fun y => (hFB' t y i).symm
  rw [hxB]
  set L := fun t => hessian P π (B' t)
  have hends : IsEndFraming P π (d.rep a) (d.framing a) ∧
      IsEndFraming P π (gaugeTransform e g (d.rep c))
        ((d.framing c).transport (gaugeConj g) (gaugeConj g⁻¹)) := by
    rw [← pointFraming_rep d a, ← pointFraming_rep_gauge d c hg]
    exact ⟨isEndFraming_pointFraming d (mem_criticalSet_rep d a) (isIrreducible_rep d a),
      isEndFraming_pointFraming d
        (gaugeTransform_mem_criticalSet P π hg (mem_criticalSet_rep d c))
        (isIrreducible_gaugeTransform (isIrreducible_rep d c) hg)⟩
  have hsw : IsSwitchable e L (d.framing a)
      ((d.framing c).transport (gaugeConj g) (gaugeConj g⁻¹)) :=
    hS.switchable _ _ B' _ _ hends.1 hends.2 (isEndPath_of_isFlowLine hB)
  have hsec : ∀ {u : PairPath M}, u ∈ sections e → u ∈ orientationSubmodule e := fun hu => by
    refine sectionsSubmodule_le_orientationSubmodule ?_
    rwa [← SetLike.mem_coe, coe_sectionsSubmodule]
  have hker : ∀ {u : PairPath M}, linearizedOperator P π B' u = 0 →
      pathOperator L (fun _ => 0) u = 0 := fun hu => by
    rw [pathOperator_hessian_zero]; exact hu
  have hend : gaugeTransform e g' (d.rep c) = gaugeTransform e g (d.rep c) :=
    funext fun i => funext fun y => tendsto_nhds_unique
      (tendsto_ends_of_isFlowLine hB' i y).2 (tendsto_ends_of_isFlowLine hB i y).2
  rw [← pointFraming_rep_gauge d c hg', hend, pointFraming_rep_gauge d c hg] at hbs'
  have hpos' : 0 < planeDet b hbn (velocity B') k' := by
    have hiff := (hsw.isPositivePlane_iff hbf hbm hbn hbs (hsec (velocity_mem_sections hB))
      (hsec hks') (hker (linearizedOperator_velocity hB)) (hker hkL')
      (linearIndependent_of_planeDet_ne_zero (hn := hbn') hbf'.2
        (hsec (velocity_mem_sections hB)) (hsec hks') hbd'.ne')).1
      ⟨b', hbn', hbm', hbf', hbs', hbd'⟩
    simpa using hiff
  exact exists_eq_smul_add_smul_of_planeDet hsw.linear hbm hbn hbf.2
    (hsec (velocity_mem_sections hB)) (hsec hks) (hsec hks')
    (hker (linearizedOperator_velocity hB)) (hker hkL) (hker hkL') hbd hpos'

/-- **The forms to read the space of trajectories of index two with**: at each point a time and a
form orthogonal to the orbit and to the velocity that is positive on the positive tangents. -/
theorem exists_readingForm_trajectory (hS : HasSwitchTheory P π)
    (x : trajectoryModuli d η a c) :
    ∃ (t : ℝ) (h : Form M), IsConnection h ∧
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (covDeriv e (pathForm x.1 t) ψ) h = 0) ∧
      l2Inner e (vectorField P π (pathForm x.1 t)) h = 0 ∧
      ∀ k, IsPositiveTangent d a c x.1 k → 0 < l2Inner e (k t).2 h := by
  by_cases hex : ∃ k, IsPositiveTangent d a c x.1 k
  swap
  · exact ⟨0, 0, fun _ => ⟨contMDiff_const, fun _ => rfl⟩, fun _ _ => by simp [l2Inner],
      by simp [l2Inner], fun k hk => absurd ⟨k, hk⟩ hex⟩
  obtain ⟨k, hk⟩ := hex
  have hk₀ := hk
  obtain ⟨B, g, hg, hB, hFB, hks, hkL, b, hbn, hbm, hbf, hbs, hbd⟩ := hk₀
  have hxB : pathForm x.1 = B := funext fun t => funext fun i => funext fun y => hFB t y i
  rw [hxB]
  have hsec : ∀ {u : PairPath M}, u ∈ sections e → u ∈ orientationSubmodule e := fun hu => by
    refine sectionsSubmodule_le_orientationSubmodule ?_
    rwa [← SetLike.mem_coe, coe_sectionsSubmodule]
  have hvv : velocity B ≠ 0 := fun h0 => by
    have h1 : b.Q (velocity B) = 0 := by
      rw [h0]; exact hbf.2.Q_zero (Submodule.zero_mem _)
    simp [h1] at hbd
  have hne : ∀ r : ℝ, k ≠ r • velocity B := fun r h0 => by
    rw [h0, hbf.2.2.2.2.1 r _ (hsec (velocity_mem_sections hB))] at hbd
    simp at hbd
    linarith
  obtain ⟨t, h, hh, horth, hhv, hpos⟩ := exists_normalForm_pos hB (isConnection_rep d a)
    (isConnection_gaugeTransform e hg (isConnection_rep d c)) (isIrreducible_rep d a) hks hkL
    hvv hne
  refine ⟨t, h, hh, horth, hhv, fun k' hk' => ?_⟩
  obtain ⟨r, s, hs, rfl⟩ := exists_eq_smul_add_smul_of_isPositiveTangent hS hk hk'
  have hkc : ∀ a, Continuous ((k t).2 a) := fun a =>
    (contMDiff_slice (F := fun r x => (k r).2 a x) (hks.2.1 a) t).continuous
  have hvel : (velocity B t).2 = vectorField P π (B t) := formVelocity_of_isFlowLine hB t
  rw [hxB]
  change 0 < l2Inner e (r • (velocity B t).2 + s • (k t).2) h
  rw [hvel, l2Inner_add_smul_left e
    (fun a => (isConnection_vectorField P π (hB.1 t) a).1.continuous) hkc
    (fun a => (hh a).1.continuous), hhv, mul_zero, zero_add]
  exact mul_pos hs hpos

/-- **The readings of the space of trajectories of index two.**  For curves in it whose tangents
are positive, with the products with forms orthogonal to the orbits and to the velocities as
derivatives, rescaled curves and readings satisfy the curve clauses of
`differential_comp_differential_of_curves`, and every half-line along which a function grows
reads with the sign of the derivative of that function along the curves. -/
theorem exists_trajectoryReading (hS : HasSwitchTheory P π)
    (G : trajectoryModuli d η a c → ℝ → trajectoryModuli d η a c)
    (hc : ∀ x, ContinuousOn (G x) (Icc (-1) 1)) (hi : ∀ x, InjOn (G x) (Icc (-1) 1))
    (h0 : ∀ x, G x 0 = x) (hn : ∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x)
    (hcurve : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ k, IsPositiveTangent d a c (G x r).1 k ∧
      ∀ (t : ℝ) (h : Form M), IsConnection h →
        (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (covDeriv e (pathForm (G x r).1 t) ψ) h = 0) →
        l2Inner e (vectorField P π (pathForm (G x r).1 t)) h = 0 →
        HasDerivAt (fun s => l2Inner e (pathForm (G x s).1 t) h) (l2Inner e (k t).2 h) r) :
    ∃ (G' : trajectoryModuli d η a c → ℝ → trajectoryModuli d η a c)
      (g : trajectoryModuli d η a c → trajectoryModuli d η a c → ℝ),
      (∀ x, ContinuousOn (G' x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G' x) (Icc (-1) 1)) ∧
      (∀ x, G' x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G' x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G' x u) ↔ 0 < u) ∧ (g x (G' x u) < 0 ↔ u < 0)) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G' x r) (G' x (r + h))) ∧
      ∀ (E : ℝ → trajectoryModuli d η a c) (T₀ : ℝ) (ℓ : ℝ → trajectoryModuli d η a c → ℝ)
        (σ : ℤ),
        ContinuousOn E (Ici T₀) → (∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, ℓ T (E T) < ℓ T (E T')) →
        (∀ᶠ T in atTop, ∃ q, HasDerivAt (fun s => ℓ T (G (E T) s)) q 0 ∧
          (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) →
        ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
          σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0 := by
  choose τ h hh horth hvel hpos using
    fun x : trajectoryModuli d η a c => exists_readingForm_trajectory hS x
  set g : trajectoryModuli d η a c → trajectoryModuli d η a c → ℝ := fun x y =>
    l2Inner e (pathForm y.1 (τ x)) (h x) - l2Inner e (pathForm x.1 (τ x)) (h x)
  have hg : ∀ x, g x x = 0 := fun x => sub_self _
  have hd : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ q > 0, HasDerivAt (fun s => g (G x r) (G x s)) q r :=
    fun x => (hcurve x).mono fun r ⟨k, hk, hkd⟩ =>
      ⟨_, hpos (G x r) k hk,
        (hkd (τ (G x r)) _ (hh _) (horth _) (hvel _)).sub_const _⟩
  obtain ⟨G', h1, h2, h3, h4, h5, h6⟩ := exists_readingCurves hg hc hi h0 hn hd
  refine ⟨G', g, h1, h2, h3, h4, h5, h6, fun E T₀ ℓ σ hE hdir hℓ =>
    eventually_reading_of_curve hg h0 hn (fun x => ?_) hE ℓ σ hdir hℓ⟩
  obtain ⟨q, hq, hq'⟩ := (hd x).self_of_nhds
  rw [h0] at hq'
  exact ⟨q, hq, hq'⟩

end FarTopology.InstantonClosed

end
