/-
The curves with a hole are a pinching.
-/
import Canon.Lemmas.BareCurves.Neck.HoleParts
import Canon.Lemmas.BareCurves.Neck.PolarSections

/-!
# The curves with a hole are a pinching

## Main results

* `BareCurves.Hole.Turns.exists_pinching`: the curves with a hole are a pinching; the jump of the
  section with the image `pole` is read off from a solution with a pole at the node.
-/

open ComplexConjugate Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {e : ℂ → Fin 3 → ℂ} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {u : BareMap (range i)} {B : Hole J' i t₀ u}

/-- The linearised equation of the opposite field. -/
theorem linearisedEquation_neg {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (J : EndoField E X) (u : S → X) (w : S → E) (p : S) :
    linearisedEquation J u (-w) p = -linearisedEquation J u w p := by
  have h1 : alongDeriv u (-w) p = -alongDeriv u w p := by
    have h2 : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) ((-w) q)) =
        -fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q) :=
      funext fun q => map_neg _ _
    rw [alongDeriv, h2]
    exact mfderiv_neg
  rw [linearisedEquation, h1, linearisedEquation, Pi.neg_apply, map_neg]
  ext a
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, map_neg]
  abel

/-- **The curves with a hole are a pinching**; the jump of the section with the image `pole` is read
off from a solution with a pole at the node. -/
theorem Hole.Turns.exists_pinching (T : B.Turns N W)
    (hJ : IsSmoothFamily J' t₀) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hN : IsHoleModel N W e) (hW : SplitsHole W) :
    ∃ P : Pinching (fun e => J' (B.time (e ^ 2))) i u.toFun T.limit fun e => B.curve (e ^ 2),
      P.turn = T.turn ∧ ∀ n h, B.IsPolar n h → ∃ z ∈ normalSections u.toFun i T.limit,
        (∀ p, normalOperator (J' t₀) u.toFun T.limit 0 z p = P.pole p) ∧
          P.jump z = -(h 0 2).im := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hu.finrank_eq]; norm_num)
  have := u.borderedRiemannSurface.toT2Space
  set ρ := T.size / 2
  have hρ0 : 0 < ρ := half_pos T.size_pos
  have hρT : ρ < T.size := half_lt_self T.size_pos
  have hρB : ρ < B.radius := hρT.trans T.size_lt
  have hbord := B.eventually_isBorderedCurve hJ hu hr hB
  have hp0 : B.path (0 ^ 2) = u.toFun := by rw [zero_pow two_ne_zero, B.path_zero]
  have hJ0 : J' (B.time (0 ^ 2)) = J' t₀ := by rw [zero_pow two_ne_zero, B.time_zero]
  have hopen {s : ℝ} (hs : s ≤ B.radius) : IsOpen (B.disc '' ball 0 s) :=
    B.isOpen_image_disc isOpen_ball (ball_subset_ball hs)
  have hclosed {s : ℝ} (hs : s < B.radius) : IsClosed (B.disc '' closedBall 0 s) :=
    B.isClosed_image_disc hs
  -- the cutoff
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2)
    (hclosed (s := ρ / 2) (by linarith)) (hopen (s := 5 / 8 * ρ) (by linarith))
    (image_mono (closedBall_subset_ball (by linarith)))
  replace hβ1 (p) (hp : p ∈ B.disc '' closedBall 0 (ρ / 2)) : β =ᶠ[𝓝 p] 1 :=
    eventually_nhdsSet_iff_forall.1 hβ1 p hp
  -- the disc as a flat part
  have hcl : closure (B.disc '' ball 0 ρ) ⊆ B.disc '' closedBall 0 ρ :=
    closure_minimal (image_mono ball_subset_closedBall) (hclosed hρB)
  have hclT : closure (B.disc '' ball 0 ρ) ⊆ B.disc '' ball 0 T.size :=
    hcl.trans (image_mono (closedBall_subset_ball hρT))
  have hflat := T.isFlatPart.mono (image_mono (ball_subset_ball hρT.le)) (hopen hρB.le)
  obtain ⟨L, hL, hL'⟩ := T.isFlatPart.exists_forms hclT
  -- the common part
  obtain ⟨ψ, hψ⟩ := B.exists_inverse (δ := ρ / 4) ⟨by linarith, by linarith⟩
  have hK {x : u.carrier} (hx : x ∈ (B.disc '' ball 0 (ρ / 2))ᶜ) (a : ℂ) (ha : a ∈ ball 0 (ρ / 2)) :
      x ≠ B.disc a := fun h => hx ⟨a, ha, h.symm⟩
  have hmap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ (B.disc '' ball 0 (ρ / 2))ᶜ,
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (B.map (ε ^ 2)) p ∧
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ (ε ^ 2)) (B.map (ε ^ 2) p) ∧
      (∀ᶠ q in 𝓝 p, ψ (ε ^ 2) (B.map (ε ^ 2) q) = q ∧
        (B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) q) = B.path (ε ^ 2) q ∧
        (B.map (ε ^ 2) q ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier ↔
          q ∈ (𝓡∂ 2).boundary u.carrier)) ∧
      ∀ᶠ q in 𝓝 (B.map (ε ^ 2) p), B.map (ε ^ 2) (ψ (ε ^ 2) q) = q := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ / 4 by linarith)] with ε hε p hp
    exact hψ _ ⟨pow_pos hε.1 2, pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero⟩ p
      fun h => hp (image_mono (closedBall_subset_ball (by linarith)) h)
  have hturn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ (B.disc '' ball 0 (ρ / 2))ᶜ,
      (∀ v, T.turn ε (B.map (ε ^ 2) p) (T.transport ε p v) = T.transport ε p (T.limit p v)) ∧
        T.term ε (B.map (ε ^ 2) p) = 0 :=
    (T.turn_map (ρ / 2) (half_pos hρ0)).mono fun ε h p hp => h p (hK hp)
  have htrans : IsTransport (fun e => J' (B.time (e ^ 2))) i 0 (fun e => B.path (e ^ 2))
      (B.disc '' ball 0 (ρ / 2))ᶜ T.transport T.transportInv :=
    (T.isTransport (ρ / 2) (half_pos hρ0)).mono fun p hp => hK hp
  have hcommon : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCommonPart (J' t₀) (J' (B.time (ε ^ 2))) i u.toFun
      (B.curve (ε ^ 2)).toFun (B.disc '' ball 0 (ρ / 2))ᶜ (B.map (ε ^ 2)) (ψ (ε ^ 2))
      (T.transport ε) (T.transportInv ε) T.limit (T.turn ε) := by
    have h1 := htrans.eventually_isCommonPart (hopen (by linarith)).isClosed_compl.isCompact
      (by simpa only [hp0] using hu.contMDiff) (hbord.mono fun ε h => h.contMDiff) hmap
      (hturn.mono fun ε h p hp => (h p hp).1)
    simpa only [hp0, hJ0] using h1
  obtain ⟨C, hC⟩ := T.exists_splits hN hW hu hbord ⟨hρ0, hρT⟩ hβ hβs hβ1 hcommon hL'
  -- the forms
  have hβ0 {p : u.carrier} (hp : p ∉ B.disc '' ball 0 (5 / 8 * ρ)) : β =ᶠ[𝓝 p] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hβs h)
  have hform {F : u.carrier → Fin 3 → ℂ}
      (hF : ∀ p ∈ B.disc '' {a | ρ / 2 < ‖a‖ ∧ ‖a‖ < ρ}, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ F p ∧
        ∃ c d : ℂ, F p = c • ![1, Complex.I, 0] + d • ![0, 0, 1]) :
      flatForm (B.chart 0) u.toFun β F ∈
          bundleForms (J' t₀) u.toFun (fun p => -(T.limit p).comp (T.limit p)) ∧
        ∀ p ∉ B.disc '' closedBall 0 (5 / 8 * ρ),
          flatForm (E := E) (B.chart 0) u.toFun β F p = 0 := by
    refine ⟨hflat.flatForm_mem hu hβ fun p => ?_, fun p hp => ?_⟩
    · by_cases hp : p ∈ B.disc '' ball 0 ρ
      · obtain ⟨a, ha, rfl⟩ := hp
        by_cases ha' : ‖a‖ ≤ ρ / 2
        · exact .inl ⟨1, hβ1 _ ⟨a, mem_closedBall_zero_iff.2 ha', rfl⟩⟩
        · exact .inr ⟨⟨a, ha, rfl⟩, hF _ ⟨a, ⟨not_le.1 ha', mem_ball_zero_iff.1 ha⟩, rfl⟩⟩
      · exact .inl ⟨0, hβ0 fun h => hp (image_mono (ball_subset_ball (by linarith)) h)⟩
    · rw [flatForm, gradTerm_eq_zero (hβ0 fun h => hp (image_mono ball_subset_closedBall h)),
        zero_apply, ContinuousLinearMap.comp_zero]
  have hint : (interior (B.disc '' closedBall 0 (5 / 8 * ρ)))ᶜ ⊆ (B.disc '' ball 0 (ρ / 2))ᶜ :=
    compl_subset_compl.2 (interior_maximal (image_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))) (hopen (by linarith)))
  have hcoord {a : ℂ} (ha : ‖a‖ < ρ) : B.coord (B.disc a) = a :=
    B.coord_disc (mem_ball_zero_iff.2 (ha.trans hρB))
  have hpole : flatForm (B.chart 0) u.toFun β (fun q => (B.coord q)⁻¹ • ![1, Complex.I, 0]) ∈
      bundleForms (J' t₀) u.toFun (fun p => -(T.limit p).comp (T.limit p)) ∧
      ∀ p ∉ B.disc '' closedBall 0 (5 / 8 * ρ), flatForm (E := E) (B.chart 0) u.toFun β
        (fun q => (B.coord q)⁻¹ • ![1, Complex.I, 0]) p = 0 := by
    refine hform ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := norm_pos_iff.1 ((half_pos hρ0).trans ha.1)
    refine ⟨T.contMDiffAt_comp_coord hu ⟨a, mem_ball_zero_iff.2 (ha.2.trans hρT), rfl⟩
      (F := fun b => b⁻¹ • ![1, Complex.I, 0]) ?_, (B.coord (B.disc a))⁻¹, 0, by module⟩
    rw [hcoord ha.2]
    exact (contDiffAt_inv ℝ ha0).smul contDiffAt_const
  have hI := T.isBoundaryRotation_limit.1
  refine ⟨{
    path := fun ε => B.path (ε ^ 2)
    map := fun ε => B.map (ε ^ 2)
    inv := fun ε => ψ (ε ^ 2)
    disc := B.disc '' closedBall 0 (5 / 8 * ρ)
    largeDisc := B.disc '' ball 0 ρ
    transport := T.transport
    transportInv := T.transportInv
    turn := T.turn
    term := T.term
    ratio := fun ε => ε⁻¹
    residue := fun ε w => (holeForm (ε ^ 2) ε (B.thinField (ε ^ 2) w ε)).re
    jump := fun z =>
      (chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0)) (z (B.disc 0)) 2).im
    pole := flatForm (B.chart 0) u.toFun β fun q => (B.coord q)⁻¹ • ![1, Complex.I, 0]
    isClosed_disc := hclosed (by linarith)
    disc_subset := (image_mono (closedBall_subset_ball (by linarith))).trans
      (hopen hρB.le).interior_eq.ge
    nonempty_inter := fun p => (B.connectedComponent_inter_nonempty hρB hρ0.le p).mono
      (inter_subset_inter_right _ (compl_subset_compl.2 hcl))
    path_zero := hp0
    contMDiffAt_path := fun p hp => (htrans.eventually_contMDiffAt
      (by simpa only [hp0] using hu.contMDiff) (hint hp)).self_of_nhds
    isTransport := htrans.mono hint
    isBorderedCurve := hbord
    contMDiffAt_map := hmap.mono fun ε h p hp => h p (hint hp)
    isBoundaryRotation := T.isBoundaryRotation
    turn_map := hturn.mono fun ε h p hp => (h p (hint hp)).1
    term_mem := T.term_mem
    term_map := hturn.mono fun ε h p hp => (h p (hint hp)).2
    commute := (T.eventually_commute hN hbord ⟨hρ0, hρT.le⟩).mono fun ε h w hw p hp => h w hw.1 p hp
    normalOperator_one := fun z hz p hp => by
      rw [hJ0]
      exact hflat.normalOperator_one hz.1 hp hu hI
    eq_zero := fun z hz h0 h1 => by
      rw [hJ0] at h0
      exact eq_zero_of_normalOperator_eq_zero hu hI (fun p =>
        (B.connectedComponent_inter_nonempty hρB hρ0.le p).mono
          (inter_subset_inter_right _ (compl_subset_compl.2 hcl))) hz h0 h1
    exists_jump := by
      rw [hJ0]
      obtain ⟨z, hz, h1⟩ := T.isFlatPart.exists_solution hclT hu (hopen hρB.le)
        (F := fun _ => Complex.I • ![0, 0, 1]) (fun p hp => ⟨contMDiffAt_const,
          ⟨0, Complex.I, by module⟩,
          fun hb => absurd (T.isFlatPart.im_eq_zero p hp hb 1) (by simp)⟩)
        fun p _ => dbar_eq_zero_of_eventuallyEq .rfl
      refine ⟨z, hz, fun p hp => (h1 p hp).1, ?_⟩
      rw [(h1 _ ⟨0, mem_ball_self hρ0, rfl⟩).2]
      simp
    jump_eq := ⟨_, ⟨B.disc 0, Complex.imCLM.comp ((ContinuousLinearMap.proj 2).comp
      (chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0)))), rfl⟩, fun _ => 0,
      ⟨B.disc 0, 0, rfl⟩, (sub_zero _).symm⟩
    residue_mem := .of_forall fun ε => ⟨B.map (ε ^ 2) (B.disc ε), Complex.reCLM.comp
      (((holeForm (ε ^ 2) ε).restrictScalars ℝ).comp (chartVector (E := E) (B.chart (ε ^ 2))
        ((B.curve (ε ^ 2)).toFun (B.map (ε ^ 2) (B.disc ε))))), rfl⟩
    tendsto_ratio := tendsto_inv_nhdsGT_zero
    pole_mem := by
      rw [hJ0]
      exact hpole
    splits := by
      rw [hJ0]
      refine ⟨4, 4, fun j => flatForm (B.chart 0) u.toFun β fun _ => flatFrame ![1, Complex.I, 0] j,
        L, C, fun j => hform fun p _ => ⟨contMDiffAt_const, ?_⟩, hL, hC⟩
      fin_cases j
      exacts [⟨1, 0, by simp [flatFrame]⟩, ⟨Complex.I, 0, by simp [flatFrame]⟩,
        ⟨0, 1, by simp [flatFrame]⟩, ⟨0, Complex.I, by simp [flatFrame]⟩] }, rfl, fun n h hn => ?_⟩
  -- the solution with a pole
  have hDT {p : u.carrier} (hp : p ∈ B.disc '' ball 0 ρ) : p ∈ B.disc '' ball 0 T.size :=
    image_mono (ball_subset_ball hρT.le) hp
  have hDB {p : u.carrier} (hp : p ∈ B.disc '' ball 0 ρ) : p ∉ (𝓡∂ 2).boundary u.carrier :=
    fun hb => absurd (hflat.im_eq_zero p hp hb 1) (by simp)
  have key := hflat.exists_polar_section hu hI hβ
    (hβs.trans (image_mono (ball_subset_ball (by linarith)))) (finite_singleton (B.disc 0))
    (n := -n) (H := fun p => -h (B.coord p)) (σ := fun p => (B.coord p)⁻¹) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨z, hz, h1, h2⟩ := key
    refine ⟨z, hz, h1, ?_⟩
    change (chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0)) (z (B.disc 0)) 2).im = _
    rw [h2 _ rfl, hcoord (norm_zero.trans_lt hρ0)]
    simp
  · rintro _ rfl
    exact hβ1 _ ⟨0, mem_closedBall_self (half_pos hρ0).le, rfl⟩
  · intro p hp
    have h1 := contMDiffAt_field_iff.1 (hn.contMDiffAt p hp)
    refine contMDiffAt_field_iff.2 ⟨h1.1, ?_⟩
    simpa only [Pi.neg_apply, map_neg] using h1.2.neg
  · intro p hp _
    obtain ⟨m, v, hm, hv⟩ := hn.boundary p hp
    exact ⟨m, -v, hm, by rw [Pi.neg_apply, hv, map_neg]⟩
  · intro p hp a
    obtain ⟨b, hb⟩ := hn.equation p hp a
    exact ⟨-b, by rw [map_neg, hb, linearisedEquation_neg, neg_apply]⟩
  · intro p hp
    refine T.contMDiffAt_comp_coord hu (hDT hp) (F := fun b => -h b)
      (hn.contDiffOn.neg.contDiffAt ?_)
    obtain ⟨a, ha, rfl⟩ := hp
    rw [hcoord (mem_ball_zero_iff.1 ha)]
    exact isOpen_ball.mem_nhds (ball_subset_ball hρB.le ha)
  · exact fun p hp hb => absurd hb (hDB hp)
  · rintro _ ⟨⟨a, ha, rfl⟩, ha'⟩
    have ha0 : a ≠ 0 := fun h => ha' (h ▸ rfl)
    refine T.dbar_comp_coord hu (hDT ⟨a, ha, rfl⟩) (F := fun b => b⁻¹ • ![1, Complex.I, 0]) ?_
    rw [hcoord (mem_ball_zero_iff.1 ha)]
    exact (differentiableAt_inv ha0).smul_const _
  · rintro _ ⟨⟨a, ha, rfl⟩, ha'⟩
    have ha0 : a ≠ 0 := fun h => ha' (h ▸ rfl)
    have h3 := hflat.form_apply (B.disc a) ⟨a, ha, rfl⟩
    rw [Pi.neg_apply, map_neg, hn.disc a (ball_subset_ball hρB.le ha) ha0,
      hcoord (mem_ball_zero_iff.1 ha)]
    constructor
    · rw [map_neg, map_add, map_smul, h3.1, map_neg]
      change -(normalForm (h a) + a⁻¹ * 1) = -normalForm (h a) - a⁻¹
      ring
    · change -(h a 2 + a⁻¹ * 0) = -h a 2
      rw [mul_zero, add_zero]

end BareCurves
