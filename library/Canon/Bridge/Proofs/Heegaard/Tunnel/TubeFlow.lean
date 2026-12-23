/-
Flows which cross the boundary of a tube outwards, with one source.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.GluedCut
import Canon.Bridge.Proofs.Heegaard.Tunnel.KeptBranches
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeHeight

/-!
# A flow with a tube as a sublevel

Every closed oriented three-manifold with a tube about a knot has a flow with linear zeros,
branches to extrema and one source which crosses the boundary of the tube outwards and has only
the source and one saddle of index one in the tube.

## Main definitions and results

* `Bridge.IsTubeCut H T h`: these properties of the flow;
* `Bridge.exists_linearZeroFlow_isTubeCut`: the flow.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Bridge

open Canon Canon.LinearZeroFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier 1}

/-- The `i`-th of the two zeros on the core of a tube. -/
def tubeZero (T : Knot.Tube L) (i : ℕ) : M.carrier := tubeParam T (axisPoint (i * π))

/-- The cut has the closed tube as sublevel, and the zeros below it are a source and a saddle of
index one. -/
structure IsTubeCut (H : LinearZeroFlow M) (T : Knot.Tube L) (h : M.carrier → ℝ) : Prop where
  cut : IsFlowCut H.field h
  sublevel : T.closedTube = {x | h x ≤ 0}
  source_mem : tubeZero T 0 ∈ H.zeros 0
  saddle_mem : tubeZero T 1 ∈ H.zeros 1
  eq_or_eq : ∀ i, ∀ p ∈ H.zeros i, h p < 0 → p = tubeZero T 0 ∨ p = tubeZero T 1

/-- A backward limit of a point of the sublevel of a cut is in it. -/
theorem le_zero_of_tendsto_atBot {X : M.carrier → E3} {φ : ℝ → M.carrier → M.carrier}
    {h : M.carrier → ℝ} (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x a : M.carrier}
    (hx : h x ≤ 0) (hlim : Tendsto (fun t => φ t x) atBot (𝓝 a)) : h a ≤ 0 := by
  refine le_of_tendsto ((hh.contMDiff.continuous.tendsto a).comp hlim) ?_
  filter_upwards [eventually_lt_atBot 0] with t ht
  by_contra! hpos
  have := hh.pos_of_lt hφ (s := t) (t := 0) hpos.le ht
  rw [hφ.map_zero] at this
  linarith

/-- The orbit of a forward limit below a cut stays below it. -/
theorem neg_of_tendsto_atTop {X : M.carrier → E3} {φ : ℝ → M.carrier → M.carrier}
    {h : M.carrier → ℝ} (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x a : M.carrier}
    (ha : h a < 0) (hlim : Tendsto (fun t => φ t x) atTop (𝓝 a)) (t : ℝ) : h (φ t x) < 0 := by
  by_contra! hpos
  obtain ⟨s, hs, hts⟩ := ((((hh.contMDiff.continuous.tendsto a).comp hlim).eventually
    (eventually_lt_nhds ha)).and (eventually_gt_atTop t)).exists
  exact (hh.pos_of_lt hφ hpos hts).not_gt hs

/-- The tube is the sublevel of a cut of a field which is the model field on it. -/
theorem IsTubeField.exists_cut {T : Knot.Tube L} {X : M.carrier → E3}
    {φ : ℝ → M.carrier → M.carrier} (hX : IsTubeField T X) (hφ : IsFlowOf φ X) :
    ∃ h : M.carrier → ℝ, IsFlowCut X h ∧ T.closedTube = {x | h x ≤ 0} := by
  have hK : IsClosed T.closedTube := T.isCompact_closedTube.isClosed
  refine exists_isFlowCut_eq hφ hK fun x hx => ?_
  obtain ⟨y₀, -, rfl⟩ := exists_of_mem_closedTube T (hK.frontier_subset hx)
  set W : Set E3 := {y | |y 0 - y₀ 0| < π}
  have hW : IsOpen W := isOpen_lt (f := fun y : E3 => |y 0 - y₀ 0|) (by fun_prop) continuous_const
  have hinj : InjOn (tubeParam T) W := injOn_tubeParam T fun y hy => hy
  have hrad : ContDiff ℝ ∞ fun y : E3 => radialSq y - 1 := by unfold radialSq; fun_prop
  have hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
      ((fun y : E3 => radialSq y - 1) ∘ invFunOn (tubeParam T) W) (tubeParam T '' W) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hrad.contMDiff.contMDiffAt.comp _ (contMDiffAt_invFunOn_of_injOn hW hinj hy
      (isLocalDiffeomorph_tubeParam T y)).1).contMDiffWithinAt
  have hO := (isLocalDiffeomorph_tubeParam T).isOpenMap W hW
  refine ⟨_, hO, mem_image_of_mem _ (by simp [W, pi_pos]), _, hu, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hev : ∀ z ∈ W, ((fun y : E3 => radialSq y - 1) ∘ invFunOn (tubeParam T) W)
      (tubeParam T z) = radialSq z - 1 := fun z hz => by
    simp only [comp_apply, hinj.leftInvOn_invFunOn hz]
  rw [hev y hy, sub_eq_zero, sub_nonpos]
  refine ⟨tubeParam_mem_closedTube_iff T, fun h1 => ?_⟩
  rw [hX y h1.le, differential_apply_image
    ((hu.contMDiffAt (hO.mem_nhds (mem_image_of_mem _ hy))).mdifferentiableAt (by simp))
    (eventually_of_mem (hW.mem_nhds hy) hev)]
  have hp : ∀ l : Fin 3, HasFDerivAt (fun y : E3 => y l)
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y := fun l =>
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun y : E3 => radialSq y - 1) _ y :=
    (((hp 1).pow 2).add ((hp 2).pow 2)).sub_const 1
  rw [hd.fderiv]
  simp [modelField_apply]
  unfold radialSq at h1
  nlinarith

open Classical in
/-- Cancellations of sources can be made away from a tube. -/
theorem cancelKeeps_isTubeCut (T : Knot.Tube L) (h : M.carrier → ℝ) :
    CancelKeeps fun H : LinearZeroFlow M => IsTubeCut H T h := by
  intro H p p' q x y hH hc hp hp' hne hq hxp hxq hyp hyq
  wlog hpa : p ≠ tubeZero T 0 generalizing p p' x y
  · push Not at hpa
    exact this hp' hp hne.symm hyp hyq hxp hxq fun e => hne (hpa.trans e.symm)
  have hlow : ∀ {z a : M.carrier}, a ∈ H.zeros 0 → h z ≤ 0 →
      Tendsto (fun t => H.flow t z) atBot (𝓝 a) → a = tubeZero T 0 := fun {z a} ha hz hlim =>
    ((hc.eq_or_eq 0 a ha ((le_zero_of_tendsto_atBot hc.cut H.isFlow hz hlim).lt_of_ne
      (hc.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero ha)))).resolve_right
      fun e => ne_of_mem_zeros_zero_of_mem_zeros_one ha hc.saddle_mem e)
  have hhq : 0 < h q := by
    refine lt_of_le_of_ne (not_lt.1 fun hneg => hpa (hlow hp ?_ hxp))
      (hc.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hq)).symm
    simpa [H.isFlow.map_zero] using (neg_of_tendsto_atTop hc.cut H.isFlow hneg hxq 0).le
  have hqK : q ∉ T.closedTube := by rw [hc.sublevel]; exact not_le.2 hhq
  obtain ⟨H', hH', hout, h0, h1, h2⟩ := exists_cancel_eqOn hH hp hp' hne hq hxp hxq hyp hyq
    T.isCompact_closedTube.isClosed hqK fun z hz hlim =>
      hpa (hlow hp (by rwa [hc.sublevel] at hz) hlim)
  refine ⟨H', hH', ⟨⟨hc.cut.contMDiff, fun z hz => ?_⟩, hc.sublevel, ?_, ?_, fun i z hz => ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hout (by rw [hc.sublevel]; exact hz.le)]
    exact hc.cut.pos z hz
  · rw [h0]
    exact Finset.mem_erase.2 ⟨hpa.symm, hc.source_mem⟩
  · rw [h1]
    refine Finset.mem_erase.2 ⟨fun e => hqK ?_, hc.saddle_mem⟩
    rw [← e]
    exact (tubeParam_mem_closedTube_iff T).2 (by simp [radialSq, axisPoint_apply])
  · refine hc.eq_or_eq i z ?_
    rcases i with _ | _ | i
    · rw [h0] at hz; exact Finset.mem_of_mem_erase hz
    · rw [h1] at hz; exact Finset.mem_of_mem_erase hz
    · rwa [h2 _ (by omega)] at hz
  · rw [h0, Finset.card_erase_add_one hp]
  · rw [h1, Finset.card_erase_add_one hq]
  · rw [h2 2 le_rfl]
  · rw [h2 3 (by omega)]

/-- Every tube about a knot in a connected closed oriented manifold is the sublevel of a cut of a
flow with branches to extrema and one source, which has two zeros in the tube. -/
theorem exists_linearZeroFlow_isTubeCut [ConnectedSpace M.carrier] (T : Knot.Tube L) :
    ∃ (H : LinearZeroFlow M) (h : M.carrier → ℝ),
      H.HasBranchesToExtrema ∧ IsTubeCut H T h ∧ (H.zeros 0).card = 1 := by
  obtain ⟨f, X, hf, hX, hXT, hcrit⟩ := exists_isGradientLike_isTubeField T
  obtain ⟨φX, hφX⟩ := exists_isFlowOf hX.1
  obtain ⟨h, hh, hsub⟩ := hXT.exists_cut hφX
  have hfield : ∀ {Y : M.carrier → E3}, EqOn Y X T.closedTube → IsTubeField T Y :=
    fun hYX y hy => (hYX ((tubeParam_mem_closedTube_iff T).2 hy)).trans (hXT y hy)
  have hcut : ∀ {Y : M.carrier → E3}, EqOn Y X T.closedTube → IsFlowCut Y h := fun hYX =>
    ⟨hh.contMDiff, fun z hz => by
      rw [hYX (by rw [hsub]; exact hz.le)]
      exact hh.pos z hz⟩
  have hzero : ∀ {Y : M.carrier → E3} {p i}, IsGradientLike f Y → EqOn Y X T.closedTube →
      IsLinearZero Y p i → p ∈ T.closedTube →
        p = tubeZero T 0 ∧ i = 0 ∨ p = tubeZero T 1 ∧ i = 1 := fun {Y p i} hY hYX hp hpK =>
    (hcrit p hpK (hY.isCriticalPoint_of_field_eq_zero hp.field_eq_zero)).imp
      (fun e => ⟨e, hp.unique (e ▸ (hfield hYX).isLinearZero zero_le_one)⟩)
      (fun e => ⟨e, hp.unique (e ▸ (hfield hYX).isLinearZero le_rfl)⟩)
  obtain ⟨X', φ', h', hφ', hXK, -, hlow, hhigh⟩ := exists_branches_of_keeps hX hf
    (K₀ := T.closedTube) T.isCompact_closedTube.isClosed
    (fun p hpK hp => by rcases hzero hX (fun _ _ => rfl) hp hpK with ⟨-, h⟩ | ⟨-, h⟩ <;> omega)
    fun p hp hpK Y ψ hY hYX hψ x hxp hlim => by
      obtain ⟨rfl, -⟩ : p = tubeZero T 1 ∧ 1 = 1 :=
        (hzero hX (fun _ _ => rfl) hp hpK).resolve_left fun h => absurd h.2 one_ne_zero
      have hle : h (tubeZero T 1) ≤ 0 := by rwa [hsub] at hpK
      have hxK : h x ≤ 0 := by
        simpa [hψ.map_zero] using (neg_of_tendsto_atTop (hcut hYX) hψ (hle.lt_of_ne
          (hh.ne_zero_of_field_eq_zero hp.field_eq_zero)) hlim 0).le
      obtain ⟨a, ha, hbot⟩ := hY.exists_tendsto_atBot hψ hf x
      have haK : a ∈ T.closedTube := by
        rw [hsub]; exact le_zero_of_tendsto_atBot (hcut hYX) hψ hxK hbot
      rcases hcrit a haK ha with e | e
      · exact ⟨a, e ▸ (hfield hYX).isLinearZero zero_le_one, hbot⟩
      · exfalso
        have hnc : ¬IsCriticalPoint (𝓡 3) f x := fun hc => hxp <| tendsto_nhds_unique
          (by simp [hY.flow_eq_self hψ hc]) hlim
        have hm := hY.strictMono_height hψ hf.1 hnc
        have h₁ := hm.monotone.le_of_tendsto ((hf.1.continuous.tendsto _).comp hbot) 0
        have h₂ := hm.monotone.ge_of_tendsto ((hf.1.continuous.tendsto _).comp hlim) 1
        have h₃ := hm (zero_lt_one (α := ℝ))
        rw [show a = tubeZero T 1 from e] at h₁
        linarith
  have hB : (h'.linearZeroFlow hf hφ').HasBranchesToExtrema := by
    refine ⟨fun x q hq hne hlim => ?_, fun x q hq hne hlim => ?_⟩ <;>
      simp only [IsGradientLike.mem_linearZeroFlow_zeros] at hq ⊢
    exacts [hlow x q hq hne hlim, hhigh x q hq hne hlim]
  have hP : IsTubeCut (h'.linearZeroFlow hf hφ') T h := by
    refine ⟨hcut hXK, hsub, ?_, ?_, fun i p hp hneg => ?_⟩
    · exact (h'.mem_linearZeroFlow_zeros hf hφ').2 ((hfield hXK).isLinearZero zero_le_one)
    · exact (h'.mem_linearZeroFlow_zeros hf hφ').2 ((hfield hXK).isLinearZero le_rfl)
    · exact (hzero h' hXK ((h'.mem_linearZeroFlow_zeros hf hφ').1 hp)
        (by rw [hsub]; exact hneg.le)).imp And.left And.left
  obtain ⟨H, hH, hHP, hcard, -⟩ :=
    LinearZeroFlow.exists_one_source (cancelKeeps_isTubeCut T h) _ hB hP
  exact ⟨H, h, hH, hHP, hcard⟩

end Bridge

end
