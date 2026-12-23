/-
Flows which cross the boundary tori of a link outwards and have no source outside the tubes.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeFlow
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TubeFields

/-!
# A flow with the tubes of a link as a sublevel

Every tube about a link in a connected closed oriented three-manifold is the sublevel of a cut of
a flow with branches to extrema whose only zeros in the tube are a source and a saddle of index
one on each core, and which has no further source: a source outside is cancelled against a saddle
which joins it to another one, and there is such a saddle as the lower graph is connected.

## Main definitions and results

* `FloerAnalysis.Link.exists_saddle_at_source`: a source is joined to another one by a saddle;
* `FloerAnalysis.Link.IsLinkTubeCut H T h`: the flow has the tubes as sublevel;
* `FloerAnalysis.Link.exists_linearZeroFlow_isLinkTubeCut`: the flow.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Link

open Canon Canon.LinearZeroFlow Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3}

/-- A source which is not the only one is joined by a saddle of index one to another source. -/
theorem exists_saddle_at_source [ConnectedSpace M.carrier] {H : LinearZeroFlow M}
    (hH : H.HasBranchesToExtrema) {p₀ : M.carrier} (hp₀ : p₀ ∈ H.zeros 0) {p₁ : M.carrier}
    (hp₁ : p₁ ∈ H.zeros 0) (h01 : p₁ ≠ p₀) :
    ∃ p' ∈ H.zeros 0, p' ≠ p₀ ∧ ∃ q ∈ H.zeros 1, ∃ x y,
      Tendsto (fun t => H.flow t x) atBot (𝓝 p₀) ∧ Tendsto (fun t => H.flow t x) atTop (𝓝 q) ∧
      Tendsto (fun t => H.flow t y) atBot (𝓝 p') ∧ Tendsto (fun t => H.flow t y) atTop (𝓝 q) := by
  classical
  by_contra hno
  have huniq : ∀ q ∈ H.zeros 1, ∀ x y p p', p ∈ H.zeros 0 → p' ∈ H.zeros 0 →
      Tendsto (fun t => H.flow t x) atBot (𝓝 p) → Tendsto (fun t => H.flow t x) atTop (𝓝 q) →
      Tendsto (fun t => H.flow t y) atBot (𝓝 p') → Tendsto (fun t => H.flow t y) atTop (𝓝 q) →
      (p = p₀ ↔ p' = p₀) := by
    intro q hq x y p p' hp hp' h₁ h₂ h₃ h₄
    constructor <;> intro h <;> subst h <;> by_contra hne
    · exact hno ⟨p', hp', hne, q, hq, x, y, h₁, h₂, h₃, h₄⟩
    · exact hno ⟨p, hp, hne, q, hq, y, x, h₃, h₄, h₁, h₂⟩
  -- the parts of the lower graph that hang on `p₀` and on the other sources
  let part : Prop → Set M.carrier := fun b => {p | p ∈ H.zeros 0 ∧ (p = p₀ ↔ b)} ∪
    {x | ∃ q ∈ H.zeros 1, Tendsto (fun t => H.flow t x) atTop (𝓝 q) ∧
      ∃ z p, z ≠ q ∧ Tendsto (fun t => H.flow t z) atTop (𝓝 q) ∧ p ∈ H.zeros 0 ∧ (p = p₀ ↔ b) ∧
        Tendsto (fun t => H.flow t z) atBot (𝓝 p)}
  have hcover : H.lowGraph ⊆ part True ∪ part False := by
    rintro x (hx | ⟨q, hq, hx⟩)
    · by_cases e : x = p₀
      · exact Or.inl (Or.inl ⟨hx, iff_true_intro e⟩)
      · exact Or.inr (Or.inl ⟨hx, iff_false_intro e⟩)
    · obtain ⟨z, hz, hlim⟩ := exists_branch hq
      obtain ⟨p, hp, hlim'⟩ := hH.1 z q hq hz hlim
      by_cases e : p = p₀
      · exact Or.inl (Or.inr ⟨q, hq, hx, z, p, hz, hlim, hp, iff_true_intro e, hlim'⟩)
      · exact Or.inr (Or.inr ⟨q, hq, hx, z, p, hz, hlim, hp, iff_false_intro e, hlim'⟩)
  have hdisj : ∀ x, x ∈ part True → x ∈ part False → False := by
    intro x hx hx'
    rcases hx with ⟨hp, he⟩ | ⟨q, hq, hxq, z, p, hz, hzq, hp, he, hzp⟩ <;>
      rcases hx' with ⟨hp', he'⟩ | ⟨q', hq', hxq', z', p', hz', hzq', hp', he', hzp'⟩
    · exact he'.1 (he.2 trivial)
    · exact absurd (tendsto_nhds_unique (tendsto_atTop_self hp) hxq')
        (ne_of_mem_zeros_zero_of_mem_zeros_one hp hq')
    · exact absurd (tendsto_nhds_unique (tendsto_atTop_self hp') hxq)
        (ne_of_mem_zeros_zero_of_mem_zeros_one hp' hq)
    · obtain rfl := tendsto_nhds_unique hxq hxq'
      exact he'.1 ((huniq q hq z z' p p' hp hp' hzp hzq hzp' hzq').1 (he.2 trivial))
  obtain ⟨F, hF, hFx⟩ := exists_finite_branch_orbits (H := H)
  have hclosed : ∀ b, IsClosed (part b) := by
    intro b
    have horb : ∀ y ∈ F ∩ part b, ∃ K, IsClosed K ∧ range (fun t => H.flow t y) ⊆ K ∧
        K ⊆ part b := by
      rintro y ⟨-, hy⟩
      have hc : Continuous fun t => H.flow t y :=
        H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
      rcases hy with ⟨hp, he⟩ | ⟨q, hq, hyq, z, p, hz, hzq, hp, he, hzp⟩
      · exact ⟨{y}, isClosed_singleton,
          range_subset_iff.2 fun t => H.flow_zero_eq hp t,
          singleton_subset_iff.2 (Or.inl ⟨hp, he⟩)⟩
      · have hqp : q ∈ part b :=
          Or.inr ⟨q, hq, tendsto_atTop_self hq, z, p, hz, hzq, hp, he, hzp⟩
        by_cases hne : y = q
        · subst hne
          exact ⟨{y}, isClosed_singleton,
            range_subset_iff.2 fun t => H.flow_zero_eq hq t, singleton_subset_iff.2 hqp⟩
        obtain ⟨p', hp', hyp'⟩ := hH.1 y q hq hne hyq
        refine ⟨_, isClosed_insert_limits hc hyp' hyq,
          (subset_insert _ _).trans (subset_insert _ _), ?_⟩
        refine insert_subset (Or.inl ⟨hp', (huniq q hq y z p' p hp' hp hyp' hyq hzp hzq).trans he⟩)
          (insert_subset hqp ?_)
        rintro _ ⟨t, rfl⟩
        exact Or.inr ⟨q, hq, (H.tendsto_atTop_flow_iff t).2 hyq, z, p, hz, hzq, hp, he, hzp⟩
    choose K hKc hKsup hKsub using horb
    have e : part b = {p | p ∈ H.zeros 0 ∧ (p = p₀ ↔ b)} ∪
        ⋃ y : (F ∩ part b : Set M.carrier), K y y.2 := by
      refine subset_antisymm ?_ (union_subset (fun p hp => Or.inl hp)
        (iUnion_subset fun y => hKsub y y.2))
      rintro x (hx | ⟨q, hq, hxq, z, p, hz, hzq, hp, he, hzp⟩)
      · exact Or.inl hx
      · obtain ⟨y, hy, t, rfl⟩ := hFx x q hq hxq
        have hyp : y ∈ part b :=
          Or.inr ⟨q, hq, (H.tendsto_atTop_flow_iff t).1 hxq, z, p, hz, hzq, hp, he, hzp⟩
        exact Or.inr (mem_iUnion.2 ⟨⟨y, hy, hyp⟩, hKsup y _ ⟨t, rfl⟩⟩)
    have := (hF.inter_of_left (part b)).to_subtype
    rw [e]
    exact ((H.zeros 0).finite_toSet.subset fun p hp => hp.1).isClosed.union
      (isClosed_iUnion_of_finite fun y => hKc y y.2)
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 (isConnected_lowGraph hH).isPreconnected
    (part True) (part False) (hclosed _) (hclosed _) hcover
    ⟨p₀, Or.inl hp₀, Or.inl ⟨hp₀, iff_true_intro rfl⟩⟩
    ⟨p₁, Or.inl hp₁, Or.inl ⟨hp₁, iff_false_intro h01⟩⟩
  exact hdisj x hx hx'

variable {n : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}

/-- The `a`-th of the two zeros on the core of the `i`-th solid torus. -/
abbrev compZero (T : Knot.Tube L) (i : Fin n) (a : ℕ) : M.carrier :=
  compParam T i (axisPoint (a * π))

/-- The zeros on the cores lie in the closed tube. -/
theorem compZero_mem_closedTube (T : Knot.Tube L) (i : Fin n) (a : ℕ) :
    compZero T i a ∈ T.closedTube :=
  (compParam_mem_closedTube_iff T).2 (by simp [radialSq, axisPoint_apply])

/-- The cut has the closed tubes as sublevel, and the zeros below it are a source and a saddle of
index one on each core. -/
structure IsLinkTubeCut (H : LinearZeroFlow M) (T : Knot.Tube L) (h : M.carrier → ℝ) : Prop where
  cut : IsFlowCut H.field h
  sublevel : T.closedTube = {x | h x ≤ 0}
  source_mem : ∀ i, compZero T i 0 ∈ H.zeros 0
  saddle_mem : ∀ i, compZero T i 1 ∈ H.zeros 1
  eq_or_eq : ∀ a, ∀ p ∈ H.zeros a, h p < 0 → ∃ i, p = compZero T i 0 ∨ p = compZero T i 1

/-- The closed tubes are the sublevel of a cut of a field which is the model field on them. -/
theorem exists_cut {T : Knot.Tube L} {X : M.carrier → E3} {φ : ℝ → M.carrier → M.carrier}
    (hX : ∀ i, IsTubeField (T.componentTube i) X) (hφ : IsFlowOf φ X) :
    ∃ h : M.carrier → ℝ, IsFlowCut X h ∧ T.closedTube = {x | h x ≤ 0} := by
  have hK : IsClosed T.closedTube := T.isCompact_closedTube.isClosed
  refine exists_isFlowCut_eq hφ hK fun x hx => ?_
  obtain ⟨i, y₀, -, rfl⟩ := exists_of_mem_closedTube T (hK.frontier_subset hx)
  set W : Set E3 := {y | |y 0 - y₀ 0| < π}
  have hW : IsOpen W := isOpen_lt (f := fun y : E3 => |y 0 - y₀ 0|) (by fun_prop) continuous_const
  have hinj : InjOn (compParam T i) W := injOn_tubeParam _ fun y hy => hy
  have hrad : ContDiff ℝ ∞ fun y : E3 => radialSq y - 1 := by unfold radialSq; fun_prop
  have hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
      ((fun y : E3 => radialSq y - 1) ∘ invFunOn (compParam T i) W) (compParam T i '' W) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hrad.contMDiff.contMDiffAt.comp _ (contMDiffAt_invFunOn_of_injOn hW hinj hy
      (isLocalDiffeomorph_tubeParam _ y)).1).contMDiffWithinAt
  have hO := (isLocalDiffeomorph_tubeParam (T.componentTube i)).isOpenMap W hW
  refine ⟨_, hO, mem_image_of_mem _ (by simp [W, pi_pos]), _, hu, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hev : ∀ z ∈ W, ((fun y : E3 => radialSq y - 1) ∘ invFunOn (compParam T i) W)
      (compParam T i z) = radialSq z - 1 := fun z hz => by
    simp only [comp_apply, hinj.leftInvOn_invFunOn hz]
  rw [hev y hy, sub_eq_zero, sub_nonpos]
  refine ⟨compParam_mem_closedTube_iff T, fun h1 => ?_⟩
  rw [hX i y h1.le, differential_apply_image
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
/-- The flow has no source outside the tubes, after cancelling each of them. -/
theorem exists_only_tube_sources [ConnectedSpace M.carrier] (T : Knot.Tube L)
    {h : M.carrier → ℝ} (hn : 0 < n) (H : LinearZeroFlow M) (hH : H.HasBranchesToExtrema)
    (hc : IsLinkTubeCut H T h) :
    ∃ H' : LinearZeroFlow M, H'.HasBranchesToExtrema ∧ IsLinkTubeCut H' T h ∧
      H'.zeros 0 = Finset.univ.image (fun i => compZero T i 0) := by
  induction hN : (H.zeros 0).card using Nat.strong_induction_on generalizing H with
  | _ N ih =>
  by_cases hall : ∀ p ∈ H.zeros 0, ∃ i, p = compZero T i 0
  · refine ⟨H, hH, hc, subset_antisymm (fun p hp => ?_) fun p hp => ?_⟩
    · obtain ⟨i, rfl⟩ := hall p hp
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact hc.source_mem i
  push Not at hall
  obtain ⟨p, hp, hpa⟩ := hall
  obtain ⟨p', hp', hne, q, hq, x, y, hxp, hxq, hyp, hyq⟩ :=
    exists_saddle_at_source hH hp (hc.source_mem ⟨0, hn⟩) (hpa ⟨0, hn⟩).symm
  have hlow : ∀ {z a : M.carrier}, a ∈ H.zeros 0 → h z ≤ 0 →
      Tendsto (fun t => H.flow t z) atBot (𝓝 a) → ∃ i, a = compZero T i 0 := fun {z a} ha hz hlim =>
    (hc.eq_or_eq 0 a ha ((le_zero_of_tendsto_atBot hc.cut H.isFlow hz hlim).lt_of_ne
      (hc.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero ha)))).imp fun i e =>
      e.resolve_right fun e => ne_of_mem_zeros_zero_of_mem_zeros_one ha (hc.saddle_mem i) e
  have hnot : ∀ {z : M.carrier}, h z ≤ 0 → ¬Tendsto (fun t => H.flow t z) atBot (𝓝 p) :=
    fun hz hlim => by
      obtain ⟨i, e⟩ := hlow hp hz hlim
      exact hpa i e
  have hhq : 0 < h q := by
    refine lt_of_le_of_ne (not_lt.1 fun hneg => hnot (z := x) ?_ hxp)
      (hc.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hq)).symm
    simpa [H.isFlow.map_zero] using (neg_of_tendsto_atTop hc.cut H.isFlow hneg hxq 0).le
  have hqK : q ∉ T.closedTube := by rw [hc.sublevel]; exact not_le.2 hhq
  obtain ⟨H', hH', hout, h0, h1, h2⟩ := exists_cancel_eqOn hH hp hp' hne.symm hq hxp hxq hyp hyq
    T.isCompact_closedTube.isClosed hqK fun z hz hlim =>
      hnot (by rwa [hc.sublevel] at hz) hlim
  refine ih _ ?_ H' hH' ⟨⟨hc.cut.contMDiff, fun z hz => ?_⟩, hc.sublevel, fun i => ?_,
    fun i => ?_, fun a z hz => ?_⟩ rfl
  · rw [h0, ← hN]
    exact Finset.card_erase_lt_of_mem hp
  · rw [hout (by rw [hc.sublevel]; exact hz.le)]
    exact hc.cut.pos z hz
  · rw [h0]
    exact Finset.mem_erase.2 ⟨(hpa i).symm, hc.source_mem i⟩
  · rw [h1]
    exact Finset.mem_erase.2 ⟨fun e => hqK (e ▸ compZero_mem_closedTube T i 1), hc.saddle_mem i⟩
  · refine hc.eq_or_eq a z ?_
    rcases a with _ | _ | a
    · rw [h0] at hz; exact Finset.mem_of_mem_erase hz
    · rw [h1] at hz; exact Finset.mem_of_mem_erase hz
    · rwa [h2 _ (by omega)] at hz

open Classical in
/-- **Flows with the tubes of a link as sublevel.**  Every tube about a non-empty link in a
connected closed oriented manifold is the sublevel of a cut of a flow with branches to extrema
whose sources are one on each core, with one saddle of index one on each core and no other zero
in the tubes. -/
theorem exists_linearZeroFlow_isLinkTubeCut [ConnectedSpace M.carrier] (T : Knot.Tube L)
    (hn : 0 < n) :
    ∃ (H : LinearZeroFlow M) (h : M.carrier → ℝ), H.HasBranchesToExtrema ∧ IsLinkTubeCut H T h ∧
      H.zeros 0 = Finset.univ.image (fun i => compZero T i 0) := by
  obtain ⟨f, X, hf, hX, hXT, hcrit, hval⟩ := exists_isGradientLike_tubeFields T
  obtain ⟨φX, hφX⟩ := exists_isFlowOf hX.1
  obtain ⟨h, hh, hsub⟩ := exists_cut hXT hφX
  have hfield : ∀ {Y : M.carrier → E3}, EqOn Y X T.closedTube →
      ∀ i, IsTubeField (T.componentTube i) Y := fun hYX i y hy =>
    (hYX ((compParam_mem_closedTube_iff T).2 hy)).trans (hXT i y hy)
  have hcut : ∀ {Y : M.carrier → E3}, EqOn Y X T.closedTube → IsFlowCut Y h := fun hYX =>
    ⟨hh.contMDiff, fun z hz => by
      rw [hYX (by rw [hsub]; exact hz.le)]
      exact hh.pos z hz⟩
  have hzero : ∀ {Y : M.carrier → E3} {p a}, IsGradientLike f Y → EqOn Y X T.closedTube →
      IsLinearZero Y p a → p ∈ T.closedTube → ∃ i, p = compZero T i a ∧ a ≤ 1 :=
    fun {Y p a} hY hYX hp hpK => by
      obtain ⟨i, b, hb, rfl⟩ :=
        hcrit p hpK (hY.isCriticalPoint_of_field_eq_zero hp.field_eq_zero)
      obtain rfl : a = b := hp.unique ((hfield hYX i).isLinearZero hb)
      exact ⟨i, rfl, hb⟩
  obtain ⟨X', φ', h', hφ', hXK, -, hlow, hhigh⟩ := exists_branches_of_keeps hX hf
    (K₀ := T.closedTube) T.isCompact_closedTube.isClosed
    (fun p hpK hp => by obtain ⟨-, -, h⟩ := hzero hX (fun _ _ => rfl) hp hpK; omega)
    fun p hp hpK Y ψ hY hYX hψ x hxp hlim => by
      obtain ⟨i, rfl, -⟩ := hzero hX (fun _ _ => rfl) hp hpK
      have hle : h (compZero T i 1) ≤ 0 := by rwa [hsub] at hpK
      have hxK : h x ≤ 0 := by
        simpa [hψ.map_zero] using (neg_of_tendsto_atTop (hcut hYX) hψ (hle.lt_of_ne
          (hh.ne_zero_of_field_eq_zero hp.field_eq_zero)) hlim 0).le
      obtain ⟨a, ha, hbot⟩ := hY.exists_tendsto_atBot hψ hf x
      have haK : a ∈ T.closedTube := by
        rw [hsub]; exact le_zero_of_tendsto_atBot (hcut hYX) hψ hxK hbot
      obtain ⟨j, b, hb, e⟩ := hcrit a haK ha
      interval_cases b
      · exact ⟨a, e ▸ (hfield hYX j).isLinearZero zero_le_one, hbot⟩
      · exfalso
        -- the orbit would rise from a saddle of the tubes to one of the same height
        have hnc : ¬IsCriticalPoint (𝓡 3) f x := fun hc => hxp <| tendsto_nhds_unique
          (by simp [hY.flow_eq_self hψ hc]) hlim
        have hm := hY.strictMono_height hψ hf.1 hnc
        have h₁ := hm.monotone.le_of_tendsto ((hf.1.continuous.tendsto _).comp hbot) 0
        have h₂ := hm.monotone.ge_of_tendsto ((hf.1.continuous.tendsto _).comp hlim) 1
        have h₃ := hm (zero_lt_one (α := ℝ))
        rw [e, hval j] at h₁
        rw [hval i] at h₂
        linarith
  have hB : (h'.linearZeroFlow hf hφ').HasBranchesToExtrema := by
    refine ⟨fun x q hq hne hlim => ?_, fun x q hq hne hlim => ?_⟩ <;>
      simp only [IsGradientLike.mem_linearZeroFlow_zeros] at hq ⊢
    exacts [hlow x q hq hne hlim, hhigh x q hq hne hlim]
  have hP : IsLinkTubeCut (h'.linearZeroFlow hf hφ') T h := by
    refine ⟨hcut hXK, hsub, fun i => ?_, fun i => ?_, fun a p hp hneg => ?_⟩
    · exact (h'.mem_linearZeroFlow_zeros hf hφ').2 ((hfield hXK i).isLinearZero zero_le_one)
    · exact (h'.mem_linearZeroFlow_zeros hf hφ').2 ((hfield hXK i).isLinearZero le_rfl)
    · obtain ⟨i, rfl, ha⟩ := hzero h' hXK ((h'.mem_linearZeroFlow_zeros hf hφ').1 hp)
        (by rw [hsub]; exact hneg.le)
      interval_cases a
      exacts [⟨i, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩]
  obtain ⟨H, hH, hHP, hsrc⟩ := exists_only_tube_sources T hn _ hB hP
  exact ⟨H, h, hH, hHP, hsrc⟩

end FloerAnalysis.Link

end
