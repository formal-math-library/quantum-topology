import Canon.Bridge.Proofs.HigherBord.Smoothing.Jet

/-!
# Smoothing in the parameter

A map on an open subset of `E × V`, smooth along the fibres, is approximated by jointly smooth maps
so closely that an open condition on the jets along fibres survives along the segment.  The map is
kept over a closed set of parameters near which finitely many smoothing reparametrisations
combine to it, as do the retractions onto some coordinate hyperplanes.  On small boxes such
combinations, or frozen parameters away from the closed set, are combined by functions of the
parameter alone, and the boxes are glued by a partition of unity.

## Main definitions

* `HigherBord.IsRelSmooth`

## Main results

* `HigherBord.exists_approximation_box`
* `HigherBord.exists_smoothApproximation`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E × V → F} {W : Set (E × V)}

/-- A factor in the unit interval does not lengthen a jet. -/
theorem norm_smul_le_self {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (v : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) :
    ‖t • v‖ ≤ ‖v‖ := by
  have h : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a : A), ‖t • a‖ ≤ ‖a‖ :=
      fun a ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  simp only [Prod.norm_def, Prod.smul_fst, Prod.smul_snd]
  exact max_le_max (h v.1) (max_le_max (h v.2.1) (h v.2.2))

omit [NormedSpace ℝ V] in
/-- An open condition on jets which holds along a compact set holds near it with a uniform
margin. -/
theorem exists_margin (hW : IsOpen W) (hg : IsSmoothAlongFibres g W)
    {Ω : Set ((E × V) × (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)))} (hΩo : IsOpen Ω)
    (hΩ : ∀ q ∈ W, (q, fibreJet g q) ∈ Ω) {K : Set (E × V)} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ ε > 0, ∀ q ∈ K, ∀ v, ‖v‖ < ε → (q, fibreJet g q + v) ∈ Ω := by
  have hev : ∀ᶠ v in 𝓝 (0 : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)),
      ∀ q ∈ K, (q, fibreJet g q + v) ∈ Ω := by
    refine hK.eventually_forall_of_forall_eventually fun q hq ↦ ?_
    have hc : ContinuousAt (fun z : (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) × (E × V) ↦
        (z.2, fibreJet g z.2 + z.1)) (0, q) :=
      continuous_snd.continuousAt.prodMk (((((continuousOn_fibreJet hW hg).continuousAt
        (hW.mem_nhds (hKW hq))).comp' continuous_snd.continuousAt)).add continuous_fst.continuousAt)
    exact hc.eventually_mem (hΩo.mem_nhds (by simpa using hΩ q (hKW hq)))
  obtain ⟨ε, hε, hball⟩ :=
    (Metric.eventually_nhds_iff (α := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))).1 hev
  exact ⟨ε, hε, fun q hq v hv ↦ hball ((dist_zero_right v).trans_lt hv) q hq⟩

omit [NormedSpace ℝ V] in
/-- A scalar factor magnifies small jets boundedly on a compact set. -/
theorem exists_margin_smul {c : E × V → ℝ} (hW : IsOpen W) (hc : IsSmoothAlongFibres c W)
    {K : Set (E × V)} (hK : IsCompact K) (hKW : K ⊆ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ K, ∀ v : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F), ‖v‖ < δ →
      ‖jetSMul (fibreJet c q) v‖ < ε := by
  have hev : ∀ᶠ v in 𝓝 (0 : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)),
      ∀ q ∈ K, ‖jetSMul (fibreJet c q) v‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun q hq ↦ ?_
    have h : ContinuousAt (fun z : (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) × (E × V) ↦
        ‖jetSMul (fibreJet c z.2) z.1‖) (0, q) := by
      refine (continuous_norm (E := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))).continuousAt.comp' ?_
      exact continuous_jetSMul.continuousAt.comp' ((((continuousOn_fibreJet hW hc).continuousAt
        (hW.mem_nhds (hKW hq))).comp' continuous_snd.continuousAt).prodMk
          continuous_fst.continuousAt)
    refine h.eventually_lt continuousAt_const ?_
    rw [jetSMul_zero_right]
    exact (norm_zero (E := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))).trans_lt hε
  obtain ⟨δ, hδ, hball⟩ :=
    (Metric.eventually_nhds_iff (α := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))).1 hev
  exact ⟨δ, hδ, fun q hq v hv ↦ hball ((dist_zero_right v).trans_lt hv) q hq⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The map is smooth relative to a set of parameters: near each of them it is, over the set, an
affine combination of reparametrisations which are jointly smooth and fix that parameter. -/
def IsRelSmooth (g : E × V → F) (W : Set (E × V)) (H : Set V) : Prop :=
  ∀ s₀ ∈ H, ∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → V → V) (O : Set V), IsOpen O ∧ s₀ ∈ O ∧
    ∑ i, c i = 1 ∧ (∀ i, ψ i s₀ = s₀ ∧ Continuous (ψ i) ∧
      ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ i x.2))
        ((fun x : E × V ↦ (x.1, ψ i x.2)) ⁻¹' W)) ∧
    ∀ s ∈ O ∩ H, ∀ e, (∀ i, (e, ψ i s) ∈ W) → ∑ i, c i • g (e, ψ i s) = g (e, s)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Away from a closed set of parameters a frozen parameter serves as reparametrisation. -/
theorem IsRelSmooth.exists_everywhere {H : Set V} (hH : IsClosed H)
    (hg : IsSmoothAlongFibres g W) (hgH : IsRelSmooth g W H) (s₀ : V) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → V → V) (O : Set V), IsOpen O ∧ s₀ ∈ O ∧
      ∑ i, c i = 1 ∧ (∀ i, ψ i s₀ = s₀ ∧ Continuous (ψ i) ∧
        ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ i x.2))
          ((fun x : E × V ↦ (x.1, ψ i x.2)) ⁻¹' W)) ∧
      ∀ s ∈ O ∩ H, ∀ e, (∀ i, (e, ψ i s) ∈ W) → ∑ i, c i • g (e, ψ i s) = g (e, s) := by
  by_cases hs : s₀ ∈ H
  · exact hgH s₀ hs
  refine ⟨1, fun _ ↦ 1, fun _ _ ↦ s₀, Hᶜ, hH.isOpen_compl, hs, by simp,
    fun i ↦ ⟨rfl, continuous_const, fun x hx ↦ ?_⟩, fun s hs' ↦ absurd hs'.2 hs'.1⟩
  have hx' : (x.1, s₀) ∈ W := hx
  exact (ContDiffAt.comp (g := fun e ↦ g (e, s₀)) x (hg.1 (x.1, s₀) hx')
    contDiffAt_fst).contDiffWithinAt

/-- On a small box a map smooth along fibres is approximated by a jointly smooth one equal to it
over the relative set. -/
theorem exists_approximation_box (hW : IsOpen W) (hg : IsSmoothAlongFibres g W) {H : Set V}
    (hH : IsClosed H) (hgH : IsRelSmooth g W H) {p : E × V} {r : ℝ}
    (hr : Metric.closedBall p.1 r ×ˢ Metric.closedBall p.2 r ⊆ W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : E × V → F, ContDiffOn ℝ ∞ h (Metric.ball p.1 r ×ˢ Metric.ball p.2 r) ∧
      (∀ q ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r, q.2 ∈ H → h q = g q) ∧
      ∀ q ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r, ‖fibreJet h q - fibreJet g q‖ < δ := by
  classical
  have := FiniteDimensional.proper ℝ E
  let B : Set (E × V) := Metric.ball p.1 r ×ˢ Metric.ball p.2 r
  have hU : ∀ s₀ : Metric.ball p.2 r, ∃ (k : E × V → F) (U : Set V), IsOpen U ∧ (s₀ : V) ∈ U ∧
      ContDiffOn ℝ ∞ k (Metric.ball p.1 r ×ˢ U) ∧
      ∀ x ∈ Metric.ball p.1 r ×ˢ U,
        (x.2 ∈ H → k x = g x) ∧ ‖fibreJet k x - fibreJet g x‖ < δ := by
    rintro ⟨s₀, hs₀⟩
    obtain ⟨m, c, ψ, O, hO, hsO, hc, hψ, hexact⟩ := hgH.exists_everywhere hH hg s₀
    have hev : ∀ᶠ s in 𝓝 s₀, ∀ e ∈ Metric.closedBall p.1 r, (∀ i, (e, ψ i s) ∈ W) ∧
        ‖∑ i, c i • fibreJet g (e, ψ i s) - fibreJet g (e, s)‖ < δ := by
      refine (ProperSpace.isCompact_closedBall _ _).eventually_forall_of_forall_eventually
        fun e he ↦ ?_
      have hmem : (e, s₀) ∈ W := hr ⟨he, Metric.ball_subset_closedBall hs₀⟩
      have hj := (continuousOn_fibreJet hW hg).continuousAt (hW.mem_nhds hmem)
      have hcont : ∀ i, ContinuousAt (fun z : V × E ↦ (z.2, ψ i z.1)) (s₀, e) := fun i ↦
        (continuous_snd.prodMk ((hψ i).2.1.comp continuous_fst)).continuousAt
      refine (eventually_all.2 fun i ↦ (hcont i).eventually_mem
        (hW.mem_nhds (by rw [(hψ i).1]; exact hmem))).and ?_
      have h : ContinuousAt (fun z : V × E ↦
          ‖∑ i, c i • fibreJet g (z.2, ψ i z.1) - fibreJet g (z.2, z.1)‖) (s₀, e) := by
        refine (continuous_norm (E := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))).continuousAt.comp'
            (ContinuousAt.sub (G := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) ?_ ?_)
        · exact tendsto_finsetSum _ fun i _ ↦ (hj.comp_of_eq
            (hcont i) (by simp [(hψ i).1])).const_smul (c i)
        · exact hj.comp_of_eq (f := fun z : V × E ↦ (z.2, z.1))
            (continuous_snd.prodMk continuous_fst).continuousAt rfl
      refine h.eventually_lt continuousAt_const ?_
      simp only [(hψ _).1, ← Finset.sum_smul, hc, one_smul]
      rw [sub_self]
      exact (norm_zero (E := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))).trans_lt hδ
    obtain ⟨U, hUsub, hUo, hsU⟩ := eventually_nhds_iff.1 (hev.and (hO.mem_nhds hsO))
    have hdom : ∀ i, ∀ x ∈ Metric.ball p.1 r ×ˢ U, (x.1, ψ i x.2) ∈ W := fun i x hx ↦
      ((hUsub x.2 hx.2).1 x.1 (Metric.ball_subset_closedBall hx.1)).1 i
    have hBU : IsOpen (Metric.ball p.1 r ×ˢ U) := Metric.isOpen_ball.prod hUo
    have hterm : ∀ i, ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ i x.2))
        (Metric.ball p.1 r ×ˢ U) := fun i ↦ (hψ i).2.2.mono fun x hx ↦ hdom i x hx
    refine ⟨fun x ↦ ∑ i, c i • g (x.1, ψ i x.2), U, hUo, hsU,
      ContDiffOn.sum fun i _ ↦ (hterm i).const_smul _, fun x hx ↦ ⟨fun hxH ↦ ?_, ?_⟩⟩
    · exact hexact x.2 ⟨(hUsub x.2 hx.2).2, hxH⟩ x.1 fun i ↦ hdom i x hx
    · rw [fibreJet_sum Finset.univ hBU (g := fun i (x : E × V) ↦ c i • g (x.1, ψ i x.2))
        (fun i _ ↦ isSmoothAlongFibres_of_contDiffOn hBU ((hterm i).const_smul _)) hx]
      refine lt_of_eq_of_lt (congrArg (fun v ↦ ‖v - fibreJet g x‖) ?_)
        ((hUsub x.2 hx.2).1 x.1 (Metric.ball_subset_closedBall hx.1)).2
      exact Finset.sum_congr rfl fun i _ ↦
        fibreJet_const_smul (c := fun _ ↦ c i) hBU (isSmoothAlongFibres_of_contDiffOn
            hBU (hterm i)) hx
  choose k U hUo hsU hk hkU using hU
  obtain ⟨β, hβ⟩ := exists_smoothPartition Metric.isOpen_ball U hUo
    fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, hsU _⟩
  have hρ : IsSmoothPartition B (fun i ↦ Metric.ball p.1 r ×ˢ U i) (fun i x ↦ β i x.2) := by
    refine ⟨fun i ↦ (hβ.contDiffOn i).comp contDiffOn_snd fun x hx ↦ hx.2,
      fun i x ↦ hβ.nonneg i _, fun x hx ↦ ?_⟩
    obtain ⟨t, N, hN, hxN, hNM, hNU, hy⟩ := hβ.exists_finset x.2 hx.2
    exact ⟨t, Metric.ball p.1 r ×ˢ N, Metric.isOpen_ball.prod hN, ⟨hx.1, hxN⟩,
      Set.prod_mono Subset.rfl hNM, fun i hi ↦ Set.prod_mono Subset.rfl (hNU i hi),
      fun y hy' ↦ hy y.2 hy'.2⟩
  let h : E × V → F := fun x ↦ ∑ᶠ i, β i x.2 • k i x
  have hh : ContDiffOn ℝ ∞ h B := by
    have := hρ.contDiffOn_glue (g := k) isOpen_univ (fun i ↦ Metric.isOpen_ball.prod (hUo i))
      fun i ↦ (hk i).mono inter_subset_left
    rwa [inter_univ] at this
  refine ⟨h, hh, fun q hq hqH ↦ hρ.glue_mem_convex k hq (convex_singleton (g q))
    fun i hi ↦ (hkU i q hi).1 hqH, fun q hq ↦ ?_⟩
  obtain ⟨t, N, hN, hqN, hNB, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum k hq
  have hsm : ∀ i ∈ t, IsSmoothAlongFibres (k i) N := fun i hi ↦
    (isSmoothAlongFibres_of_contDiffOn (Metric.isOpen_ball.prod (hUo i)) (hk i)).mono (hNU i hi)
  have hsc : ∀ i ∈ t, IsSmoothAlongFibres (fun x : E × V ↦ β i x.2 • k i x) N := fun i hi ↦
    isSmoothAlongFibres_smul hN (isSmoothAlongFibres_of_contDiffOn hN
      ((hρ.contDiffOn i).mono hNB)) (hsm i hi)
  have hjet : fibreJet h q = ∑ i ∈ t, β i q.2 • fibreJet (k i) q := by
    rw [fibreJet_congr hN heq hqN, fibreJet_sum t hN hsc hqN]
    exact Finset.sum_congr rfl fun i hi ↦ fibreJet_const_smul hN (hsm i hi) hqN
  rw [hjet]
  refine (dist_eq_norm (E := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) _ _).symm.trans_lt
      (Metric.mem_ball.1
    ((convex_ball (E := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) (fibreJet g q) δ).sum_mem
        (fun i _ ↦ hβ.nonneg i _)
      (hsum q hqN) fun i hi ↦ Metric.mem_ball.2 ((dist_eq_norm _ _).trans_lt ?_)))
  exact (hkU i q (hNU i hi hqN)).2

/-- A map smooth along fibres, smooth relative to a closed set of parameters, has a jointly
smooth approximation equal to it over that set, along whose segment an open condition on jets
holds. -/
theorem exists_smoothApproximation (hW : IsOpen W) (hg : IsSmoothAlongFibres g W) {H : Set V}
    (hH : IsClosed H) (hgH : IsRelSmooth g W H)
    {Ω : Set ((E × V) × (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)))} (hΩo : IsOpen Ω)
    (hΩ : ∀ q ∈ W, (q, fibreJet g q) ∈ Ω) :
    ∃ g' : E × V → F, ContDiffOn ℝ ∞ g' W ∧ EqOn g' g (W ∩ Prod.snd ⁻¹' H) ∧
      ∀ q ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (q, fibreJet g q + t • (fibreJet g' q - fibreJet g q)) ∈ Ω := by
  classical
  have := FiniteDimensional.proper ℝ E
  have := FiniteDimensional.proper ℝ V
  have hbox : ∀ p : W, ∃ r > 0, Metric.closedBall p.1.1 r ×ˢ Metric.closedBall p.1.2 r ⊆ W := by
    rintro ⟨p, hp⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hp)
    exact ⟨r, hr, by rwa [closedBall_prod_same]⟩
  choose r hr hrsub using hbox
  let Wp : W → Set (E × V) := fun p ↦ Metric.ball p.1.1 (r p) ×ˢ Metric.ball p.1.2 (r p)
  let Kp : W → Set (E × V) := fun p ↦
    Metric.closedBall p.1.1 (r p) ×ˢ Metric.closedBall p.1.2 (r p)
  have hWK : ∀ p, Wp p ⊆ Kp p := fun p ↦
    Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hK : ∀ p, IsCompact (Kp p) := fun p ↦
    (ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _)
  have hWp : ∀ p, IsOpen (Wp p) := fun p ↦ Metric.isOpen_ball.prod Metric.isOpen_ball
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hW Wp hWp fun q hq ↦
    mem_iUnion.2 ⟨⟨q, hq⟩, Metric.mem_ball_self (hr _), Metric.mem_ball_self (hr _)⟩
  have hρs : ∀ i, IsSmoothAlongFibres (ρ i) W := fun i ↦
    isSmoothAlongFibres_of_contDiffOn hW (hρ.contDiffOn i)
  -- the functions that matter near a compact box are finitely many
  have hfin : ∀ p : W, ∃ T : Finset W, ∀ q ∈ Kp p, ∀ i ∉ T, ρ i =ᶠ[𝓝 q] 0 := by
    intro p
    refine (hK p).induction_on ⟨∅, fun _ h ↦ h.elim⟩ (fun _ _ hst ⟨T, hT⟩ ↦
      ⟨T, fun q hq ↦ hT q (hst hq)⟩) (fun _ _ ⟨T, hT⟩ ⟨T', hT'⟩ ↦ ⟨T ∪ T', fun q hq i hi ↦ ?_⟩)
      fun q hq ↦ ?_
    · rw [Finset.notMem_union] at hi
      rcases hq with hq | hq
      exacts [hT q hq i hi.1, hT' q hq i hi.2]
    · obtain ⟨t, N, hN, hqN, -, -, hy⟩ := hρ.exists_finset q (hrsub p hq)
      exact ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hqN), t, fun y hyN i hi ↦
        eventually_of_mem (hN.mem_nhds hyN) fun z hz ↦ (hy z hz).1 i hi⟩
  choose T hT using hfin
  choose ε hε hεΩ using fun p : W ↦ exists_margin hW hg hΩo hΩ (hK p) (hrsub p)
  choose δ hδ hδε using fun p : W ↦ exists_margin_smul (F := F) hW (hρs p) (hK p) (hrsub p)
    (div_pos (hε p) (Nat.cast_add_one_pos (T p).card))
  choose h hh hhH hhδ using fun p : W ↦ exists_approximation_box hW hg hH hgH (hrsub p) (hδ p)
  let g' : E × V → F := fun x ↦ ∑ᶠ i, ρ i x • h i x
  refine ⟨g', ?_, fun q hq ↦ hρ.glue_mem_convex h hq.1 (convex_singleton (g q))
    fun i hi ↦ hhH i q hi hq.2, fun q hq t ht ↦ ?_⟩
  · have := hρ.contDiffOn_glue (g := h) isOpen_univ hWp fun i ↦ (hh i).mono inter_subset_left
    rwa [inter_univ] at this
  obtain ⟨t₀, N, hN, hqN, hNW, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum h hq
  have hsh : ∀ i ∈ t₀, IsSmoothAlongFibres (h i) N := fun i hi ↦
    (isSmoothAlongFibres_of_contDiffOn (hWp i) (hh i)).mono (hNU i hi)
  have hg'N : IsSmoothAlongFibres g' N :=
    (hρ.isSmoothAlongFibres_glue fun i ↦
      isSmoothAlongFibres_of_contDiffOn (hWp i) (hh i)).mono hNW
  have hgN := hg.mono hNW
  have hρh : ∀ i ∈ t₀, IsSmoothAlongFibres (fun x ↦ h i x - g x) N := fun i hi ↦
    IsSmoothAlongFibres.congr ((hsh i hi).add (hgN.comp_left (-ContinuousLinearMap.id ℝ F))) hN
      fun x _ ↦ by simp [sub_eq_add_neg]
  have hD : fibreJet g' q - fibreJet g q =
      ∑ i ∈ t₀, jetSMul (fibreJet (ρ i) q) (fibreJet (fun x ↦ h i x - g x) q) := by
    rw [← fibreJet_sub hN hg'N hgN hqN]
    have heq' : EqOn (fun x ↦ g' x - g x) (fun x ↦ ∑ i ∈ t₀, ρ i x • (h i x - g x)) N :=
      fun x hx ↦ by
        show g' x - g x = _
        rw [show g' x = _ from heq hx]
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum x hx, one_smul]
    rw [fibreJet_congr hN heq' hqN, fibreJet_sum t₀ hN (fun i hi ↦
      isSmoothAlongFibres_smul hN ((hρs i).mono hNW) (hρh i hi)) hqN]
    exact Finset.sum_congr rfl fun i hi ↦
      fibreJet_smul hN ((hρs i).mono hNW) (hρh i hi) hqN
  -- only the functions that are non-zero near the point contribute
  let R : Finset W := t₀.filter fun i ↦ ¬ ρ i =ᶠ[𝓝 q] 0
  have hD' : fibreJet g' q - fibreJet g q =
      ∑ i ∈ R, jetSMul (fibreJet (ρ i) q) (fibreJet (fun x ↦ h i x - g x) q) := by
    rw [hD, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    split_ifs with hc
    swap
    · rfl
    obtain ⟨O, hOz, hO, hqO⟩ := eventually_nhds_iff.1 hc
    rw [fibreJet_eq_zero hO hOz hqO, jetSMul_zero_left]
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hD', hR, Finset.sum_empty, smul_zero, add_zero]
    exact hΩ q hq
  -- the largest margin bounds the sum
  have hqi : ∀ i ∈ R, q ∈ Wp i := fun i hi ↦ hNU i (Finset.mem_filter.1 hi).1 hqN
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image R ε hR
  refine hεΩ i₀ q (hWK i₀ (hqi i₀ hi₀)) _ ?_
  have hterm : ∀ i ∈ R, ‖jetSMul (fibreJet (ρ i) q) (fibreJet (fun x ↦ h i x - g x) q)‖ <
      ε i₀ / R.card := by
    intro i hi
    refine (hδε i q (hWK i (hqi i hi)) _ ?_).trans_le ?_
    · rw [fibreJet_sub hN (hsh i (Finset.mem_filter.1 hi).1) hgN hqN]
      exact hhδ i q (hqi i hi)
    have hRT : R ⊆ T i := fun j hj ↦ by
      by_contra hjT
      exact (Finset.mem_filter.1 hj).2 (hT i q (hWK i (hqi i hi)) j hjT)
    exact div_le_div₀ (hε i₀).le (hmax i hi) (Nat.cast_pos.2 hR.card_pos)
      ((Nat.cast_le.2 (Finset.card_le_card hRT)).trans (le_add_of_nonneg_right zero_le_one))
  calc ‖t • (fibreJet g' q - fibreJet g q)‖
      ≤ ‖fibreJet g' q - fibreJet g q‖ := norm_smul_le_self ht _
    _ ≤ ∑ i ∈ R, ‖jetSMul (fibreJet (ρ i) q) (fibreJet (fun x ↦ h i x - g x) q)‖ := by
        rw [hD']
        exact norm_sum_le (E := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) _ _
    _ < ∑ i ∈ R, ε i₀ / R.card := Finset.sum_lt_sum_of_nonempty hR hterm
    _ = ε i₀ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.card_pos.ne')]

end HigherBord
