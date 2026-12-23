import Canon.CobordismGeneral.FramedFunctions.Proofs.Engine.Colours
import Canon.CobordismGeneral.FramedFunctions.Proofs.Engine.Compensation
import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Engine
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary

/-!
# The engine with several transverse variables

A family of labelled functions on the lines of `ℝ × ℝ^p`, continuous in parameters of a simplex and
with null zeros on the lines in a window, becomes valid in a smaller window over a compact set by
adding the derivative along the lines of a function which is small together with its derivative in
all the variables of the fibre.  Added to a time function this moves its derivative along the lines
to a valid one and changes the transverse derivatives little.

## Main results

* `CobordismGeneral.Engine.exists_engine`: the engine, over a simplex.
-/

open Set Filter Function Canon.Bordism MeasureTheory Metric
open CobordismLow
open CobordismLow.DimensionTwo (IsValidAt exists_bound_deriv_step)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Engine

variable {p d : ℕ}

/-- **The engine.** A family with null zeros on the lines over a compact set of parameters has a
function `h`, small with its derivative and zero outside a compact part of the window, and a label,
such that adding the derivative of `h` along the lines makes it valid in the inner window over `K`
and keeps it valid on `V`. -/
theorem exists_engine_tuples {f g : (ℝ × (Fin p → ℝ)) × (Fin d → ℝ) → ℝ}
    (hf : IsSmoothAlongFibres f univ)
    (hg : Continuous g) {V : Set ((ℝ × (Fin p → ℝ)) × (Fin d → ℝ))} (hV : IsCompact V)
    (hVv : ∀ q ∈ V, IsValidPoint f g q) {O K : Set ((Fin p → ℝ) × (Fin d → ℝ))} (hO : IsCompact O)
    (hK : IsCompact K) (hKO : K ⊆ interior O) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hnull : ∀ z ∈ O, volume {s | s ∈ Icc (-R) R ∧ f (linePoint s z) = 0} = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (h g' : (ℝ × (Fin p → ℝ)) × (Fin d → ℝ) → ℝ) (Z : Set ((ℝ × (Fin p → ℝ)) × (Fin d → ℝ))),
      IsSmoothAlongFibres h univ ∧ Continuous g' ∧ IsCompact Z ∧
      (∀ q ∈ Z, q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ interior O) ∧
      (∀ q ∉ Z, h q = 0 ∧ g' q = g q) ∧ (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) ∧
      ∀ q, q ∈ V ∨ (q.1.1 ∈ Icc (-r) r ∧ lineParam q ∈ K) →
        IsValidPoint (fun q ↦ f q + fibreDeriv h q (1, 0)) g' q := by
  obtain ⟨c₁, c₂, hrc, hc, hcR⟩ : ∃ c₁ c₂, r < c₁ ∧ c₁ < c₂ ∧ c₂ < R :=
    ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith, by linarith, by linarith⟩
  let Φ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - c₁) / (c₂ - c₁))
  have hΦ : ContDiff ℝ ∞ Φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hΦ₀ : ∀ s ≤ c₁, Φ s = 0 := fun s hs ↦ Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hΦ₁ : ∀ s, c₂ ≤ s → Φ s = 1 := fun s hs ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  obtain ⟨C, hC⟩ := exists_bound_deriv_step hΦ hΦ₀ hΦ₁
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  obtain ⟨η, hη, hmargin⟩ := exists_margin hf hg (contDiff_infty_iff_deriv.1 hΦ).2 hV hVv
  obtain ⟨ε₀, hε₀, hε₀η, hε₀2, hε₀C⟩ : ∃ e > 0, e ≤ η ∧ 2 * e ≤ ε ∧ (C + 3) * e ≤ ε :=
    ⟨min η (min (ε / 2) (ε / (C + 3))), by positivity, min_le_left _ _,
      by linarith [(min_le_right η (min (ε / 2) (ε / (C + 3)))).trans (min_le_left _ _)],
      (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨f', g', Z, hf', hg', hZ, hZO, hZV, heq, hval, hsmall, hint⟩ :=
    exists_valid_family hf hg hV hVv hO hK hKO hrR hnull hε₀
  let D : (ℝ × (Fin p → ℝ)) × (Fin d → ℝ) → ℝ := fun q ↦ f' q - f q
  have hD : IsSmoothAlongFibres D univ :=
    IsSmoothAlongFibres.comp_contDiff (f := fun q ↦ (f' q, f q))
      (g := fun v : ℝ × ℝ ↦ v.1 - v.2) (contDiff_fst.sub contDiff_snd)
      (hf'.prodMk hf) isOpen_univ
  have hDx : ∀ q v, fibreDeriv D q (0, v) = fibreDeriv f' q (0, v) - fibreDeriv f q (0, v) :=
    fun q v ↦ (hasDerivAt_transverse hD q.1.1 q.1.2 v q.2).unique
      ((hasDerivAt_transverse hf' q.1.1 q.1.2 v q.2).sub
        (hasDerivAt_transverse hf q.1.1 q.1.2 v q.2))
  obtain ⟨h, Z', hh, hZ', hZZ', hZ'O, hzero, hbd, hder⟩ :=
    exists_compensation hD hΦ (R := R) (c₁ := c₁) (c₂ := c₂)
      ⟨by linarith, by linarith⟩ ⟨by linarith, hcR⟩ hΦ₀ hΦ₁
      (fun s ↦ abs_le.2 ⟨neg_one_lt_zero.le.trans (Real.smoothTransition.nonneg _),
        Real.smoothTransition.le_one _⟩)
      (fun s ↦ (hC s).1) hZ hZO (fun q hq ↦ sub_eq_zero.2 (heq q hq).1) hε₀.le hsmall
      fun z v hv ↦ ⟨(hint z v hv).1, fun u ↦ by simpa only [hDx] using (hint z v hv).2 u⟩
  refine ⟨h, g', Z', hh, hg', hZ', hZ'O,
    fun q hq ↦ ⟨hzero q hq, (heq q fun hc ↦ hq (hZZ' hc)).2⟩,
    fun q ↦ ⟨(hbd q).1.trans hε₀2, (hbd q).2.trans hε₀C⟩, fun q hq ↦ ?_⟩
  -- along the line the change is the change of the family less a multiple of the step
  let I : ℝ := linePrimitive (-R) D (linePoint R (lineParam q))
  have hI : |I| ≤ η :=
    ((hint (lineParam q) R ⟨by linarith, le_rfl⟩).1).trans hε₀η
  have hline : ∀ u, f (linePoint u (lineParam q)) +
      fibreDeriv h (linePoint u (lineParam q)) (1, 0) =
        f' (linePoint u (lineParam q)) - I * deriv Φ u := fun u ↦ by
    rw [hder]
    simp only [D, I, linePoint, lineParam]
    ring
  rcases hq with hq | ⟨hqs, hqK⟩
  · have hqZ : q ∉ Z := fun hc ↦ Set.disjoint_left.1 hZV hc hq
    refine IsValidAt.congr (hmargin I hI q hq) ?_ (heq q hqZ).2
    filter_upwards [((continuous_linePoint.comp (Continuous.prodMk_left (lineParam q))).tendsto'
      q.1.1 q rfl).eventually (hZ.isClosed.isOpen_compl.mem_nhds hqZ)] with u hu
    exact (hline u).trans (by rw [(heq (linePoint u (lineParam q)) hu).1]; rfl)
  · refine IsValidAt.congr (hval (lineParam q) hqK q.1.1 hqs) ?_ rfl
    refine (gt_mem_nhds (show q.1.1 < c₁ by linarith [hqs.2])).mono fun u hu ↦ ?_
    exact (hline u).trans (by rw [(hC u).2 hu, mul_zero, sub_zero]; rfl)

/-- **The engine, over a simplex.** The simplex is a retract of the space of its tuples, so the
engine applies to parameters in a simplex, with compact sets of them. -/
theorem exists_engine {l : ℕ} {f g : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hf : IsSmoothAlongFibres f univ) (hg : Continuous g)
    {V : Set ((ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)))} (hV : IsCompact V)
    (hVv : ∀ q ∈ V, IsValidPoint f g q) {O K : Set ((Fin p → ℝ) × stdSimplex ℝ (Fin (l + 1)))}
    (hO : IsCompact O) (hK : IsCompact K) (hKO : K ⊆ interior O) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R)
    (hnull : ∀ z ∈ O, volume {s | s ∈ Icc (-R) R ∧ f (linePoint s z) = 0} = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (h g' : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ)
      (Z : Set ((ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)))),
      IsSmoothAlongFibres h univ ∧ Continuous g' ∧ IsCompact Z ∧
      (∀ q ∈ Z, q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ interior O) ∧
      (∀ q ∉ Z, h q = 0 ∧ g' q = g q) ∧ (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) ∧
      ∀ q, q ∈ V ∨ (q.1.1 ∈ Icc (-r) r ∧ lineParam q ∈ K) →
        IsValidPoint (fun q ↦ f q + fibreDeriv h q (1, 0)) g' q := by
  obtain ⟨π, hπ⟩ := exists_retraction_stdSimplex l
  let T := stdSimplex ℝ (Fin (l + 1))
  let up : (ℝ × (Fin p → ℝ)) × T → (ℝ × (Fin p → ℝ)) × (Fin (l + 1) → ℝ) := fun q ↦ (q.1, q.2.1)
  let upz : (Fin p → ℝ) × T → (Fin p → ℝ) × (Fin (l + 1) → ℝ) := fun z ↦ (z.1, z.2.1)
  let down : (Fin p → ℝ) × (Fin (l + 1) → ℝ) → (Fin p → ℝ) × T := fun z ↦ (z.1, π z.2)
  have hup : Continuous up := by fun_prop
  have hupz : Continuous upz := by fun_prop
  have hdown : Continuous down := by fun_prop
  have hemb : Topology.IsClosedEmbedding up :=
    .prodMap .id (isClosed_stdSimplex ℝ (Fin (l + 1))).isClosedEmbedding_subtypeVal
  let f₁ : (ℝ × (Fin p → ℝ)) × (Fin (l + 1) → ℝ) → ℝ := fun q ↦ f (q.1, π q.2)
  let g₁ : (ℝ × (Fin p → ℝ)) × (Fin (l + 1) → ℝ) → ℝ := fun q ↦ g (q.1, π q.2)
  have hf₁ : IsSmoothAlongFibres f₁ univ := hf.pullback π.continuous
  have hg₁ : Continuous g₁ := hg.comp (by fun_prop)
  have hval : ∀ (F G : (ℝ × (Fin p → ℝ)) × T → ℝ) q,
      IsValidPoint (fun q ↦ F (q.1, π q.2)) (fun q ↦ G (q.1, π q.2)) (up q) ↔
        IsValidPoint F G q := fun F G q ↦ by
    simp only [IsValidPoint, linePoint, lineParam, up, hπ]
  -- the tuples over the parameters, in a bounded set
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hupz.continuousOn
  let O₁ : Set ((Fin p → ℝ) × (Fin (l + 1) → ℝ)) := down ⁻¹' O ∩ closedBall 0 (M + 1)
  have hO₁ : IsCompact O₁ := (isCompact_closedBall _ _).inter_left (hO.isClosed.preimage hdown)
  have hKO₁ : upz '' K ⊆ interior O₁ := by
    rintro _ ⟨z, hz, rfl⟩
    refine interior_maximal (s := O₁) (t := down ⁻¹' interior O ∩ ball 0 (M + 1))
      (inter_subset_inter (preimage_mono interior_subset) ball_subset_closedBall)
      ((isOpen_interior.preimage hdown).inter isOpen_ball) ⟨?_, ?_⟩
    · change (z.1, π z.2.1) ∈ interior O
      rw [hπ]
      exact hKO hz
    · exact mem_ball_zero_iff.2 (by linarith [hM z hz])
  obtain ⟨h₁, g'₁, Z₁, hh₁, hg'₁, hZ₁, hZO, hoff, hsmall, hvalid⟩ := exists_engine_tuples hf₁ hg₁
    (hV.image hup) (by
      rintro _ ⟨q, hq, rfl⟩
      exact (hval f g q).2 (hVv q hq))
    hO₁ (hK.image hupz) hKO₁ hr hrR (fun z hz ↦ hnull _ hz.1) hε
  refine ⟨fun q ↦ h₁ (up q), fun q ↦ g'₁ (up q), up ⁻¹' Z₁, hh₁.pullback continuous_subtype_val,
    hg'₁.comp hup, hemb.isCompact_preimage hZ₁, fun q hq ↦ ⟨(hZO _ hq).1, ?_⟩,
    fun q hq ↦ ⟨(hoff _ hq).1, (hoff _ hq).2.trans (by simp only [g₁, up, hπ])⟩,
    fun q ↦ hsmall (up q), fun q hq ↦ ?_⟩
  · refine interior_maximal (s := O) (t := upz ⁻¹' interior O₁) (fun z hz ↦ ?_)
      (isOpen_interior.preimage hupz) (hZO _ hq).2
    have := (interior_subset hz).1
    simpa [down, upz, hπ] using this
  · have hq' : up q ∈ up '' V ∨ ((up q).1.1 ∈ Icc (-r) r ∧ lineParam (up q) ∈ upz '' K) :=
      hq.imp (mem_image_of_mem up) fun h ↦ ⟨h.1, lineParam q, h.2, rfl⟩
    have := hvalid _ hq'
    simp only [IsValidPoint, linePoint, lineParam, up, f₁, hπ] at this ⊢
    exact this

end CobordismGeneral.Engine
