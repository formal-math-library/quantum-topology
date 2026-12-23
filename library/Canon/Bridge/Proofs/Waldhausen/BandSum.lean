/-
Cutting a core open along an arc of a crossing core.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Counting
import Canon.Bridge.Proofs.Waldhausen.BandSum.Null

/-!
# Band sums

An arc of the core of a band `g` which leaves and reaches the core of a band `a` on the same side
cuts the latter into two loops.  Pushed off `a` they are the cores of two bands, which cross other
cores together as often as that of `a` and that of `g` twice less.

## Main definitions

* `WaldhausenSphere.Band.IsBandSum`: what two such bands satisfy.

## Main results

* `WaldhausenSphere.Band.exists_bandSum`: they exist.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere.Band

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- The bands `l₁`, `l₂` cut the core of `a` open along the arc `[v₀, v₁]` of that of `g`. -/
structure IsBandSum {ι : Type*} (a g : Band h) (v₀ v₁ : ℝ) (K : ι → Band h) (O : Set N)
    (l₁ l₂ : Band h) : Prop where
  core_subset : l₁.core ⊆ O ∧ l₂.core ⊆ O
  disjoint : Disjoint l₁.core l₂.core
  disjoint_core : Disjoint l₁.core a.core ∧ Disjoint l₂.core a.core
  disjoint_arc : Disjoint l₁.core ((fun v : ℝ => g.strip (0, v)) '' Icc v₀ v₁) ∧
    Disjoint l₂.core ((fun v : ℝ => g.strip (0, v)) '' Icc v₀ v₁)
  transverse : g.IsTransverse l₁ ∧ g.IsTransverse l₂
  transverse_family : ∀ i, (K i).IsTransverse l₁ ∧ (K i).IsTransverse l₂
  ncard_family : ∀ i, ((K i).core ∩ l₁.core).ncard + ((K i).core ∩ l₂.core).ncard =
    ((K i).core ∩ a.core).ncard
  ncard_le : (g.core ∩ l₁.core).ncard + (g.core ∩ l₂.core).ncard + 2 ≤ (g.core ∩ a.core).ncard
  homotopic : ∃ y₀ y₁ : ℝ, y₀ < y₁ ∧ y₁ < y₀ + 1 ∧ a.strip (0, y₀) = g.strip (0, v₀) ∧
    a.strip (0, y₁) = g.strip (0, v₁) ∧
    PeriodicHomotopic ({x | h x = 0} ∩ O) (fun t => l₁.strip (0, t)) (arcLoop a g y₀ y₁ v₁ v₀) ∧
    PeriodicHomotopic ({x | h x = 0} ∩ O) (fun t => l₂.strip (0, t))
      (arcLoop a g y₁ (y₀ + 1) v₀ v₁)
  isNullIn : ∀ A : Set N, {x | h x = 0} ∩ O ⊆ A → l₁.IsNullIn A → l₂.IsNullIn A → a.IsNullIn A

/-- Transversality only sees the core curve. -/
theorem IsTransverse.congr_left {g g' b : Band h} (hg : g'.IsTransverse b)
    (h : ∀ u, g'.strip (0, u) = g.strip (0, u)) : g.IsTransverse b := by
  rw [isTransverse_iff_strip] at hg ⊢
  intro y v he
  rw [← funext h]
  exact hg y v ((h y).trans he)

/-- Band sums only see the core curve of the guiding band. -/
theorem IsBandSum.congr_guide {ι : Type*} {a g g' : Band h} {v₀ v₁ : ℝ} {K : ι → Band h}
    {O : Set N} {l₁ l₂ : Band h} (H : IsBandSum a g' v₀ v₁ K O l₁ l₂)
    (h : ∀ u, g'.strip (0, u) = g.strip (0, u)) : IsBandSum a g v₀ v₁ K O l₁ l₂ := by
  have hc : g'.core = g.core := by rw [← range_strip_zero, ← range_strip_zero, funext h]
  have hloop : ∀ p q r s t, arcLoop a g' p q r s t = arcLoop a g p q r s t := fun p q r s t => by
    simp only [arcLoop, h]
  obtain ⟨y₀, y₁, h1, h2, h3, h4, h5, h6⟩ := H.homotopic
  refine ⟨H.core_subset, H.disjoint, H.disjoint_core, ?_,
    ⟨H.transverse.1.congr_left h, H.transverse.2.congr_left h⟩, H.transverse_family,
    H.ncard_family, hc ▸ H.ncard_le, ⟨y₀, y₁, h1, h2, h3.trans (h v₀), h4.trans (h v₁), ?_, ?_⟩,
    H.isNullIn⟩
  · simpa only [h] using H.disjoint_arc
  · rwa [funext (hloop _ _ _ _)] at h5
  · rwa [funext (hloop _ _ _ _)] at h6

/-- Band sums only see the core of the band cut open. -/
theorem IsBandSum.of_flip {ι : Type*} {a g : Band h} {v₀ v₁ : ℝ} {K : ι → Band h} {O : Set N}
    {l₁ l₂ : Band h} (H : IsBandSum a.flip g v₀ v₁ K O l₁ l₂) : IsBandSum a g v₀ v₁ K O l₁ l₂ := by
  have hloop : ∀ p q r s t, arcLoop a.flip g p q r s t = arcLoop a g p q r s t := fun p q r s t =>
    by
    simp only [arcLoop, strip_flip, neg_zero]
  obtain ⟨y₀, y₁, h1, h2, h3, h4, h5, h6⟩ := H.homotopic
  rw [strip_flip, neg_zero] at h3 h4
  refine ⟨H.core_subset, H.disjoint, a.core_flip ▸ H.disjoint_core, H.disjoint_arc, H.transverse,
    H.transverse_family, fun i => a.core_flip ▸ H.ncard_family i, a.core_flip ▸ H.ncard_le,
    ⟨y₀, y₁, h1, h2, h3, h4, ?_, ?_⟩, fun A hA n₁ n₂ => (H.isNullIn A hA n₁ n₂).congr fun z hz =>
      ?_⟩
  · rwa [funext (hloop _ _ _ _)] at h5
  · rwa [funext (hloop _ _ _ _)] at h6
  · obtain ⟨y, rfl, hy⟩ := a.flip.exists_strip_eq (mem_sphere_zero_iff_norm.1 hz)
    rw [← hy, strip_flip, neg_zero, strip_zero, Circle.coe_exp]
    congr 2
    push_cast
    ring

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The band sum when `g` is on its positive side just after the first end on the core of `a`. -/
private theorem exists_bandSum_of_slope (o : Manifold.Orientation (𝓡 3) N)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {a g : Band h} (hag : a.IsTransverse g) (Ta : a.Tube) (Tg : g.Tube) {v₀ v₁ y₀ y₁ : ℝ}
    (hv : v₀ < v₁) (hv' : v₁ < v₀ + 1) (hy : y₀ < y₁) (hy' : y₁ < y₀ + 1)
    (h₀ : a.strip (0, y₀) = g.strip (0, v₀)) (h₁ : a.strip (0, y₁) = g.strip (0, v₁))
    (hint : ∀ v ∈ Ioo v₀ v₁, g.strip (0, v) ∉ a.core)
    (hX₀ : 0 < deriv (fun u => Ta.radial (g.strip (0, u))) v₀)
    (hX₁ : deriv (fun u => Ta.radial (g.strip (0, u))) v₁ < 0)
    (hU₀ : 0 < deriv (fun u => Tg.radial (a.strip (0, u))) y₀)
    {ι : Type*} [Finite ι] {K : ι → Band h} (hKa : ∀ i, (K i).IsTransverse a)
    (hKg : ∀ i, Disjoint (K i).core g.core)
    {O : Set N} (hO : IsOpen O) (haO : a.core ⊆ O)
    (hgO : (fun v : ℝ => g.strip (0, v)) '' Icc v₀ v₁ ⊆ O) :
    ∃ l₁ l₂ : Band h, IsBandSum a g v₀ v₁ K O l₁ l₂ := by
  have hl0 : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hU₁ : deriv (fun u => Tg.radial (a.strip (0, u))) y₁ < 0 := by
    have hp := Ta.mul_deriv_radial_pos o Tg hag h₀ h₁
    by_contra! hle
    nlinarith [mul_pos hX₀ hU₀, mul_nonpos_of_nonpos_of_nonneg hX₁.le hle]
  have hA : Continuous fun y => a.strip (0, y) := continuous_iff_continuousAt.2 fun y =>
    (a.contMDiffAt_strip_line hl0 (g := fun u => u) (t := y) contDiffAt_id).continuousAt
  have hgc : Continuous fun v => g.strip (0, v) := continuous_iff_continuousAt.2 fun v =>
    (g.contMDiffAt_strip_line hl0 (g := fun u => u) (t := v) contDiffAt_id).continuousAt
  have hper : ∀ y, a.strip (0, y + 1) = a.strip (0, y) := fun y => by
    simpa using a.strip_add_int 0 y 1
  -- the guides of the two loops
  set g₁ := g.reverse
  set g₂ := g.flip
  obtain ⟨T₁⟩ := exists_tube hh hreg g₁
  obtain ⟨T₂⟩ := exists_tube hh hreg g₂
  have hs₁ : ∀ p : ℝ × ℝ, g₁.strip (1 * p.1, -1 * p.2) = g.strip p := fun p => by
    simp [g₁, strip_reverse]
  have hs₂ : ∀ p : ℝ × ℝ, g₂.strip (-1 * p.1, 1 * p.2) = g.strip p := fun p => by
    simp [g₂, strip_flip]
  have hcg : ∀ y v : ℝ, a.strip (0, y) = g.strip (0, v) → a.strip (0, y) ∈ g.core := fun y v he =>
    he ▸ g.range_strip_zero ▸ mem_range_self v
  obtain ⟨d₁₀, e₁₀⟩ := Tg.deriv_radial_eq T₁ hs₁ (hcg _ _ h₀)
  obtain ⟨d₁₁, e₁₁⟩ := Tg.deriv_radial_eq T₁ hs₁ (hcg _ _ h₁)
  obtain ⟨d₂₁, e₂₁⟩ := Tg.deriv_radial_eq T₂ hs₂ (hcg _ _ h₁)
  obtain ⟨d₂₀, e₂₀⟩ := Tg.deriv_radial_eq T₂ hs₂ (y := y₀ + 1)
    (hcg _ _ ((hper y₀).trans h₀))
  have hU' : deriv (fun u => Tg.radial (a.strip (0, u))) (y₀ + 1) =
      deriv (fun u => Tg.radial (a.strip (0, u))) y₀ := by
    conv_rhs => rw [show (fun u => Tg.radial (a.strip (0, u))) =
      fun u => Tg.radial (a.strip (0, u + 1)) from funext fun u => by rw [hper]]
    rw [deriv_comp_add_const (f := fun u => Tg.radial (a.strip (0, u)))]
  rw [one_mul] at e₁₀ e₁₁
  rw [hU', neg_one_mul] at e₂₀
  rw [neg_one_mul] at e₂₁
  -- the cores to be avoided
  set Kc : Set N := ⋃ i, (K i).core
  have hKc : IsClosed Kc := isClosed_iUnion_of_finite fun i => (K i).isCompact_core.isClosed
  have hKcg : ∀ x ∈ g.core, x ∉ Kc := fun x hx hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact Set.disjoint_left.1 (hKg i) hi hx
  have hend : ∀ {c : Band h} (T : c.Tube) {σ y : ℝ}, a.strip (0, y) ∈ T.dom →
      a.strip (0, y) ∈ g.core → 0 < σ * deriv (fun u => T.radial (a.strip (0, u))) y →
      ∀ᶠ u in 𝓝 y, a.strip (0, u) ∈ T.dom ∧
        0 < σ * deriv (fun u => T.radial (a.strip (0, u))) u ∧ a.strip (0, u) ∉ Kc :=
    fun {c} T {σ y} hd hc hs => by
    filter_upwards [((Continuous.prodMk_right (0 : ℝ)).tendsto y).eventually
        (T.eventually_slope_pos σ hd hs),
      hA.continuousAt.eventually_mem (hKc.isOpen_compl.mem_nhds (hKcg _ hc))] with u hu hu'
    exact ⟨hu.2.1, hu.2.2, hu'⟩
  have P₁₀ := hend T₁ (σ := 1) d₁₀ (hcg _ _ h₀) (by rw [one_mul, e₁₀]; exact hU₀)
  have P₁₁ := hend T₁ (σ := -1) d₁₁ (hcg _ _ h₁) (by rw [e₁₁]; linarith)
  have P₂₁ := hend T₂ (σ := 1) d₂₁ (hcg _ _ h₁) (by rw [one_mul, e₂₁]; linarith)
  have P₂₀ := hend T₂ (σ := -1) d₂₀ (hcg _ _ ((hper y₀).trans h₀)) (by rw [e₂₀]; linarith)
  have hgrow : ∀ {P : ℝ → Prop} {y : ℝ}, (∀ᶠ u in 𝓝 y, P u) →
      ∀ᶠ δ in 𝓝 (0 : ℝ), (∀ u ∈ Icc y (y + δ), P u) ∧ ∀ u ∈ Icc (y - δ) y, P u :=
    fun {P y} hP => by
    have hp : ∀ u, u = y → ∀ᶠ p in 𝓝 ((0 : ℝ), u), P p.2 := fun u hu =>
      hu ▸ (continuous_snd.tendsto ((0 : ℝ), y)).eventually hP
    exact (eventually_forall_Icc (P := fun _ u => P u) continuousAt_const (by fun_prop) (by simp)
      fun u hu => hp u (by simpa [eq_comm] using hu)).and
      (eventually_forall_Icc (P := fun _ u => P u) (by fun_prop) continuousAt_const (by simp)
      fun u hu => hp u (by simpa [eq_comm] using hu))
  obtain ⟨δ, ⟨⟨hP₁₀, -⟩, ⟨-, hP₁₁⟩, ⟨hP₂₁, -⟩, ⟨-, hP₂₀⟩, hδ₁, hδ₂⟩, hδ⟩ :=
    ((((hgrow P₁₀).and ((hgrow P₁₁).and ((hgrow P₂₁).and ((hgrow P₂₀).and
      (((tendsto_id (α := ℝ)).eventually_lt_const (show 0 < (y₁ - y₀) / 2 by linarith)).and
        ((tendsto_id (α := ℝ)).eventually_lt_const
          (show 0 < (y₀ + 1 - y₁) / 2 by linarith))))))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  simp only [id] at hδ₁ hδ₂
  have hδ : 0 < δ := hδ
  set M₁ : Set ℝ := Icc (y₀ + δ) (y₁ - δ)
  set M₂ : Set ℝ := Icc (y₁ + δ) (y₀ + 1 - δ)
  set E₁ : Set ℝ := Icc y₀ (y₀ + δ) ∪ Icc (y₁ - δ) y₁
  set E₂ : Set ℝ := Icc y₁ (y₁ + δ) ∪ Icc (y₀ + 1 - δ) (y₀ + 1)
  -- the neighbourhoods of the arc and of the ends
  set Γ : Set N := (fun v => g.strip (0, v)) '' Icc v₀ v₁
  have hΓ : IsCompact Γ := isCompact_Icc.image hgc
  have hsep : ∀ (E M : Set ℝ), IsCompact E → IsCompact M → M ⊆ Ioo y₀ (y₀ + 1) → y₁ ∉ M →
      E ⊆ Icc y₀ (y₀ + 1) → Disjoint E M → ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧
        Γ ⊆ U ∧ (∀ y ∈ E, a.strip (0, y) ∈ U) ∧ (∀ y ∈ M, a.strip (0, y) ∈ V) ∧ Disjoint U V := by
    intro E M hE hM hMI hy1 hEI hEM
    have hd : Disjoint (Γ ∪ (fun y => a.strip (0, y)) '' E) ((fun y => a.strip (0, y)) '' M) := by
      rw [Set.disjoint_left]
      rintro x hx ⟨y, hyM, rfl⟩
      obtain ⟨l1, l2⟩ := hMI hyM
      rcases hx with ⟨v, hv1, he⟩ | ⟨u, hu, he⟩
      · rcases hv1.1.eq_or_lt with rfl | hv2
        · exact l1.ne (a.eq_of_strip_eq hl0 (h₀.trans he) (by linarith) (by linarith))
        rcases hv1.2.eq_or_lt with rfl | hv3
        · exact hy1 ((a.eq_of_strip_eq hl0 (h₁.trans he) (by linarith) (by linarith)) ▸ hyM)
        exact hint v ⟨hv2, hv3⟩ (a.range_strip_zero ▸ ⟨y, he.symm⟩)
      · obtain ⟨u1, u2⟩ := hEI hu
        exact Set.disjoint_left.1 hEM hu
          ((a.eq_of_strip_eq hl0 he (by linarith) (by linarith)) ▸ hyM)
    obtain ⟨U, V, hU, hV, hU', hV', hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hΓ.union (hE.image hA)) (hM.image hA) hd
    exact ⟨U, V, hU, hV, subset_union_left.trans hU', fun y hy => hU' (Or.inr ⟨y, hy, rfl⟩),
      fun y hy => hV' ⟨y, hy, rfl⟩, hUV⟩
  obtain ⟨U₁, V₁, hU₁o, hV₁o, hΓU₁, hEU₁, hMV₁, hUV₁⟩ := hsep E₁ M₂
    (isCompact_Icc.union isCompact_Icc) isCompact_Icc
    (fun y h => ⟨by linarith [h.1], by linarith [h.2]⟩) (fun h => by linarith [h.1])
    (union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) (by
        linarith)))
    (by
      rw [Set.disjoint_left]
      rintro y (h | h) h' <;> linarith [h.1, h.2, h'.1, h'.2])
  obtain ⟨U₂, V₂, hU₂o, hV₂o, hΓU₂, hEU₂, hMV₂, hUV₂⟩ := hsep E₂ M₁
    (isCompact_Icc.union isCompact_Icc) isCompact_Icc
    (fun y h => ⟨by linarith [h.1], by linarith [h.2]⟩) (fun h => by linarith [h.2])
    (union_subset (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith)
        le_rfl))
    (by
      rw [Set.disjoint_left]
      rintro y (h | h) h' <;> linarith [h.1, h.2, h'.1, h'.2])
  have haA : ∀ y, a.strip (0, y) ∈ a.core := fun y => a.range_strip_zero ▸ mem_range_self y
  have hgG : ∀ v, g.strip (0, v) ∈ g.core := fun v => g.range_strip_zero ▸ mem_range_self v
  set W₁ : Set N := U₁ ∩ (O ∩ Kcᶜ)
  set W₂ : Set N := U₂ ∩ (O ∩ Kcᶜ)
  -- the two loops
  have hΓ₁ : (fun w => g₁.strip (0, w)) '' Icc (-v₁) (-v₀) = Γ := by
    simp only [g₁, strip_reverse, Γ]
    rw [← image_image (fun v => g.strip (0, v)) Neg.neg]
    simp
  have hg₁ : ∀ w, g₁.strip (0, w) = g.strip (0, -w) := fun w => by simp [g₁, strip_reverse]
  have hg₂ : ∀ w, g₂.strip (0, w) = g.strip (0, w) := fun w => by simp [g₂, strip_flip]
  have L₁ := exists_loop o hh hreg Ta T₁ hag.reverse_right (ya := y₀) (yb := y₁) (wa := -v₁)
    (wb := -v₀) (δ := δ) hy hy' (by linarith) (by linarith) hδ (by linarith)
    (by rw [hg₁, neg_neg, h₁]) (by rw [hg₁, neg_neg, h₀])
    (by simp only [hg₁, deriv_comp_neg (f := fun u => Ta.radial (g.strip (0, u))), neg_neg]
        linarith)
    (by simp only [hg₁, deriv_comp_neg (f := fun u => Ta.radial (g.strip (0, u))), neg_neg]
        linarith)
    (fun w hw1 => by rw [hg₁]; exact hint _ ⟨by linarith [hw1.2], by linarith [hw1.1]⟩)
    (fun y h => ⟨(hP₁₀ y h).1, by simpa using (hP₁₀ y h).2.1⟩)
    (fun y h => ⟨(hP₁₁ y h).1, by simpa using (hP₁₁ y h).2.1⟩)
    (W := W₁) (O := O) (hU₁o.inter (hO.inter hKc.isOpen_compl)) hO (fun x hx => hx.2.1)
    (fun w hw1 => by
      have hm : g₁.strip (0, w) ∈ Γ := hΓ₁ ▸ mem_image_of_mem _ hw1
      exact ⟨hΓU₁ hm, hgO hm, hKcg _ (by rw [hg₁]; exact hgG _)⟩)
    (fun y hy1 => ⟨hEU₁ y hy1, haO (haA y),
      hy1.elim (fun h => (hP₁₀ y h).2.2) fun h => (hP₁₁ y h).2.2⟩)
    (fun y _ => haO (haA y))
  have L₂ := exists_loop o hh hreg Ta T₂ hag.flip_right (ya := y₁) (yb := y₀ + 1) (wa := v₀)
    (wb := v₁) (δ := δ) hy' (by linarith) hv hv' hδ (by linarith)
    (by rw [hg₂, hper, h₀]) (by rw [hg₂, h₁])
    (by simpa only [hg₂] using hX₀) (by simpa only [hg₂] using hX₁)
    (fun w hw1 => by rw [hg₂]; exact hint w hw1)
    (fun y h => ⟨(hP₂₁ y h).1, by simpa using (hP₂₁ y h).2.1⟩)
    (fun y h => ⟨(hP₂₀ y h).1, by simpa using (hP₂₀ y h).2.1⟩)
    (W := W₂) (O := O) (hU₂o.inter (hO.inter hKc.isOpen_compl)) hO (fun x hx => hx.2.1)
    (fun w hw1 => by
      have hm : g₂.strip (0, w) ∈ Γ := by rw [hg₂]; exact mem_image_of_mem _ hw1
      exact ⟨hΓU₂ hm, hgO hm, hKcg _ (by rw [hg₂]; exact hgG _)⟩)
    (fun y hy1 => ⟨hEU₂ y hy1, haO (haA y),
      hy1.elim (fun h => (hP₂₁ y h).2.2) fun h => (hP₂₀ y h).2.2⟩)
    (fun y _ => haO (haA y))
  -- the ends meet the core of `g` only at the two crossings
  have honly : ∀ {c : Band h} (T : c.Tube) (σ : ℝ) {l r z : ℝ}, z ∈ Icc l r →
      a.strip (0, z) ∈ c.core →
      (∀ u ∈ Icc l r, a.strip (0, u) ∈ T.dom ∧
        0 < σ * deriv (fun u => T.radial (a.strip (0, u))) u ∧ a.strip (0, u) ∉ Kc) →
      ∀ u ∈ Icc l r, a.strip (0, u) ∈ c.core → u = z := fun {c} T σ {l r z} hz hzc hP u hu huc =>
    (T.strictMonoOn_radial σ fun w hw => ⟨hl0, (hP w hw).1, (hP w hw).2.1⟩).injOn hu hz (by
      simp only [((T.mem_core_iff (a.map_strip (p := (0, u)) hl0)).1 huc).2,
        ((T.mem_core_iff (a.map_strip (p := (0, z)) hl0)).1 hzc).2])
  have hc₁ : g₁.core = g.core := g.core_reverse
  have hc₂ : g₂.core = g.core := g.core_flip
  have o₁₀ := honly T₁ 1 (left_mem_Icc.2 (by linarith)) (hc₁ ▸ hcg _ _ h₀) hP₁₀
  have o₁₁ := honly T₁ (-1) (right_mem_Icc.2 (by linarith)) (hc₁ ▸ hcg _ _ h₁) hP₁₁
  have o₂₁ := honly T₂ 1 (left_mem_Icc.2 (by linarith)) (hc₂ ▸ hcg _ _ h₁) hP₂₁
  have o₂₀ := honly T₂ (-1) (right_mem_Icc.2 (by linarith))
    (hc₂ ▸ hcg _ _ ((hper y₀).trans h₀)) hP₂₀
  rw [hc₁] at o₁₀ o₁₁
  rw [hc₂] at o₂₁ o₂₀
  -- crossings with the parallels
  have hlevel : ∀ (k : Band h) (T : k.Tube), a.IsTransverse k →
      a.strip (0, y₀ + δ) ∉ k.core → a.strip (0, y₁ - δ) ∉ k.core →
      a.strip (0, y₁ + δ) ∉ k.core → a.strip (0, y₀ + 1 - δ) ∉ k.core →
      ({y ∈ M₁ | a.strip (0, y) ∈ k.core}.Finite ∧ {y ∈ M₂ | a.strip (0, y) ∈ k.core}.Finite) ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ M : Set ℝ, (M = M₁ ∨ M = M₂) →
        {y ∈ M | a.strip (ε, y) ∈ k.core}.ncard = {y ∈ M | a.strip (0, y) ∈ k.core}.ncard ∧
        ∀ y ∈ M, a.strip (ε, y) ∈ k.core →
          a.strip (ε, y) ∈ T.dom ∧ deriv (fun u => T.radial (a.strip (ε, u))) y ≠ 0 :=
    fun k T hak c1 c2 c3 c4 => by
    obtain ⟨f1, e1⟩ := T.eventually_level hak c1 c2
    obtain ⟨f2, e2⟩ := T.eventually_level hak c3 c4
    refine ⟨⟨f1, f2⟩, ?_⟩
    filter_upwards [e1, e2] with ε u1 u2 M hM
    rcases hM with rfl | rfl
    exacts [⟨u1.2.2.1, u1.2.2.2⟩, ⟨u2.2.2.1, u2.2.2.2⟩]
  have gne : ∀ {u z : ℝ}, u ≠ z → (a.strip (0, u) ∈ g.core → u = z) → a.strip (0, u) ∉ g.core :=
    fun hne hh' hm => hne (hh' hm)
  obtain ⟨⟨fg₁, fg₂⟩, Eg⟩ := hlevel g Tg hag
    (gne (by linarith) (o₁₀ _ (right_mem_Icc.2 (by linarith))))
    (gne (by linarith) (o₁₁ _ (left_mem_Icc.2 (by linarith))))
    (gne (by linarith) (o₂₁ _ (right_mem_Icc.2 (by linarith))))
    (gne (by linarith) (o₂₀ _ (left_mem_Icc.2 (by linarith))))
  have hKend : ∀ i y, y ∈ E₁ ∪ E₂ → a.strip (0, y) ∉ (K i).core := fun i y hy1 hm => by
    rcases hy1 with (h | h) | (h | h)
    exacts [(hP₁₀ y h).2.2 (mem_iUnion.2 ⟨i, hm⟩), (hP₁₁ y h).2.2 (mem_iUnion.2 ⟨i, hm⟩),
      (hP₂₁ y h).2.2 (mem_iUnion.2 ⟨i, hm⟩), (hP₂₀ y h).2.2 (mem_iUnion.2 ⟨i, hm⟩)]
  have TK := fun i => (exists_tube hh hreg (K i)).some
  have HK := fun i => hlevel (K i) (TK i) (hKa i).symm
    (hKend i _ (Or.inl (Or.inl (right_mem_Icc.2 (by linarith)))))
    (hKend i _ (Or.inl (Or.inr (left_mem_Icc.2 (by linarith)))))
    (hKend i _ (Or.inr (Or.inl (right_mem_Icc.2 (by linarith)))))
    (hKend i _ (Or.inr (Or.inr (left_mem_Icc.2 (by linarith)))))
  have EK := eventually_all.2 fun i => (HK i).2
  have hinM : ∀ {M : Set ℝ} {V : Set N}, IsCompact M → IsOpen V →
      (∀ y ∈ M, a.strip (0, y) ∈ V) →
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ M, a.strip (ε, y) ∈ V := fun hM hV hMV =>
    hM.eventually_forall_of_forall_eventually fun y hy1 =>
      (a.eventually_strip_mem hV (hMV y hy1)).mono fun p hp => hp.2
  obtain ⟨ε, ⟨⟨l₁, p₁, q₁, n₁, r₁, v₁', H₁⟩, ⟨l₂, p₂, q₂, n₂, r₂, v₂', H₂⟩⟩,
      hεl, hV₁, hV₂, hO₁, hO₂, hg', hK'⟩ := ((L₁.and L₂).and
    ((((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
      (Real.log_pos one_lt_two)).and ((hinM isCompact_Icc hV₁o hMV₁).and
        ((hinM isCompact_Icc hV₂o hMV₂).and
          ((hinM (M := M₁) isCompact_Icc hO fun y _ => haO (haA y)).and
            ((hinM (M := M₂) isCompact_Icc hO fun y _ => haO (haA y)).and
              (Eg.and EK)))))).filter_mono nhdsWithin_le_nhds)).exists
  rw [hΓ₁] at r₁
  simp only [hg₂] at r₂
  have hpos₁ : g₁.posSide = g.posSide := g.posSide_reverse
  have hK₁ : ∀ i, Disjoint (W₁ ∩ g₁.posSide) (K i).core := fun i =>
    Set.disjoint_left.2 fun x hx hm => hx.1.2.2 (mem_iUnion.2 ⟨i, hm⟩)
  have hK₂ : ∀ i, Disjoint (W₂ ∩ g₂.posSide) (K i).core := fun i =>
    Set.disjoint_left.2 fun x hx hm => hx.1.2.2 (mem_iUnion.2 ⟨i, hm⟩)
  have hG₁ : Disjoint (W₁ ∩ g₁.posSide) g.core :=
    (hc₁ ▸ g₁.disjoint_posSide_core).mono_left inter_subset_right
  have hG₂ : Disjoint (W₂ ∩ g₂.posSide) g.core :=
    (hc₂ ▸ g₂.disjoint_posSide_core).mono_left inter_subset_right
  have hM₁ := hg' M₁ (Or.inl rfl)
  have hM₂ := hg' M₂ (Or.inr rfl)
  have cg₁ := a.isTransverse_and_ncard g l₁ Tg (by linarith) hεl hG₁ p₁ q₁ v₁' hM₁.2
  have cg₂ := a.isTransverse_and_ncard g l₂ Tg (by linarith) hεl hG₂ p₂ q₂ v₂' hM₂.2
  have cK₁ := fun i => a.isTransverse_and_ncard (K i) l₁ (TK i) (by linarith) hεl (hK₁ i) p₁ q₁
    v₁' (hK' i M₁ (Or.inl rfl)).2
  have cK₂ := fun i => a.isTransverse_and_ncard (K i) l₂ (TK i) (by linarith) hεl (hK₂ i) p₂ q₂
    v₂' (hK' i M₂ (Or.inr rfl)).2
  have hparts : ∀ y ∈ Ico y₀ (y₀ + 1), y ∈ M₁ ∨ y ∈ M₂ ∨ y ∈ E₁ ∪ E₂ := fun y hy1 => by
    rcases le_or_gt y (y₀ + δ) with h1 | h1
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hy1.1, h1⟩)))
    rcases le_or_gt y (y₁ - δ) with h2 | h2
    · exact Or.inl ⟨h1.le, h2⟩
    rcases le_or_gt y y₁ with h3 | h3
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h2.le, h3⟩)))
    rcases le_or_gt y (y₁ + δ) with h4 | h4
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.le, h4⟩)))
    rcases le_or_gt y (y₀ + 1 - δ) with h5 | h5
    · exact Or.inr (Or.inl ⟨h4.le, h5⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5.le, hy1.2.le⟩)))
  have hMM : ∀ {P : ℝ → Prop}, Disjoint {y ∈ M₁ | P y} {y ∈ M₂ | P y} := fun {P} =>
    Set.disjoint_left.2 fun y h h' => by linarith [h.1.2, h'.1.1]
  have hMI : ∀ {P : ℝ → Prop}, {y ∈ M₁ | P y} ∪ {y ∈ M₂ | P y} ⊆ Ico y₀ (y₀ + 1) := by
    rintro P y (h | h) <;> exact ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  have hloop₁ : arcLoop a g₁ y₀ y₁ (-v₁) (-v₀) = arcLoop a g y₀ y₁ v₁ v₀ := funext fun t => by
    simp only [arcLoop, hg₁]
    congr 3
    ring
  have hloop₂ : arcLoop a g₂ y₁ (y₀ + 1) v₀ v₁ = arcLoop a g y₁ (y₀ + 1) v₀ v₁ := funext fun t => by
    simp only [arcLoop, hg₂]
  rw [hloop₁] at H₁
  rw [hloop₂] at H₂
  refine ⟨l₁, l₂, ⟨⟨?_, ?_⟩, ?_, ⟨n₁, n₂⟩, ⟨r₁, r₂⟩, ⟨cg₁.1, cg₂.1⟩,
    fun i => ⟨(cK₁ i).1, (cK₂ i).1⟩, fun i => ?_, ?_, ⟨y₀, y₁, hy, hy', h₀, h₁, ?_, ?_⟩,
    fun A hA m₁ m₂ => ?_⟩⟩
  · exact q₁.trans (union_subset (image_subset_iff.2 hO₁) fun x hx => hx.1.2.1)
  · exact q₂.trans (union_subset (image_subset_iff.2 hO₂) fun x hx => hx.1.2.1)
  · refine Set.disjoint_of_subset q₁ q₂ ?_
    rw [Set.disjoint_left]
    rintro x (⟨y, hy1, rfl⟩ | hx) (⟨y', hy2, he⟩ | hx')
    · have h := a.eq_of_strip_eq hεl he (by linarith [hy1.1, hy2.2]) (by linarith [hy1.2, hy2.1])
      linarith [hy1.2, hy2.1]
    · exact Set.disjoint_left.1 hUV₂ hx'.1.1 (hV₂ y hy1)
    · exact Set.disjoint_left.1 hUV₁ hx.1.1 (he ▸ hV₁ y' hy2)
    · exact Set.disjoint_left.1 g.disjoint_posSide_flip (hpos₁ ▸ hx.2) hx'.2
  · rw [(cK₁ i).2, (cK₂ i).2, (hK' i M₁ (Or.inl rfl)).1, (hK' i M₂ (Or.inr rfl)).1,
      ← ncard_union_eq hMM (HK i).1.1 (HK i).1.2]
    refine (a.ncard_inter_core (K i) y₀ hMI fun y hy1 => ⟨fun hm => ?_, ?_⟩).symm
    · rcases hparts y hy1 with h | h | h
      exacts [Or.inl ⟨h, hm⟩, Or.inr ⟨h, hm⟩, absurd hm (hKend i y h)]
    · rintro (h | h) <;> exact h.2
  · rw [cg₁.2, cg₂.2, hM₁.1, hM₂.1, ← ncard_union_eq hMM fg₁ fg₂]
    set S := {y ∈ M₁ | a.strip (0, y) ∈ g.core} ∪ {y ∈ M₂ | a.strip (0, y) ∈ g.core}
    have hSE : Disjoint S {y₀, y₁} := Set.disjoint_left.2 fun y hy1 hy2 => by
      rcases hy1 with h | h <;> rcases hy2 with rfl | rfl <;> linarith [h.1.1, h.1.2]
    refine le_of_eq ?_
    rw [a.ncard_inter_core g y₀ (S := S ∪ {y₀, y₁}) (union_subset hMI ?_) fun y hy1 => ?_,
      ncard_union_eq hSE (fg₁.union fg₂) (toFinite _), ncard_pair hy.ne]
    · rintro y (rfl | rfl) <;> constructor <;> linarith
    refine ⟨fun hm => ?_, ?_⟩
    · rcases hparts y hy1 with h | h | (h | h) | (h | h)
      · exact Or.inl (Or.inl ⟨h, hm⟩)
      · exact Or.inl (Or.inr ⟨h, hm⟩)
      · exact Or.inr (Or.inl (o₁₀ y h hm))
      · exact Or.inr (Or.inr (o₁₁ y h hm))
      · exact Or.inr (Or.inr (o₂₁ y h hm))
      · linarith [hy1.2, o₂₀ y h hm]
    · rintro ((h | h) | (rfl | rfl))
      exacts [h.2, h.2, hcg _ _ h₀, hcg _ _ h₁]
  · exact H₁
  · exact H₂
  · refine a.isNullIn_of_arcLoops g l₁ l₂ hA (fun x hx => hA ⟨a.core_subset hx, haO hx⟩)
      (fun v hv1 => hA ⟨g.map_strip (p := (0, v)) hl0, hgO ⟨v, uIcc_of_le hv.le ▸ hv1, rfl⟩⟩)
      h₀ h₁ H₁ H₂ m₁ m₂

/-- **Band sum.**  An arc of the core of `g` between two points of the core of `a`, with interior
off it and both ends on the same side of it, cuts it open into two bands. -/
theorem exists_bandSum (o : Manifold.Orientation (𝓡 3) N)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {a g : Band h} (hga : g.IsTransverse a) {v₀ v₁ : ℝ} (hv : v₀ < v₁) (hv' : v₁ < v₀ + 1)
    (h₀ : g.strip (0, v₀) ∈ a.core) (h₁ : g.strip (0, v₁) ∈ a.core)
    (hint : ∀ v ∈ Ioo v₀ v₁, g.strip (0, v) ∉ a.core)
    (hside : ((∀ᶠ v in 𝓝[>] v₀, g.strip (0, v) ∈ a.toFun '' {z | ‖z‖ ∈ Ioo 1 2}) ∧
        ∀ᶠ v in 𝓝[<] v₁, g.strip (0, v) ∈ a.toFun '' {z | ‖z‖ ∈ Ioo 1 2}) ∨
      ((∀ᶠ v in 𝓝[>] v₀, g.strip (0, v) ∈ a.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2) 1}) ∧
        ∀ᶠ v in 𝓝[<] v₁, g.strip (0, v) ∈ a.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2) 1}))
    {ι : Type*} [Finite ι] {K : ι → Band h} (hKa : ∀ i, (K i).IsTransverse a)
    (hKg : ∀ i, Disjoint (K i).core g.core)
    {O : Set N} (hO : IsOpen O) (haO : a.core ⊆ O)
    (hgO : (fun v : ℝ => g.strip (0, v)) '' Icc v₀ v₁ ⊆ O) :
    ∃ l₁ l₂ : Band h, IsBandSum a g v₀ v₁ K O l₁ l₂ := by
  suffices key : ∀ a : Band h, g.IsTransverse a → g.strip (0, v₀) ∈ a.core →
      g.strip (0, v₁) ∈ a.core → (∀ v ∈ Ioo v₀ v₁, g.strip (0, v) ∉ a.core) →
      (∀ᶠ v in 𝓝[>] v₀, g.strip (0, v) ∈ a.posSide) →
      (∀ᶠ v in 𝓝[<] v₁, g.strip (0, v) ∈ a.posSide) → (∀ i, (K i).IsTransverse a) →
      a.core ⊆ O → ∃ l₁ l₂ : Band h, IsBandSum a g v₀ v₁ K O l₁ l₂ by
    rcases hside with ⟨hs, hs'⟩ | ⟨hs, hs'⟩
    · exact key a hga h₀ h₁ hint hs hs' hKa haO
    have hneg : a.toFun '' {z | ‖z‖ ∈ Ioo (1 / 2) 1} ⊆ a.flip.posSide := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(starRingEnd ℂ z)⁻¹, ?_, ?_⟩
      · have hpos : 0 < ‖z‖ := lt_trans (by norm_num) hz.1
        show ‖(starRingEnd ℂ z)⁻¹‖ ∈ Ioo (1 : ℝ) 2
        rw [norm_inv, Complex.norm_conj]
        exact ⟨one_lt_inv₀ hpos |>.2 hz.2, (inv_lt_comm₀ hpos two_pos).2 (by linarith [hz.1])⟩
      · show a.toFun ((starRingEnd ℂ ((starRingEnd ℂ z)⁻¹))⁻¹) = a.toFun z
        simp
    obtain ⟨l₁, l₂, H⟩ := key a.flip hga.flip_right (a.core_flip ▸ h₀) (a.core_flip ▸ h₁)
      (a.core_flip ▸ hint) (hs.mono fun v h => hneg h) (hs'.mono fun v h => hneg h)
      (fun i => (hKa i).flip_right) (a.core_flip ▸ haO)
    exact ⟨l₁, l₂, H.of_flip⟩
  intro a hga h₀ h₁ hint hs hs' hKa haO
  have hl0 : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  obtain ⟨y₀, hy₀⟩ : ∃ y, a.strip (0, y) = g.strip (0, v₀) := by
    rw [← a.range_strip_zero] at h₀
    exact h₀
  obtain ⟨y', hy'⟩ : ∃ y, a.strip (0, y) = g.strip (0, v₁) := by
    rw [← a.range_strip_zero] at h₁
    exact h₁
  obtain ⟨y₁, hy₁, hlt, hlt'⟩ :
      ∃ y₁, a.strip (0, y₁) = g.strip (0, v₁) ∧ y₀ < y₁ ∧ y₁ < y₀ + 1 := by
    have heq : a.strip (0, y₀ + Int.fract (y' - y₀)) = g.strip (0, v₁) := by
      have := a.strip_add_int 0 (y₀ + Int.fract (y' - y₀)) ⌊y' - y₀⌋
      rw [add_assoc, Int.fract_add_floor, add_sub_cancel] at this
      rw [← this, hy']
    refine ⟨_, heq, lt_add_of_pos_right _ ((Int.fract_nonneg _).lt_of_ne fun hz => hv.ne ?_),
      by linarith [Int.fract_lt_one (y' - y₀)]⟩
    rw [← hz, add_zero, hy₀] at heq
    exact g.eq_of_strip_eq hl0 heq (by linarith) (by linarith)
  have hag := hga.symm
  obtain ⟨Ta⟩ := exists_tube hh hreg a
  have hX₀ := (Ta.slope_of_eventually_posSide hag hy₀).1 hs
  have hX₁ := (Ta.slope_of_eventually_posSide hag hy₁).2 hs'
  obtain ⟨Tg⟩ := exists_tube hh hreg g
  rcases (Tg.deriv_radial_ne_zero hga hy₀.symm).2.lt_or_gt with hneg | hpos
  · obtain ⟨Tf⟩ := exists_tube hh hreg g.flip
    have hs₂ : ∀ u, g.flip.strip (0, u) = g.strip (0, u) := fun u => by
      rw [strip_flip, neg_zero]
    obtain ⟨hd, he⟩ := Tg.deriv_radial_eq Tf (a := a) (σ := -1) (τ := 1)
      (fun p => by simp [strip_flip]) (y := y₀)
      (hy₀ ▸ g.range_strip_zero ▸ mem_range_self v₀)
    obtain ⟨l₁, l₂, H⟩ := exists_bandSum_of_slope o hh hreg hag.flip_right Ta Tf hv hv' hlt hlt'
      (by rw [hs₂, hy₀]) (by rw [hs₂, hy₁]) (by simpa only [hs₂] using hint)
      (by simpa only [hs₂] using hX₀) (by simpa only [hs₂] using hX₁) (by rw [he]; linarith)
      hKa (fun i => g.core_flip.symm ▸ hKg i) hO haO (by simpa only [hs₂] using hgO)
    exact ⟨l₁, l₂, H.congr_guide hs₂⟩
  · exact exists_bandSum_of_slope o hh hreg hag Ta Tg hv hv' hlt hlt' hy₀ hy₁ hint hX₀ hX₁ hpos
      hKa hKg hO haO hgO

end WaldhausenSphere.Band
