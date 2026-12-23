import Canon.Knot.StateSurface.Proofs.Injective.Charts
import Canon.Knot.StateSurface.Proofs.Injective.Turns
import Canon.Knot.StateSurface.Proofs.Injective.Values

/-!
# No loop of a state surface is a power of a meridian

Every component runs through a box as an upper or a lower arc.  Halfway to an end of the arc the
surface is a band seen from above, the loops of the surface there have their values in a conjugate
of the words in the crossings, and a circle round the arc has as value a power of the quotient of
the labels at a slot, which no such word is.

## Main results

* `SkeinStructure.StateSurface.Drawing.IsPathValue.exists_chart_over`
* `SkeinStructure.StateSurface.Drawing.IsPathValue.exists_chart_under`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold Real
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)
open Canon.LinkDiagram.Visits (quarterSlot)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {G : Type} [Group G] {R κ : Fin C.numCrossings × Fin 4 → G}
  {φ : ℝ × ℝ → G} {ι : FreeGroup (Fin C.numCrossings) →* G}
  {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G}
  {e : Fin C.numCrossings → Bool → Fin d.numDiscs}

/-- Near an inner point of an edge of a band, the surface less the link is that band, off the
crossing line. -/
theorem eventually_eq_bandPoint (d : Drawing L F V) (c : Fin C.numCrossings) {u₀ : ℝ}
    (hu₀ : u₀ = 0 ∨ u₀ = 1) :
    ∀ᶠ q in 𝓝 (d.bandPoint c (1 / 2, u₀)), q ∈ F \ L.carrier →
      ∃ s ∈ Ioc (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, q = d.bandPoint c (s, u) := by
  have hs : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hu : u₀ ∈ Icc (0 : ℝ) 1 := by rcases hu₀ with rfl | rfl <;> norm_num
  have hbase : bandBase (1 / 2) u₀ ∈ square := bandBase_mem_square (Ioo_subset_Icc_self hs) hu
  set P := d.bandPoint c (1 / 2, u₀)
  have hdisc : ∀ j, P ∉ range (d.disc j) := fun j hj => by
    rcases d.disc_inter_band j c (1 / 2) (Ioo_subset_Icc_self hs) u₀ hu hj with h | h <;>
      norm_num at h
  have hother : ∀ c', c' ≠ c → P ∉ d.band c' := by
    rintro c' hne ⟨⟨s, u⟩, ⟨hs', hu'⟩, e⟩
    have e' := congrArg groundPoint e
    rw [groundPoint_bandPoint, groundPoint_bandPoint] at e'
    exact disjoint_left.1 (d.disjoint_box hne) ⟨_, bandBase_mem_square hs' hu', e'⟩ ⟨_, hbase, rfl⟩
  have hhalf : P ∉ d.bandPoint c '' (Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨⟨s, u⟩, ⟨hs', hu'⟩, e⟩
    have e' := congrArg groundPoint e
    rw [groundPoint_bandPoint, groundPoint_bandPoint] at e'
    have e'' := d.injOn_box c (bandBase_mem_square ⟨hs'.1, hs'.2.trans zero_le_one⟩ hu') hbase e'
    simp only [bandBase, Prod.mk.injEq] at e''
    linarith [hs'.2, e''.1, e''.2]
  have h1 : ∀ᶠ q in 𝓝 P, ∀ j, q ∉ range (d.disc j) := eventually_all.2 fun j =>
    (isCompact_range (d.isEmbedding_disc j).continuous).isClosed.isOpen_compl.mem_nhds (hdisc j)
  have h2 : ∀ᶠ q in 𝓝 P, ∀ c', c' ≠ c → q ∉ d.band c' := eventually_all.2 fun c' => by
    by_cases hc : c' = c
    · exact Eventually.of_forall fun q h => absurd hc h
    · filter_upwards [isClosed_band.isOpen_compl.mem_nhds (hother c' hc)] with q hq _ using hq
  have h3 : ∀ᶠ q in 𝓝 P, q ∉ d.bandPoint c '' (Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1) :=
    ((isCompact_Icc.prod isCompact_Icc).image
      (d.continuous_bandPoint c)).isClosed.isOpen_compl.mem_nhds hhalf
  filter_upwards [h1, h2, h3] with q hd hb hh ⟨hqF, hqL⟩
  rw [d.surface_eq] at hqF
  obtain ⟨c', hc'⟩ := mem_iUnion.1 (hqF.resolve_left fun h => (mem_iUnion.1 h).elim hd)
  obtain rfl : c' = c := by_contra fun h => hb c' h hc'
  obtain ⟨⟨s, u⟩, ⟨hs', hu'⟩, rfl⟩ := hc'
  have hs0 : 0 < s := not_le.1 fun h => hh ⟨(s, u), ⟨⟨hs'.1, h⟩, hu'⟩, rfl⟩
  refine ⟨s, ⟨hs0, hs'.2⟩, u, ⟨hu'.1.lt_of_ne' fun h0 => hqL ?_, hu'.2.lt_of_ne fun h1 => hqL ?_⟩,
    rfl⟩
  · subst h0
    exact (d.mem_carrier_iff c' _ (bandBase_mem_square hs' hu') _).2
      (Or.inl ⟨by simp [bandBase], by simp [bandBase]⟩)
  · subst h1
    exact (d.mem_carrier_iff c' _ (bandBase_mem_square hs' hu') _).2
      (Or.inr ⟨by simp [bandBase], by simp [bandBase]⟩)

variable (h : d.IsPathValue R φ Φ) (hφ : V.IsFaceLabel R φ) (he : d.IsEndDisc e)
  (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹)
  (hκ : ∀ x y, C.toUnorientedDiagram.circleAt x = C.toUnorientedDiagram.circleAt y → κ x = κ y)
  (hedge : ∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹)
  (hcirc : ∀ c c' σ σ', e c σ = e c' σ' →
    C.toUnorientedDiagram.circleAt (endSlot c σ) = C.toUnorientedDiagram.circleAt (endSlot c' σ'))
  {𝒞 : Canon.GraphCover ↥(F \ L.carrier) (Fin d.numDiscs) (Fin C.numCrossings)}
  (h𝒞 : d.IsSurfaceCover e 𝒞) [PathConnectedSpace ↥(F \ L.carrier)]
  (hmer : ∀ x (j : ℤ) w, j ≠ 0 →
    ((R (C.toUnorientedDiagram.turn x))⁻¹ * R x) ^ j ≠ κ x * ι w * (κ x)⁻¹)
include h hφ he hdehn hκ hedge hcirc h𝒞 hmer

/-- At a point of a band halfway to its positive end, a circle round either edge of the band is
no loop of the surface, unless it turns no times. -/
theorem IsPathValue.eventually_eq_zero {c : Fin C.numCrossings} {u₀ : ℝ} (hu₀ : u₀ = 0 ∨ u₀ = 1)
    {ech : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (hec : Continuous ech)
    (heK : ∀ p, ech p ∈ L.carrier ↔ p.1 = 0) (he0 : ech (0, 0) = d.bandPoint c (1 / 2, u₀))
    (hup : ∀ p : ℂ × ℝ, ech p ∈ upper (L := L) ↔ p.1.re ≠ 0 ∨ 0 < p.1.im) {ε : ℝ}
    (hε : ε ∈ Ioo 0 π) {s t : Fin 4}
    (hst : (s = 2 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hbot : ∀ (x y : L.toPeriodOne.complement) (P : Path x y),
      x.1 = ech (Complex.exp ((3 * π / 2 - ε : ℝ) * Complex.I), 0) →
      y.1 = ech (Complex.exp ((3 * π / 2 + ε : ℝ) * Complex.I), 0) →
      (∀ t, ∃ θ ∈ Icc (3 * π / 2 - ε) (3 * π / 2 + ε),
        (P t).1 = ech (Complex.exp ((θ : ℂ) * Complex.I), 0)) →
      Φ (cls P) = R (c, s) * (R (c, t))⁻¹) :
    ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℝ)), ∀ (k : ℤ) (y : ↥(F \ L.carrier)) (γ : Path y y)
      (μ : Path (surfaceInclusion y) (surfaceInclusion y)), y.1 = ech p →
      (∀ t, (μ t).1 = ech (p.1 * Circle.exp (2 * π * k * t), p.2)) →
      (γ.map surfaceInclusion.continuous).Homotopic μ → k = 0 := by
  filter_upwards [(hec.tendsto _).eventually (he0.symm ▸ d.eventually_eq_bandPoint c hu₀)]
    with p hp k y γ μ hy hμ hhom
  obtain ⟨a, ha, u, hu, hpa⟩ := hp (hy ▸ y.2)
  have hpu : ech p ∈ upper (L := L) :=
    hpa ▸ d.bandPoint_mem_upper c ⟨by linarith [ha.1], ha.2⟩ ha.1.ne' hu
  obtain ⟨w, hw⟩ := h.exists_loop_value_of_cover hφ he hdehn hκ hedge hcirc h𝒞
    ⟨by linarith [ha.1], ha.2⟩ ha.1.ne' hu (hy.trans hpa) (cls γ)
  have hμv := h.value_turns hec heK (fun q => (hup q).2) hε hbot ((hup p).1 hpu) μ hμ
  rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq.2 hhom, hμv, if_pos ha.1] at hw
  by_contra hk
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine hmer (c, 1) (-k) w (neg_ne_zero.2 hk) ?_
    rw [show C.toUnorientedDiagram.turn (c, 1) = (c, 2) from rfl, zpow_neg, ← inv_zpow,
      mul_inv_rev, inv_inv]
    calc ((R (c, 1))⁻¹ * R (c, 2)) ^ k
        = ((R (c, 1))⁻¹ * (R (c, 2) * (R (c, 1))⁻¹) * ((R (c, 1))⁻¹)⁻¹) ^ k := by group
      _ = (R (c, 1))⁻¹ * (R (c, 2) * (R (c, 1))⁻¹) ^ k * ((R (c, 1))⁻¹)⁻¹ := conj_zpow
      _ = _ := by rw [hw]; group
  · refine hmer (c, 0) (-k) w (neg_ne_zero.2 hk) ?_
    have h01 : κ (c, 0) = κ (c, 1) := hκ _ _ (by
      simpa [Canon.UnorientedDiagram.arcPartner_false_apply] using
        (Canon.UnorientedDiagram.circleAt_arcPartner (D := C.toUnorientedDiagram) (c, 0)).symm)
    rw [show C.toUnorientedDiagram.turn (c, 0) = (c, 1) from rfl, zpow_neg, ← inv_zpow,
      mul_inv_rev, inv_inv, h01]
    calc ((R (c, 0))⁻¹ * R (c, 1)) ^ k
        = ((R (c, 1))⁻¹ * (R (c, 1) * (R (c, 0))⁻¹) * ((R (c, 1))⁻¹)⁻¹) ^ k := by group
      _ = (R (c, 1))⁻¹ * (R (c, 1) * (R (c, 0))⁻¹) ^ k * ((R (c, 1))⁻¹)⁻¹ := conj_zpow
      _ = _ := by rw [hw]; group

/-- The chart round the upper arc of a box. -/
theorem IsPathValue.exists_chart_over (c : Fin C.numCrossings) :
    ∃ ech : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding ech ∧
      (∀ p, ech p ∈ L.carrier ↔ p.1 = 0) ∧ ech (0, 0) = d.bandPoint c (1 / 2, 0) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℝ)), ∀ (k : ℤ) (y : ↥(F \ L.carrier)) (γ : Path y y)
        (μ : Path (surfaceInclusion y) (surfaceInclusion y)), y.1 = ech p →
        (∀ t, (μ t).1 = ech (p.1 * Circle.exp (2 * π * k * t), p.2)) →
        (γ.map surfaceInclusion.continuous).Homotopic μ → k = 0 := by
  let K : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (1 / 2 + q.2, q.1)
      invFun := fun q => (q.2, q.1 - 1 / 2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let hi : C(ℝ × ℝ, ℝ) := ⟨fun u => d.hi c u.1, (d.continuous_hi c).comp continuous_fst⟩
  have hβ : 0 < d.hi c (1 / 2) := d.hi_pos c _ (by norm_num)
  have hK : ∀ v w, v ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → w ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) →
      K (v, w) ∈ openSquare := fun v w hv hw =>
    ⟨⟨by show -1 < 1 / 2 + w; linarith [hw.1], by show 1 / 2 + w < 1; linarith [hw.2]⟩,
      by show -1 < v; linarith [hv.1], by show v < 1; linarith [hv.2]⟩
  set ech := d.arcChart c K hi (d.hi c (1 / 2))
  have hmem : ∀ p : ℂ × ℝ, ech p ∈ d.aboveBox c ∧
      d.coord c (ech p) = (1 / 2 + quarterLine p.2, quarterLine p.1.re) ∧
      ech p 2 = d.hi c (1 / 2 + quarterLine p.2) + d.hi c (1 / 2) * quarterLine p.1.im := fun p =>
    arcChart_mem hK p
  have hx : ∀ p : ℂ × ℝ, (1 / 2 : ℝ) + quarterLine p.2 ≠ 0 := fun p => by
    linarith [(quarterLine_mem p.2).1]
  have hup : ∀ p, ech p ∈ upper (L := L) ↔ p.1.re ≠ 0 ∨ 0 < p.1.im := fun p => by
    obtain ⟨ha, hco, hz⟩ := hmem p
    rw [mem_upper_iff ha, hco, hz]
    simp only [quarterLine_eq_zero, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hβ,
      quarterLine_pos, hx p, false_imp_iff, and_true]
    tauto
  have heK : ∀ p, ech p ∈ L.carrier ↔ p.1 = 0 := fun p => by
    refine (d.mem_carrier_iff c _ (openSquare_subset (hK _ _ (quarterLine_mem p.1.re)
      (quarterLine_mem p.2))) _).trans ?_
    show quarterLine p.1.re = 0 ∧ _ = d.hi c _ ∨ 1 / 2 + quarterLine p.2 = 0 ∧ _ ↔ _
    simp only [hx p, false_and, or_false, quarterLine_eq_zero]
    simp [hi, K, quarterLine_eq_zero, Complex.ext_iff]
    exact fun _ h0 => absurd h0 (by simpa using hβ.ne')
  have he0 : ech (0, 0) = d.bandPoint c (1 / 2, 0) := by
    simp [ech, arcChart, K, hi, bandPoint, bandBase]
  -- near the bottom of the unit circle the chart is between the arcs
  have hec : Continuous ech := (d.isOpenEmbedding_arcChart c hi hβ.ne' hK).continuous
  have hbottom : ech (Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I), 0) ∈ d.between c := by
    obtain ⟨ha, hco, hz⟩ := hmem (Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I), 0)
    refine ⟨ha, ?_⟩
    rw [hco, hz]
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, quarterLine_zero, add_zero,
      show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero,
      Real.sin_add_pi, Real.sin_pi_div_two]
    have hlo := d.lo_neg c 0 (by norm_num)
    have hq := quarterLine_mem (-1)
    have hq0 : quarterLine (-1) < 0 := by
      rw [← quarterLine_zero]; exact strictMono_quarterLine (by norm_num)
    constructor <;> nlinarith [hq.1]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hec.comp (by fun_prop : Continuous fun θ : ℝ =>
      (Complex.exp ((θ : ℂ) * Complex.I), (0 : ℝ)))).continuousAt.eventually
        (isOpen_between.mem_nhds hbottom))
  set ε := min (δ / 2) (π / 4)
  have hε : ε ∈ Ioo 0 π :=
    ⟨lt_min (by linarith) (by positivity), by linarith [min_le_right (δ / 2) (π / 4), Real.pi_pos]⟩
  refine ⟨ech, d.isOpenEmbedding_arcChart c hi hβ.ne' hK, heK, he0,
    h.eventually_eq_zero hφ he hdehn hκ hedge hcirc h𝒞 hmer (Or.inl rfl) hec heK he0 hup hε
      (s := 2) (t := 1) (Or.inl ⟨rfl, rfl⟩) fun x y P hx hy hP => ?_⟩
  have hcos : Real.cos (3 * π / 2 - ε) < 0 ∧ 0 < Real.cos (3 * π / 2 + ε) := by
    have hε4 : ε ≤ π / 4 := min_le_right _ _
    refine ⟨Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [hε.1]),
      ?_⟩
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1], by linarith [Real.pi_pos]⟩
  have hupper : ∀ θ, Real.cos θ ≠ 0 →
      ech (Complex.exp ((θ : ℂ) * Complex.I), 0) ∈ upper (L := L) := fun θ hθ =>
    (hup _).2 (Or.inl (by rwa [Complex.exp_ofReal_mul_I_re]))
  refine (h.between_eq c P ?_ ?_ fun t => ?_).trans ?_
  · show x.1 ∈ upper (L := L); exact hx ▸ hupper _ hcos.1.ne
  · show y.1 ∈ upper (L := L); exact hy ▸ hupper _ hcos.2.ne'
  · obtain ⟨θ, hθ, e'⟩ := hP t
    rw [e']
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, min_le_left (δ / 2) (π / 4)]
  · show d.bridgeLabel c R y.1 * (d.bridgeLabel c R x.1)⁻¹ = _
    rw [bridgeLabel, bridgeLabel, hx, hy, (hmem _).2.1, (hmem _).2.1]
    simp only [Complex.exp_ofReal_mul_I_re, quarterLine_pos]
    rw [if_pos hcos.2, if_neg (not_lt.2 hcos.1.le)]
    simp

/-- The chart round the lower arc of a box. -/
theorem IsPathValue.exists_chart_under (c : Fin C.numCrossings) :
    ∃ ech : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding ech ∧
      (∀ p, ech p ∈ L.carrier ↔ p.1 = 0) ∧ ech (0, 0) = d.bandPoint c (1 / 2, 1) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℝ)), ∀ (k : ℤ) (y : ↥(F \ L.carrier)) (γ : Path y y)
        (μ : Path (surfaceInclusion y) (surfaceInclusion y)), y.1 = ech p →
        (∀ t, (μ t).1 = ech (p.1 * Circle.exp (2 * π * k * t), p.2)) →
        (γ.map surfaceInclusion.continuous).Homotopic μ → k = 0 := by
  let K : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (q.1, -(1 / 2) + q.2)
      invFun := fun q => (q.1, q.2 + 1 / 2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let lo : C(ℝ × ℝ, ℝ) := ⟨fun u => d.lo c u.2, (d.continuous_lo c).comp continuous_snd⟩
  have hK : ∀ v w, v ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → w ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) →
      K (v, w) ∈ openSquare := fun v w hv hw =>
    ⟨⟨by show -1 < v; linarith [hv.1], by show v < 1; linarith [hv.2]⟩,
      by show -1 < -(1 / 2) + w; linarith [hw.1], by show -(1 / 2) + w < 1; linarith [hw.2]⟩
  set ech := d.arcChart c K lo 1
  have hmem : ∀ p : ℂ × ℝ, ech p ∈ d.aboveBox c ∧
      d.coord c (ech p) = (quarterLine p.1.re, -(1 / 2) + quarterLine p.2) ∧
      ech p 2 = d.lo c (-(1 / 2) + quarterLine p.2) + 1 * quarterLine p.1.im := fun p =>
    arcChart_mem hK p
  have hy0 : ∀ p : ℂ × ℝ, -(1 / 2 : ℝ) + quarterLine p.2 < 0 := fun p => by
    linarith [(quarterLine_mem p.2).2]
  have hup : ∀ p, ech p ∈ upper (L := L) ↔ p.1.re ≠ 0 ∨ 0 < p.1.im := fun p => by
    obtain ⟨ha, hco, hz⟩ := hmem p
    rw [mem_upper_iff ha, hco, hz]
    simp only [quarterLine_eq_zero, one_mul, lt_add_iff_pos_right, quarterLine_pos,
      (hy0 p).ne, false_imp_iff, true_and]
    tauto
  have heK : ∀ p, ech p ∈ L.carrier ↔ p.1 = 0 := fun p => by
    refine (d.mem_carrier_iff c _ (openSquare_subset (hK _ _ (quarterLine_mem p.1.re)
      (quarterLine_mem p.2))) _).trans ?_
    show -(1 / 2) + quarterLine p.2 = 0 ∧ _ ∨ quarterLine p.1.re = 0 ∧ _ = d.lo c _ ↔ _
    simp only [(hy0 p).ne, false_and, false_or, quarterLine_eq_zero]
    simp [lo, K, quarterLine_eq_zero, Complex.ext_iff]
  have he0 : ech (0, 0) = d.bandPoint c (1 / 2, 1) := by
    simp [ech, arcChart, K, lo, bandPoint, bandBase]
  -- near the bottom of the unit circle the chart is below the plane, off the pocket
  have hec : Continuous ech := (d.isOpenEmbedding_arcChart c lo one_ne_zero hK).continuous
  set P₀ := ech (Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I), 0)
  obtain ⟨ha₀, hco₀, hz₀⟩ : P₀ ∈ d.aboveBox c ∧ d.coord c P₀ = (0, -(1 / 2)) ∧
      P₀ 2 < d.lo c (-(1 / 2)) := by
    obtain ⟨ha, hco, hz⟩ := hmem (Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I), 0)
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, quarterLine_zero, add_zero,
      show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero,
      Real.sin_add_pi, Real.sin_pi_div_two, one_mul] at hco hz
    refine ⟨ha, by simpa [P₀, show 3 * π / 2 = π / 2 + π by ring] using hco, ?_⟩
    have hq0 : quarterLine (-1) < 0 := by
      rw [← quarterLine_zero]; exact strictMono_quarterLine (by norm_num)
    simp only [P₀, show 3 * π / 2 = π / 2 + π by ring]
    linarith
  have hlo := d.lo_neg c (-(1 / 2)) (by norm_num)
  have hbelow : P₀ ∈ d.below := by
    refine ⟨hz₀.trans hlo, fun c' ⟨⟨s, u⟩, ⟨hs, hu⟩, e'⟩ => ?_⟩
    have hg := congrArg groundPoint e'
    rw [groundPoint_bandPoint, ← (coord_spec ha₀).2, hco₀] at hg
    obtain rfl : c' = c := by_contra fun hne =>
      disjoint_left.1 (d.disjoint_box hne) ⟨_, bandBase_mem_square hs hu, rfl⟩
        ⟨(0, -(1 / 2)), ⟨by norm_num, by norm_num⟩, hg.symm⟩
    have hb := d.injOn_box c' (bandBase_mem_square hs hu) ⟨by norm_num, by norm_num⟩ hg
    simp only [bandBase, Prod.mk.injEq] at hb
    have hh := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e'
    simp only [bandPoint_height] at hh
    have hu1 : u = 1 := by
      rcases mul_eq_zero.1 hb.1 with h0 | h0
      · linarith
      · subst h0; simp at hb
    have hs1 : s = 1 / 2 := by rw [hu1] at hb; linarith [hb.2]
    rw [hu1, hs1] at hh
    norm_num at hh hz₀
    linarith
  have hnear : ∀ᶠ r in 𝓝 P₀, r ∈ d.below ∧ r ∈ d.aboveBox c ∧
      r 2 < d.bandHeight c (d.coord c r) := by
    have hne : (d.coord c P₀).1 - (d.coord c P₀).2 ≠ 0 := by rw [hco₀]; norm_num
    have hlt : P₀ 2 - d.bandHeight c (d.coord c P₀) < 0 := by
      rw [hco₀, bandHeight]
      norm_num
      linarith
    filter_upwards [isOpen_below.mem_nhds hbelow, isOpen_aboveBox.mem_nhds ha₀,
      (continuousAt_height ha₀ hne).eventually (eventually_lt_nhds hlt)] with r h1 h2 h3
    exact ⟨h1, h2, sub_neg.1 h3⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hec.comp (by fun_prop : Continuous fun θ : ℝ =>
      (Complex.exp ((θ : ℂ) * Complex.I), (0 : ℝ)))).continuousAt.eventually hnear)
  set ε := min (δ / 2) (π / 4)
  have hε : ε ∈ Ioo 0 π :=
    ⟨lt_min (by linarith) (by positivity), by linarith [min_le_right (δ / 2) (π / 4), Real.pi_pos]⟩
  refine ⟨ech, d.isOpenEmbedding_arcChart c lo one_ne_zero hK, heK, he0,
    h.eventually_eq_zero hφ he hdehn hκ hedge hcirc h𝒞 hmer (Or.inr rfl) hec heK he0 hup hε
      (s := 1) (t := 0) (Or.inr ⟨rfl, rfl⟩) fun x y P hx hy hP => ?_⟩
  have hcos : Real.cos (3 * π / 2 - ε) < 0 ∧ 0 < Real.cos (3 * π / 2 + ε) := by
    have hε4 : ε ≤ π / 4 := min_le_right _ _
    refine ⟨Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [hε.1]),
      ?_⟩
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1], by linarith [Real.pi_pos]⟩
  have hlab : ∀ θ ∈ Icc (3 * π / 2 - ε) (3 * π / 2 + ε), Real.cos θ ≠ 0 →
      ech (Complex.exp ((θ : ℂ) * Complex.I), 0) ∈ upper (L := L) ∧
        d.belowLabel R φ (ech (Complex.exp ((θ : ℂ) * Complex.I), 0)) =
          R (c, if 0 < Real.cos θ then 1 else 0) := by
    intro θ hθ h0
    obtain ⟨-, hab, hlt⟩ : ech (Complex.exp ((θ : ℂ) * Complex.I), 0) ∈ d.below ∧
        ech (Complex.exp ((θ : ℂ) * Complex.I), 0) ∈ d.aboveBox c ∧
        ech (Complex.exp ((θ : ℂ) * Complex.I), 0) 2 <
          d.bandHeight c (d.coord c (ech (Complex.exp ((θ : ℂ) * Complex.I), 0))) :=
      hball (show dist θ (3 * π / 2) < δ by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, min_le_left (δ / 2) (π / 4)])
    obtain ⟨-, hco, -⟩ := hmem (Complex.exp ((θ : ℂ) * Complex.I), 0)
    have hx0 : quarterLine (Real.cos θ) ≠ 0 := fun h' => h0 (quarterLine_eq_zero.1 h')
    simp only [Complex.exp_ofReal_mul_I_re, quarterLine_zero, add_zero] at hco
    refine ⟨(hup _).2 (Or.inl (by rwa [Complex.exp_ofReal_mul_I_re])), ?_⟩
    have hnot : ∀ c', ¬ d.IsBeside c' (ech (Complex.exp ((θ : ℂ) * Complex.I), 0)) := by
      intro c' hc'
      obtain rfl := eq_of_mem_aboveBox hc'.mem_aboveBox hab
      rcases hc' with ⟨-, -, -, hp⟩ | ⟨-, hp⟩
      · exact lt_asymm hlt hp
      · exact hx0 (by simpa [hco] using hp)
    rw [belowLabel_of_not hnot, ← (coord_spec hab).2,
      d.quarter R φ hφ c _ (coord_spec hab).1 (by simpa [hco] using hx0) (by norm_num [hco]), hco]
    by_cases h' : 0 < Real.cos θ <;> norm_num [quarterSlot, quarterLine_pos, h']
  obtain ⟨hl, hlx⟩ := hlab _ ⟨le_rfl, by linarith [hε.1]⟩ hcos.1.ne
  obtain ⟨hr, hry⟩ := hlab _ ⟨by linarith [hε.1], le_rfl⟩ hcos.2.ne'
  refine (h.below_eq P ?_ ?_ fun t => ?_).trans ?_
  · show x.1 ∈ upper (L := L); exact hx ▸ hl
  · show y.1 ∈ upper (L := L); exact hy ▸ hr
  · obtain ⟨θ, hθ, e'⟩ := hP t
    rw [e']
    refine (hball ?_).1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, min_le_left (δ / 2) (π / 4)]
  · show d.belowLabel R φ y.1 * (d.belowLabel R φ x.1)⁻¹ = _
    rw [hx, hy, hlx, hry, if_pos hcos.2, if_neg (not_lt.2 hcos.1.le)]

end SkeinStructure.StateSurface.Drawing
