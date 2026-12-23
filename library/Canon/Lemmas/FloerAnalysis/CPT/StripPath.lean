/-
Maps of the disc as paths of arcs along the strip.
-/
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Discs and paths of arcs

The closed disc without `±i` is the strip `[0, 1] × ℝ`, so a map `u` of the disc gives the path
`t ↦ u (·, t)` in the space `C(I, X)` of arcs, which tends to constant arcs at both ends.  Every
such path comes from exactly one map of the disc, translation of the disc is the shift of the
path, and uniform convergence of paths is uniform convergence of discs.

## Main results

* `FloerAnalysis.StripPath.stripArc`: the path of arcs of a map of the disc.
* `FloerAnalysis.StripPath.stripArc_comp_diskShift`: translation is shift.
* `FloerAnalysis.StripPath.exists_stripArc_eq`: a path with constant ends is the path of a disc.
* `FloerAnalysis.StripPath.isWhitneyDisk_of_stripArc`: its Whitney conditions.
* `FloerAnalysis.StripPath.tendsto_iff_tendstoUniformly_stripArc`: convergence.
-/

open Complex Set Filter
open scoped Topology Real unitInterval
open HeegaardFloer (IsWhitneyDisk stripMap stripInv)

noncomputable section

namespace FloerAnalysis.StripPath

/-- The point `s + i t` of the closed strip, for the pair `(t, s)`. -/
def stripPair (p : ℝ × I) : ℂ :=
  (p.2 : ℝ) + p.1 * Complex.I

/-- Its real part is `s`. -/
theorem re_stripPair (p : ℝ × I) : (stripPair p).re = p.2 := by simp [stripPair]

/-- Its imaginary part is `t`. -/
theorem im_stripPair (p : ℝ × I) : (stripPair p).im = p.1 := by simp [stripPair]

/-- It lies in the closed strip. -/
theorem re_stripPair_mem (p : ℝ × I) : (stripPair p).re ∈ Icc (0 : ℝ) 1 := by
  rw [re_stripPair]; exact p.2.2

/-- The point of the closed disc of the point `s + i t` of the strip. -/
def stripPoint : C(ℝ × I, Metric.closedBall (0 : ℂ) 1) where
  toFun p := ⟨stripMap (stripPair p), StripDisc.stripMap_mem_closedBall (re_stripPair_mem p)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
    refine ContinuousAt.comp (x := p)
      (StripDisc.contDiffAt_stripMap (n := 0)
        (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (re_stripPair_mem p).1
          (re_stripPair_mem p).2)).continuousAt ?_
    unfold stripPair
    fun_prop

/-- The value of the map of the strip. -/
theorem coe_stripPoint (p : ℝ × I) :
    (stripPoint p : ℂ) = stripMap (stripPair p) := rfl

/-- The point `-i` of the disc, the end `t = -∞` of the strip. -/
def bottomPoint : Metric.closedBall (0 : ℂ) 1 :=
  ⟨-Complex.I, by simp⟩

/-- The point `i` of the disc, the end `t = +∞` of the strip. -/
def topPoint : Metric.closedBall (0 : ℂ) 1 :=
  ⟨Complex.I, by simp⟩

/-- The strip is mapped injectively. -/
theorem stripPoint_injective : Function.Injective stripPoint := by
  intro p q h
  have hinv : ∀ r : ℝ × I, stripInv (stripPoint r : ℂ) = stripPair r := by
    intro r
    have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (re_stripPair_mem r).1 (re_stripPair_mem r).2
    have him : (↑π * Complex.I * stripPair r).im = π * r.2 := by simp [re_stripPair]
    rw [coe_stripPoint, stripInv, HeegaardFloer.halfPlanePoint_stripMap hE, Complex.log_exp
      (by rw [him]; nlinarith [Real.pi_pos, r.2.2.1])
      (by rw [him]; nlinarith [Real.pi_pos, r.2.2.2]),
      mul_div_cancel_left₀]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have hw : stripPair p = stripPair q := by rw [← hinv p, ← hinv q, h]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← im_stripPair p, ← im_stripPair q, hw]
  · rw [← re_stripPair p, ← re_stripPair q, hw]

/-- The strip misses `-i`. -/
theorem stripPoint_ne_bottomPoint (p : ℝ × I) : stripPoint p ≠ bottomPoint := fun h =>
  HeegaardFloer.stripMap_ne_neg_I
    (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (re_stripPair_mem p).1 (re_stripPair_mem p).2)
    (congrArg Subtype.val h)

/-- The strip misses `i`. -/
theorem stripPoint_ne_topPoint (p : ℝ × I) : stripPoint p ≠ topPoint := by
  intro h
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (re_stripPair_mem p).1 (re_stripPair_mem p).2
  have h1 := HeegaardFloer.halfPlanePoint_stripMap hE
  rw [← coe_stripPoint, h] at h1
  exact exp_ne_zero _ (h1.symm.trans (by simp [topPoint, HeegaardFloer.halfPlanePoint]))

/-- A point of the disc is one of the ends or comes from the strip. -/
theorem eq_or_mem_range (z : Metric.closedBall (0 : ℂ) 1) :
    z = bottomPoint ∨ z = topPoint ∨ z ∈ range stripPoint := by
  by_cases hb : (z : ℂ) = -Complex.I
  · exact Or.inl (Subtype.ext hb)
  by_cases ht : (z : ℂ) = Complex.I
  · exact Or.inr (Or.inl (Subtype.ext ht))
  refine Or.inr (Or.inr ⟨((stripInv z).im, ⟨(stripInv z).re, StripDisc.re_stripInv_mem z.2⟩),
    Subtype.ext ?_⟩)
  rw [coe_stripPoint]
  convert StripDisc.stripMap_stripInv ht hb using 2
  exact Complex.ext (re_stripPair _) (im_stripPair _)

/-- The upper end, uniformly in `s`. -/
theorem exists_forall_mem_top {W : Set (Metric.closedBall (0 : ℂ) 1)} (hW : W ∈ 𝓝 topPoint) :
    ∃ R : ℝ, ∀ p : ℝ × I, R ≤ p.1 → stripPoint p ∈ W := by
  obtain ⟨W', hW', hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hW
  obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_top hW'
  exact ⟨R, fun p hp => hsub (hR _ (re_stripPair_mem p) (by rw [im_stripPair]; exact hp))⟩

/-- The lower end, uniformly in `s`. -/
theorem exists_forall_mem_bottom {W : Set (Metric.closedBall (0 : ℂ) 1)}
    (hW : W ∈ 𝓝 bottomPoint) : ∃ R : ℝ, ∀ p : ℝ × I, p.1 ≤ R → stripPoint p ∈ W := by
  obtain ⟨W', hW', hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hW
  obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_bot hW'
  exact ⟨-R, fun p hp => hsub (hR _ (re_stripPair_mem p) (by rw [im_stripPair]; linarith))⟩

/-- The points far down, together with `-i`, form a closed set. -/
theorem isClosed_below (R : ℝ) : IsClosed (insert bottomPoint (stripPoint '' (Iic R ×ˢ univ))) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  by_cases hb : z = bottomPoint
  · exact Or.inl hb
  obtain ⟨W, hW, W', hW', hdisj⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 hb)
  obtain ⟨R', hR'⟩ := exists_forall_mem_bottom hW'
  set K := stripPoint '' (Icc R' R ×ˢ univ) with hK
  have hKc : IsClosed K := ((isCompact_Icc.prod isCompact_univ).image stripPoint.continuous).isClosed
  have hz' : z ∈ closure K := by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨y, ⟨⟨hyU, hyW⟩, hyb⟩, hy⟩ := mem_closure_iff_nhds.1 hz
      ((U ∩ W) ∩ {bottomPoint}ᶜ)
      (inter_mem (inter_mem hU hW) (isOpen_compl_singleton.mem_nhds hb))
    obtain ⟨p, hp, rfl⟩ := hy.resolve_left hyb
    exact ⟨_, hyU, mem_image_of_mem _ ⟨⟨le_of_not_ge fun hle =>
      disjoint_left.1 hdisj hyW (hR' p hle), hp.1⟩, hp.2⟩⟩
  exact Or.inr (image_mono (prod_mono Icc_subset_Iic_self subset_rfl) (hKc.closure_subset hz'))

/-- The points far up, together with `i`, form a closed set. -/
theorem isClosed_above (R : ℝ) : IsClosed (insert topPoint (stripPoint '' (Ici R ×ˢ univ))) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  by_cases hb : z = topPoint
  · exact Or.inl hb
  obtain ⟨W, hW, W', hW', hdisj⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 hb)
  obtain ⟨R', hR'⟩ := exists_forall_mem_top hW'
  set K := stripPoint '' (Icc R R' ×ˢ univ) with hK
  have hKc : IsClosed K := ((isCompact_Icc.prod isCompact_univ).image stripPoint.continuous).isClosed
  have hz' : z ∈ closure K := by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨y, ⟨⟨hyU, hyW⟩, hyb⟩, hy⟩ := mem_closure_iff_nhds.1 hz
      ((U ∩ W) ∩ {topPoint}ᶜ)
      (inter_mem (inter_mem hU hW) (isOpen_compl_singleton.mem_nhds hb))
    obtain ⟨p, hp, rfl⟩ := hy.resolve_left hyb
    exact ⟨_, hyU, mem_image_of_mem _ ⟨⟨hp.1, le_of_not_ge fun hle =>
      disjoint_left.1 hdisj hyW (hR' p hle)⟩, hp.2⟩⟩
  exact Or.inr (image_mono (prod_mono Icc_subset_Ici_self subset_rfl) (hKc.closure_subset hz'))

/-- The points of the strip are dense in the disc. -/
theorem denseRange_stripPoint : DenseRange stripPoint := by
  have h0 : (0 : I) ∈ (univ : Set I) := mem_univ _
  have hb : bottomPoint ∈ closure (range stripPoint) := mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨R, hR⟩ := exists_forall_mem_bottom hU
    exact ⟨_, hR (R, 0) le_rfl, mem_range_self _⟩
  have ht : topPoint ∈ closure (range stripPoint) := mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨R, hR⟩ := exists_forall_mem_top hU
    exact ⟨_, hR (R, 0) le_rfl, mem_range_self _⟩
  intro z
  rcases eq_or_mem_range z with rfl | rfl | h
  exacts [hb, ht, subset_closure h]

section Paths

variable {X : Type*} [TopologicalSpace X]

/-- The path of arcs `t ↦ u (·, t)` of a map of the disc. -/
def stripArc (u : C(Metric.closedBall (0 : ℂ) 1, X)) : C(ℝ, C(I, X)) :=
  (u.comp stripPoint).curry

/-- The values of the path of arcs. -/
theorem stripArc_apply (u : C(Metric.closedBall (0 : ℂ) 1, X)) (t : ℝ) (s : I) :
    stripArc u t s = u (stripPoint (t, s)) := rfl

/-- The values of the path of arcs are those of the strip form. -/
theorem stripArc_eq_stripForm (u : C(Metric.closedBall (0 : ℂ) 1, X)) (t : ℝ) (s : I) :
    stripArc u t s = stripForm u ((s : ℝ), t) :=
  (StripDisc.diskExtension_apply (u := u) (stripPoint (t, s)).2).symm

/-- At the upper end the path tends to the constant arc at `u i`. -/
theorem tendsto_stripArc_atTop (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    Tendsto (stripArc u) atTop (𝓝 (ContinuousMap.const I (u topPoint))) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K _ U hU hKU => ?_
  rcases K.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp [mapsTo_empty]
  obtain ⟨R, hR⟩ := exists_forall_mem_top
    (u.continuous.continuousAt (hU.mem_nhds (hKU hs₀)))
  filter_upwards [eventually_ge_atTop R] with t ht s _ using hR (t, s) ht

/-- At the lower end the path tends to the constant arc at `u (-i)`. -/
theorem tendsto_stripArc_atBot (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    Tendsto (stripArc u) atBot (𝓝 (ContinuousMap.const I (u bottomPoint))) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K _ U hU hKU => ?_
  rcases K.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp [mapsTo_empty]
  obtain ⟨R, hR⟩ := exists_forall_mem_bottom
    (u.continuous.continuousAt (hU.mem_nhds (hKU hs₀)))
  filter_upwards [eventually_le_atBot R] with t ht s _ using hR (t, s) ht

/-- A map of the disc into a Hausdorff space is determined by its path of arcs. -/
theorem stripArc_injective [T2Space X] :
    Function.Injective (stripArc (X := X)) := fun u v h =>
  DFunLike.coe_injective (denseRange_stripPoint.equalizer u.continuous v.continuous
    (funext fun p => DFunLike.congr_fun (DFunLike.congr_fun h p.1) p.2))

/-- The translation of the disc by `τ` is the translation `t ↦ t + τ` of the strip. -/
theorem diskShift_stripPoint (τ t : ℝ) (s : I) :
    diskShift τ (stripPoint (t, s)) = stripPoint (t + τ, s) := by
  refine Subtype.ext ?_
  rw [coe_stripPoint]
  have h : stripPair (t + τ, s) = stripPair (t, s) + τ * Complex.I := by
    simp [stripPair]; ring
  rw [h, HeegaardFloer.stripMap_add_mul_I τ (re_stripPair_mem _).1 (re_stripPair_mem _).2]
  rfl

/-- The path of a translated disc is the shifted path. -/
theorem stripArc_comp_diskShift (u : C(Metric.closedBall (0 : ℂ) 1, X)) (τ t : ℝ) :
    stripArc (u.comp (diskShift τ)) t = stripArc u (t + τ) := by
  ext s
  simp [stripArc_apply, diskShift_stripPoint]

/-- **A path of arcs with constant ends is the path of a disc.** -/
theorem exists_stripArc_eq (γ : C(ℝ, C(I, X))) {x y : X}
    (hx : Tendsto γ atBot (𝓝 (ContinuousMap.const I x)))
    (hy : Tendsto γ atTop (𝓝 (ContinuousMap.const I y))) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, X),
      stripArc u = γ ∧ u bottomPoint = x ∧ u topPoint = y := by
  classical
  let f : Metric.closedBall (0 : ℂ) 1 → X := fun z =>
    if h : z ∈ range stripPoint then γ.uncurry h.choose else if z = bottomPoint then x else y
  have hf : ∀ p, f (stripPoint p) = γ p.1 p.2 := fun p => by
    simp only [f]
    rw [dif_pos (mem_range_self p)]
    have h := stripPoint_injective (mem_range_self (f := stripPoint) p).choose_spec
    simp only [h]
    rfl
  have hfb : f bottomPoint = x := by
    simp only [f]
    rw [dif_neg (fun ⟨p, hp⟩ => stripPoint_ne_bottomPoint p hp)]
    simp
  have hne : topPoint ≠ bottomPoint := fun h => by
    have := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).im) h
    norm_num [topPoint, bottomPoint] at this
  have hft : f topPoint = y := by
    simp only [f]
    rw [dif_neg (fun ⟨p, hp⟩ => stripPoint_ne_topPoint p hp), if_neg hne]
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
    · rw [ContinuousAt, hfb]
      refine tendsto_nhds.2 fun U hU hxU => ?_
      obtain ⟨R, hR⟩ := eventually_atBot.1
        (hx (ContinuousMap.eventually_mapsTo isCompact_univ hU fun _ _ => hxU))
      have hmem : (insert topPoint (stripPoint '' (Ici R ×ˢ univ)))ᶜ ∈ 𝓝 bottomPoint :=
        (isClosed_above R).isOpen_compl.mem_nhds fun h => by
          rcases h with h | ⟨p, _, hp⟩
          exacts [hne h.symm, stripPoint_ne_bottomPoint p hp]
      filter_upwards [hmem] with w hw
      rcases eq_or_mem_range w with rfl | rfl | ⟨p, rfl⟩
      · simpa [hfb] using hxU
      · exact absurd (Or.inl rfl) hw
      · rw [mem_preimage, hf]
        refine hR p.1 (le_of_not_ge fun hle => hw (Or.inr ?_)) (mem_univ _)
        exact mem_image_of_mem _ ⟨hle, mem_univ _⟩
    · rw [ContinuousAt, hft]
      refine tendsto_nhds.2 fun U hU hyU => ?_
      obtain ⟨R, hR⟩ := eventually_atTop.1
        (hy (ContinuousMap.eventually_mapsTo isCompact_univ hU fun _ _ => hyU))
      have hmem : (insert bottomPoint (stripPoint '' (Iic R ×ˢ univ)))ᶜ ∈ 𝓝 topPoint :=
        (isClosed_below R).isOpen_compl.mem_nhds fun h => by
          rcases h with h | ⟨p, _, hp⟩
          exacts [hne h, stripPoint_ne_topPoint p hp]
      filter_upwards [hmem] with w hw
      rcases eq_or_mem_range w with rfl | rfl | ⟨p, rfl⟩
      · exact absurd (Or.inl rfl) hw
      · simpa [hft] using hyU
      · rw [mem_preimage, hf]
        refine hR p.1 (le_of_not_ge fun hle => hw (Or.inr ?_)) (mem_univ _)
        exact mem_image_of_mem _ ⟨hle, mem_univ _⟩
    · set T := stripPoint '' (Icc (p.1 - 1) (p.1 + 1) ×ˢ univ) with hT
      have hTn : T ∈ 𝓝 (stripPoint p) := by
        refine mem_of_superset (((isClosed_below (p.1 - 1)).union
          (isClosed_above (p.1 + 1))).isOpen_compl.mem_nhds ?_) fun w hw => ?_
        · rintro ((h | ⟨q, hq, he⟩) | (h | ⟨q, hq, he⟩))
          · exact stripPoint_ne_bottomPoint p h
          · rw [stripPoint_injective he] at hq
            linarith [show p.1 ≤ p.1 - 1 from hq.1]
          · exact stripPoint_ne_topPoint p h
          · rw [stripPoint_injective he] at hq
            linarith [show p.1 + 1 ≤ p.1 from hq.1]
        · rcases eq_or_mem_range w with rfl | rfl | ⟨q, rfl⟩
          · exact absurd (Or.inl (Or.inl rfl)) hw
          · exact absurd (Or.inr (Or.inl rfl)) hw
          · exact mem_image_of_mem _ ⟨⟨le_of_not_ge fun h => hw (Or.inl (Or.inr
              (mem_image_of_mem _ ⟨h, mem_univ _⟩))), le_of_not_ge fun h => hw (Or.inr (Or.inr
              (mem_image_of_mem _ ⟨h, mem_univ _⟩)))⟩, mem_univ _⟩
      have hcomp : IsCompact (Icc (p.1 - 1) (p.1 + 1) ×ˢ (univ : Set I)) :=
        isCompact_Icc.prod isCompact_univ
      have hon : ContinuousOn f T := by
        refine continuousOn_iff_isClosed.2 fun C hC => ?_
        refine ⟨stripPoint '' ((Icc (p.1 - 1) (p.1 + 1) ×ˢ univ) ∩ γ.uncurry ⁻¹' C),
          ((hcomp.inter_right (hC.preimage γ.uncurry.continuous)).image
            stripPoint.continuous).isClosed, ?_⟩
        ext w
        constructor
        · rintro ⟨hw, q, hq, rfl⟩
          rw [mem_preimage, hf] at hw
          exact ⟨⟨q, ⟨hq, hw⟩, rfl⟩, q, hq, rfl⟩
        · rintro ⟨⟨q, ⟨hq, hw⟩, rfl⟩, -⟩
          exact ⟨by rw [mem_preimage, hf]; exact hw, q, hq, rfl⟩
      exact hon.continuousAt hTn
  exact ⟨⟨f, hcont⟩, ContinuousMap.ext fun t => ContinuousMap.ext fun s => hf (t, s), hfb, hft⟩

/-- The path of a Whitney disc runs in the arcs from `Tβ` to `Tα`. -/
theorem stripArc_mem {Tα Tβ : Set X} {x y : X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) (t : ℝ) :
    stripArc u t 0 ∈ Tβ ∧ stripArc u t 1 ∈ Tα := by
  rw [stripArc_eq_stripForm, stripArc_eq_stripForm]
  exact ⟨StripDisc.stripForm_mem_of_zero hu t, StripDisc.stripForm_mem_of_one hu t⟩

/-- A disc whose path runs in the arcs from `Tβ` to `Tα`, with ends in both sets, is a Whitney
disc. -/
theorem isWhitneyDisk_of_stripArc {Tα Tβ : Set X} {x y : X}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hx : u bottomPoint = x) (hy : u topPoint = y)
    (hxT : x ∈ Tα ∩ Tβ) (hyT : y ∈ Tα ∩ Tβ) (hβ : ∀ t, stripArc u t 0 ∈ Tβ)
    (hα : ∀ t, stripArc u t 1 ∈ Tα) : IsWhitneyDisk Tα Tβ x y u := by
  have edge : ∀ {p : ℝ × I}, ‖(stripPoint p : ℂ)‖ = 1 →
      (p.2 = 0 ∧ (stripPoint p : ℂ).re < 0) ∨ (p.2 = 1 ∧ 0 < (stripPoint p : ℂ).re) := by
    intro p hp
    rw [coe_stripPoint] at hp ⊢
    rcases (re_stripPair_mem p).1.eq_or_lt with h0 | h0
    · exact Or.inl ⟨Subtype.ext ((re_stripPair p).symm.trans h0.symm),
        HeegaardFloer.re_stripMap_neg_of_re_eq_zero h0.symm⟩
    rcases (re_stripPair_mem p).2.eq_or_lt with h1 | h1
    · exact Or.inr ⟨Subtype.ext ((re_stripPair p).symm.trans h1),
        HeegaardFloer.re_stripMap_pos_of_re_eq_one h1⟩
    exact absurd hp (HeegaardFloer.norm_stripMap_lt h0 h1).ne
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hr => ?_, fun z hn hr => ?_⟩
  · rw [show z = bottomPoint from Subtype.ext hz, hx]
  · rw [show z = topPoint from Subtype.ext hz, hy]
  · rcases eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
    · exact hx ▸ hxT.1
    · exact hy ▸ hyT.1
    · rcases edge hn with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (not_lt.2 hr)
      · simpa [stripArc_apply, ← h] using hα p.1
  · rcases eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
    · exact hx ▸ hxT.2
    · exact hy ▸ hyT.2
    · rcases edge hn with ⟨h, -⟩ | ⟨-, h⟩
      · simpa [stripArc_apply, ← h] using hβ p.1
      · exact absurd h (not_lt.2 hr)

end Paths

section Convergence

variable {X : Type*} [MetricSpace X]

/-- The distance of the paths is at most that of the discs. -/
theorem dist_stripArc_le (u v : C(Metric.closedBall (0 : ℂ) 1, X)) (t : ℝ) :
    dist (stripArc u t) (stripArc v t) ≤ dist u v :=
  (ContinuousMap.dist_le dist_nonneg).2 fun s =>
    ContinuousMap.dist_apply_le_dist (f := u) (g := v) (stripPoint (t, s))

/-- A bound on the distance of the paths bounds that of the discs. -/
theorem dist_le_of_forall_dist_stripArc_le {u v : C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℝ}
    (h : ∀ t, dist (stripArc u t) (stripArc v t) ≤ ε) : dist u v ≤ ε := by
  refine (ContinuousMap.dist_le (dist_nonneg.trans (h 0))).2 fun z => ?_
  have hclosed : IsClosed {z | dist (u z) (v z) ≤ ε} :=
    isClosed_le (u.continuous.dist v.continuous) continuous_const
  refine (closure_minimal ?_ hclosed) (denseRange_stripPoint z)
  rintro _ ⟨p, rfl⟩
  exact (ContinuousMap.dist_apply_le_dist p.2).trans (h p.1)

/-- Discs converge uniformly exactly when their paths of arcs do, uniformly in `t`. -/
theorem tendsto_iff_tendstoUniformly_stripArc {ι : Type*} {l : Filter ι}
    {u : ι → C(Metric.closedBall (0 : ℂ) 1, X)} {v : C(Metric.closedBall (0 : ℂ) 1, X)} :
    Tendsto u l (𝓝 v) ↔ TendstoUniformly (fun i => stripArc (u i)) (stripArc v) l := by
  rw [Metric.tendsto_nhds, Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with i hi t
    rw [dist_comm]
    exact (dist_stripArc_le _ _ t).trans_lt hi
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with i hi
    exact (dist_le_of_forall_dist_stripArc_le fun t => by rw [dist_comm]; exact (hi t).le).trans_lt
      (half_lt_self hε)

end Convergence

end FloerAnalysis.StripPath
