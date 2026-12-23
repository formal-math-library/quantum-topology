/-
The limit of the areas is positive on sheets.
-/
import Canon.Lemmas.BareCurves.AreaLimit
import Canon.Lemmas.BareCurves.Sheets.GreenSheets
import Canon.Lemmas.BareCurves.Sheets.Threshold

/-!
# The area of sheets

## Main result

* `BareCurves.HasLimits.measure_pos`: the limit of the areas is positive on each sheet.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Topology

variable {S V : Type*} [TopologicalSpace S] [LocallyConnectedSpace S] [NormedAddCommGroup V]
  {f : S → V} {p : S}

/-- A map that is constant on a component of an open set, but not on the component of the space, has
the same value at a point of the frontier. -/
theorem exists_mem_frontier_of_forall_eq (hf : Continuous f)
    (hp : ∃ q ∈ connectedComponent p, f q ≠ f p) {O : Set S} (hO : IsOpen O) (hpO : p ∈ O)
    (h : ∀ q ∈ connectedComponentIn O p, f q = f p) : ∃ q ∈ frontier O, f q = f p := by
  by_contra! h1
  have h2 : closure (connectedComponentIn O p) ⊆ connectedComponentIn O p := fun y hy => by
    refine Sheets.mem_connectedComponentIn_of_mem_closure hO ?_ hy
    by_contra hyO
    refine h1 y ⟨closure_mono (connectedComponentIn_subset O p) hy, fun h =>
      hyO (interior_subset h)⟩ ?_
    exact closure_minimal (t := {q | f q = f p}) h (isClosed_eq hf continuous_const) hy
  obtain ⟨q, hq, hqp⟩ := hp
  exact hqp (h q (IsClopen.connectedComponent_subset
    ⟨isClosed_of_closure_subset h2, hO.connectedComponentIn⟩ (mem_connectedComponentIn hpO) hq))

/-- On each sheet there is a point whose fibre avoids a given finite set. -/
theorem exists_forall_mem_and_notMem (hf : Continuous f)
    (hp : ∃ q ∈ connectedComponent p, f q ≠ f p) (P : Finset S) {r : ℝ} (hr : 0 < r) :
    ∃ p' ∈ connectedComponentIn {x | ‖f x - f p‖ < r} p, ∃ r' > 0,
      ∀ x ∈ closure (connectedComponentIn {x | ‖f x - f p‖ < r} p), ‖f x - f p'‖ ≤ r' →
        x ∈ connectedComponentIn {x | ‖f x - f p‖ < r} p ∧ x ∉ P := by
  classical
  have hg : Continuous fun x => ‖f x - f p‖ := (hf.sub continuous_const).norm
  have hN : IsOpen {x | ‖f x - f p‖ < r} := isOpen_lt hg continuous_const
  have hpN : p ∈ {x | ‖f x - f p‖ < r} := by simpa using hr
  set D := connectedComponentIn {x | ‖f x - f p‖ < r} p
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ D, f q ≠ f p := by
    by_contra! h
    obtain ⟨y, hy, hyp⟩ := exists_mem_frontier_of_forall_eq hf hp hN hpN h
    exact hy.2 (hN.interior_eq.symm ▸ by simpa [hyp] using hr)
  have hq0 : 0 < ‖f q - f p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
  obtain ⟨v, hv, hvP⟩ := (Ioo_infinite hq0).exists_notMem_finset (P.image fun x => ‖f x - f p‖)
  obtain ⟨p', hp', hp'v⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hpN) hq hg.continuousOn (show v ∈ Icc ‖f p - f p‖ ‖f q - f p‖ by
      rw [sub_self, norm_zero]
      exact Ioo_subset_Icc_self hv)
  have hqr : ‖f q - f p‖ < r := connectedComponentIn_subset {x | ‖f x - f p‖ < r} p hq
  have h1 : ∀ᶠ r' in 𝓝[>] (0 : ℝ), (∀ x ∈ P, r' < |‖f x - f p‖ - v|) ∧ r' < r - v := by
    refine ((Filter.eventually_all_finset P).2 fun x hx => ?_).and
      (nhdsWithin_le_nhds (gt_mem_nhds (by linarith [hv.2])))
    exact nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 fun h =>
      hvP (Finset.mem_image.2 ⟨x, hx, h⟩))))
  obtain ⟨r', ⟨hr'P, hr'⟩, hr'0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨p', hp', r', hr'0, fun x hx hxp => ?_⟩
  have h2 : |‖f x - f p‖ - v| ≤ r' := by
    rw [← hp'v]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rwa [sub_sub_sub_cancel_right]
  exact ⟨Sheets.mem_connectedComponentIn_of_mem_closure hN
    (show ‖f x - f p‖ < r by linarith [(abs_le.1 h2).2]) hx, fun h => (hr'P x h).not_ge h2⟩

/-- The image of an open set in the domain of a near map. -/
theorem isOpen_image_of_isCloseOff {X : Type} [TopologicalSpace X] {L : Set X} {u v : BareMap L}
    {W D : Set u.carrier} {U : Set (u.carrier × X)} {ψ : u.carrier → v.carrier}
    (h : BareMap.IsExactOff W U ψ) (hD : IsOpen D) (hDW : closure D ⊆ Wᶜ) :
    IsOpen (ψ '' D) ∧ closure (ψ '' D) ⊆ ψ '' closure D ∧ ∀ x ∉ W, ψ x ∈ ψ '' D → x ∈ D := by
  obtain ⟨⟨O, hO, hψ, -⟩, -⟩ := h
  have hDO : closure D ⊆ O := hDW.trans hO
  have h1 : (fun x : O => ψ x) '' (Subtype.val ⁻¹' D) = ψ '' D := by
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hDO (subset_closure hx)⟩, hx, h⟩⟩
  refine ⟨h1 ▸ hψ.isOpenMap _ (hD.preimage continuous_subtype_val), ?_, fun x hx ⟨y, hy, hyx⟩ => ?_⟩
  · have h2 : ContinuousOn ψ O := continuousOn_iff_continuous_domRestrict.2 hψ.continuous
    exact closure_minimal (image_mono subset_closure)
      ((isClosed_closure.isCompact.image_of_continuousOn (h2.mono hDO)).isClosed)
  · have h2 : y = x := congrArg Subtype.val (hψ.injective (a₁ := ⟨y, hDO (subset_closure hy)⟩)
      (a₂ := ⟨x, hO hx⟩) hyx)
    exact h2 ▸ hy

end Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V}

/-- **The limit of the areas is positive** on each sheet. -/
theorem HasLimits.measure_pos {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    {μ : ℝ → ∀ u : BareMap (range i), Measure u.carrier} (hμ : HasLimits σ J μ)
    (hμ' : ∀ t (u : BareMap (range i)), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u))
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {t : ℝ} {u : BareMap (range i)} {P₀ : Finset u.carrier}
    (hu : (nearly (σ t) (J t) u P₀).NeBot) (p : u.carrier) {r : ℝ} (hr : 0 < r) :
    0 < μ t u (connectedComponentIn {x | ‖w (u.toFun x) - w (u.toFun p)‖ < r} p) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hJ' : IsAlmostComplexStructure (J t) := by
    obtain ⟨O, hO, h, -⟩ := hJ t
    exact h t (mem_of_mem_nhds hO)
  obtain ⟨C, R, _, -, hap⟩ := exists_forall_isApproach hw hJ' (hσ t) (hi t) hc u
  obtain ⟨hA, hT⟩ := hap P₀
  obtain ⟨c, hc0, hcE⟩ := exists_forall_mul_sq_le E X V C
  have hR := hA.pos
  have hbare (v : BareMap (range i)) (x : v.carrier) :
      ∃ y ∈ connectedComponent x, w (v.toFun y) ≠ w (v.toFun x) :=
    (v.isBare x).imp fun y hy => ⟨hy.1, fun h => hy.2 (hw.isEmbedding.injective h)⟩
  have hf : Continuous fun x => w (u.toFun x) := hw.contMDiff.continuous.comp u.continuous_toFun
  obtain ⟨p', hp', r₁, hr₁, hD⟩ := exists_forall_mem_and_notMem hf (hbare u p) P₀ hr
  have hDo : IsOpen (connectedComponentIn {x | ‖w (u.toFun x) - w (u.toFun p)‖ < r} p) :=
    (isOpen_lt (hf.sub continuous_const).norm continuous_const).connectedComponentIn
  set D := connectedComponentIn {x | ‖w (u.toFun x) - w (u.toFun p)‖ < r} p
  set s := min r₁ R
  have hs : 0 < s := lt_min hr₁ hR
  -- a part of the sheet
  let D' : Set u.carrier := D ∩ {x | ‖w (u.toFun x) - w (u.toFun p')‖ < s}
  have hD'o : IsOpen D' := hDo.inter (isOpen_lt (hf.sub continuous_const).norm continuous_const)
  have hD' : ∀ x ∈ closure D', x ∈ D ∧ x ∉ P₀ ∧ ‖w (u.toFun x) - w (u.toFun p')‖ ≤ s :=
    fun x hx => by
      have h1 : ‖w (u.toFun x) - w (u.toFun p')‖ ≤ s :=
        closure_minimal (t := {x | ‖w (u.toFun x) - w (u.toFun p')‖ ≤ s}) (fun y hy =>
          le_of_lt (show ‖w (u.toFun y) - w (u.toFun p')‖ < s from hy.2))
          (isClosed_le (hf.sub continuous_const).norm continuous_const) hx
      have h2 := hD x (closure_mono inter_subset_left hx) (h1.trans (min_le_left _ _))
      exact ⟨h2.1, h2.2, h1⟩
  have hp'D : p' ∈ D' := ⟨hp', by simpa using hs⟩
  -- the test functions
  let A (v : BareMap (range i)) (x : v.carrier) : ℝ := 4 * ‖w (v.toFun x) - w (u.toFun p')‖ / s
  have hAc (v : BareMap (range i)) : Continuous (Sheets.level 4 (A v)) :=
    continuous_const.max (continuous_const.min (continuous_const.sub ((continuous_const.mul
      ((hw.contMDiff.continuous.comp v.continuous_toFun).sub continuous_const).norm).div_const s)))
  have hA0 {v : BareMap (range i)} {x : v.carrier} (h : s ≤ ‖w (v.toFun x) - w (u.toFun p')‖) :
      Sheets.level 4 (A v) x = 0 :=
    Sheets.level_eq_zero ((le_div_iff₀ hs).2 (by linarith))
  have hI {S : Type} (T : Set S) (a : S → ℝ) (x : S) : |T.indicator (Sheets.level 4 a) x| ≤ 1 := by
    have h1 := Sheets.level_nonneg (t := 4) (A := a) (p := x)
    have h2 := Sheets.level_le_one (t := 4) (A := a) (p := x)
    by_cases hx : x ∈ T
    · rwa [indicator_of_mem hx, abs_of_nonneg h1]
    · rw [indicator_of_notMem hx, abs_zero]
      exact zero_le_one
  let f (q : Σ v : BareMap (range i), u.carrier → v.carrier) : q.1.carrier → ℝ :=
    (interior (q.2 '' D')).indicator (Sheets.level 4 (A q.1))
  let g : u.carrier → ℝ := D.indicator (Sheets.level 4 (A u))
  have hg : Continuous g := by
    refine continuous_indicator (fun x hx => hA0 (le_of_not_ge fun h => hx.2 ?_))
      (hAc u).continuousOn
    rw [hDo.interior_eq]
    exact (hD x hx.1 (h.trans (min_le_left _ _))).1
  have ht : Tendsto (fun q => (t, q)) (nearly (σ t) (J t) u P₀)
      (𝓝 t ×ˢ nearly (σ t) (J t) u P₀) := tendsto_const_nhds.prodMk tendsto_id
  have hlim := hμ.2 t u P₀ ht f g 1
    (fun q => (hAc q.1).measurable.indicator isOpen_interior.measurableSet)
    (fun q x => hI _ _ x) (fun x => hI _ _ x) hg.continuousOn fun O hO hPO ε hε => ?_
  · have hW : IsOpen (closure D')ᶜ := isClosed_closure.isOpen_compl
    have hWP : ↑P₀ ⊆ (closure D')ᶜ := fun x hx h => (hD' x h).2.1 hx
    have key : ∀ᶠ q in nearly (σ t) (J t) u P₀, c * (s / 2) ^ 2 ≤ ∫ x, f q x ∂μ t q.1 := by
      filter_upwards [hA.eventually_isCloseOff hW hWP (ε := s / 8) (by positivity), hT] with q hq hT
      obtain ⟨h1, h2, -⟩ := isOpen_image_of_isCloseOff hq hD'o (compl_compl _).ge
      have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) q.1.carrier
      have hq' : ∀ x ∈ closure D', ‖w (q.1.toFun (q.2 x)) - w (u.toFun x)‖ < s / 8 := fun x hx =>
        hq.2.1 x (not_not_intro hx)
      have hv : Continuous fun x => w (q.1.toFun x) :=
        hw.contMDiff.continuous.comp q.1.continuous_toFun
      have hm := hμ' t q.1 hT.2.1.contMDiff hT.2.1.density_nonneg
      have hfr : ∀ y ∈ frontier (q.2 '' D'), s / 2 ≤
          ‖w (q.1.toFun y) - w (q.1.toFun (q.2 p'))‖ := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := h2 hy.1
        have h3 : s ≤ ‖w (u.toFun x) - w (u.toFun p')‖ := not_lt.1 fun h =>
          hy.2 (h1.interior_eq.symm ▸ mem_image_of_mem _ ⟨(hD' x hx).1, h⟩)
        have h4 := norm_sub_le_norm_sub_add_norm_sub (w (u.toFun x)) (w (q.1.toFun (q.2 x)))
          (w (u.toFun p'))
        have h5 := norm_sub_le_norm_sub_add_norm_sub (w (q.1.toFun (q.2 x)))
          (w (q.1.toFun (q.2 p'))) (w (u.toFun p'))
        rw [norm_sub_rev (w (u.toFun x)) (w (q.1.toFun (q.2 x)))] at h4
        linarith [hq' x hx, hq' p' (subset_closure hp'D)]
      have h3 := hcE (σ t) (range i) w q.1 (μ t q.1) (q.2 '' D') (q.2 p') (s / 2) hw.contMDiff
        hT.2.1 hm h1 (mem_image_of_mem _ hp'D) (half_pos hs) hfr ?_
      · refine (h3.resolve_right fun h => ?_).trans ?_
        · obtain ⟨y, hy, hyp⟩ := exists_mem_frontier_of_forall_eq hv (hbare q.1 _) h1
            (mem_image_of_mem _ hp'D) h
          have := hfr y hy
          rw [hyp, sub_self, norm_zero] at this
          linarith
        · have := hm.1
          have hmeas : MeasurableSet {y | y ∈ q.2 '' D' ∧
              ‖w (q.1.toFun y) - w (q.1.toFun (q.2 p'))‖ < s / 2} :=
            (h1.inter (isOpen_lt (hv.sub continuous_const).norm continuous_const)).measurableSet
          rw [← integral_indicator_one hmeas]
          refine integral_mono_of_nonneg (.of_forall fun x => indicator_nonneg (fun _ _ =>
            zero_le_one) x) (.of_bound ((hAc q.1).measurable.indicator
              isOpen_interior.measurableSet).aestronglyMeasurable 1 (.of_forall fun x => hI _ _ x))
                (.of_forall fun x => ?_)
          show _ ≤ (interior (q.2 '' D')).indicator (Sheets.level 4 (A q.1)) x
          rw [h1.interior_eq]
          refine indicator_apply_le' (fun hx => ?_) fun _ =>
            indicator_nonneg (fun _ _ => Sheets.level_nonneg) x
          have h4 : A q.1 x ≤ 4 - 1 := by
            have h5 := norm_sub_le_norm_sub_add_norm_sub (w (q.1.toFun x))
              (w (q.1.toFun (q.2 p'))) (w (u.toFun p'))
            have h6 : ‖w (q.1.toFun x) - w (q.1.toFun (q.2 p'))‖ < s / 2 := hx.2
            exact (div_le_iff₀ hs).2 (by linarith [hq' p' (subset_closure hp'D)])
          rw [indicator_of_mem hx.1, Sheets.level_eq_one h4]
          exact le_rfl
      · exact (hA.hasPrimitiveNear p').of_near le_rfl
          (by linarith [hq' p' (subset_closure hp'D), min_le_right r₁ R])
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h1 := ge_of_tendsto hlim key
    rw [integral_indicator hDo.measurableSet, setIntegral_measure_zero _ h0] at h1
    have : 0 < c * (s / 2) ^ 2 := by positivity
    linarith
  · have hW : IsOpen (O ∩ (closure D')ᶜ) := hO.inter isClosed_closure.isOpen_compl
    have hWP : ↑P₀ ⊆ O ∩ (closure D')ᶜ := fun x hx => ⟨hPO hx, fun h => (hD' x h).2.1 hx⟩
    filter_upwards [hA.eventually_isCloseOff hW hWP (ε := ε * s / 4) (by positivity)] with q hq x hx
    obtain ⟨h1, -, h2⟩ := isOpen_image_of_isCloseOff hq hD'o fun y hy h => h.2 hy
    have hxW : x ∉ O ∩ (closure D')ᶜ := fun h => hx h.1
    show |(interior (q.2 '' D')).indicator _ (q.2 x) - D.indicator _ x| ≤ ε
    rw [h1.interior_eq]
    by_cases hxD : x ∈ D'
    · rw [indicator_of_mem (mem_image_of_mem _ hxD), indicator_of_mem hxD.1]
      have h3 : ‖w (q.1.toFun (q.2 x)) - w (u.toFun x)‖ < ε * s / 4 := hq.2.1 x hxW
      have h4 := abs_norm_sub_norm_le (w (q.1.toFun (q.2 x)) - w (u.toFun p'))
        (w (u.toFun x) - w (u.toFun p'))
      rw [sub_sub_sub_cancel_right] at h4
      have h5 : |A q.1 (q.2 x) - A u x| ≤ ε := by
        simp only [A]
        rw [← sub_div, ← mul_sub, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul, Nat.abs_ofNat]
        linarith
      exact Sheets.abs_level_sub_le.trans h5
    · rw [indicator_of_notMem fun h => hxD (h2 x hxW h), zero_sub, abs_neg]
      by_cases hx' : x ∈ D
      · rw [indicator_of_mem hx', hA0 (not_lt.1 fun h => hxD ⟨hx', h⟩), abs_zero]
        exact hε.le
      · rw [indicator_of_notMem hx', abs_zero]
        exact hε.le

end BareCurves
