/-
An immersed Whitney disc from a model along its edge.
-/
import Canon.Lemmas.DiscEmbedding.Dual.ImmersionExtension
import Canon.Lemmas.DiscEmbedding.Dual.Thickening
import Canon.Lemmas.DiscEmbedding.Dual.TubeImplant
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.NormalWinding
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.WhitneyPosition
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Arc
import Canon.Lemmas.Topology.DiscCone
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# An immersed Whitney disc from a model along its edge

A local diffeomorphism near the edge of the Whitney disc into an open set of interior points in
which its image of the edge is null-homotopic extends, after a boundary twist along the lower edge,
to a local diffeomorphism near the whole disc into that set.  Near the upper edge it is unchanged;
near the lower edge it is changed by a map which keeps the first sheet.  No condition on framings
is needed, as a boundary twist changes the winding by any integer.

## Main results

* `DiscEmbedding.exists_whitneyDisc_of_germ`: the immersed disc.
-/

open Set Filter Function Metric HandleCalculus.Wall
open scoped Manifold ContDiff Topology ComplexConjugate Classical

noncomputable section

namespace DiscEmbedding

/-- The disc is compact. -/
private theorem isCompact_plateBase : IsCompact whitneyDisc := by
  refine Metric.isCompact_iff_isClosed_bounded.2 ⟨?_, (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨2, fun x hx => ?_⟩⟩
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im (continuous_const.sub (Complex.continuous_re.pow 2)))
  · rw [mem_closedBall_zero_iff]
    obtain ⟨h0, h1⟩ := hx
    have := Complex.norm_le_abs_re_add_abs_im x
    have : |x.re| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have : |x.im| ≤ 1 := abs_le.2 ⟨by linarith, by nlinarith [sq_nonneg x.re]⟩
    linarith

/-- The disc lies in the open disc of radius two. -/
private theorem plateBase_subset_ball : whitneyDisc ⊆ ball (0 : ℂ) 2 := fun x ⟨h0, h1⟩ => by
  rw [mem_ball_zero_iff]
  have hn : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg x, sq_nonneg x.re]

/-- The edge is the union of the two edges. -/
private theorem mem_edge_iff {w : ℂ} : w ∈ whitneyEdge ↔ w ∈ bottomEdge ∪ topEdge :=
  ⟨fun ⟨h, h'⟩ => h'.imp (fun e => ⟨h, e⟩) (fun e => ⟨h, e⟩),
    fun h => h.elim (fun e => ⟨e.1, Or.inl e.2⟩) (fun e => ⟨e.1, Or.inr e.2⟩)⟩

variable {X : Type*} [TopologicalSpace X]

/-- A map near the edge extends over the plane into a space in which the edge is null-homotopic. -/
private theorem exists_extension {O : Set X} {f : ℂ → X}
    (hnull : ∀ (γ : C(Circle, ↥O)) (c : C(Circle, ℂ)), (∀ θ, c θ ∈ whitneyEdge) →
      (∀ θ, (γ θ : X) = f (c θ)) → γ.Nullhomotopic)
    {U : Set ℂ} (hU : IsOpen U) (hUe : whitneyEdge ⊆ U) (hf : ContinuousOn f U)
    (hfO : MapsTo f U O) :
    ∃ (g : ℂ → X) (U' : Set ℂ), IsOpen U' ∧ whitneyEdge ⊆ U' ∧ U' ⊆ U ∧ Continuous g ∧
      (∀ x, g x ∈ O) ∧ EqOn g f U' := by
  obtain ⟨h, hint, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_whitneyDisc ⟨⟨0, 1 / 2⟩, mem_interior_whitneyDisc
      ⟨by norm_num, by norm_num⟩ (fun e => by simpa using e.2) (fun e => by
        have := e.2
        norm_num at this)⟩ isCompact_plateBase.isBounded
  have hedge : ∀ x, ‖h x‖ = 1 → x ∈ whitneyEdge := fun x hx => by
    have hxf : x ∈ frontier whitneyDisc := by
      obtain ⟨y, hy, hyx⟩ := (Set.ext_iff.1 hfr (h x)).2 (mem_sphere_zero_iff_norm.2 hx)
      exact h.injective hyx ▸ hy
    have hxW : x ∈ whitneyDisc := isCompact_plateBase.isClosed.frontier_subset hxf
    by_contra hne
    rw [mem_edge_iff, mem_union, not_or] at hne
    exact hxf.2 (mem_interior_whitneyDisc hxW hne.1 hne.2)
  have hedge' : ∀ x ∈ whitneyEdge, ‖h x‖ = 1 := fun x hx => by
    have hxf : x ∈ frontier whitneyDisc := by
      rw [isCompact_plateBase.isClosed.frontier_eq]
      exact ⟨hx.1, notMem_interior_of_mem_edge (mem_edge_iff.1 hx)⟩
    exact mem_sphere_zero_iff_norm.1 ((Set.ext_iff.1 hfr (h x)).1 ⟨x, hxf, rfl⟩)
  -- an annulus about the edge
  obtain ⟨d, hd, hdU⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (hU.preimage h.symm.continuous) fun u hu => hUe (hedge _ (by
      rw [h.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 hu))
  set ε := min (d / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεd : ε < d := (min_le_left _ _).trans_lt (by linarith)
  have hann : ∀ u : ℂ, |‖u‖ - 1| ≤ ε → h.symm u ∈ U := fun u hu => by
    refine hdU (mem_thickening_iff.2 ⟨(‖u‖⁻¹ : ℝ) • u, ?_, ?_⟩)
    · have : u ≠ 0 := fun h0 => by
        have := min_le_right (d / 2) (1 / 2)
        simp [h0] at hu
        linarith
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]
    · rw [dist_eq_norm, show u - (‖u‖⁻¹ : ℝ) • u = (1 - ‖u‖⁻¹ : ℝ) • u by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      rcases eq_or_ne ‖u‖ 0 with h0 | h0
      · simp [h0, hd]
      · rw [show |1 - ‖u‖⁻¹| * ‖u‖ = |‖u‖ - 1| by
          rw [← abs_norm u, ← abs_mul, abs_norm]; congr 1; field_simp]
        exact lt_of_le_of_lt hu hεd
  -- clamp to the annulus, fill the hole
  have ha : (0 : ℝ) < 1 - ε := by linarith [min_le_right (d / 2) (1 / 2)]
  set clamp : ℂ → ℂ := fun u =>
    (min ‖u‖ (1 + ε) / max ‖u‖ (1 - ε) : ℝ) • u with hclamp
  have hclampc : Continuous clamp :=
    ((continuous_norm.min continuous_const).div (continuous_norm.max continuous_const) fun u =>
      (ha.trans_le (le_max_right _ _)).ne').smul continuous_id
  have hclampn : ∀ u : ℂ, 1 - ε ≤ ‖u‖ → |‖clamp u‖ - 1| ≤ ε := fun u hu => by
    have hmin : 0 ≤ min ‖u‖ (1 + ε) := le_min (norm_nonneg _) (by linarith)
    rw [hclamp, norm_smul, Real.norm_eq_abs, max_eq_left hu,
      abs_of_nonneg (div_nonneg hmin (norm_nonneg _)), div_mul_cancel₀ _ (by linarith)]
    rw [abs_le]
    exact ⟨by linarith [le_min hu (show 1 - ε ≤ 1 + ε by linarith)],
      by linarith [min_le_right ‖u‖ (1 + ε)]⟩
  set fO : ↥U → ↥O := fun x => ⟨f x, hfO x.2⟩
  have hfOc : Continuous fO := (hf.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  have hγU : ∀ θ : Circle, h.symm ((1 - ε : ℝ) * (θ : ℂ)) ∈ U := fun θ => hann _ (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
    simp [abs_of_pos hε0])
  have hedgeU : ∀ θ : Circle, h.symm (θ : ℂ) ∈ whitneyEdge := fun θ => hedge _ (by
    rw [h.apply_symm_apply, Circle.norm_coe])
  obtain ⟨y₀, hy₀⟩ := hnull
    ⟨fun θ => fO ⟨h.symm (θ : ℂ), hUe (hedgeU θ)⟩, hfOc.comp (Continuous.subtype_mk
      (h.symm.continuous.comp continuous_subtype_val) _)⟩
    ⟨fun θ => h.symm (θ : ℂ), h.symm.continuous.comp continuous_subtype_val⟩ hedgeU fun θ => rfl
  -- the curve on the inner circle runs to the edge
  set r : unitInterval → ℝ := fun t => 1 - ε + t * ε
  have hrU : ∀ w : unitInterval × Circle, h.symm ((r w.1 : ℂ) * (w.2 : ℂ)) ∈ U := fun w =>
    hann _ (by
      have h0 := mul_nonneg w.1.2.1 hε0.le
      have h1 := mul_le_mul_of_nonneg_right w.1.2.2 hε0.le
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ r w.1 by simp only [r]; linarith), abs_le]
      simp only [r]
      constructor <;> linarith)
  have hnullε : ContinuousMap.Nullhomotopic
      (⟨fun θ => fO ⟨_, hγU θ⟩, hfOc.comp (Continuous.subtype_mk
        (h.symm.continuous.comp (by fun_prop)) _)⟩ : C(Circle, ↥O)) :=
    ⟨y₀, ContinuousMap.Homotopic.trans
      ⟨{ toFun := fun w => fO ⟨_, hrU w⟩
         continuous_toFun := hfOc.comp (Continuous.subtype_mk
           (h.symm.continuous.comp (by fun_prop)) _)
         map_zero_left := fun θ => congrArg fO (Subtype.ext (by simp [r]))
         map_one_left := fun θ => congrArg fO (Subtype.ext (by simp [r])) }⟩ hy₀⟩
  obtain ⟨Φ, hΦ⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hnullε
  set g : ℂ → X := fun x => if 1 - ε ≤ ‖h x‖ then f (h.symm (clamp (h x))) else
    if hx : ‖(1 - ε)⁻¹ • h x‖ ≤ 1 then (Φ ⟨_, mem_closedBall_zero_iff.2 hx⟩ : X)
    else f (h.symm (clamp (h x))) with hg
  have hin : ∀ x, ¬ 1 - ε ≤ ‖h x‖ → ‖(1 - ε)⁻¹ • h x‖ ≤ 1 := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha, mul_one]
    exact (not_le.1 hx).le
  refine ⟨g, {x | |‖h x‖ - 1| < ε}, isOpen_lt
    (continuous_abs.comp (h.continuous.norm.sub continuous_const)) continuous_const,
    fun x hx => ?_, fun x hx => ?_, ?_, fun x => ?_, fun x hx => ?_⟩
  · show |‖h x‖ - 1| < ε
    simp [hedge' x hx, hε0]
  · simpa using hann (h x) (le_of_lt hx)
  · refine continuous_if (fun x hx => ?_) ?_ ?_
    · have hxeq : 1 - ε = ‖h x‖ :=
        frontier_le_subset_eq continuous_const h.continuous.norm hx
      have hle : ‖(1 - ε)⁻¹ • h x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), ← hxeq, inv_mul_cancel₀ ha.ne']
      simp only [dif_pos hle]
      have hcl : clamp (h x) = h x := by
        rw [hclamp]
        simp [← hxeq, min_eq_left (show 1 - ε ≤ 1 + ε by linarith), ha.ne']
      rw [hcl]
      let θ : Circle := Circle.ofNormOne ((1 - ε)⁻¹ • h x) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), ← hxeq, inv_mul_cancel₀ ha.ne'])
      have hθ : ((1 - ε : ℝ) : ℂ) * (θ : ℂ) = h x := by
        show ((1 - ε : ℝ) : ℂ) * ((1 - ε)⁻¹ • h x) = h x
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
          Complex.ofReal_one, one_mul]
      rw [show (⟨_, mem_closedBall_zero_iff.2 hle⟩ : closedBall (0 : ℂ) 1) = Circle.toClosedBall θ
        from rfl, hΦ θ]
      show f _ = f (h.symm (((1 - ε : ℝ) : ℂ) * (θ : ℂ)))
      rw [hθ]
    · refine hf.comp (h.symm.continuous.comp (hclampc.comp h.continuous)).continuousOn fun x hx =>
        ?_
      rw [(isClosed_le continuous_const h.continuous.norm).closure_eq] at hx
      exact hann _ (hclampn _ hx)
    · have hsub : closure {x | ¬ 1 - ε ≤ ‖h x‖} ⊆ {x | ‖(1 - ε)⁻¹ • h x‖ ≤ 1} :=
        closure_minimal (fun x hx => hin x hx) (isClosed_le (by fun_prop) continuous_const)
      refine ContinuousOn.mono ?_ hsub
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (Φ.continuous.comp (Continuous.subtype_mk
        (p := (· ∈ closedBall (0 : ℂ) 1))
        (show Continuous fun x : {x // ‖(1 - ε)⁻¹ • h x‖ ≤ 1} => (1 - ε)⁻¹ • h x.1 by fun_prop)
          fun x => mem_closedBall_zero_iff.2 x.2))).congr fun x => ?_
      simp only [Set.domRestrict, comp_apply, dif_pos (show ‖(1 - ε)⁻¹ • h x‖ ≤ 1 from x.2)]
  · simp only [hg]
    split_ifs with h1 h2
    · exact hfO (hann _ (hclampn _ h1))
    · exact (Φ _).2
    · exact absurd (hin x h1) h2
  · have hx' := abs_lt.1 (show |‖h x‖ - 1| < ε from hx)
    have hne : ‖h x‖ ≠ 0 := by linarith [hx'.1]
    simp only [hg, if_pos (show 1 - ε ≤ ‖h x‖ by linarith [hx'.1])]
    congr 1
    rw [hclamp]
    simp only
    rw [max_eq_left (by linarith [hx'.1]), min_eq_left (by linarith [hx'.2]), div_self hne,
      one_smul, h.symm_apply_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]

omit [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] in
/-- Where a map is a local diffeomorphism it is one nearby, with injective differential. -/
private theorem localDiffeo_facts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → M} {z : E} (h : IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ G z) :
    Injective (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) G z) ∧
      (∀ᶠ y in 𝓝 z, IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ G y) ∧
      ∀ᶠ p in 𝓝 (z, z), G p.1 = G p.2 → p.1 = p.2 := by
  obtain ⟨Φ, hz, hΦ⟩ := h
  have hh : IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ G z := ⟨Φ, hz, hΦ⟩
  refine ⟨(hh.mfderivToContinuousLinearEquiv (by simp)).injective,
    eventually_of_mem (Φ.open_source.mem_nhds hz) fun y hy => ⟨Φ, hy, hΦ⟩, ?_⟩
  filter_upwards [(Φ.open_source.prod Φ.open_source).mem_nhds
    (show (z, z) ∈ Φ.source ×ˢ Φ.source from ⟨hz, hz⟩)] with p hp heq
  exact Φ.toPartialEquiv.injOn hp.1 hp.2 (by rw [← hΦ hp.1, ← hΦ hp.2]; exact heq)

/-- The conjugation of the fibre. -/
private def conjFibre : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A model near the edge reads in a thickening of its plane as a germ fixing the plane, with
orientation preserving normal part after a choice of the orientation of the fibre. -/
private theorem exists_reading {Θ : ℂ × ℂ → M} {N₀ : Set (ℂ × ℂ)} (hN₀ : IsOpen N₀)
    (he : whitneyEdge ×ˢ ({0} : Set ℂ) ⊆ N₀)
    (hΘ : ∀ z ∈ N₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ z)
    {H₀ : ℂ × ℂ → M} {NH : Set (ℂ × ℂ)} (hNH : IsOpen NH)
    (hH₀ : ∀ z ∈ NH, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H₀ z)
    (hW : whitneyDisc ×ˢ ({0} : Set ℂ) ⊆ NH) {O : Set M} (hH₀O : MapsTo H₀ NH O)
    (heq : ∀ᶠ x in 𝓝ˢ whitneyEdge, H₀ (x, 0) = Θ (x, 0)) :
    ∃ (H : ℂ × ℂ → M) (N : Set (ℂ × ℂ)) (ξ : ℂ × ℂ → ℂ × ℂ) (V : Set (ℂ × ℂ)) (U : Set ℂ),
      IsOpen N ∧ whitneyDisc ×ˢ ({0} : Set ℂ) ⊆ N ∧ MapsTo H N O ∧
      (∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H z) ∧ IsOpen V ∧
      ContDiffOn ℝ ∞ ξ V ∧ (∀ z ∈ V, ξ z ∈ N ∧ H (ξ z) = Θ z) ∧
      IsOpen U ∧ whitneyEdge ⊆ U ∧ (∀ x ∈ U, ((x, 0) : ℂ × ℂ) ∈ V ∧ ξ (x, 0) = (x, 0)) ∧
      ∀ x ∈ U, 0 < (conj (fderiv ℝ ξ (x, 0) (0, 1)).2 *
        (fderiv ℝ ξ (x, 0) (0, Complex.I)).2).im := by
  have hΘc : Continuous fun z : ↥N₀ => Θ z :=
    ContinuousOn.comp_continuous (fun z hz => (hΘ z hz).contMDiffAt.continuousAt.continuousWithinAt)
      continuous_subtype_val fun z => z.2
  have hL : IsCompact (Subtype.val ⁻¹' (whitneyEdge ×ˢ ({0} : Set ℂ)) : Set ↥N₀) :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rw [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
      exact isCompact_whitneyEdge.prod isCompact_singleton)
  have hedge : ∀ z ∈ whitneyEdge ×ˢ ({0} : Set ℂ), z ∈ NH ∧ H₀ z = Θ z := by
    rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    exact ⟨hW ⟨hx.1, rfl⟩, heq.self_of_nhdsSet x hx⟩
  obtain ⟨V₁, ι, hLV, hι, hιeq⟩ := exists_lift_extension hNH hH₀ hΘc hL
    continuous_subtype_val.continuousOn (fun z hz => (hedge _ hz).1) fun z hz => (hedge _ hz).2
  set ξ : ℂ × ℂ → ℂ × ℂ := fun z => if h : z ∈ N₀ then ι ⟨z, h⟩ else z with hξ
  set V : Set (ℂ × ℂ) := Subtype.val '' V₁
  have hV : IsOpen V := hN₀.isOpenMap_subtype_val _ hι.isOpen
  have hlift : IsLiftOn H₀ NH Θ V ξ := by
    refine ⟨hV, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h1 := hι.continuousOn.continuousAt (hι.isOpen.mem_nhds hz)
      refine (hN₀.isOpenEmbedding_subtypeVal.continuousAt_iff).1 (h1.congr ?_)
      exact Eventually.of_forall fun y => by simp [hξ]
    · rintro _ ⟨z, hz, rfl⟩
      simp only [hξ, dif_pos z.2]
      exact hι.mapsTo hz
    · rintro _ ⟨z, hz, rfl⟩
      simp only [hξ, dif_pos z.2]
      exact hι.apply_eq z hz
  have hξs : ContDiffOn ℝ ∞ ξ V := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hz
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hlift.contMDiffWithinAt (s := univ) hH₀ ⟨y, hy, rfl⟩
        (hΘ y y.2).contMDiffAt.contMDiffWithinAt).mono (subset_univ _))
  have hfix : ∀ x ∈ whitneyEdge, ((x, 0) : ℂ × ℂ) ∈ V ∧ ∀ᶠ y in 𝓝 x, ξ (y, 0) = (y, 0) := by
    intro x hx
    have hz : ((x, 0) : ℂ × ℂ) ∈ N₀ := he ⟨hx, rfl⟩
    have hzL : (⟨(x, 0), hz⟩ : ↥N₀) ∈ Subtype.val ⁻¹' (whitneyEdge ×ˢ ({0} : Set ℂ)) := ⟨hx, rfl⟩
    have hzV : ((x, 0) : ℂ × ℂ) ∈ V := ⟨_, hLV hzL, rfl⟩
    refine ⟨hzV, ?_⟩
    have hξx : ξ (x, 0) = (x, 0) := by simp only [hξ, dif_pos hz]; exact hιeq hzL
    have hc : ContinuousAt (fun y : ℂ => (ξ (y, 0), ((y, 0) : ℂ × ℂ))) x :=
      ((hlift.continuousOn.continuousAt (hV.mem_nhds hzV)).comp (f := fun y : ℂ => (y, (0 : ℂ)))
        (by fun_prop)).prodMk (by fun_prop)
    have hc' := hc.tendsto
    simp only [hξx] at hc'
    filter_upwards [hc'.eventually (localDiffeo_facts (hH₀ _ (hW
      (show ((x, 0) : ℂ × ℂ) ∈ whitneyDisc ×ˢ ({0} : Set ℂ) from ⟨hx.1, rfl⟩)))).2.2,
      (heq.filter_mono (nhds_le_nhdsSet hx)),
      (show ContinuousAt (fun y : ℂ => ((y, 0) : ℂ × ℂ)) x by fun_prop).preimage_mem_nhds
        (hV.mem_nhds hzV)] with y h1 h2 h3
    exact h1 ((hlift.apply_eq _ h3).trans h2.symm)
  set U₀ : Set ℂ := interior {y | ((y, 0) : ℂ × ℂ) ∈ V ∧ ξ (y, 0) = (y, 0)}
  have hU₀e : whitneyEdge ⊆ U₀ := fun x hx => by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hfix x hx).2, (show ContinuousAt (fun y : ℂ => ((y, 0) : ℂ × ℂ)) x by
      fun_prop).preimage_mem_nhds (hV.mem_nhds (hfix x hx).1)] with y h1 h2
    exact ⟨h2, h1⟩
  set s : ℂ → ℝ := fun x =>
    (conj (fderiv ℝ ξ (x, 0) (0, 1)).2 * (fderiv ℝ ξ (x, 0) (0, Complex.I)).2).im with hs
  have hsc : ContinuousOn s U₀ := fun x hx => by
    have hd : ContinuousAt (fun y : ℂ => fderiv ℝ ξ (y, 0)) x :=
      ((hξs.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt
        (hV.mem_nhds (interior_subset hx).1)).comp (f := fun y : ℂ => (y, (0 : ℂ))) (by fun_prop)
    exact (Complex.continuous_im.continuousAt.comp (((Complex.continuous_conj.continuousAt).comp
      (hd.clm_apply continuousAt_const).snd).mul (hd.clm_apply continuousAt_const).snd)
        ).continuousWithinAt
  have hsne : ∀ x ∈ U₀, s x ≠ 0 := by
    intro x hx
    obtain ⟨hxV, hξx⟩ := interior_subset hx
    have hd := ((hξs.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
    have hinj : Injective (fderiv ℝ ξ (x, 0)) := by
      obtain ⟨y, hyV, hy⟩ := hxV
      have hN₀x : ((x, 0) : ℂ × ℂ) ∈ N₀ := hy ▸ y.2
      have hH := hH₀ _ (hlift.mapsTo ⟨y, hyV, hy⟩)
      have h1 : H₀ ∘ ξ =ᶠ[𝓝 (x, 0)] Θ :=
        eventually_of_mem (hV.mem_nhds ⟨y, hyV, hy⟩) hlift.apply_eq
      have h2 := (localDiffeo_facts (hΘ _ hN₀x)).1
      rw [← h1.mfderiv_eq, mfderiv_comp (x, 0) (hH.mdifferentiableAt (by simp))
        hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv] at h2
      exact Injective.of_comp h2
    -- the differential fixes the plane
    have hplane : ∀ a, fderiv ℝ ξ (x, 0) (a, 0) = (a, 0) := fun a => by
      have h1 := hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℂ))
      have h2 : HasFDerivAt (fun y : ℂ => ((y, 0) : ℂ × ℂ)) (ContinuousLinearMap.inl ℝ ℂ ℂ) x :=
        hasFDerivAt_prodMk_left x (0 : ℂ)
      have h3 := (h1.congr_of_eventuallyEq (eventually_of_mem (isOpen_interior.mem_nhds hx)
        fun y hy => ((interior_subset hy).2).symm)).unique h2
      exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L a) h3
    intro h0
    set a := (fderiv ℝ ξ (x, 0) (0, 1)).2 with ha
    set b := (fderiv ℝ ξ (x, 0) (0, Complex.I)).2 with hb
    -- a combination with no normal part is tangent
    have hkey : ∀ p q : ℝ, p • a + q • b = 0 → p = 0 ∧ q = 0 := fun p q hpq => by
      set u : ℂ := p • (1 : ℂ) + q • Complex.I
      have hu : (0, u) = p • ((0, 1) : ℂ × ℂ) + q • ((0, Complex.I) : ℂ × ℂ) := by simp [u]
      have h1 : (fderiv ℝ ξ (x, 0) (0, u)).2 = 0 := by
        rw [hu, map_add, map_smul, map_smul]
        exact hpq
      have h2 : ((0, u) : ℂ × ℂ) = ((fderiv ℝ ξ (x, 0) (0, u)).1, 0) := hinj (by
        rw [hplane]
        exact Prod.ext rfl h1)
      have h3 : u = 0 := congrArg Prod.snd h2
      exact ⟨by simpa [u] using congrArg Complex.re h3, by simpa [u] using congrArg Complex.im h3⟩
    have ha0 : a ≠ 0 := fun h => one_ne_zero (hkey 1 0 (by simp [h])).1
    set r : ℝ := (conj a * b).re / Complex.normSq a
    have hz : conj a * b = ((conj a * b).re : ℂ) := Complex.ext (by simp) (by simpa [hs] using h0)
    have : (-r) • a + (1 : ℝ) • b = 0 := by
      have hN : (Complex.normSq a : ℂ) ≠ 0 := by simpa [Complex.normSq_eq_zero] using ha0
      have hb' : b = ((conj a * b).re : ℂ) * a / (Complex.normSq a : ℂ) := by
        rw [← hz, eq_div_iff hN, ← Complex.mul_conj]
        ring
      rw [one_smul, Complex.real_smul]
      conv_lhs => rw [hb']
      simp only [r]
      push_cast
      field_simp
      ring
    exact one_ne_zero (hkey _ _ this).2
  have hsign : (∀ x ∈ whitneyEdge, 0 < s x) ∨ ∀ x ∈ whitneyEdge, s x < 0 := by
    by_cases h : ∀ x ∈ whitneyEdge, 0 < s x
    · exact Or.inl h
    · push Not at h
      obtain ⟨x₀, hx₀, hle⟩ := h
      refine Or.inr fun x hx => not_le.1 fun hge => ?_
      obtain ⟨y, hy, hy0⟩ := isPreconnected_whitneyEdge.intermediate_value hx₀ hx
        (hsc.mono hU₀e) (mem_Icc.2 ⟨hle, hge⟩)
      exact hsne y (hU₀e hy) hy0
  rcases hsign with hpos | hneg
  · refine ⟨H₀, NH, ξ, V, U₀ ∩ s ⁻¹' Ioi 0, hNH, hW, hH₀O, hH₀, hV, hξs,
      fun z hz => ⟨hlift.mapsTo hz, hlift.apply_eq z hz⟩,
      hsc.isOpen_inter_preimage isOpen_interior isOpen_Ioi,
      fun x hx => ⟨hU₀e hx, hpos x hx⟩,
      fun x hx => by obtain ⟨h1, h2⟩ := interior_subset hx.1; exact ⟨h1, h2⟩,
      fun x hx => hx.2⟩
  · refine ⟨H₀ ∘ conjFibre, conjFibre ⁻¹' NH, conjFibre ∘ ξ, V, U₀ ∩ s ⁻¹' Iio 0,
      hNH.preimage conjFibre.continuous, fun z hz => ?_, fun z hz => hH₀O hz,
      fun z hz => ?_, hV, conjFibre.contDiff.comp_contDiffOn hξs, fun z hz => ?_,
      hsc.isOpen_inter_preimage isOpen_interior isOpen_Iio,
      fun x hx => ⟨hU₀e hx, hneg x hx⟩, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨x, v⟩ := z
      obtain ⟨hx, rfl : v = 0⟩ := hz
      show conjFibre (x, 0) ∈ NH
      rw [show conjFibre (x, 0) = (x, 0) by simp [conjFibre]]
      exact hW ⟨hx, rfl⟩
    · exact IsLocalDiffeomorphAt.comp (f := conjFibre) (g := H₀) _ _
        (isLocalDiffeomorphAt_of_injective_fderiv (Eventually.of_forall fun _ =>
          conjFibre.contDiff.contDiffAt) (by rw [conjFibre.fderiv]; exact conjFibre.injective))
        (hH₀ _ hz)
    · refine ⟨?_, ?_⟩
      · show conjFibre (conjFibre (ξ z)) ∈ NH
        rw [show conjFibre (conjFibre (ξ z)) = ξ z by simp [conjFibre]]
        exact hlift.mapsTo hz
      · show H₀ (conjFibre (conjFibre (ξ z))) = Θ z
        rw [show conjFibre (conjFibre (ξ z)) = ξ z by simp [conjFibre]]
        exact hlift.apply_eq z hz
    · obtain ⟨h1, h2⟩ := interior_subset hx.1
      exact ⟨h1, by show conjFibre (ξ (x, 0)) = (x, 0); rw [h2]; simp [conjFibre]⟩
    · have hd := ((hξs.contDiffAt (hV.mem_nhds (interior_subset hx.1).1)).differentiableAt
        (by simp)).hasFDerivAt
      rw [(conjFibre.hasFDerivAt.comp _ hd).fderiv]
      have hx2 : s x < 0 := hx.2
      simp only [hs] at hx2
      simp [conjFibre] at hx2 ⊢
      linarith

/-- **An immersed Whitney disc from a model along its edge.** -/
theorem exists_whitneyDisc_of_germ {O : Set M} (hO : IsOpen O)
    (hOint : O ⊆ (𝓡∂ 4).interior M) {Θ : ℂ × ℂ → M}
    (hnull : ∀ (γ : C(Circle, ↥O)) (c : C(Circle, ℂ)), (∀ θ, c θ ∈ whitneyEdge) →
      (∀ θ, (γ θ : M) = Θ (c θ, 0)) → γ.Nullhomotopic) {N₀ : Set (ℂ × ℂ)} (hN₀ : IsOpen N₀)
    (he : whitneyEdge ×ˢ ({0} : Set ℂ) ⊆ N₀)
    (hΘ : ∀ z ∈ N₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ z)
    (hΘO : MapsTo Θ N₀ O) :
    ∃ (q : ℂ × ℂ → M) (N : Set (ℂ × ℂ)) (P : ℂ × ℂ → ℂ × ℂ), IsOpen N ∧ whitneyPlate ⊆ N ∧
      (∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q z) ∧ MapsTo q N O ∧
      ∀ w ∈ bottomEdge ∪ topEdge, P (w, 0) = (w, 0) ∧ ContinuousAt P (w, 0) ∧
        (∀ᶠ z in 𝓝 (w, 0), q z = Θ (P z)) ∧
        (w ∈ bottomEdge → ∀ᶠ z in 𝓝 ((w, 0) : ℂ × ℂ), P z ∈ sheet ↔ z ∈ sheet) ∧
        (w ∈ topEdge → ∀ᶠ z in 𝓝 ((w, 0) : ℂ × ℂ), P z = z) := by
  have hinl : Continuous fun x : ℂ => ((x, 0) : ℂ × ℂ) := by fun_prop
  set U₁ : Set ℂ := (fun x : ℂ => ((x, 0) : ℂ × ℂ)) ⁻¹' N₀
  have hU₁ : IsOpen U₁ := hN₀.preimage hinl
  have hU₁e : whitneyEdge ⊆ U₁ := fun x hx => he ⟨hx, rfl⟩
  -- a continuous disc, made an immersion
  obtain ⟨g, U', hU', hU'e, hU'U, hg, hgO, hgf⟩ := exists_extension hnull hU₁ hU₁e
    (f := fun x => Θ (x, 0))
    (fun x hx => ((hΘ _ hx).contMDiffAt.continuousAt.comp (f := fun x : ℂ => (x, (0 : ℂ)))
      hinl.continuousAt).continuousWithinAt) fun x hx => hΘO hx
  have hgimm : ∀ x ∈ U', ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ g x ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) g x) := fun x hx => by
    have heq : g =ᶠ[𝓝 x] Θ ∘ fun x : ℂ => ((x, 0) : ℂ × ℂ) :=
      eventually_of_mem (hU'.mem_nhds hx) hgf
    have hinlD : ContDiff ℝ ∞ fun x : ℂ => ((x, 0) : ℂ × ℂ) :=
      contDiff_id.prodMk contDiff_const
    refine ⟨((hΘ _ (hU'U hx)).contMDiffAt.comp x hinlD.contMDiff.contMDiffAt).congr_of_eventuallyEq
      heq, ?_⟩
    rw [heq.mfderiv_eq, mfderiv_comp x ((hΘ _ (hU'U hx)).mdifferentiableAt (by simp))
      (hinlD.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℂ)).fderiv]
    exact (localDiffeo_facts (hΘ _ (hU'U hx))).1.comp fun a b h => (Prod.ext_iff.1 h).1
  obtain ⟨E, hE, heE, hEU⟩ := exists_compact_between isCompact_whitneyEdge hU' hU'e
  obtain ⟨k, -, hkO, hkE, hkimm⟩ := exists_immersion_extension (I := 𝓡∂ 4) (by simp) hg hO hOint
    hgO hE.isClosed hU' hEU hgimm (isCompact_closedBall (0 : ℂ) 2)
  obtain ⟨H₀, NH, hNH, hballN, hH₀, hH₀O, hH₀k⟩ := exists_localDiffeomorph_thickening hO hOint
    hkO fun x hx => hkimm.self_of_nhdsSet x (Or.inr hx)
  -- the germ read in the thickening
  obtain ⟨H, NH', ξ, V, U, hNH', hW, hHO, hH, hV, hξs, hξ, hU, hUe, hUfix, hpos⟩ :=
    exists_reading hN₀ he hΘ hNH hH₀
      (fun z hz => hballN ⟨plateBase_subset_ball hz.1, hz.2⟩) hH₀O (by
        filter_upwards [(isOpen_interior.inter (hU'.inter isOpen_ball)).mem_nhdsSet.2
          (fun x hx => ⟨heE hx, hU'e hx, plateBase_subset_ball hx.1⟩),
          hkE.filter_mono (nhdsSet_mono (heE.trans interior_subset))] with x hx hxk
        rw [hH₀k x hx.2.2, hxk]
        exact hgf hx.2.1)
  -- extend the normal part
  set A : ℂ → ℂ →L[ℝ] ℂ := fun x => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    ((fderiv ℝ ξ (x, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  have hAs : ContDiffOn ℝ ∞ A U := by
    refine contDiffOn_const.clm_comp (ContDiffOn.clm_comp ?_ contDiffOn_const)
    exact (hξs.fderiv_of_isOpen hV (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun x hx => (hUfix x hx).1
  obtain ⟨j, B, hB, hBinj, hBA⟩ := exists_normalExtension hU hUe hAs fun x hx => hpos x hx
  obtain ⟨W, hW', hWe, hWA⟩ : ∃ W, IsOpen W ∧ whitneyEdge ⊆ W ∧
      ∀ x ∈ W, (∀ v, B x v = A x (edgeTurn j x * v)) ∧ x ∈ U ∧ x ∈ edgeTurnDomain := by
    obtain ⟨W, hW, hWsub⟩ := eventually_nhdsSet_iff_exists.1 hBA
    exact ⟨W ∩ (U ∩ edgeTurnDomain), hW.inter (hU.inter isOpen_edgeTurnDomain),
      subset_inter hWsub.1 (subset_inter hUe whitneyEdge_subset_edgeTurnDomain),
      fun x hx => ⟨hWsub.2 x hx.1, hx.2.1, hx.2.2⟩⟩
  obtain ⟨K, hK, heK, hKW⟩ := exists_compact_between isCompact_whitneyEdge hW' hWe
  obtain ⟨K', hK', hKK', hK'W⟩ := exists_compact_between hK hW' hKW
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℂ) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_left.2 fun x h h' => h (hKK' h'))
  set τ : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, edgeTurn j z.1 * z.2) with hτdef
  set Ξ : ℂ × ℂ → ℂ × ℂ := fun z => χ z.1 • ξ (τ z) + (1 - χ z.1) • (z.1, B z.1 z.2) with hΞdef
  have hτs : ∀ z : ℂ × ℂ, z.1 ∈ W → ContDiffAt ℝ ∞ τ z := fun z hz =>
    contDiffAt_fst.prodMk (((contDiffAt_edgeTurn j (hWA _ hz).2.2).comp z contDiffAt_fst).mul
      contDiffAt_snd)
  have hτ0 : ∀ x : ℂ, τ (x, 0) = (x, 0) := fun x => by simp [hτdef]
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hlin : ContDiff ℝ ∞ fun z : ℂ × ℂ => (z.1, B z.1 z.2) :=
    contDiff_fst.prodMk ((hB.comp contDiff_fst).clm_apply contDiff_snd)
  have hΞs : ∀ x : ℂ, ∀ᶠ z in 𝓝 ((x, 0) : ℂ × ℂ), ContDiffAt ℝ ∞ Ξ z := fun x => by
    by_cases hx : x ∈ K'
    · have hxW := hK'W hx
      have hxV : τ (x, 0) ∈ V := (hτ0 x).symm ▸ (hUfix x (hWA x hxW).2.1).1
      filter_upwards [(hW'.preimage continuous_fst).mem_nhds (x := ((x, 0) : ℂ × ℂ)) hxW,
        (hτs (x, 0) hxW).continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with z hz hzV
      exact ((hχs.contDiffAt.comp z contDiffAt_fst).smul
        ((hξs.contDiffAt (hV.mem_nhds hzV)).comp z (hτs z hz))).add
        ((contDiffAt_const.sub (hχs.contDiffAt.comp z contDiffAt_fst)).smul hlin.contDiffAt)
    · filter_upwards [(hK'.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
        (x := ((x, 0) : ℂ × ℂ)) hx] with z hz
      refine hlin.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hK'.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hz] with y hy
      simp [hΞdef, show χ y.1 = 0 from hχ0 fun h => hy (interior_subset h)]
  have hΞ0 : ∀ x : ℂ, Ξ (x, 0) = (x, 0) := fun x => by
    by_cases hx : x ∈ K'
    · simp only [hΞdef, hτ0, (hUfix x (hWA x (hK'W hx)).2.1).2, map_zero]
      rw [← add_smul, add_sub_cancel, one_smul]
    · simp [hΞdef, show χ x = 0 from hχ0 fun h => hx (interior_subset h)]
  have hΞinj : ∀ x : ℂ, Injective (fderiv ℝ Ξ (x, 0)) := fun x => by
    have hd := ((hΞs x).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hplane : ∀ a, fderiv ℝ Ξ (x, 0) (a, 0) = (a, 0) := fun a => by
      have h1 := (hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℂ))).congr_of_eventuallyEq
        (f₁ := fun y : ℂ => ((y, 0) : ℂ × ℂ)) (Eventually.of_forall fun y => by simp [hΞ0])
      exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L a) (h1.unique (hasFDerivAt_prodMk_left x (0 : ℂ)))
    have hnormal : ∀ v, (fderiv ℝ Ξ (x, 0) (0, v)).2 = B x v := fun v => by
      have h2 := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp (0 : ℂ)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : ℂ))
      refine congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h2.unique ?_)
      by_cases hx : x ∈ K'
      · have hxW := hK'W hx
        have hξd := ((hξs.contDiffAt (hV.mem_nhds (hUfix x (hWA x hxW).2.1).1)).differentiableAt
          (by simp)).hasFDerivAt
        have h3 : HasFDerivAt (fun u : ℂ => (ξ (x, edgeTurn j x * u)).2)
            ((A x).comp (ContinuousLinearMap.mul ℝ ℂ (edgeTurn j x))) 0 := by
          have h1 : HasFDerivAt (fun p => (ξ p).2)
              ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ ξ (x, 0)))
              ((fun u : ℂ => ((x, edgeTurn j x * u) : ℂ × ℂ)) 0) := by
            simp only [mul_zero]
            exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hξd
          refine (HasFDerivAt.comp (f := fun u : ℂ => ((x, edgeTurn j x * u) : ℂ × ℂ)) (0 : ℂ) h1
            ((hasFDerivAt_const x (0 : ℂ)).prodMk
              (ContinuousLinearMap.mul ℝ ℂ (edgeTurn j x)).hasFDerivAt)).congr_fderiv ?_
          ext v; simp [A]
        refine ((h3.const_smul (χ x)).add (((B x).hasFDerivAt (x := 0)).const_smul (1 - χ x))
          |>.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
        · refine ContinuousLinearMap.ext fun u => ?_
          show χ x • A x (edgeTurn j x * u) + (1 - χ x) • B x u = B x u
          rw [← (hWA x hxW).1 u, ← add_smul, add_sub_cancel, one_smul]
        · simp [hΞdef, hτdef]
      · refine (B x).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
        simp [hΞdef, show χ x = 0 from hχ0 fun h => hx (interior_subset h)]
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hav
    have hsplit : fderiv ℝ Ξ (x, 0) (a, v) = (a, 0) + fderiv ℝ Ξ (x, 0) (0, v) := by
      conv_lhs => rw [show ((a, v) : ℂ × ℂ) = (a, 0) + (0, v) by simp, map_add, hplane]
    rw [hsplit] at hav
    have hv : v = 0 := by
      refine hBinj x ?_
      rw [map_zero, ← hnormal]
      simpa using congrArg Prod.snd hav
    subst hv
    simpa [show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, Prod.ext_iff] using hav
  set G : ℂ × ℂ → M := H ∘ Ξ with hGdef
  set NG : Set (ℂ × ℂ) :=
    interior {z | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G z ∧ G z ∈ O}
  have hGO : ∀ x ∈ whitneyDisc, H (x, 0) ∈ O := fun x hx => hHO (hW ⟨hx, rfl⟩)
  have hNGW : whitneyDisc ×ˢ ({0} : Set ℂ) ⊆ NG := by
    rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    rw [mem_interior_iff_mem_nhds]
    have hld : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G (x, 0) :=
      IsLocalDiffeomorphAt.comp (f := Ξ) (g := H) _ _
        (isLocalDiffeomorphAt_of_injective_fderiv (hΞs x) (hΞinj x))
        (by rw [hΞ0]; exact hH _ (hW ⟨hx, rfl⟩))
    filter_upwards [(localDiffeo_facts hld).2.1, hld.contMDiffAt.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (show G (x, 0) ∈ O by rw [hGdef, comp_apply, hΞ0]; exact hGO x hx))] with z h h'
    exact ⟨h, h'⟩
  -- near the bottom edge the germ is unchanged
  set R : Set (ℂ × ℂ) := (Prod.fst ⁻¹' interior K ∩ {z | z.1.im < 1 / 2}) ∩ V ∩ NG
  have hR : IsOpen R :=
    ((((isOpen_interior.preimage continuous_fst)).inter (isOpen_lt (show Continuous fun z : ℂ × ℂ => z.1.im by fun_prop) continuous_const)
      ).inter hV).inter isOpen_interior
  have hbot : bottomEdge ×ˢ ({0} : Set ℂ) ⊆ R := by
    rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    have hxe : x ∈ whitneyEdge := mem_edge_iff.2 (Or.inl hx)
    exact ⟨⟨⟨heK hxe, show x.im < 1 / 2 by rw [hx.2]; norm_num⟩, (hUfix x (hUe hxe)).1⟩,
      hNGW ⟨hx.1, rfl⟩⟩
  have hbc : IsCompact bottomEdge :=
    isCompact_plateBase.inter_right (isClosed_eq Complex.continuous_im continuous_const)
  obtain ⟨d, hd, hdR⟩ := (hbc.prod isCompact_singleton).exists_thickening_subset_open hR hbot
  set δ := min (d / 3) (1 / 8) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  set Q := twistMap j δ with hQ
  have hG1 : ∀ z : ℂ × ℂ, z.1 ∈ interior K → G z = H (ξ (τ z)) := fun z hz => by
    simp [hGdef, hΞdef, show χ z.1 = 1 from hχ1 (interior_subset hz),
      show ((0 : ℂ), (0 : ℂ)) = 0 from rfl]
  have hplate : ∀ x ∈ whitneyDisc, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (G ∘ Q) (x, 0) ∧
      G (Q (x, 0)) ∈ O := fun x hx => by
    have hQx : Q (x, 0) ∈ NG := by
      by_cases hband : 1 / 4 ≤ |x.re|
      · rw [hQ, twistMap_eq_self hband]; exact hNGW ⟨hx, rfl⟩
      by_cases ht : δ ≤ x.im
      · rw [hQ, twistMap_eq_rotate hδ (z := (x, 0)) ht, mul_zero]; exact hNGW ⟨hx, rfl⟩
      · refine (hdR (mem_thickening_iff.2 ⟨((x.re : ℂ), 0), ⟨⟨⟨by simp, ?_⟩, by simp⟩, rfl⟩, ?_⟩)).2
        · have h1 : x.re ^ 2 < 1 := by
            nlinarith [sq_abs x.re, abs_nonneg x.re, not_le.1 hband]
          simpa using h1.le
        · have hn := sq_add_normSq_twistMap j δ (x, 0)
          simp only [map_zero, add_zero] at hn
          have him : x.im < δ := not_le.1 ht
          have h0 : 0 ≤ x.im := hx.1
          have hδd : δ < d := (min_le_left _ _).trans_lt (by linarith)
          rw [Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Complex.dist_eq, show (Q (x, 0)).1 - (x.re : ℂ) =
              ((Q (x, 0)).1.im : ℂ) * Complex.I from Complex.ext (by simp [hQ]) (by simp),
              norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            refine (abs_le.2 ?_).trans_lt (him.trans hδd)
            constructor <;> nlinarith [Complex.normSq_nonneg (Q (x, 0)).2]
          · rw [Complex.dist_eq, sub_zero]
            refine lt_of_le_of_lt ?_ (him.trans hδd)
            have := Complex.normSq_eq_norm_sq (Q (x, 0)).2
            nlinarith [norm_nonneg (Q (x, 0)).2, sq_nonneg (Q (x, 0)).1.im]
    obtain ⟨hld, hmem⟩ := interior_subset hQx
    exact ⟨IsLocalDiffeomorphAt.comp (f := Q) (g := G) _ _
      (isLocalDiffeomorphAt_of_injective_fderiv (Eventually.of_forall fun z =>
        (contDiff_twistMap j δ).contDiffAt) (injective_fderiv_twistMap hδ j x)) hld, hmem⟩
  set N : Set (ℂ × ℂ) :=
    interior {z | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (G ∘ Q) z ∧ G (Q z) ∈ O}
  set P : ℂ × ℂ → ℂ × ℂ := fun z => if z.1.im < 1 / 2 then Q z else z with hP
  refine ⟨G ∘ Q, N, P, isOpen_interior, ?_, fun z hz => (interior_subset hz).1,
    fun z hz => (interior_subset hz).2, fun w hw => ?_⟩
  · rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    obtain ⟨h1, h2⟩ := hplate x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(localDiffeo_facts h1).2.1,
      h1.contMDiffAt.continuousAt.preimage_mem_nhds (hO.mem_nhds h2)] with z h h'
    exact ⟨h, h'⟩
  have hwe : w ∈ whitneyEdge := mem_edge_iff.2 hw
  have hQw : Q (w, 0) = (w, 0) := by
    rcases hw with hb | ht
    · exact twistMap_of_mem_sheet hδ ⟨hb.2, by simp⟩
    · by_cases hband : 1 / 4 ≤ |w.re|
      · exact twistMap_eq_self hband
      · have h1 : δ ≤ w.im := by
          rw [ht.2]
          nlinarith [min_le_right (d / 3) (1 / 8), sq_abs w.re, abs_nonneg w.re, not_le.1 hband]
        rw [hQ, twistMap_eq_rotate hδ (z := (w, 0)) h1, mul_zero]
  have hQc : Continuous Q := (contDiff_twistMap j δ).continuous
  have hQt : Tendsto Q (𝓝 (w, 0)) (𝓝 (w, 0)) := hQc.tendsto' _ _ hQw
  have hKw : ∀ᶠ z in 𝓝 ((w, 0) : ℂ × ℂ), (Q z).1 ∈ interior K ∧ τ (Q z) ∈ V := by
    refine (hQt.eventually ((isOpen_interior.preimage continuous_fst).mem_nhds (heK hwe))).and
      (hQt.eventually ((hτs (w, 0) (hKW (interior_subset (heK hwe)))).continuousAt.preimage_mem_nhds
        (hV.mem_nhds ?_)))
    rw [hτ0]
    exact (hUfix w (hUe hwe)).1
  have hqQ : ∀ᶠ z in 𝓝 ((w, 0) : ℂ × ℂ), G (Q z) = Θ (τ (Q z)) :=
    hKw.mono fun z hz => (hG1 _ hz.1).trans (hξ _ hz.2).2
  -- the turns undo the twist
  by_cases hlow : w.im < 1 / 2
  · have hlowev : ∀ᶠ z in 𝓝 ((w, 0) : ℂ × ℂ), z.1.im < 1 / 2 ∧ (Q z).1.im < 1 / 2 :=
      (((show Continuous fun z : ℂ × ℂ => z.1.im by fun_prop).tendsto ((w, 0) : ℂ × ℂ)
        ).eventually_lt_const hlow).and (hQt.eventually
          (((show Continuous fun z : ℂ × ℂ => z.1.im by fun_prop).tendsto ((w, 0) : ℂ × ℂ)
            ).eventually_lt_const hlow))
    refine ⟨by rw [hP]; simp only; rw [if_pos hlow, hQw], ?_, ?_, fun hb => ?_, fun ht => ?_⟩
    · exact hQc.continuousAt.congr (hlowev.mono fun z hz => by simp only [hP, if_pos hz.1])
    · filter_upwards [hqQ, hlowev] with z h1 h2
      simp only [comp_apply, h1, hP, if_pos h2.1, hτdef, edgeTurn_eq_one (Or.inr h2.2), one_mul]
    · filter_upwards [hlowev, (show Continuous fun z : ℂ × ℂ => z.1.im by fun_prop
        ).tendsto ((w, 0) : ℂ × ℂ) |>.eventually_lt_const (show w.im < δ / 3 by rw [hb.2]; linarith)] with z h1 h2
      simp only [hP, if_pos h1.1]
      exact twistMap_mem_sheet_iff hδ h2.le
    · have hband : 1 / 4 < |w.re| := by
        rw [ht.2] at hlow
        nlinarith [sq_abs w.re, abs_nonneg w.re]
      filter_upwards [hlowev, (show Continuous fun z : ℂ × ℂ => |z.1.re| by fun_prop
        ).tendsto ((w, 0) : ℂ × ℂ) |>.eventually_const_lt hband] with z h1 h2
      simp only [hP, if_pos h1.1]
      exact twistMap_eq_self h2.le
  · have ht : w ∈ topEdge := hw.resolve_left fun hb => by
      rw [hb.2] at hlow; norm_num at hlow
    have hδw : δ < w.im := by
      linarith [not_lt.1 hlow, min_le_right (d / 3) (1 / 8)]
    have htop : ∀ᶠ z in 𝓝 ((w, 0) : ℂ × ℂ), τ (Q z) = z ∧ P z = z := by
      have hdich : ∀ᶠ z in 𝓝 ((w, 0) : ℂ × ℂ), z.1.im < 1 / 2 → 1 / 4 ≤ |z.1.re| := by
        rcases eq_or_lt_of_le (not_lt.1 hlow) with h | h
        · have hre : 1 / 4 < |w.re| := by
            have := ht.2
            nlinarith [sq_abs w.re, abs_nonneg w.re]
          filter_upwards [(show Continuous fun z : ℂ × ℂ => |z.1.re| by fun_prop
            ).tendsto ((w, 0) : ℂ × ℂ) |>.eventually_const_lt hre] with z hz _ using hz.le
        · filter_upwards [(show Continuous fun z : ℂ × ℂ => z.1.im by fun_prop
            ).tendsto ((w, 0) : ℂ × ℂ) |>.eventually_const_lt h] with z hz h' using absurd h' hz.not_gt
      filter_upwards [hdich, (show Continuous fun z : ℂ × ℂ => z.1.im by fun_prop
        ).tendsto ((w, 0) : ℂ × ℂ) |>.eventually_const_lt hδw,
        (show Continuous fun z : ℂ × ℂ => z.1.im by fun_prop).tendsto ((w, 0) : ℂ × ℂ) |>.eventually_const_lt
          (show (1 : ℝ) / 4 < w.im by linarith [not_lt.1 hlow])] with z h3 h1 h1'
      have hQz : Q z = (z.1, (twistPhase j z.1.re : ℂ) * z.2) := twistMap_eq_rotate hδ h1.le
      by_cases h2 : z.1.im < 1 / 2
      · have hre : 1 / 4 ≤ |z.1.re| := (h3 h2)
        simp [hP, hQ, twistMap_eq_self hre, hτdef, edgeTurn_eq_one (j := j) (Or.inl hre)]
      · refine ⟨?_, if_neg h2⟩
        rw [hQz, hτdef]
        simp only [edgeTurn, if_neg h2, twistPhase, Circle.coe_exp, ← mul_assoc,
          ← Complex.exp_add]
        simp
    refine ⟨(htop.self_of_nhds).2, ?_, ?_, fun hb => absurd (hb.2.symm ▸ (by norm_num : (0 : ℝ) < 1 / 2)) hlow,
      fun _ => htop.mono fun z hz => hz.2⟩
    · exact continuousAt_id.congr (htop.mono fun z hz => hz.2.symm)
    · filter_upwards [hqQ, htop] with z h1 h2
      rw [comp_apply, h1, h2.1, h2.2]

end DiscEmbedding
