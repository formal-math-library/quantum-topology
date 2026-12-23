/-
Quaternion valued functions without zeros, extended over a four-manifold off finitely many points.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.RegularValue
import Canon.Lemmas.Manifold.Integral.InteriorParametrization
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Extension off finitely many points

On a compact four-manifold a continuous function without zeros on a closed set, with values in the
quaternions, extends continuously without zeros off finitely many interior points: a smooth function
near an extension takes almost every value finitely often, and only at interior points.

## Main results

* `Manifold.ae_finite_preimage`: almost every value is taken at finitely many interior points.
* `FloerAnalysis.exists_extension_off_finite`: the extension.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Module MeasureTheory Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- The image of the boundary by a smooth map to a space of the same dimension is a null set. -/
theorem addHaar_image_boundary_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {u : M → E}
    (hu : ContMDiff I 𝓘(ℝ, E) ∞ u) : μ (u '' I.boundary M) = 0 := by
  obtain ⟨s, -, hs⟩ := (isCompact_univ (X := M)).elim_nhds_subcover
    (fun a => (extChartAt I a).source) fun a _ => extChartAt_source_mem_nhds a
  let Z : M → Set E := fun a =>
    {y | y ∈ (extChartAt I a).target ∧ (extChartAt I a).symm y ∈ I.boundary M}
  refine measure_mono_null (t := ⋃ a ∈ s, (u ∘ (extChartAt I a).symm) '' Z a) ?_
    ((measure_biUnion_null_iff s.countable_toSet).2 fun a _ =>
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ ?_
        (measure_boundary_eq_zero I μ a))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    refine mem_iUnion₂.2 ⟨a, ha, extChartAt I a x, ⟨(extChartAt I a).map_source hxa, ?_⟩, ?_⟩
    · rwa [(extChartAt I a).left_inv hxa]
    · rw [Function.comp_apply, (extChartAt I a).left_inv hxa]
  · exact (((contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm a))).differentiableOn (by simp))).mono fun y hy => hy.1

/-- A smooth map to a space of the same dimension takes almost every value finitely often, and only
at interior points. -/
theorem ae_finite_preimage (μ : Measure E) [μ.IsAddHaarMeasure] {u : M → E}
    (hu : ContMDiff I 𝓘(ℝ, E) ∞ u) :
    ∀ᵐ c ∂μ, (u ⁻¹' {c}).Finite ∧ ∀ x, u x = c → I.IsInteriorPoint x := by
  have h1 := addHaar_image_not_surjective_mfderiv_eq_zero μ isOpen_univ hu.contMDiffOn
  have h2 := addHaar_image_boundary_eq_zero μ hu
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2]
    with c hc hb
  have hi (x) (hx : u x = c) : I.IsInteriorPoint x :=
    (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hb ⟨x, h, hx⟩
  refine ⟨by_contra fun hinf => ?_, hi⟩
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_univ
    (subset_univ _)
  have hxc : u x = c := (isClosed_singleton.preimage hu.continuous).closure_eq.subset
    (mem_closure_iff_clusterPt.2 hx.clusterPt)
  have hs : Function.Surjective (mfderiv I 𝓘(ℝ, E) u x) :=
    by_contra fun h => hc ⟨x, ⟨mem_univ x, hi x hxc, h⟩, hxc⟩
  -- the value is not taken at other points near `x`
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, A = mfderiv I 𝓘(ℝ, E) u x := ⟨_, rfl⟩
  have hd : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, E) x u) A (range I)
      (extChartAt I x x) := hA ▸ ((hu.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).2
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap
    (LinearMap.ker_eq_bot.2 (LinearMap.injective_iff_surjective.2 (hA ▸ hs)))
  have hne := hd.eventually_ne (c := c) ⟨K, hK⟩
  have ht : Tendsto (extChartAt I x) (𝓝[≠] x)
      (𝓝[range I \ {extChartAt I x x}] extChartAt I x x) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(continuousAt_extChartAt x).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := I) x)] with y hy hys
    exact ⟨extChartAt_target_subset_range x ((extChartAt I x).map_source hys), fun h => hy
      ((extChartAt I x).injOn hys (mem_extChartAt_source x) h)⟩
  refine accPt_iff_frequently_nhdsNE.1 hx ?_
  filter_upwards [ht.eventually hne,
    mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := I) x)] with y hy hys h
  refine hy (Eq.trans ?_ h)
  show u ((extChartAt I x).symm (extChartAt I x y)) = u y
  rw [(extChartAt I x).left_inv hys]

end Manifold

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- A function without zeros on a closed set extends with finitely many zeros, all in the
interior. -/
theorem exists_extension_finite_zeros {A : Set X} (hA : IsClosed A) {f : X → ℍ[ℝ]}
    (hf : ContinuousOn f A) (h0 : ∀ x ∈ A, f x ≠ 0) :
    ∃ F : X → ℍ[ℝ], Continuous F ∧ EqOn F f A ∧ {x | F x = 0}.Finite ∧
      ∀ x, F x = 0 → (𝓡∂ 4).IsInteriorPoint x := by
  have : TietzeExtension.{0} ℍ[ℝ] := TietzeExtension.of_tvs ℝ
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_restrict_eq hA ⟨A.domRestrict f, hf.domRestrict⟩
  have hF₀f : EqOn F₀ f A := fun x hx => DFunLike.congr_fun hF₀ ⟨x, hx⟩
  obtain ⟨δ, hδ, hδA⟩ := hA.isCompact.exists_forall_le' (a := 0) (f := fun x => ‖F₀ x‖)
    (by fun_prop) fun x hx => norm_pos_iff.2 (hF₀f hx ▸ h0 x hx)
  -- a smooth function near the extension, with finitely many zeros
  obtain ⟨g, hg, -⟩ := F₀.continuous.exists_contMDiff_approx (𝓡∂ 4) ⊤
    (continuous_const (y := δ / 8)) fun _ => by positivity
  have hu : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (Quaternion.linearIsometryEquivTuple ∘ g) :=
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contMDiff).comp
      g.contMDiff
  obtain ⟨c, ⟨hc, hci⟩, hc0⟩ := (Measure.dense_of_ae
    (Manifold.ae_finite_preimage volume hu)).exists_dist_lt 0 (show 0 < δ / 8 by positivity)
  set c' := Quaternion.linearIsometryEquivTuple.symm c
  have hc' : ‖c'‖ < δ / 8 := by
    rwa [LinearIsometryEquiv.norm_map, ← dist_zero_left]
  let φ : X → ℝ := fun x => max 0 (min 1 (2 - 2 * ‖F₀ x‖ / δ))
  have hφ (x) : 0 ≤ φ x ∧ φ x ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hz (x) (hx : F₀ x + φ x • (g x - c' - F₀ x) = 0) : g x = c' := by
    have h1 : ‖F₀ x‖ ≤ δ / 4 := by
      rw [eq_neg_of_add_eq_zero_left hx, norm_neg, norm_smul, Real.norm_of_nonneg (hφ x).1]
      have h2 : ‖g x - c' - F₀ x‖ ≤ δ / 4 := by
        have h3 := norm_sub_le (g x - F₀ x) c'
        have h4 := hg x
        rw [dist_eq_norm] at h4
        rw [sub_right_comm]
        linarith
      calc φ x * ‖g x - c' - F₀ x‖ ≤ 1 * (δ / 4) :=
            mul_le_mul (hφ x).2 h2 (norm_nonneg _) zero_le_one
        _ = δ / 4 := one_mul _
    have h2 : φ x = 1 := by
      have h3 : 2 * ‖F₀ x‖ / δ ≤ 1 := by
        rw [div_le_one hδ]
        linarith
      show max 0 (min 1 _) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [h2, one_smul, add_sub_cancel] at hx
    exact sub_eq_zero.1 hx
  have hgc (x) (h : g x = c') : (Quaternion.linearIsometryEquivTuple ∘ g) x = c := by
    rw [Function.comp_apply, h, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨fun x => F₀ x + φ x • (g x - c' - F₀ x), ?_, fun x hx => ?_, hc.subset fun x hx =>
    hgc x (hz x hx), fun x hx => hci x (hgc x (hz x hx))⟩
  · have hg' : Continuous g := g.contMDiff.continuous
    fun_prop
  · have h1 : φ x = 0 := by
      have h2 : 1 ≤ ‖F₀ x‖ / δ := (one_le_div hδ).2 (hδA x hx)
      refine max_eq_left ((min_le_right _ _).trans ?_)
      rw [mul_div_assoc]
      linarith
    simp only [h1, zero_smul, add_zero]
    exact hF₀f hx

/-- **Extension off finitely many points.** The function `f` is continuous without zeros on the open
set `U`, off finitely many interior points; its restriction to the closed part `E` is extended. -/
theorem exists_extension_off_finite {E U : Set X} (hE : IsClosed E) (hU : IsOpen U) (hEU : E ⊆ U)
    {P : Finset X} (hP : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) {f : X → ℍ[ℝ]}
    (hf : ContinuousOn f (U \ P)) (hf0 : ∀ x ∈ U \ P, f x ≠ 0) :
    ∃ (Q : Finset X) (f' : X → ℍ[ℝ]), (∀ q ∈ Q, (𝓡∂ 4).IsInteriorPoint q) ∧
      ContinuousOn f' (Q : Set X)ᶜ ∧ (∀ x ∉ Q, f' x ≠ 0) ∧ ∀ x ∈ E, x ∉ P → f' x = f x := by
  classical
  -- the function is kept near its punctures in `E`
  have hPf (S : Set X) : IsClosed (P ∩ S : Set X) := (P.finite_toSet.inter_of_left S).isClosed
  obtain ⟨V, hV, hPV, hVU⟩ := normal_exists_closure_subset (hPf E)
    (hU.sdiff (hPf Eᶜ)) fun x hx => ⟨hEU hx.2, fun h => h.2 hx.2⟩
  have hVP {x} (hx : x ∈ E ∪ closure V) (h : x ∉ (P ∩ E : Set X)) : x ∈ U \ P := by
    refine ⟨hx.elim (fun h => hEU h) fun h => (hVU h).1, fun hxP => h ⟨hxP, ?_⟩⟩
    exact hx.elim id fun h => by_contra fun hxE => (hVU h).2 ⟨hxP, hxE⟩
  have hA {x} (hx : x ∈ (E ∪ closure V) \ V) : x ∈ U \ P := hVP hx.1 fun h => hx.2 (hPV h)
  obtain ⟨F, hF, hFf, hfin, hi⟩ := exists_extension_finite_zeros
    ((hE.union isClosed_closure).sdiff hV) (hf.mono fun x hx => hA hx) fun x hx => hf0 x (hA hx)
  refine ⟨P.filter (· ∈ E) ∪ hfin.toFinset, V.piecewise f F, fun q hq => ?_, ?_, fun x hx => ?_,
    fun x hx hxP => ?_⟩
  · rcases Finset.mem_union.1 hq with hq | hq
    · exact hP q (Finset.mem_filter.1 hq).1
    · exact hi q (hfin.mem_toFinset.1 hq)
  · refine ContinuousOn.piecewise (fun x hx => (hFf ?_).symm) (hf.mono fun x hx => hVP (.inr hx.2)
      fun h => hx.1 ?_) hF.continuousOn
    · rw [hV.frontier_eq] at hx
      exact ⟨.inr hx.2.1, hx.2.2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 h)
  · rw [Finset.mem_union, not_or, hfin.mem_toFinset] at hx
    by_cases hxV : x ∈ V
    · rw [piecewise_eq_of_mem _ _ _ hxV]
      exact hf0 x (hVP (.inr (subset_closure hxV)) fun h => hx.1 (Finset.mem_filter.2 h))
    · rw [piecewise_eq_of_notMem _ _ _ hxV]
      exact hx.2
  · by_cases hxV : x ∈ V
    · exact piecewise_eq_of_mem _ _ _ hxV
    · exact (piecewise_eq_of_notMem _ _ _ hxV).trans (hFf ⟨.inl hx, hxV⟩)

end FloerAnalysis
