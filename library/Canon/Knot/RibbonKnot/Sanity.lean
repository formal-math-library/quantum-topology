/-
Tests for ribbon discs and ribbon knots.
-/
import Canon.Knot.RibbonKnot
import Canon.Lemmas.Knot.RibbonDisc.GraphDisc
import Canon.Lemmas.Knot.RibbonDisc.SpunDisc
import Canon.Knot.SliceKnot.Sanity

/-!
# Tests for `Knot.IsRibbonDisc` and `Knot.IsRibbonKnot`

The discs are the graph discs `graphDisc a b` over the unit disc of the plane, at heights
`a (1 - r²)` and `b x₀ (1 - r²)`, all bounded by the unknot, and the flat disc.

* Ribbon discs: `graphDisc (1/4) 0`, with one minimum, and `graphDisc (18/25) (1/4)`, with minima
  and a saddle.  So the unknot is ribbon.  A shrunk folded trefoil bounds a ribbon disc too: a
  ribbon knot that is not trivial.
* Slice discs that are no ribbon discs, each failing one condition: the flat disc passes through
  the centre; the disc with `a² = 1/2`, `b = 0` has a degenerate minimum, its only critical point,
  and no local maximum; the disc `graphDisc (9/10) (1/10)` has non-degenerate critical points, one
  of them a local maximum.
* A ribbon knot is slice and bounds a slice surface of genus zero, so the trefoil `T(2, 3)` and
  every knot with a non-zero invariant `s` are not ribbon.
* At the boundary of a ribbon disc the radial function has no critical point; orientation does
  not matter.
-/

namespace Knot.RibbonKnotTest

open scoped Manifold ContDiff Topology
open Metric Set

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))}

/-! ### What a ribbon disc is -/

/-- A ribbon disc is a slice surface of genus zero of the knot. -/
theorem isSliceSurface_of_isRibbonDisc (h : IsRibbonDisc K S) : IsSliceSurface K S 0 := h.1

/-- A ribbon disc lies in the closed ball, misses the centre and meets the sphere in the knot. -/
theorem subset_of_isRibbonDisc (h : IsRibbonDisc K S) :
    S ⊆ closedBall 0 1 \ {0} ∧ S ∩ sphere 0 1 = Subtype.val '' K.carrier :=
  ⟨fun _ hp => ⟨h.1.subset_closedBall hp, fun h0 => h.2.1 (h0 ▸ hp)⟩, h.1.2.1⟩

/-- The radial function has no critical point at the boundary of a ribbon disc: some curve in
the disc leaves the sphere with a non-zero rate. -/
theorem no_critical_point_at_boundary (h : IsRibbonDisc K S) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ S) (hp1 : ‖p‖ = 1) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 4), c 0 = p ∧ (∀ᶠ t in 𝓝[≥] (0 : ℝ), c t ∈ S) ∧
      DifferentiableAt ℝ c 0 ∧ deriv (fun t => ‖c t‖) 0 ≠ 0 :=
  h.1.exists_deriv_norm_ne_zero hp hp1

/-- A ribbon disc has no local maximum of the radial function in a parametrization of a piece of
it: the values are below one and none is largest nearby. -/
theorem not_isLocalMax_of_isRibbonDisc (h : IsRibbonDisc K S)
    {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hmaps : MapsTo G U S) {z : ℝ × ℝ} (hz : z ∈ U)
    (hinj : Function.Injective (fderiv ℝ G z)) (hopen : ∀ N ∈ 𝓝 z, G '' N ∈ 𝓝[S] (G z)) :
    ¬ IsLocalMax (fun r => ‖G r‖) z := by
  intro hloc
  refine h.2.2.2 (G z) (hmaps hz) (h.1.norm_lt_one_of_immersion hU hG hmaps hz hinj) ?_
  have := hopen _ hloc
  filter_upwards [this] with x hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact hr

/-! ### Ribbon discs -/

/-- **One minimum.**  The graph disc of height `(1 - r²) / 4` is a ribbon disc of the unknot. -/
theorem isRibbonDisc_cap : IsRibbonDisc unknot.toSphere (graphDisc (1 / 4) 0) :=
  ⟨isSurface_graphDisc (by norm_num), zero_notMem_graphDisc (by norm_num),
    radial_conditions_graphDisc (by norm_num) (by norm_num)
    (fun _ hz h => hessian_radiusSq_injective (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨rfl, by norm_num⟩) hz h)
    fun z _ => not_isLocalMax_radiusSq_of_le_half (by norm_num) z⟩

/-- At the centre of the cap the radial function has its least value. -/
theorem cap_isLocalMinOn_centre :
    graphMap (1 / 4) 0 (0, 0) ∈ graphDisc (1 / 4) 0 ∧
      IsMinOn (fun x => ‖x‖) (graphDisc (1 / 4) 0) (graphMap (1 / 4) 0 (0, 0)) ∧
      ‖graphMap (1 / 4) 0 (0, 0)‖ < 1 := by
  have h0 : ‖graphMap (1 / 4) 0 (0, 0)‖ ^ 2 = 1 / 16 := by
    rw [norm_sq_graphMap]
    norm_num [radiusSq]
  refine ⟨graphMap_mem (by norm_num), fun x hx => ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [h0, norm_sq_of_mem_graph hx.1 hx.2.1]
    simp only [radiusSq]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  · nlinarith [norm_nonneg (graphMap (1 / 4) 0 (0, 0))]

/-- Along the first axis through the centre of the disc with saddle the squared radius is at
least its value at the centre, and along the second axis it is at most that value. -/
theorem saddle_at_centre :
    (∀ᶠ x in 𝓝[≠] (0 : ℝ), radiusSq (18 / 25) (1 / 4) (0, 0) < radiusSq (18 / 25) (1 / 4) (x, 0)) ∧
      ∀ᶠ y in 𝓝[≠] (0 : ℝ),
        radiusSq (18 / 25) (1 / 4) (0, y) < radiusSq (18 / 25) (1 / 4) (0, 0) := by
  constructor <;>
  · have hI : Ioo (-(1 / 10) : ℝ) (1 / 10) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hI, self_mem_nhdsWithin] with t ht hne
    have h2 : 0 < t ^ 2 := by
      have : t ≠ 0 := hne
      positivity
    have h3 : t ^ 2 < 1 / 100 := by nlinarith [ht.1, ht.2]
    simp only [radiusSq]
    nlinarith [mul_pos h2 h2, mul_lt_mul_of_pos_left h3 h2,
      mul_lt_mul_of_pos_left h3 (mul_pos h2 h2)]

/-- **Minima and a saddle.**  The graph disc with `a = 18/25`, `b = 1/4` is a ribbon disc of the
unknot, although the radial function has a saddle on it. -/
theorem isRibbonDisc_saddle : IsRibbonDisc unknot.toSphere (graphDisc (18 / 25) (1 / 4)) := by
  refine ⟨isSurface_graphDisc (by norm_num), zero_notMem_graphDisc (by norm_num), ?_⟩
  refine radial_conditions_graphDisc (by norm_num) (by norm_num)
    (fun _ hz h => hessian_radiusSq_injective (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) hz h) fun z hz hloc => ?_
  obtain ⟨x, y⟩ := z
  have hz' : x ^ 2 + y ^ 2 < 1 := hz
  rcases eq_zero_or_of_fderiv_radiusSq hz' hloc.fderiv_eq_zero with
    ⟨rfl, rfl⟩ | ⟨rfl, hy, he⟩ | ⟨hx, rfl, he⟩ | ⟨hx, hy, hb, he⟩
  · have ht : Filter.Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝[≠] 0) (𝓝 (0, 0)) :=
      ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2⟩ := ((ht.eventually hloc).and saddle_at_centre.1).exists
    exact absurd h1 (not_le.2 h2)
  · have ht : Filter.Tendsto (fun t : ℝ => (t, y)) (𝓝[≠] 0) (𝓝 (0, y)) :=
      ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    have hI : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ^ 2 < (1 - y ^ 2) / 32 := by
      refine nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
      show (0 : ℝ) ^ 2 < _
      nlinarith
    obtain ⟨t, ⟨h1, h2⟩, hne⟩ := (((ht.eventually hloc).and hI).and self_mem_nhdsWithin).exists
    have h3 : 0 < t ^ 2 := by
      have : t ≠ 0 := hne
      positivity
    simp only [radiusSq] at h1
    have hy2 : 0 < y ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left h2 h3, mul_pos h3 hy2, mul_pos h3 h3,
      mul_pos (mul_pos h3 h3) h3]
  · nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 (le_of_lt (show x ^ 2 < 1 by simpa using hz'))),
      sq_nonneg (1 - x ^ 2)]
  · norm_num at hb

/-- The unknot is ribbon. -/
theorem isRibbonKnot_unknot : IsRibbonKnot unknot.toSphere := ⟨_, isRibbonDisc_cap⟩

/-! ### Slice discs that are no ribbon discs -/

/-- **Through the centre.**  The flat disc is a slice disc of the unknot, but no ribbon disc. -/
theorem not_isRibbonDisc_flatDisc :
    IsSlice.IsSurface unknot.toSphere flatDisc 0 ∧ ¬ IsRibbonDisc unknot.toSphere flatDisc :=
  ⟨isSurface_flatDisc.1, fun h => h.2.1 ⟨by simp, by simp, by simp⟩⟩

/-- **A degenerate minimum.**  For `a² = 1/2` the graph disc `graphDisc a 0` is a slice disc that
misses the centre and has no local maximum of the radial function in the open ball, but at its
centre the second derivative of the radial function vanishes: it is no ribbon disc. -/
theorem not_isRibbonDisc_degenerate {a : ℝ} (ha : a ^ 2 = 1 / 2) :
    IsSlice.IsSurface unknot.toSphere (graphDisc a 0) 0 ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∉ graphDisc a 0 ∧
      (∀ p ∈ graphDisc a 0, ‖p‖ < 1 → ¬ IsLocalMaxOn (fun x => ‖x‖) (graphDisc a 0) p) ∧
      ¬ IsRibbonDisc unknot.toSphere (graphDisc a 0) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  refine ⟨isSurface_graphDisc (by rw [ha]; norm_num), zero_notMem_graphDisc ha0, ?_, ?_⟩
  · intro p hp hlt hloc
    refine not_isLocalMax_radiusSq_of_le_half (a := a) (by linarith) (p 0, p 1) ?_
    have hin : (p 0, p 1) ∈ openDisc := by
      rcases hp.2.2.lt_or_eq with h | h
      · exact h
      · exact absurd ((graph_norm_eq_one_iff (by rw [ha]; norm_num) hp.1 hp.2.1).2 h) hlt.ne
    have ht : Filter.Tendsto (graphMap a 0) (𝓝 (p 0, p 1)) (𝓝[graphDisc a 0] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.eventually_of_mem
        (isOpen_openDisc.mem_nhds hin) fun z hz => graphMap_mem (le_of_lt hz)⟩
      conv_rhs => rw [mem_graphDisc_eq hp]
      exact contDiff_graphMap.continuous.continuousAt
    filter_upwards [ht.eventually hloc] with r hr
    rw [← norm_sq_graphMap, ← norm_sq_graphMap, ← mem_graphDisc_eq hp]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  · intro h
    have hz : ((0 : ℝ), (0 : ℝ)) ∈ openDisc := by norm_num [openDisc]
    have heq : (fun r => ‖graphMap a 0 r‖) = (fun t => √t) ∘ radiusSq a 0 := by
      funext r
      show _ = √(radiusSq a 0 r)
      rw [← norm_sq_graphMap, Real.sqrt_sq (norm_nonneg _)]
    have hψ : ContDiffAt ℝ 2 (fun t => √t) (radiusSq a 0 (0, 0)) :=
      Real.contDiffAt_sqrt (radiusSq_pos ha0 hz).ne'
    have hF0 : fderiv ℝ (radiusSq a 0) (0, 0) = 0 :=
      (fderiv_radiusSq_eq_zero_iff _).2 ⟨by simp [partialX], by simp [partialY]⟩
    have hcrit : fderiv ℝ (fun r => ‖graphMap a 0 r‖) (0, 0) = 0 := by
      rw [heq, fderiv_comp _ (hψ.differentiableAt (by norm_num))
        ((contDiff_radiusSq (n := 2)).differentiable (by norm_num) _), hF0]
      exact ContinuousLinearMap.comp_zero _
    have hinj := h.2.2.1 openDisc (graphMap a 0) isOpen_openDisc contDiff_graphMap.contDiffOn
      (fun z hz => graphMap_mem (le_of_lt hz)) (0, 0) hz (injective_fderiv_graphMap _) hcrit
    -- the second derivative vanishes
    have hX : HasFDerivAt (partialX a 0) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
      have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_fst
      have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_snd
      have hw := ((hf.pow 2).fun_add (hs.pow 2)).const_sub 1
      have h := (hf.const_mul 2).fun_mul
        (((((((hf.pow 2).const_mul ((0 : ℝ) ^ 2)).const_add (a ^ 2)).const_mul 2).fun_mul
          hw).const_sub 1).fun_add ((hw.pow 2).const_mul ((0 : ℝ) ^ 2)))
      refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [ha]
    have hY : HasFDerivAt (partialY a 0) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
      have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_fst
      have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_snd
      have hw := ((hf.pow 2).fun_add (hs.pow 2)).const_sub 1
      have h := (hs.const_mul 2).fun_mul
        ((((((hf.pow 2).const_mul ((0 : ℝ) ^ 2)).const_add (a ^ 2)).const_mul 2).fun_mul
          hw).const_sub 1)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [ha]
    have hF2 : fderiv ℝ (fderiv ℝ (radiusSq a 0)) (0, 0) = 0 := by
      rw [fderiv_radiusSq, ((hX.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fun_add
        (hY.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).fderiv]
      simp
    have hev : fderiv ℝ ((fun t => √t) ∘ radiusSq a 0) =ᶠ[𝓝 (0, 0)]
        fun y => deriv (fun t => √t) (radiusSq a 0 y) • fderiv ℝ (radiusSq a 0) y := by
      filter_upwards [isOpen_openDisc.mem_nhds hz] with y hy
      exact ((Real.hasDerivAt_sqrt (radiusSq_pos ha0 hy).ne').differentiableAt.hasDerivAt
        |>.comp_hasFDerivAt y (hasFDerivAt_radiusSq y |>.differentiableAt.hasFDerivAt)).fderiv
    have hc : DifferentiableAt ℝ (fun y => deriv (fun t => √t) (radiusSq a 0 y)) (0, 0) :=
      ((hψ.derivWithin (m := 1) (by norm_num)).comp _
        (contDiff_radiusSq (n := 1)).contDiffAt).differentiableAt (by norm_num)
    have hD : HasFDerivAt (fderiv ℝ (radiusSq a 0)) (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (0, 0) :=
      hF2 ▸ (((contDiff_radiusSq (n := 2)).contDiffAt.fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    rw [heq, hev.fderiv_eq, (hc.hasFDerivAt.fun_smul hD).fderiv, hF0] at hinj
    have h10 : ((1 : ℝ), (0 : ℝ)) = (0, 0) := hinj (by simp)
    simp at h10

/-- **A local maximum.**  The graph disc with `a = 9/10`, `b = 1/10` is a slice disc that misses
the centre, with non-degenerate critical points of the squared radius, but its centre is a local
maximum of the radial function: it is no ribbon disc. -/
theorem not_isRibbonDisc_maximum :
    IsSlice.IsSurface unknot.toSphere (graphDisc (9 / 10) (1 / 10)) 0 ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∉ graphDisc (9 / 10) (1 / 10) ∧
      (∀ z ∈ openDisc, fderiv ℝ (radiusSq (9 / 10) (1 / 10)) z = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ (radiusSq (9 / 10) (1 / 10))) z)) ∧
      ¬ IsRibbonDisc unknot.toSphere (graphDisc (9 / 10) (1 / 10)) := by
  refine ⟨isSurface_graphDisc (by norm_num), zero_notMem_graphDisc (by norm_num),
    fun _ hz h => hessian_radiusSq_injective (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) hz h, fun h => ?_⟩
  set p := graphMap (9 / 10) (1 / 10) (0, 0) with hp
  have hp2 : ‖p‖ ^ 2 = 81 / 100 := by
    rw [hp, norm_sq_graphMap]
    norm_num [radiusSq]
  refine h.2.2.2 p (graphMap_mem (by norm_num)) (by nlinarith [norm_nonneg p]) ?_
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
  have hev : ∀ᶠ x in 𝓝[graphDisc (9 / 10) (1 / 10)] p, x 0 ^ 2 + x 1 ^ 2 < 1 / 10 :=
    nhdsWithin_le_nhds
      ((isOpen_lt hc continuous_const).mem_nhds (by simp [p, graphMap]))
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hxS
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hp2, norm_sq_of_mem_graph hxS.1 hxS.2.1]
  simp only [radiusSq]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1),
    mul_nonneg (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) (sub_nonneg.2 hx.le),
    mul_nonneg (sq_nonneg (x 0)) (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]

/-! ### Ribbon knots -/

/-- A ribbon knot is slice. -/
theorem isSlice_of_isRibbonKnot (h : IsRibbonKnot K) : IsSlice K := by
  obtain ⟨S, hS⟩ := h
  exact isSlice_iff_exists_isSliceSurface.2 ⟨S, hS.1⟩

/-- A ribbon knot has slice genus zero. -/
theorem sliceGenus_eq_zero_of_isRibbonKnot (h : IsRibbonKnot K) : sliceGenus K = 0 :=
  isSlice_of_isRibbonKnot h

/-- **A ribbon knot that is not trivial.**  The folded trefoil, shrunk, is ribbon, and it is not
isotopic to the unknot. -/
theorem exists_isRibbonKnot_not_trivial :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsRibbonKnot K ∧ ¬ K.IsotopicB unknot.toSphere := by
  obtain ⟨K, S, hne, h⟩ := exists_small_foldedTrefoil
  exact ⟨K.toSphere, ⟨S, h⟩, hne⟩

/-- The trefoil `T(2, 3)` is not ribbon. -/
theorem not_isRibbonKnot_trefoil (h : Int.gcd 2 3 = 1) : ¬ IsRibbonKnot (torusKnot 2 3 h) :=
  fun hr => not_isSlice_trefoil h (isSlice_of_isRibbonKnot hr)

/-- Being ribbon depends on the points of the knot alone, not on orientation or
parametrization. -/
theorem isRibbonKnot_congr (hc : K.carrier = K'.carrier) : IsRibbonKnot K ↔ IsRibbonKnot K' := by
  simp only [IsRibbonKnot, IsRibbonDisc, IsSlice.IsSurface, hc]

end Knot.RibbonKnotTest
