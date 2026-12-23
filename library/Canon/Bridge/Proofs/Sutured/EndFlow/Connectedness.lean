/-
Connected pieces off the upper graph of a pair between two ends.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Branches
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton

/-!
# The complement of the upper graph is connected

The points of the interior whose orbits come from a zero of index two or three form the upper
graph.  When the branches of the opposite pair come from below it is closed, and it lies on
finitely many orbits.  So in every component of a sublevel set the interior without it stays
connected, and the set of the points below a height off it and off the top end becomes connected
once the bottom end is collapsed, if every component of that sublevel set reaches that end.

## Main definitions

* `Sutured.EndFlow.highSet ι v φ`: the upper graph.

## Main results

* `Sutured.EndFlow.IsPairFlow.isClosed_highSet`
* `Sutured.EndFlow.IsPairFlow.exists_preconnected_low`: the connected set of points from below.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon Canon.FlowAttractor Canon.MorseDynamics

universe u

/-- A subset that is dense in a preconnected set and near each of its points preconnected is
preconnected. -/
theorem isPreconnected_of_dense_of_locally {Z : Type*} [TopologicalSpace Z] {C G : Set Z}
    (hC : IsPreconnected C) (hGC : G ⊆ C) (hCG : C ⊆ closure G)
    (hloc : ∀ z ∈ C, ∃ N ∈ 𝓝 z, IsPreconnected (N ∩ G)) : IsPreconnected G := by
  intro U V hU hV hcov hnU hnV
  by_contra hne
  obtain ⟨z, hzC, hzU, hzV⟩ := isPreconnected_closed_iff.1 hC (closure (G ∩ U)) (closure (G ∩ V))
    isClosed_closure isClosed_closure
    (by rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hcov]; exact hCG)
    (hnU.mono fun y hy => ⟨hGC hy.1, subset_closure hy⟩)
    (hnV.mono fun y hy => ⟨hGC hy.1, subset_closure hy⟩)
  obtain ⟨N, hN, hNG⟩ := hloc z hzC
  obtain ⟨y, ⟨-, hyG⟩, hy⟩ := hNG U V hU hV (fun w hw => hcov hw.2)
    (by obtain ⟨w, hw, hwG, hwU⟩ := mem_closure_iff_nhds.1 hzU N hN
        exact ⟨w, ⟨hw, hwG⟩, hwU⟩)
    (by obtain ⟨w, hw, hwG, hwV⟩ := mem_closure_iff_nhds.1 hzV N hN
        exact ⟨w, ⟨hw, hwG⟩, hwV⟩)
  exact hne ⟨y, hyG, hy⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Near every point a curve system off a preconnected open set leaves a preconnected set. -/
theorem exists_nhds_isPreconnected_diff_curves {κ : Type*} [Countable κ] {c : κ → ℝ → P}
    (hc : ∀ i t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (c i) t) {K U : Set P}
    (hK : K ⊆ ⋃ i, range (c i)) (hU : IsOpen U) {z : P} (hz : z ∈ U) :
    ∃ N ∈ 𝓝 z, IsPreconnected (N ∩ (U \ K)) := by
  set e := extChartAt (𝓡 3) z
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem ((isOpen_extChartAt_target (I := 𝓡 3) z).mem_nhds
      (mem_extChartAt_target (I := 𝓡 3) z))
      ((continuousAt_extChartAt_symm (I := 𝓡 3) z).preimage_mem_nhds
        (hU.mem_nhds (by simpa [e] using hz))))
  refine ⟨e.symm '' ball (e z) r, ?_, ?_⟩
  · rw [e.symm_image_eq_source_inter_preimage fun w hw => (hball hw).1]
    exact Filter.inter_mem (extChartAt_source_mem_nhds z)
      ((continuousAt_extChartAt z).preimage_mem_nhds (ball_mem_nhds _ hr))
  have himage : e.symm '' ball (e z) r ∩ (U \ K) =
      e.symm '' (ball (e z) r \ e '' (e.source ∩ K)) := by
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, -, hy⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      rintro ⟨y', ⟨hy's, hy'⟩, rfl⟩
      exact hy (by rwa [e.left_inv hy's])
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (hball hw).2, fun h => hw' ⟨e.symm w,
        ⟨e.map_target (hball hw).1, h⟩, e.right_inv (hball hw).1⟩⟩
  rw [himage]
  refine (Convex.isPreconnected_diff_curves (δ := fun i => e ∘ c i)
    (s := fun i => c i ⁻¹' e.source) (by simp) (convex_ball _ r) isOpen_ball
    (fun i t ht => contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (I := 𝓡 3) (x := z) (by simpa [e] using ht)).comp t (hc i t)))
    ?_).image _ ((continuousOn_extChartAt_symm z).mono fun w hw => (hball hw.1).1)
  rintro _ ⟨⟨y, ⟨hy, hyK⟩, rfl⟩, -⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hK hyK)
  exact mem_iUnion.2 ⟨i, t, hy, rfl⟩

/-- The points whose orbits come from zeros of index two or three. -/
def highSet (ι : P → M) (v : M → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → P → P) : Set P :=
  {y | ∃ z i, IsLinearZero (pullField ι v) z i ∧ 2 ≤ i ∧ Tendsto (fun t => φ t y) atBot (𝓝 z)}

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsPairFlow

variable (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ)
include h hF

/-- The upper graph is closed when the branches of the opposite pair come from below. -/
theorem isClosed_highSet (hhi : HasLowBranches ι (fun q => -v q) fun q => -f q) :
    IsClosed (highSet ι v φ) := by
  have hn : pullField ι (fun q => -v q) = fun y => -pullField ι v y :=
    funext fun y => h.isInteriorModel.pullField_neg v y
  have hFn := hF.neg h
  have hc := hFn.isClosed_branches h.neg
    (Q := {q | IsLinearZero (pullField ι fun q => -v q) q 1})
    (h.neg.finite_zero.subset fun q hq => pullField_eq_zero_of_isLinearZero hq) (fun q hq => hq)
    fun y q hq hne hlim => hhi _ _ hFn q y hq hne hlim
  convert hc using 1
  ext y
  constructor
  · rintro ⟨z, i, hz, hi, hlim⟩
    have hzn : IsLinearZero (pullField ι fun q => -v q) z (3 - i) := hn ▸ hz.neg
    have hi3 := hz.1
    interval_cases i
    · exact Or.inr ⟨z, hzn, hlim.comp tendsto_neg_atTop_atBot⟩
    · refine Or.inl ?_
      have : y = z := IsLinearZero.eq_of_tendsto_atTop hzn hFn.isFlowOf h.neg.contMDiff_pull
        (hlim.comp tendsto_neg_atTop_atBot)
      exact this ▸ hzn
  · rintro (hy | ⟨q, hq, hlim⟩)
    · have hy3 : IsLinearZero (pullField ι v) y 3 := by
        have := hy.neg
        simpa [hn] using this
      refine ⟨y, 3, hy3, by norm_num, ?_⟩
      simp [hF.flow_eq_self h (pullField_eq_zero_of_isLinearZero hy3)]
    · have hq2 : IsLinearZero (pullField ι v) q 2 := by
        have := IsLinearZero.neg hq
        simpa [hn] using this
      refine ⟨q, 2, hq2, le_rfl, ?_⟩
      simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop

omit [CompactSpace M] [T2Space M] in
/-- The upper graph lies on finitely many orbits. -/
theorem exists_orbits_highSet :
    ∃ F : Set P, F.Finite ∧ highSet ι v φ ⊆ ⋃ y : F, range fun t => φ t (y : P) := by
  let Q := {q : P | pullField ι v q = 0}
  have hfin : Q.Finite := h.finite_zero
  -- one system of coordinates for each zero
  have hchoice : ∀ (q : P) (i : ℕ),
      ∃ (χ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 3))) (r : ℝ),
        IsLinearZero (pullField ι v) q i →
          IsLinearChart (pullField ι v) q i χ ∧ 0 < r ∧ coordBox (2 * r) ⊆ χ.target := by
    intro q i
    by_cases hq : IsLinearZero (pullField ι v) q i
    swap
    · exact ⟨chartAt _ q, 1, fun h' => absurd h' hq⟩
    obtain ⟨χ, hχ⟩ := hq.exists_chart
    obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
      (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
    exact ⟨χ, r / 2, fun _ => ⟨hχ, half_pos hr, by rw [mul_div_cancel₀ _ two_ne_zero]; exact hsub⟩⟩
  choose χ r hχ using hchoice
  refine ⟨Q ∪ ⋃ q ∈ Q, ⋃ i ∈ {i : ℕ | i ≤ 3 ∧ 2 ≤ i ∧ IsLinearZero (pullField ι v) q i},
      (fun a : Expanded 3 i 1 => chartCoords (χ q i) (r q i) (a, 0)) '' sphere 0 (r q i),
    hfin.union (hfin.biUnion fun q _ => ((finite_le_nat 3).subset fun i hi => hi.1).biUnion
      fun i hi => (LinearZeroFlow.finite_sphere_expanded fun l l' hl hl' => ?_).image _), ?_⟩
  · rw [morseSign_eq_one_iff] at hl hl'
    have := hi.2.1
    exact Fin.ext (by omega)
  rintro y ⟨z, i, hz, hi, hlim⟩
  have hz0 := pullField_eq_zero_of_isLinearZero hz
  by_cases hne : y = z
  · exact mem_iUnion.2 ⟨⟨z, Or.inl hz0⟩, 0, by simp [hne, hF.isFlowOf.map_zero]⟩
  let ψ := linearRestPoint (hχ z i hz).1 hF.isFlowOf h.contMDiff_pull (d := 1)
    (Or.inl rfl) (hχ z i hz).2.1 (hχ z i hz).2.2
  obtain ⟨t, a, ha, hta⟩ := ψ.exists_sphere_eq_of_tendsto_atBot hne (by simpa using hlim)
  refine mem_iUnion.2 ⟨⟨chartCoords (χ z i) (r z i) (a, 0), Or.inr (mem_iUnion₂.2
    ⟨z, hz0, mem_iUnion₂.2 ⟨i, ⟨hz.1, hi, hz⟩, a, mem_sphere_zero_iff_norm.2 ha, rfl⟩⟩)⟩,
    1 * t, ?_⟩
  exact hta

/-- When every component of the sublevel set below `c` reaches the bottom end, the points of
height less than `c` off the upper graph and the top end have a connected image in the collapsed
space, containing the bottom end, and their orbits come from the bottom end, from sources and from
saddles of index one, all of height less than `c`. -/
theorem exists_preconnected_low (hhi : HasLowBranches ι (fun q => -v q) fun q => -f q) {c : ℝ}
    (hc : -1 < c) (hbot : ∀ z : M, f z < c → ∃ b ∈ connectedComponentIn {x | f x < c} z, f b = -1) :
    ∃ D : Set (Ends f), IsPreconnected D ∧ {d | Ends.height d = -1} ⊆ D ∧
      (fun y => Ends.mk f (ι y)) '' {y | y ∉ highSet ι v φ ∧ f (ι y) < c} ⊆ D ∧
      ∀ d ∈ D, ∃ d' ∈ lowEnds ι v f ∪
          (fun y => Ends.mk f (ι y)) '' {q | IsLinearZero (pullField ι v) q 1},
        Ends.height d' < c ∧ Tendsto (fun t => (hF.endsFlow h).reverse t d) atTop (𝓝 d') := by
  have hι := h.isInteriorModel
  have := Ends.t2Space h.contMDiff_height.continuous
  obtain ⟨F, hFfin, hFH⟩ := hF.exists_orbits_highSet h
  have := hFfin.countable.to_subtype
  have hγ : ∀ (y : F) (t : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => φ t (y : P)) t := fun y t =>
    ((hF.isFlowOf.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt).of_le
      (by exact_mod_cast le_top)
  have hHc := hF.isClosed_highSet h hhi
  have hHi : interior (highSet ι v φ) = ∅ :=
    interior_eq_empty_of_subset_curves (γ := fun (y : F) t => φ t (y : P)) (s := fun _ => univ)
      (by simp) (fun y t _ => hγ y t) (by simpa [image_univ] using hFH)
  have hHd : Dense (highSet ι v φ)ᶜ := interior_eq_empty_iff_dense_compl.1 hHi
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have hW : IsOpen {x | f x < c} := isOpen_lt h.contMDiff_height.continuous continuous_const
  set D₀ : M → Set M := fun z =>
    {x ∈ connectedComponentIn {x | f x < c} z | f x ≠ 1 ∧ x ∉ ι '' highSet ι v φ}
  have hD₀ : ∀ z, IsPreconnected (D₀ z) := by
    intro z
    set C := connectedComponentIn {x | f x < c} z
    have hCo : IsOpen C := hW.connectedComponentIn
    have hin : IsPreconnected (C ∩ (𝓡∂ 3).interior M) := by
      refine isPreconnected_of_dense_of_locally isPreconnected_connectedComponentIn
        inter_subset_left (fun x hx => ?_) fun x hx => ?_
      · exact mem_closure_iff.2 fun U hU hxU => by
          obtain ⟨w, hw, hwi⟩ := ((𝓡∂ 3).dense_interior (M := M)).inter_open_nonempty _
            (hU.inter hCo) ⟨x, hxU, hx⟩
          exact ⟨w, hw.1, hw.2, hwi⟩
      · obtain ⟨W, hW, hWC, hWc⟩ :=
          exists_nhds_isPreconnected_interior_subset x (hCo.mem_nhds hx)
        refine ⟨W, hW, ?_⟩
        rwa [show W ∩ (C ∩ (𝓡∂ 3).interior M) = W ∩ (𝓡∂ 3).interior M from
          Subset.antisymm (fun y hy => ⟨hy.1, hy.2.2⟩) fun y hy => ⟨hy.1, hWC hy.1, hy.2⟩]
    have hU : IsPreconnected (ι ⁻¹' C) := by
      refine hι.isOpenEmbedding.isInducing.isPreconnected_image.1 ?_
      rwa [image_preimage_eq_inter_range, hι.range_eq]
    have hUo : IsOpen (ι ⁻¹' C) := hCo.preimage hι.isOpenEmbedding.continuous
    have hG : IsPreconnected (ι '' (ι ⁻¹' C \ highSet ι v φ)) := by
      refine (isPreconnected_of_dense_of_locally hU sdiff_subset
        (fun y hy => ?_) fun y hy => ?_).image _ hι.isOpenEmbedding.continuous.continuousOn
      · exact hHd.open_subset_closure_inter hUo hy
      · exact exists_nhds_isPreconnected_diff_curves hγ hFH hUo hy
    refine hG.subset_closure ?_ fun x hx => ?_
    · rintro _ ⟨y, ⟨hy, hyH⟩, rfl⟩
      exact ⟨hy, (abs_lt.1 (h.abs_lt y)).2.ne,
        fun ⟨y', hy', e⟩ => hyH (hι.isOpenEmbedding.injective e ▸ hy')⟩
    · refine mem_closure_iff.2 fun U hUopen hxU => ?_
      obtain ⟨w, hw, hwi⟩ := ((𝓡∂ 3).dense_interior (M := M)).inter_open_nonempty _
        (hUopen.inter hCo) ⟨x, hxU, hx.1⟩
      obtain ⟨y, rfl⟩ := hι.range_eq.ge hwi
      obtain ⟨y', hy', hyH⟩ := hHd.inter_open_nonempty _
        ((hUopen.inter hCo).preimage hι.isOpenEmbedding.continuous) ⟨y, hw⟩
      exact ⟨ι y', hy'.1, y', ⟨hy'.2, hyH⟩, rfl⟩
  have hb0 : ∀ {b}, f b = -1 → f b < c := fun {b} hb => by rw [hb]; exact hc
  have hbD : ∀ b, f b = -1 → b ∈ D₀ b := fun b hb =>
    ⟨mem_connectedComponentIn (hb0 hb), by rw [hb]; norm_num,
      fun ⟨y, _, hy⟩ => (h.abs_lt y).ne (by rw [hy, hb]; norm_num)⟩
  by_cases hne : ∃ b₀, f b₀ = -1
  swap
  · refine ⟨∅, isPreconnected_empty, fun d hd => ?_, fun d hd => ?_, fun d hd => hd.elim⟩
    · obtain ⟨x, rfl⟩ := Ends.mk_surjective d
      exact absurd ⟨x, hd⟩ hne
    · obtain ⟨y, ⟨-, hy⟩, -⟩ := hd
      obtain ⟨b, -, hb⟩ := hbot (ι y) hy
      exact absurd ⟨b, hb⟩ hne
  obtain ⟨b₀, hb₀⟩ := hne
  refine ⟨⋃₀ ((fun z => Ends.mk f '' D₀ z) '' {z | f z < c}),
    isPreconnected_sUnion (Ends.mk f b₀) _ ?_ ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨b, hb, hfb⟩ := hbot z hz
    exact ⟨b, ⟨hb, by rw [hfb]; norm_num, (hbD b hfb).2.2⟩,
      Ends.mk_eq_of_abs (by rw [hfb]; norm_num) (by rw [hfb, hb₀])⟩
  · rintro _ ⟨z, -, rfl⟩
    exact (hD₀ z).image _ Ends.continuous_mk.continuousOn
  · intro d hd
    obtain ⟨x, rfl⟩ := Ends.mk_surjective d
    exact mem_sUnion.2 ⟨_, ⟨x, hb0 hd, rfl⟩, x, hbD x hd, rfl⟩
  · rintro _ ⟨y, ⟨hy, hyc⟩, rfl⟩
    exact mem_sUnion.2 ⟨_, ⟨ι y, hyc, rfl⟩, ι y, ⟨mem_connectedComponentIn (F := {x | f x < c}) hyc,
      (abs_lt.1 (h.abs_lt y)).2.ne, fun ⟨y', hy', e⟩ => hy (hι.isOpenEmbedding.injective e ▸ hy')⟩,
      rfl⟩
  · rintro _ ⟨_, ⟨z, -, rfl⟩, x, ⟨hxC, hx1, hxH⟩, rfl⟩
    have hxc : f x < c := connectedComponentIn_subset {x | f x < c} z hxC
    suffices ∃ d' ∈ lowEnds ι v f ∪
        (fun y => Ends.mk f (ι y)) '' {q | IsLinearZero (pullField ι v) q 1},
        Tendsto (fun t => (hF.endsFlow h).reverse t (Ends.mk f x)) atTop (𝓝 d') by
      obtain ⟨d', hd', hlim⟩ := this
      refine ⟨d', hd', lt_of_le_of_lt ?_ hxc, hlim⟩
      refine le_of_tendsto (((Ends.continuous_height h.contMDiff_height.continuous).tendsto
        _).comp hlim) ((eventually_ge_atTop 0).mono fun t ht => ?_)
      simpa using (hF.isStrictlyDecreasing h).antitone (Ends.mk f x) ht
    by_cases hxi : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hxi
      rcases hF.exists_tendsto_atBot h y with hb | ⟨w, hw, hlim⟩
      · obtain ⟨c', hc', hl⟩ := hF.exists_tendsto_lowEnds h (y := y) (Or.inl hb)
        exact ⟨c', Or.inl hc', hl⟩
      · obtain ⟨i, hi⟩ := h.linear w hw
        rcases lt_or_ge i 2 with hi2 | hi2
        · refine ⟨Ends.mk f (ι w), ?_, (hF.tendsto_mk_iff h).2 (hlim.comp tendsto_neg_atTop_atBot)⟩
          interval_cases i
          · exact Or.inl (Or.inr ⟨w, hi, rfl⟩)
          · exact Or.inr ⟨w, hi, rfl⟩
        · exact absurd ⟨y, ⟨w, i, hi, hi2, hlim⟩, rfl⟩ hxH
    · obtain ⟨c, hc, hlim⟩ := (hF.isStrictlyDecreasing h).exists_tendsto
        (Ends.continuous_height h.contMDiff_height.continuous) (hF.finite_restPoints h)
        (Ends.mk f x)
      obtain ⟨x', rfl⟩ := Ends.mk_surjective c
      have hx'i : x' ∉ range ι := by
        rintro ⟨y, rfl⟩
        obtain ⟨y', hy'⟩ := hF.mem_range_of_tendsto h hlim
        exact hxi ⟨y', (Ends.eq_of_mk_eq (h.abs_lt y').ne hy')⟩
      have hle : f x' ≤ f x := by
        refine le_of_tendsto (((Ends.continuous_height h.contMDiff_height.continuous).tendsto
          _).comp hlim) ((eventually_ge_atTop 0).mono fun t ht => ?_)
        have := (hF.isStrictlyDecreasing h).antitone (Ends.mk f x) ht
        simpa using this
      have hlt : f x < 1 := lt_of_le_of_ne (abs_le.1 (h.abs_le x)).2 hx1
      refine ⟨_, Or.inl (Or.inl ?_), hlim⟩
      have hx' : v x' = 0 := by
        by_contra hne
        have h1 := congrArg Ends.height (hc (-1 : ℝ))
        have h2 := hF.strictMono_height h hne (show (0 : ℝ) < 1 from one_pos)
        simp at h1 h2
        linarith
      by_cases ha : |f x'| = 1
      · rcases (abs_eq (zero_le_one (α := ℝ))).1 ha with e | e
        · linarith
        · exact e
      · obtain ⟨y, rfl, -⟩ := h.exists_of_eq_zero hx' ha
        exact absurd (mem_range_self y) hx'i

end IsPairFlow

end Sutured.EndFlow
