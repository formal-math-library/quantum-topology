import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# Rows of graphs over a slab

Near a point off the coupons at which a graph is not horizontal, what it shows is a graph over the
height with one end. So near a level of the column which the graph crosses in such points only, it
shows a row of smooth graphs, ordered from left to right.

## Main definitions

* `RibbonSkein.OtherBridge.IsGraphRow`: in a slab of the column the graph is such a row.

## Main results

* `RibbonSkein.OtherBridge.exists_graphRow_of_paths`: continuous paths over the heights with ends.
* `RibbonSkein.OtherBridge.exists_graphRow_of_level`: the row near a level.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding coord columnBox
  columnBox_subset)
open Canon.Skein.RibbonExamples (Space)
open Canon.Skein.RibbonTangle (IsEnd)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M}

/-- In the column between the heights `lo` and `hi` the graph has no coupons, and its strands are
the graphs `g k` with the ends `e k`, ordered from left to right. -/
structure IsGraphRow (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M) {n : ℕ}
    (g : Fin n → ℝ → Space) (e : Fin n → TangleEnd κ) (lo hi : ℝ) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (g k)
  height : ∀ k y, g k y 1 = y
  strictMono : ∀ y ∈ Icc lo hi, StrictMono fun k => g k y 0
  inside : ∀ k, ∀ y ∈ Icc lo hi, |g k y 0| < 1 ∧ |g k y 2| < 1
  cover : strandSet φ T ∩ columnBox lo hi = ⋃ k, g k '' Icc lo hi
  coupons : Disjoint (couponSet φ T) (columnBox lo hi)
  direction : ∀ d ∈ (spacePicture φ T).ribbons, ∀ k, ∀ y ∈ Icc lo hi, d.framed.proj = g k y →
    IsEnd d (e k) ∧ ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : Space) = r • deriv (g k) y

variable {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- A row in a slab is one in a thinner slab. -/
theorem IsGraphRow.mono {n : ℕ} {g : Fin n → ℝ → Space} {e : Fin n → TangleEnd κ}
    {lo hi lo' hi' : ℝ} (h : IsGraphRow φ T g e lo hi) (h₁ : lo ≤ lo') (h₂ : hi' ≤ hi) :
    IsGraphRow φ T g e lo' hi' := by
  have hI : Icc lo' hi' ⊆ Icc lo hi := Icc_subset_Icc h₁ h₂
  refine ⟨h.contDiff, h.height, fun y hy => h.strictMono y (hI hy),
    fun k y hy => h.inside k y (hI hy), ?_, h.coupons.mono_right (columnBox_subset h₁ h₂),
    fun d hd k y hy => h.direction d hd k y (hI hy)⟩
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨k, y, -, rfl⟩ := mem_iUnion.1 (h.cover.subset ⟨hz, columnBox_subset h₁ h₂ hz'⟩)
    exact mem_iUnion.2 ⟨k, y, h.height k y ▸ hz'.2.2, rfl⟩
  · intro hz
    obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨hz, hz'⟩ := h.cover.superset (mem_iUnion.2 ⟨k, y, hI hy, rfl⟩)
    exact ⟨hz, hz'.1, hz'.2.1, (h.height k y).symm ▸ hy⟩

/-- The strands of a graph are a closed subset of the embedded space. -/
theorem isClosed_strandSet [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) : IsClosed (strandSet φ T) := by
  refine (IsCompact.isClosed (isCompact_iUnion fun e => ?_)).preimage hφ.1.continuous
  rcases e with i | i
  · show IsCompact ((fun t => (T.1.loop i t).proj) '' univ)
    rw [image_univ, ← Periodic.image_Icc (fun t => congrArg (fun q => q.proj)
      (T.1.isFramedLinkBand.periodic i t)) one_pos 0]
    exact isCompact_Icc.image (T.1.isFramedLinkBand.contMDiff_proj i).continuous
  · exact isCompact_Icc.image_of_continuousOn (T.1.contMDiffOn_curve (.inr i)).continuousOn

/-- The coupons of a graph are a closed subset of the embedded space. -/
theorem isClosed_couponSet [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) : IsClosed (couponSet φ T) :=
  (isCompact_iUnion fun c => isCompact_Icc.image (T.1.smooth_coupon c).continuous).isClosed.preimage
    hφ.1.continuous

/-- **Paths over the heights are smooth graphs.** Continuous paths that cover the strands in a slab
of the column, ordered and with ends at all their points, make a row. -/
theorem exists_graphRow_of_paths [T2Space M] (hφ : IsPositiveEmbedding o φ) {n : ℕ} {lo hi : ℝ}
    (hlh : lo < hi) {γ : Fin n → ℝ → Space} {e : Fin n → TangleEnd κ}
    (hγ : ∀ k, ContinuousOn (γ k) (Icc lo hi)) (hy : ∀ k, ∀ y ∈ Icc lo hi, γ k y 1 = y)
    (hmono : ∀ y ∈ Icc lo hi, StrictMono fun k => γ k y 0)
    (hin : ∀ k, ∀ y ∈ Icc lo hi, |γ k y 0| < 1 ∧ |γ k y 2| < 1)
    (hcover : strandSet φ T ∩ columnBox lo hi = ⋃ k, γ k '' Icc lo hi)
    (hcoupon : Disjoint (couponSet φ T) (columnBox lo hi))
    (hend : ∀ d ∈ (spacePicture φ T).ribbons, ∀ k, ∀ y ∈ Icc lo hi,
      d.framed.proj = γ k y → IsEnd d (e k)) :
    ∃ g : Fin n → ℝ → Space, IsGraphRow φ T g e lo hi ∧ ∀ k, EqOn (g k) (γ k) (Icc lo hi) := by
  have hset : (flatten (spacePicture φ T)).ribbonSet = strandSet φ T := by
    rw [← ribbonSet_spacePicture hφ]
    simp only [RibbonPicture.ribbonSet, flatten, RibbonPicture.ribbons, image_image]
    rfl
  have hg : ∀ k, ∃ g : ℝ → Space, ContDiff ℝ ∞ g ∧ (∀ y, g y 1 = y) ∧ EqOn g (γ k) (Icc lo hi) ∧
      ∀ d ∈ (flatten (spacePicture φ T)).ribbons, ∀ y ∈ Icc lo hi, d.framed.proj = γ k y →
        ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : Space) = r • deriv g y := fun k => by
    refine (hasArcs_flatten_spacePicture hφ T).exists_graph hlh (hγ k)
      (fun y hy' => ⟨hset ▸ (hcover.superset (mem_iUnion.2 ⟨k, y, hy', rfl⟩)).1, trivial⟩) (hy k) ?_
    rintro _ ⟨d, hd, rfl⟩ y hy' he h0
    obtain ⟨-, h⟩ := hend d hd k y hy' he
    change coord 1 d.direction = 0 at h0
    cases hb : (e k).2 <;> simp [hb, h0] at h
  choose g hg1 hg2 hg3 hg4 using hg
  refine ⟨g, ⟨hg1, hg2, fun y hy' i j hij => ?_, fun k y hy' => ?_, ?_, hcoupon,
    fun d hd k y hy' he => ⟨hend d hd k y hy' (he.trans (hg3 k hy')),
      hg4 k _ ⟨d, hd, rfl⟩ y hy' (he.trans (hg3 k hy'))⟩⟩, hg3⟩
  · show g i y 0 < g j y 0
    rw [hg3 i hy', hg3 j hy']
    exact hmono y hy' hij
  · rw [hg3 k hy']
    exact hin k y hy'
  · rw [hcover]
    exact iUnion_congr fun k => ((hg3 k).image_eq).symm

/-- Near a point off the coupons where the graph is not horizontal it shows one path over the
heights, with one end. -/
theorem exists_path_near [T2Space M] (hφ : IsPositiveEmbedding o φ) {q : Space}
    (hq : q ∈ (spacePicture φ T).ribbonSet) (hqc : q ∉ couponSet φ T)
    (hne : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = q → coord 1 d.direction ≠ 0) :
    ∃ (γ : ℝ → Space) (N : Set Space) (e : TangleEnd κ), γ (q 1) = q ∧ IsOpen N ∧ q ∈ N ∧
      ∀ᶠ y in 𝓝 (q 1), ContinuousAt γ y ∧ γ y 1 = y ∧ γ y ∈ strandSet φ T ∧
        (∀ z ∈ strandSet φ T ∩ N, z 1 = y → z = γ y) ∧
        ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = γ y → IsEnd d e := by
  obtain ⟨c, J, N, k₀, hc, hc0, -, -, hJc, h0J, -, hJnhds, hN, hqN, hinj, hset, hdir⟩ :=
    exists_directedArc hφ T hq
  set p : Space →L[ℝ] ℝ := EuclideanSpace.proj 1
  set f : ℝ → ℝ := fun s => c s 1
  have hf : ContDiffAt ℝ ∞ f 0 := (p.contDiff.comp hc).contDiffAt
  have hfy : f 0 = q 1 := by simp only [f, hc0]
  obtain ⟨d₀, hd₀, hd₀q⟩ := hq
  obtain ⟨-, r₀, hr₀, hd₀dir⟩ := hdir d₀ hd₀ 0 h0J (hd₀q.trans hc0.symm)
  set v : ℝ := (deriv c 0) 1
  have hv : v ≠ 0 := fun h0 => hne d₀ hd₀ hd₀q (by
    show p d₀.direction.2 = 0
    rw [hd₀dir, map_smul, show p (deriv c 0) = v from rfl, h0, smul_zero])
  have hfd : HasDerivAt f v 0 :=
    p.hasFDerivAt.comp_hasDerivAt 0 ((hc.differentiable (by simp)) 0).hasDerivAt
  have hfe : HasFDerivAt f ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 v hv) :
      ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    refine hfd.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  set inv := hf.localInverse hfe (by simp)
  have hinv : ContDiffAt ℝ ∞ inv (q 1) := hfy ▸ hf.to_localInverse hfe (by simp)
  have hinv0 : inv (q 1) = 0 := hfy ▸ hf.localInverse_apply_image hfe (by simp)
  obtain ⟨ε, hε, hleft⟩ := Metric.eventually_nhds_iff.1
    ((hf.hasStrictFDerivAt' hfe (by simp)).eventually_left_inverse : ∀ᶠ s in 𝓝 0, inv (f s) = s)
  have hright : ∀ᶠ y in 𝓝 (q 1), f (inv y) = y :=
    hfy ▸ (hf.hasStrictFDerivAt' hfe (by simp)).eventually_right_inverse
  have hfar : IsClosed (c '' (J \ Metric.ball 0 ε)) :=
    ((hJc.diff Metric.isOpen_ball).image hc.continuous).isClosed
  have hfar' : q ∉ c '' (J \ Metric.ball 0 ε) := by
    rintro ⟨s, ⟨hs, hsε⟩, he⟩
    exact hsε (hinj hs h0J (he.trans hc0.symm) ▸ Metric.mem_ball_self hε)
  refine ⟨c ∘ inv, N ∩ (c '' (J \ Metric.ball 0 ε))ᶜ, (k₀, decide (0 < v)),
    by simp [hinv0, hc0], hN.inter hfar.isOpen_compl, ⟨hqN, hfar'⟩, ?_⟩
  have hsign : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < v * (deriv c s) 1 := by
    refine ContinuousAt.eventually_lt continuousAt_const
      (continuousAt_const.mul (p.continuous.comp (hc.continuous_deriv (by simp))).continuousAt) ?_
    exact mul_self_pos.2 hv
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ J ∧ c s ∈ N ∧ 0 < v * (deriv c s) 1 :=
    (show ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ J from hJnhds hqc).and
    (((hc.continuous.tendsto 0).eventually (hN.mem_nhds (hc0.symm ▸ hqN))).and
      hsign)
  have hcont : ∀ᶠ y in 𝓝 (q 1), ContinuousAt inv y :=
    ((hinv.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun y hy => hy.continuousAt
  filter_upwards [hright, hcont,
    ((show Tendsto inv (𝓝 (q 1)) (𝓝 0) from hinv0 ▸ hinv.continuousAt.tendsto).eventually hnear)]
        with y hy hyc ⟨hJ', hN', hs⟩
  have hcmem : c (inv y) ∈ strandSet φ T := by
    rw [← ribbonSet_spacePicture hφ]
    exact (hset.superset ⟨⟨_, hJ', rfl⟩, hN'⟩).1
  refine ⟨hc.continuous.continuousAt.comp hyc, hy, hcmem, ?_, fun d hd he => ?_⟩
  · rintro z ⟨hz, hzN, hzf⟩ hz1
    obtain ⟨⟨s, hs', rfl⟩, -⟩ := hset.subset ⟨(ribbonSet_spacePicture hφ).superset hz, hzN⟩
    have hsε : s ∈ Metric.ball (0 : ℝ) ε := by_contra fun hn => hzf ⟨s, ⟨hs', hn⟩, rfl⟩
    rw [comp_apply, ← hz1, show inv (c s 1) = s from hleft hsε]
  · obtain ⟨hk, r, hr, hdd⟩ := hdir d hd _ hJ' he
    have hd1 : coord 1 d.direction = r * (deriv c (inv y)) 1 := by
      show p d.direction.2 = _
      rw [hdd, map_smul, smul_eq_mul]
      rfl
    refine ⟨hk, ?_⟩
    rcases lt_or_gt_of_ne hv with h | h
    · simp only [decide_eq_false (not_lt.2 h.le), cond_false, hd1]
      nlinarith [mul_pos hr (show 0 < -(deriv c (inv y)) 1 by nlinarith)]
    · simp only [decide_eq_true h, cond_true, hd1]
      exact mul_pos hr ((mul_pos_iff_of_pos_left h).1 hs)

/-- **The row near a level.** A level of the column that the graph crosses in finitely many points
off the coupons and nowhere horizontally has a slab around it in which the graph is a row. -/
theorem exists_graphRow_of_level [T2Space M] (hφ : IsPositiveEmbedding o φ) {n : ℕ} {y₀ : ℝ}
    (q : Fin n → Space) (hq1 : ∀ k, q k 1 = y₀) (hmono : StrictMono fun k => q k 0)
    (hin : ∀ k, |q k 0| < 1 ∧ |q k 2| < 1)
    (hlevel : strandSet φ T ∩ columnBox y₀ y₀ = range q)
    (hcoupon : Disjoint (couponSet φ T) (columnBox y₀ y₀))
    (hne : ∀ k, ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = q k →
      coord 1 d.direction ≠ 0) :
    ∃ δ > 0, ∃ g : Fin n → ℝ → Space, ∃ e : Fin n → TangleEnd κ,
      IsGraphRow φ T g e (y₀ - δ) (y₀ + δ) ∧ ∀ k, g k y₀ = q k := by
  have hmem : ∀ k, q k ∈ strandSet φ T ∧ q k ∈ columnBox y₀ y₀ := fun k =>
    hlevel.superset ⟨k, rfl⟩
  have hp := fun k => exists_path_near hφ ((ribbonSet_spacePicture hφ).superset (hmem k).1)
    (fun h => disjoint_left.1 hcoupon h (hmem k).2) (hne k)
  choose γ N e hγ hN hqN hev using hp
  simp only [hq1] at hev hγ
  -- the points of the level, and near it, lie in the chosen neighbourhoods
  set X : Set Space := (strandSet φ T \ ⋃ k, N k) ∪ couponSet φ T
  have hX : IsClosed X :=
    ((isClosed_strandSet hφ T).sdiff (isOpen_iUnion hN)).union (isClosed_couponSet hφ T)
  have hXc : IsCompact (X ∩ columnBox (y₀ - 1) (y₀ + 1)) :=
    (Canon.Skein.isCompact_columnBox _ _).inter_left hX
  have hXl : ∀ z ∈ X ∩ columnBox (y₀ - 1) (y₀ + 1), 0 < |z 1 - y₀| := by
    rintro z ⟨hz, hz'⟩
    refine abs_pos.2 (sub_ne_zero.2 fun h => ?_)
    have hz'' : z ∈ columnBox y₀ y₀ := ⟨hz'.1, hz'.2.1, by simp [h]⟩
    rcases hz with ⟨hz, hzN⟩ | hz
    · obtain ⟨k, rfl⟩ := hlevel.subset ⟨hz, hz''⟩
      exact hzN (mem_iUnion.2 ⟨k, hqN k⟩)
    · exact disjoint_left.1 hcoupon hz hz''
  obtain ⟨ρ, hρ, hρX⟩ := hXc.exists_forall_le' (a := 0) (f := fun z => |z 1 - y₀|)
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.sub continuous_const).abs.continuousOn hXl
  have hp0 : ∀ k (i : Fin 3), ∀ᶠ y in 𝓝 y₀, |γ k y i - q k i| < (1 - |q k i|) ∨ i = 1 := by
    intro k i
    by_cases hi : i = 1
    · exact Eventually.of_forall fun _ => .inr hi
    have h : |q k i| < 1 := by
      fin_cases i
      exacts [(hin k).1, absurd rfl hi, (hin k).2]
    have hc : ContinuousAt (fun y => γ k y i) y₀ :=
      (EuclideanSpace.proj i).continuous.continuousAt.comp (hev k).self_of_nhds.1
    filter_upwards [Metric.tendsto_nhds.1 hc.tendsto (1 - |q k i|) (sub_pos.2 h)] with y hy
    rw [hγ k] at hy
    exact .inl hy
  have hord : ∀ i j, i < j → ∀ᶠ y in 𝓝 y₀, γ i y 0 < γ j y 0 := fun i j hij => by
    refine ContinuousAt.eventually_lt
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.continuousAt.comp (hev i).self_of_nhds.1)
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.continuousAt.comp (hev j).self_of_nhds.1) ?_
    show γ i y₀ 0 < γ j y₀ 0
    rw [hγ i, hγ j]
    exact hmono hij
  obtain ⟨δ₀, hδ₀, hδall⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 hev).and ((eventually_all.2 fun k => eventually_all.2 (hp0 k)).and
      (eventually_all.2 fun i => eventually_all.2 fun j =>
          eventually_imp_distrib_left.2 (hord i j))))
  set δ := min (δ₀ / 2) (min (ρ / 2) 1)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min (half_pos hρ) one_pos)
  have hI : ∀ y ∈ Icc (y₀ - δ) (y₀ + δ), dist y y₀ < δ₀ ∧ |y - y₀| < ρ ∧ |y - y₀| ≤ 1 := by
    intro y hy
    have h : |y - y₀| ≤ δ := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨?_, ?_, h.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    · rw [Real.dist_eq]; linarith [h.trans (min_le_left _ _)]
    · linarith [h.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hin' : ∀ k, ∀ y ∈ Icc (y₀ - δ) (y₀ + δ), |γ k y 0| < 1 ∧ |γ k y 2| < 1 := fun k y hy => by
    obtain ⟨-, h, -⟩ := hδall (hI y hy).1
    have h0 := (h k 0).resolve_right (by decide)
    have h2 := (h k 2).resolve_right (by decide)
    constructor
    · linarith [abs_sub_abs_le_abs_sub (γ k y 0) (q k 0)]
    · linarith [abs_sub_abs_le_abs_sub (γ k y 2) (q k 2)]
  have hno : ∀ z ∈ X, z ∉ columnBox (y₀ - δ) (y₀ + δ) := fun z hz hz' => by
    obtain ⟨-, h1, h2⟩ := hI _ hz'.2.2
    have hb : z 1 ∈ Icc (y₀ - 1) (y₀ + 1) := by
      rw [abs_le] at h2
      constructor <;> linarith
    linarith [hρX z ⟨hz, hz'.1, hz'.2.1, hb⟩]
  have hcover : strandSet φ T ∩ columnBox (y₀ - δ) (y₀ + δ) =
      ⋃ k, γ k '' Icc (y₀ - δ) (y₀ + δ) := by
    ext z
    constructor
    · rintro ⟨hz, hzc⟩
      obtain ⟨k, hk⟩ : ∃ k, z ∈ N k := by
        simpa using by_contra fun h => hno z (.inl ⟨hz, h⟩) hzc
      exact mem_iUnion.2 ⟨k, z 1, hzc.2.2,
        (((hδall (hI _ hzc.2.2).1).1 k).2.2.2.1 z ⟨hz, hk⟩ rfl).symm⟩
    · intro hz
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨-, h1, h2, -⟩ := (hδall (hI y hy).1).1 k
      exact ⟨h2, (hin' k y hy).1.le, (hin' k y hy).2.le, h1.symm ▸ hy⟩
  obtain ⟨g, hg, hgeq⟩ := exists_graphRow_of_paths hφ (T := T) (γ := γ) (e := e)
    (show y₀ - δ < y₀ + δ by linarith)
    (fun k y hy => ((hδall (hI y hy).1).1 k).1.continuousWithinAt)
    (fun k y hy => ((hδall (hI y hy).1).1 k).2.1)
    (fun y hy i j hij => (hδall (hI y hy).1).2.2 i j hij) hin' hcover
    (disjoint_left.2 fun z hz => hno z (.inr hz))
    (fun d hd k y hy => ((hδall (hI y hy).1).1 k).2.2.2.2 d hd)
  exact ⟨δ, hδ, g, e, hg, fun k => (hgeq k ⟨by linarith, by linarith⟩).trans (hγ k)⟩

end RibbonSkein.OtherBridge
