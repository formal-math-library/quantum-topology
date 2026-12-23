/-
The columns of a frame round the coupons of a spine.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameTimes
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexChart

/-!
# The columns round the coupons

Every coupon of a spine has an embedded column in the drawing space, apart from those of the other
coupons, that meets the spine in the coupon and in the first parts of its legs.

## Main definitions

* `SkeinStructure.GraphBasis.VertexRegions`: such columns.

## Main results

* `SkeinStructure.GraphBasis.exists_vertexRegions`: they exist.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open TangleB (revParam revParam_revParam revParam_contDiff)
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S)

/-- Disjoint columns round the coupons of a spine, with the legs as graphs over the height. -/
structure VertexRegions where
  /-- The length of the straight ends. -/
  δ : ℝ
  /-- A bound for the parameters of the legs in the columns. -/
  η : ℝ
  /-- The columns. -/
  region : Fin M.graph.diagram.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Their domains. -/
  regionDom : Fin M.graph.diagram.graph.coupons → Set (ℝ × ℝ × ℝ)
  /-- The first coordinates of the legs. -/
  legFst : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ → ℝ
  /-- Their second coordinates. -/
  legSnd : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ → ℝ
  /-- The slopes of their framings. -/
  legSlope : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ → ℝ
  /-- The parameters from which the legs are straight. -/
  low : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ
  /-- The parameters at the tops of the columns. -/
  high : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 3
  η_lt : η < 1 / 2
  low_high : ∀ c i, 0 < low c i ∧ low c i < high c i ∧ high c i < η
  region_chart : ∀ c, IsChartInto (drawingSpace M) column (regionDom c) (region c)
  region_disjoint : Pairwise fun c c' => Disjoint (region c '' column) (region c' '' column)
  plaque_eq : ∀ c, ∀ q ∈ unitSquare,
    region c (RibbonDiagramB.square q) = M.graph.diagram.plaque c q
  leg_smooth : ∀ c i, ContDiff ℝ ∞ (legFst c i) ∧ ContDiff ℝ ∞ (legSnd c i) ∧
    ContDiff ℝ ∞ (legSlope c i)
  leg_attached : ∀ c i, legFst c i (2 / 3) = 1 / 2 ∧ deriv (legFst c i) (2 / 3) = 0 ∧
    legSnd c i (2 / 3) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  leg_mem : ∀ c i, ∀ z ∈ Icc (2 / 3 : ℝ) 2,
    legFst c i z ∈ Ioo (0 : ℝ) 1 ∧ legSnd c i z ∈ Ioo (0 : ℝ) 1
  leg_order : ∀ c, ∀ z ∈ Icc (2 / 3 : ℝ) 2, StrictMono fun i => legSnd c i z
  leg_straight : ∀ c i, ∀ z ∈ Icc (1 - δ) 2,
    legFst c i z = 1 / 2 ∧ legSnd c i z = rowPos C _ i ∧ legSlope c i z = 0
  vertex_shape : ∀ (col : Fin M.graph.diagram.graph.ribbons → C) (c),
    {z ∈ shape M.graph.diagram col | z.1 ∈ region c '' columnSlab} =
      (Figure.map (region c)
        ({w | ∃ i, ∃ z ∈ Ico (2 / 3 : ℝ) 2, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
          w = ((legFst c i z, legSnd c i z, z),
            (x * outward (M.graph.diagram.graph.upward
              ((M.graph.diagram.graph.legs c true).get i) false)) •
                ((deriv (legFst c i) z, deriv (legSnd c i) z, 1) : ℝ × ℝ × ℝ),
            y • ((1, legSlope c i z, 0) : ℝ × ℝ × ℝ) +
              k • ((deriv (legFst c i) z, deriv (legSnd c i) z, 1) : ℝ × ℝ × ℝ),
            col ((M.graph.diagram.graph.legs c true).get i).1)}, ∅)).1
  /-- The column meets the spine in the coupon and in legs. -/
  meet : ∀ c, ∀ p ∈ column, region c p ∈ M.graph.diagram.support →
    (p ∈ middleBox δ ∨ ∃ i, ∃ t ∈ Icc (low c i) (high c i), region c p = legPoint M c i t) ∧
      ((∃ q ∈ unitSquare, region c p = M.graph.diagram.plaque c q) ∨
        ∃ i, ∃ t ∈ Icc 0 (high c i), region c p = legPoint M c i t)
  /-- The first parts of the legs are in the middles of the columns. -/
  leg_middle : ∀ c i, ∀ t ∈ Ico 0 (low c i), ∃ p ∈ middleBox δ, region c p = legPoint M c i t

variable {M}

/-- **Columns round the coupons exist.** -/
theorem exists_vertexRegions (hlegs : ∀ c, M.graph.diagram.graph.legs c false = []) :
    Nonempty (VertexRegions M) := by
  classical
  -- where a short part of a leg meets a coupon
  have hshort : ∀ c i, ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ c', ∀ q ∈ unitSquare,
      legPoint M c i t = M.graph.diagram.plaque c' q → t = 0 := by
    intro c i t ht c' q hq e
    obtain ⟨e', top, -, hs, -⟩ := M.graph.diagram.strand_plaque _ c' _ q
      (revParam_mem_Icc_iff.2 ⟨ht.1, ht.2.trans (by norm_num)⟩) hq e
    revert hs
    cases ((M.graph.diagram.graph.legs c true).get i).2 <;> cases e' <;>
      simp only [revParam, level, Bool.false_eq_true, if_false, if_true] <;> intro hs <;>
      linarith [ht.1, ht.2]
  -- disjoint neighbourhoods of the coupons
  obtain ⟨N, hNo, hKN, hNd⟩ := exists_pairwise_disjoint_open
    (K := fun c => M.graph.diagram.plaque c '' unitSquare)
    (fun c => (isCompact_Icc.prod isCompact_Icc).image
      (M.graph.diagram.plaque_contDiff c).continuous)
    (fun c c' hne => Set.disjoint_left.2 fun p hp hp' => by
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨q', hq', e⟩ := hp'
      exact hne (M.graph.diagram.plaque_injective c c' q q' hq hq' e.symm).1)
  -- the rest of the spine
  set J : Fin M.graph.diagram.graph.coupons → Fin M.graph.diagram.graph.ribbons → Set ℝ :=
    fun c r => {s | ∃ i : Fin (M.graph.diagram.graph.legs c true).length,
      ((M.graph.diagram.graph.legs c true).get i).1 = r ∧
        revParam ((M.graph.diagram.graph.legs c true).get i).2 s < 1 / 4} with hJ
  have hJo : ∀ c r, IsOpen (J c r) := fun c r => by
    have : J c r = ⋃ i ∈ {i : Fin (M.graph.diagram.graph.legs c true).length |
        ((M.graph.diagram.graph.legs c true).get i).1 = r},
        revParam ((M.graph.diagram.graph.legs c true).get i).2 ⁻¹' Iio (1 / 4) := by
      ext s
      simp [J]
    rw [this]
    exact isOpen_biUnion fun i _ => isOpen_Iio.preimage (revParam_contDiff _).continuous
  set rest : Fin M.graph.diagram.graph.coupons → Set (ℝ × ℝ × ℝ) := fun c =>
    (⋃ c' ∈ {c' | c' ≠ c}, M.graph.diagram.plaque c' '' unitSquare) ∪
      ⋃ r, M.graph.diagram.strand r '' (Icc 0 1 \ J c r) with hrest
  have hrestc : ∀ c, IsClosed (rest c) := fun c =>
    (IsCompact.union ((Set.toFinite _).isCompact_biUnion fun c' _ =>
      (isCompact_Icc.prod isCompact_Icc).image (M.graph.diagram.plaque_contDiff c').continuous)
      (isCompact_iUnion fun r =>
        (isCompact_Icc.diff (hJo c r)).image
          (M.graph.diagram.strand_contDiff r).continuous)).isClosed
  have hPO : ∀ c, ∀ q ∈ unitSquare,
      M.graph.diagram.plaque c q ∈ drawingSpace M ∩ N c ∩ (rest c)ᶜ := by
    intro c q hq
    have hcube := M.graph.diagram.plaque_mem_openCube c q hq
    refine ⟨⟨⟨M.graph.support_subset_nhd ⟨M.graph.diagram.plaque_mem_support c hq, hcube⟩, hcube⟩,
      hKN c (mem_image_of_mem _ hq)⟩, ?_⟩
    rintro (h | h)
    · obtain ⟨c', hne, q', hq', e⟩ := mem_iUnion₂.1 h
      exact hne (M.graph.diagram.plaque_injective c' c q' q hq' hq e).1
    · obtain ⟨r, s, ⟨hs, hsJ⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨e', top, hl, hs', -⟩ := M.graph.diagram.strand_plaque r c s q hs hq e
      cases top
      · rw [hlegs c] at hl
        simp at hl
      · obtain ⟨i, hi⟩ := List.get_of_mem hl
        refine hsJ ⟨i, by rw [hi], ?_⟩
        rw [hi, hs']
        cases e' <;> norm_num [revParam, level]
  -- the positions of the legs
  have hxs : ∀ c, ∃ x : Fin (M.graph.diagram.graph.legs c true).length → ℝ, StrictMono x ∧
      (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ ∀ i, IsLegAt
        (M.graph.diagram.strand ((M.graph.diagram.graph.legs c true).get i).1)
        (M.graph.diagram.framing ((M.graph.diagram.graph.legs c true).get i).1)
        (M.graph.diagram.plaque c) ((M.graph.diagram.graph.legs c true).get i).2 true (x i) := by
    intro c
    obtain ⟨xs, hsort, hmem, hF⟩ := M.graph.diagram.legs_attached c true
    rw [List.forall₂_iff_get] at hF
    refine ⟨fun i => xs.get (i.cast hF.1), fun i i' h => List.SortedLT.strictMono_get hsort h,
      fun i => hmem _ (List.get_mem _ _), fun i => hF.2 i.1 i.2 (hF.1 ▸ i.2)⟩
  choose x hx hxm hleg using hxs
  have hrow : ∀ n, StrictMono (rowPos C n) ∧ ∀ i : Fin n, rowPos C n i ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨fun i j h => RibbonDiagramB.strictMono_rowY (C := C) _ h,
      fun i => RibbonDiagramB.rowY_mem (C := C) _ _⟩
  -- the columns
  have hchart := fun c => exists_vertexChart
    (O := drawingSpace M ∩ N c ∩ (rest c)ᶜ)
    (((isOpen_drawingSpace M).inter (hNo c)).inter (hrestc c).isOpen_compl)
    (M.graph.diagram.plaque_contDiff c) (M.graph.diagram.plaque_immersion c)
    (fun q hq q' hq' e => (M.graph.diagram.plaque_injective c c q q' hq hq' e).2) (hPO c)
    (γ := fun i => legPoint M c i)
    (ν := fun i t => M.graph.diagram.framing ((M.graph.diagram.graph.legs c true).get i).1
      (revParam ((M.graph.diagram.graph.legs c true).get i).2 t))
    (fun i => (M.graph.diagram.strand_contDiff _).comp (revParam_contDiff _))
    (fun i => (M.graph.diagram.framing_contDiff _).comp (revParam_contDiff _))
    (hx c) (hrow _).1 (hxm c) (hrow _).2
    (fun i => by
      obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := hleg c i
      have e0 : revParam ((M.graph.diagram.graph.legs c true).get i).2 0 =
          level ((M.graph.diagram.graph.legs c true).get i).2 := by
        cases ((M.graph.diagram.graph.legs c true).get i).2 <;> simp [revParam, level]
      have hd := (((M.graph.diagram.strand_contDiff
        ((M.graph.diagram.graph.legs c true).get i).1).differentiable (by simp)
          (revParam ((M.graph.diagram.graph.legs c true).get i).2 0)).hasDerivAt).scomp 0
        (hasDerivAt_revParam ((M.graph.diagram.graph.legs c true).get i).2 0)
      refine ⟨?_, ⟨a, b, hb, ?_⟩, ?_⟩
      · show legPoint M c i (level false) = _
        rw [legPoint, show level false = 0 from if_neg Bool.false_ne_true, e0]
        exact h1
      · rw [show level false = 0 from if_neg Bool.false_ne_true,
          show legPoint M c i =
            M.graph.diagram.strand ((M.graph.diagram.graph.legs c true).get i).1 ∘
            revParam ((M.graph.diagram.graph.legs c true).get i).2 from rfl, hd.deriv, e0, ← h2]
        simp [outward]
      · simp only [show level false = 0 from if_neg Bool.false_ne_true, e0]
        exact h3)
    (η := 1 / 4) (by norm_num)
    (fun i t ht ⟨q, hq, e⟩ =>
      ht.1.ne' (hshort c i t ⟨ht.1.le, ht.2⟩ c q hq e.symm))
  choose δ₀ U Ψ fa fb fs τ hδ₀ hδ₀' hUo hcolU hΨ hinj hmaps hdet hsq hsmooth hatt hval hord hstr
    hlast using hchart
  obtain ⟨δ, hδ, hδ3, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 3 ∧ ∀ c, δ ≤ δ₀ c := by
    have hne : (insert (1 / 4 : ℝ) (Finset.univ.image δ₀)).Nonempty := Finset.insert_nonempty _ _
    refine ⟨Finset.min' _ hne, (Finset.lt_min'_iff _ hne).2 fun y hy => ?_,
      lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) (by norm_num),
      fun c => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_univ c)))⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact hδ₀ c
  have hmono : ∀ c i, StrictMonoOn (τ c i) (Icc (2 / 3) 2) := fun c i =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hsmooth c i).2.2.2.continuous.continuousOn
      fun z hz => (hval c i z (interior_subset hz)).2.2.2.1
  have hcolmem : ∀ c i, ∀ z ∈ Icc (2 / 3 : ℝ) 2,
      ((fa c i z, fb c i z, z) : ℝ × ℝ × ℝ) ∈ column := fun c i z hz =>
    ⟨⟨Ioo_subset_Icc_self (hval c i z hz).1, Ioo_subset_Icc_self (hval c i z hz).2.1⟩,
      by linarith [hz.1], hz.2⟩
  -- a point of the spine in a column is on a leg
  have hstrand : ∀ c, ∀ p ∈ column, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      Ψ c p = M.graph.diagram.strand r s → ∃ i, ∃ z ∈ Icc (2 / 3 : ℝ) 2,
        ((M.graph.diagram.graph.legs c true).get i).1 = r ∧
        s = revParam ((M.graph.diagram.graph.legs c true).get i).2 (τ c i z) ∧
        p = (fa c i z, fb c i z, z) := by
    intro c p hp r s hs e
    obtain ⟨i, rfl, hi⟩ : s ∈ J c r := by
      by_contra h
      exact (hmaps c (hcolU c hp)).2 (Or.inr (mem_iUnion.2 ⟨r, s, ⟨hs, h⟩, e.symm⟩))
    have ht := (revParam_mem_Icc_iff (e := ((M.graph.diagram.graph.legs c true).get i).2)).2 hs
    have hγ : legPoint M c i (revParam ((M.graph.diagram.graph.legs c true).get i).2 s) =
        Ψ c p := by
      rw [legPoint, revParam_revParam, e]
    obtain ⟨z, hz, hτ⟩ := hlast c i _ ⟨ht.1, hi.le⟩ ⟨p, hp, hγ.symm⟩
    refine ⟨i, z, hz, rfl, by rw [hτ, revParam_revParam], hinj c (hcolU c hp)
      (hcolU c (hcolmem c i z hz)) ?_⟩
    rw [← (hval c i z hz).2.2.2.2.1, hτ, hγ]
  have hhigh : ∀ c i, τ c i 2 < 1 / 4 := fun c i => by
    obtain ⟨-, -, hτ, -, hγ, -⟩ := hval c i 2 ⟨by norm_num, le_rfl⟩
    refine lt_of_le_of_ne hτ.2 fun h => ?_
    refine (hmaps c (hcolU c (hcolmem c i 2 ⟨by norm_num, le_rfl⟩))).2
      (Or.inr (mem_iUnion.2 ⟨((M.graph.diagram.graph.legs c true).get i).1,
        revParam ((M.graph.diagram.graph.legs c true).get i).2 (τ c i 2),
        ⟨revParam_mem_Icc_iff.2 ⟨hτ.1, hτ.2.trans (by norm_num)⟩, ?_⟩, hγ⟩))
    rintro ⟨j, -, hj⟩
    rw [h] at hj
    revert hj
    cases ((M.graph.diagram.graph.legs c true).get i).2 <;>
      cases ((M.graph.diagram.graph.legs c true).get j).2 <;> norm_num [revParam]
  refine ⟨⟨δ, 1 / 4, Ψ, U, fa, fb, fs, fun c i => τ c i (1 - δ), fun c i => τ c i 2, hδ, hδ3,
    by norm_num, fun c i => ⟨?_, hmono c i ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩
      (by linarith), hhigh c i⟩, fun c => ⟨hUo c, hcolU c, hΨ c, hinj c,
        fun p hp => (hmaps c hp).1.1, hdet c⟩, ?_, hsq,
    fun c i => ⟨(hsmooth c i).1, (hsmooth c i).2.1, (hsmooth c i).2.2.1⟩,
    fun c i => ⟨(hatt c i).1, (hatt c i).2.1, ?_⟩, fun c i z hz => ⟨(hval c i z hz).1,
      (hval c i z hz).2.1⟩, hord, fun c i z hz => hstr c i z ⟨by linarith [hz.1, hδc c], hz.2⟩,
    ?_, ?_, ?_⟩⟩
  · -- the legs are straight from a positive parameter on
    rw [← (hatt c i).2.2.2]
    exact hmono c i ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · -- the columns are disjoint
    refine fun c c' hne => Set.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨a', ha', e⟩ := hp'
    exact Set.disjoint_left.1 (hNd hne) (hmaps c (hcolU c ha)).1.2
      (e ▸ (hmaps c' (hcolU c' ha')).1.2)
  · rw [(hatt c i).2.2.1]
    obtain ⟨h1, h2⟩ := hxm c i
    constructor <;> linarith
  · -- the shape
    intro col c
    have hΨd : ∀ p ∈ U c, DifferentiableAt ℝ (Ψ c) p := fun p hp =>
      ((hΨ c).contDiffAt ((hUo c).mem_nhds hp)).differentiableAt (by simp)
    have hder : ∀ i, ∀ z ∈ Icc (2 / 3 : ℝ) 2,
        fderiv ℝ (Ψ c) (fa c i z, fb c i z, z) (deriv (fa c i) z, deriv (fb c i) z, 1) =
          (deriv (τ c i) z * -outward ((M.graph.diagram.graph.legs c true).get i).2) •
            deriv (M.graph.diagram.strand ((M.graph.diagram.graph.legs c true).get i).1)
              (revParam ((M.graph.diagram.graph.legs c true).get i).2 (τ c i z)) := by
      intro i z hz
      obtain ⟨h1, h2, -, h4⟩ := hsmooth c i
      have hin : HasDerivAt (fun z => ((fa c i z, fb c i z, z) : ℝ × ℝ × ℝ))
          (deriv (fa c i) z, deriv (fb c i) z, 1) z :=
        ((h1.differentiable (by simp) z).hasDerivAt).prodMk
          (((h2.differentiable (by simp) z).hasDerivAt).prodMk (hasDerivAt_id' z))
      have hl := (hΨd _ (hcolU c (hcolmem c i z hz))).hasFDerivAt.comp_hasDerivAt z hin
      have hr := (((M.graph.diagram.strand_contDiff
        ((M.graph.diagram.graph.legs c true).get i).1).differentiable (by simp)
          _).hasDerivAt).scomp z
        ((hasDerivAt_revParam ((M.graph.diagram.graph.legs c true).get i).2 (τ c i z)).comp z
          (h4.differentiable (by simp) z).hasDerivAt)
      rw [(uniqueDiffOn_Icc (by norm_num : (2 / 3 : ℝ) < 2) z hz).eq_deriv _ hl.hasDerivWithinAt
        (hr.hasDerivWithinAt.congr (fun w hw => (hval c i w hw).2.2.2.2.1.symm)
          (hval c i z hz).2.2.2.2.1.symm)]
      rw [mul_comm]
      rfl
    have hframe : ∀ i, ∀ z ∈ Icc (2 / 3 : ℝ) 2, ∃ μ > (0 : ℝ), ∃ k : ℝ,
        fderiv ℝ (Ψ c) (fa c i z, fb c i z, z) (1, fs c i z, 0) =
          μ • M.graph.diagram.framing ((M.graph.diagram.graph.legs c true).get i).1
            (revParam ((M.graph.diagram.graph.legs c true).get i).2 (τ c i z)) +
          k • deriv (M.graph.diagram.strand ((M.graph.diagram.graph.legs c true).get i).1)
            (revParam ((M.graph.diagram.graph.legs c true).get i).2 (τ c i z)) := by
      intro i z hz
      obtain ⟨μ, hμ, k, hk⟩ := (hval c i z hz).2.2.2.2.2
      refine ⟨μ, hμ, k * -outward ((M.graph.diagram.graph.legs c true).get i).2, ?_⟩
      rw [hk, show legPoint M c i = M.graph.diagram.strand
          ((M.graph.diagram.graph.legs c true).get i).1 ∘
            revParam ((M.graph.diagram.graph.legs c true).get i).2 from rfl,
        ((((M.graph.diagram.strand_contDiff _).differentiable (by simp) _).hasDerivAt).scomp _
          (hasDerivAt_revParam _ _)).deriv, smul_smul]
    have hdir : ∀ b : Fin M.graph.diagram.graph.ribbons × Bool,
        outward (M.graph.diagram.graph.upward b false) * -outward b.2 =
          outward (M.graph.diagram.graph.dir b.1) := fun b => by
      unfold RibbonGraphB.upward
      cases b.2 <;> cases M.graph.diagram.graph.dir b.1 <;> norm_num [outward]
    have ho : ∀ e, outward e * outward e = 1 := fun e => by cases e <;> norm_num [outward]
    ext w
    simp only [Figure.map, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨hcube, r, s, hs, A, hA, B, hB, k, rfl⟩, p, hp, e⟩
      obtain ⟨i, z, hz, rfl, rfl, rfl⟩ :=
        hstrand c p (columnSlab_subset_column hp) r s hs e
      obtain ⟨μ, hμ, k₀, hk₀⟩ := hframe i z hz
      have hτ' := (hval c i z hz).2.2.2.1
      refine ⟨_, ⟨i, z, ⟨hz.1, hp.2.2⟩, A / deriv (τ c i) z, div_pos hA hτ', B / μ,
        div_pos hB hμ, (k - B / μ * k₀) /
          (deriv (τ c i) z * -outward ((M.graph.diagram.graph.legs c true).get i).2), rfl⟩, ?_⟩
      have hne : deriv (τ c i) z *
          -outward ((M.graph.diagram.graph.legs c true).get i).2 ≠ 0 := by
        refine mul_ne_zero hτ'.ne' ?_
        cases ((M.graph.diagram.graph.legs c true).get i).2 <;> norm_num [outward]
      simp only [e, map_add, map_smul, hder i z hz, hk₀, smul_smul, Prod.mk.injEq, true_and,
        and_true]
      refine ⟨?_, ?_⟩
      · congr 1
        rw [← hdir]
        field_simp
      · rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ B hμ.ne', div_mul_cancel₀ _ hne,
          add_assoc, ← add_smul]
        congr 2
        ring
    · rintro ⟨_, ⟨i, z, hz, x', hx', y, hy, k, rfl⟩, rfl⟩
      have hz' : z ∈ Icc (2 / 3 : ℝ) 2 := ⟨hz.1, hz.2.le⟩
      obtain ⟨μ, hμ, k₀, hk₀⟩ := hframe i z hz'
      have hτ' := (hval c i z hz').2.2.2.1
      obtain ⟨-, -, hτ, -, hγ, -⟩ := hval c i z hz'
      refine ⟨⟨(hmaps c (hcolU c (hcolmem c i z hz'))).1.1.2,
        ((M.graph.diagram.graph.legs c true).get i).1,
        revParam ((M.graph.diagram.graph.legs c true).get i).2 (τ c i z),
        revParam_mem_Icc_iff.2 ⟨hτ.1, hτ.2.trans (by norm_num)⟩, x' * deriv (τ c i) z,
        mul_pos hx' hτ', y * μ, mul_pos hy hμ,
        y * k₀ + k * (deriv (τ c i) z * -outward ((M.graph.diagram.graph.legs c true).get i).2),
        ?_⟩, _, ⟨⟨Ioo_subset_Icc_self (hval c i z hz').1,
          Ioo_subset_Icc_self (hval c i z hz').2.1⟩, by linarith [hz.1], hz.2⟩, rfl⟩
      simp only [← hγ, legPoint, map_add, map_smul, hder i z hz', hk₀, smul_smul, Prod.mk.injEq,
        true_and, and_true]
      refine ⟨?_, ?_⟩
      · congr 1
        rw [← hdir]
        ring
      · rw [smul_add, smul_smul, smul_smul, add_smul, add_assoc]
  · -- the points of the spine in a column
    intro c p hp hsup
    rcases hsup with h | h
    · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 h
      obtain ⟨i, z, hz, rfl, rfl, rfl⟩ := hstrand c p hp r s hs e.symm
      obtain ⟨hf, hs', hτ, -, hγ, -⟩ := hval c i z hz
      refine ⟨?_, Or.inr ⟨i, τ c i z,
        ⟨hτ.1, (hmono c i).monotoneOn hz ⟨by norm_num, le_rfl⟩ hz.2⟩, hγ.symm⟩⟩
      by_cases hzd : z < 1 - δ
      · exact Or.inl ⟨⟨hf, hs'⟩, by linarith [hz.1], hzd⟩
      · exact Or.inr ⟨i, τ c i z,
          ⟨(hmono c i).monotoneOn ⟨by linarith, by linarith⟩ hz (le_of_not_gt hzd),
            (hmono c i).monotoneOn hz ⟨by norm_num, le_rfl⟩ hz.2⟩, hγ.symm⟩
    · obtain ⟨c', q, hq, e⟩ := mem_iUnion.1 h
      obtain rfl : c' = c := by
        by_contra hne
        exact (hmaps c (hcolU c hp)).2 (Or.inl (mem_iUnion₂.2 ⟨c', hne, q, hq, e⟩))
      have hsqc : RibbonDiagramB.square q ∈ column :=
        ⟨⟨⟨by norm_num [RibbonDiagramB.square], by norm_num [RibbonDiagramB.square]⟩,
            show (0 : ℝ) ≤ 1 / 4 + q.1 / 2 by linarith [hq.1.1],
            show 1 / 4 + q.1 / 2 ≤ (1 : ℝ) by linarith [hq.1.2]⟩,
          show (-1 : ℝ) ≤ 1 / 3 + q.2 / 3 by linarith [hq.2.1],
          show 1 / 3 + q.2 / 3 ≤ (2 : ℝ) by linarith [hq.2.2]⟩
      obtain rfl : p = RibbonDiagramB.square q :=
        hinj c' (hcolU c' hp) (hcolU c' hsqc) (e.symm.trans (hsq c' q hq).symm)
      refine ⟨Or.inl ⟨⟨⟨by norm_num [RibbonDiagramB.square], by norm_num [RibbonDiagramB.square]⟩,
          show (0 : ℝ) < 1 / 4 + q.1 / 2 by linarith [hq.1.1],
          show 1 / 4 + q.1 / 2 < (1 : ℝ) by linarith [hq.1.2]⟩,
        show δ < 1 / 3 + q.2 / 3 by linarith [hq.2.1],
        show 1 / 3 + q.2 / 3 < 1 - δ by linarith [hq.2.2]⟩, Or.inl ⟨q, hq, e.symm⟩⟩
  · -- the first parts of the legs
    intro c i t ht
    rw [← (hatt c i).2.2.2] at ht
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Ico (show (2 / 3 : ℝ) ≤ 1 - δ by linarith)
      (hsmooth c i).2.2.2.continuous.continuousOn ht
    have hz' : z ∈ Icc (2 / 3 : ℝ) 2 := ⟨hz.1, by linarith [hz.2]⟩
    exact ⟨_, ⟨⟨(hval c i z hz').1, (hval c i z hz').2.1⟩, by linarith [hz.1], hz.2⟩,
      (hval c i z hz').2.2.2.2.1.symm⟩

end SkeinStructure.GraphBasis

end
