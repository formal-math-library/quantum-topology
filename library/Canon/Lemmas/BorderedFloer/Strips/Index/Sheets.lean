/-
The fibres of a branched system of charts over a small open set of the strip.
-/
import Canon.Lemmas.Analysis.Matrix.RowProjection
import Canon.Lemmas.BorderedFloer.Strips.Index.PushRows
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sheets near a point of the strip

Over a small open set about any point of the strip the fibres consist of finitely many sheets, each
read in a chart, and for each branch point over the point of the roots in its chart.  The rows of
the sheets and the unit rows of the powers at the branch points form a matrix with independent
rows, whose kernel over the regular values is the kernel of all rows over the point.

## Main definitions and results

* `BorderedFloer.Strips.Index.BranchedCharts.Sheets`, `BranchedCharts.exists_sheetsAt`.
* `BorderedFloer.Strips.Index.BranchedSystem.sheetMatrix`: the matrix.
* `BorderedFloer.Strips.Index.BranchedSystem.det_sheetMatrix_ne_zero`,
  `BorderedFloer.Strips.Index.BranchedSystem.sheetMatrix_mulVec_eq_zero_iff`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function FloerAnalysis HeegaardFloer StripCover
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

/-- The fibres over an open set: sheets in charts, and roots about branch points. -/
structure Sheets (C : BranchedCharts X ι g) (W : Set (ℝ × ℝ)) where
  /-- The set is open. -/
  isOpen : IsOpen W
  /-- The number of sheets. -/
  count : ℕ
  /-- Their charts. -/
  sheetChart : Fin count → ι
  /-- Their coordinates. -/
  sheet : Fin count → ℝ × ℝ → ℝ × ℝ
  /-- They are smooth. -/
  smooth : ∀ j, ContDiffOn ℝ ∞ (sheet j) (W ∩ strip)
  /-- The charts about the branch points of the fibres. -/
  centres : Finset ι
  /-- They are such charts. -/
  centres_subset : centres ⊆ C.branched
  /-- Disjoint open sets about the parts. -/
  nbhd : Fin count ⊕ centres → Set X
  /-- They are open. -/
  nbhd_open : ∀ a, IsOpen (nbhd a)
  /-- They are disjoint. -/
  nbhd_disjoint : Pairwise (Disjoint on nbhd)
  /-- The sheets lie over their points, off the branch points. -/
  sheet_mem : ∀ j, ∀ y ∈ W ∩ strip, sheet j y ∈ C.dom (sheetChart j) ∧
    holoMap (C.read (sheetChart j)) (sheet j y) = y ∧
    C.point (sheetChart j) (sheet j y) ∈ nbhd (.inl j) ∧
    (sheetChart j ∈ C.branched → equivRealProdCLM.symm (sheet j y) ≠ C.center (sheetChart j))
  /-- About a branch point only its chart is seen. -/
  core : ∀ k : centres, ∀ q ∈ nbhd (.inr k), C.psi k q = 1 ∧ q ∈ (C.chart k).source ∧
    ∀ i, i ≠ (k : ι) → q ∉ (C.chart i).source
  /-- The roots lie about the branch points. -/
  roots : ∀ k : centres, ∀ y ∈ W ∩ strip, ∀ z, C.read k z = equivRealProdCLM.symm y →
    z ∈ (C.chart k).target ∧ (C.chart k).invFun z ∈ nbhd (.inr k)
  /-- The cut-off functions about the branch points do not see the sheets. -/
  off : ∀ k : centres, ∀ j, ∀ y ∈ W ∩ strip, C.psi k (C.point (sheetChart j) (sheet j y)) = 0
  /-- These are all points of the fibres. -/
  cover : ∀ y ∈ W ∩ strip, ∀ q ∈ C.fibre (equivRealProdCLM.symm y),
    (∃ j, q = C.point (sheetChart j) (sheet j y)) ∨ ∃ k, q ∈ nbhd (.inr k)

variable (C : BranchedCharts X ι g)

/-- A point of the strip as a complex number. -/
theorem symm_mem_closedStrip {y : ℝ × ℝ} (hy : y ∈ strip) :
    equivRealProdCLM.symm y ∈ closedStrip := by
  simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hy.1

/-- The branch point of a chart lies over the branch value. -/
theorem proj_center {k : ι} (hk : k ∈ C.branched) :
    (C.chart k).invFun (C.center k) ∈ (C.chart k).source ∧
      C.proj ((C.chart k).invFun (C.center k)) = C.value k ∧ C.center k ∈ (C.chart k).target := by
  obtain ⟨ha, hs, -⟩ := C.region_branched k hk
  have ht : C.center k ∈ (C.chart k).target :=
    (C.chart k).isOpen_inner.2 ⟨ha, hs ha⟩
  refine ⟨(C.chart k).map_target' ht, ?_, ht⟩
  rw [C.proj_branched k hk _ ((C.chart k).map_target' ht), (C.chart k).right_inv' ht, powerMap,
    sub_self, zero_pow (by have := (C.nondegenerate k hk).1; omega), mul_zero, add_zero]

/-- A point of a chart about a branch point over the branch value is the branch point. -/
theorem eq_center {k : ι} (hk : k ∈ C.branched) {q : X} (hq : q ∈ (C.chart k).source)
    (hv : C.proj q = C.value k) : q = (C.chart k).invFun (C.center k) := by
  rw [C.proj_branched k hk q hq, powerMap, add_eq_left, mul_eq_zero] at hv
  rw [← sub_eq_zero.1 (pow_eq_zero_iff (by have := (C.nondegenerate k hk).1; omega) |>.1
    (hv.resolve_left (C.nondegenerate k hk).2)), (C.chart k).left_inv' hq]

/-- Branch points of different charts are different, and only their charts contain them. -/
theorem center_notMem {k i : ι} (hk : k ∈ C.branched) (hi : i ≠ k) :
    (C.chart k).invFun (C.center k) ∉ (C.chart i).source :=
  (C.core k hk).self_of_nhds.2 i hi

/-- The roots of the values near a branch value lie near the branch point. -/
theorem eventually_roots {k : ι} (hk : k ∈ C.branched) {N : Set ℂ} (hN : N ∈ 𝓝 (C.center k)) :
    ∀ᶠ w in 𝓝 (C.value k), ∀ z, C.read k z = w → z ∈ N := by
  obtain ⟨hm, hc⟩ := C.nondegenerate k hk
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
  refine mem_of_superset (Metric.ball_mem_nhds _
    (mul_pos (norm_pos_iff.2 hc) (pow_pos hr (C.order k)))) fun w hw z hz =>
      hball (mem_ball_iff_norm.2 ?_)
  rw [Metric.mem_ball, dist_eq_norm, ← hz, read, if_pos hk, powerMap, add_sub_cancel_left,
    norm_mul, norm_pow] at hw
  exact lt_of_pow_lt_pow_left₀ _ hr.le (lt_of_mul_lt_mul_left hw (norm_nonneg _))

variable [CompactSpace X]

/-- **Sheets near any point of the strip**, with branch points only over the point. -/
theorem exists_sheetsAt {w : ℝ × ℝ} (hw : w ∈ strip) :
    ∃ W, w ∈ W ∧ ∃ M : C.Sheets W,
      ∀ k ∈ M.centres, C.value k = equivRealProdCLM.symm w := by
  classical
  set w' : ℂ := equivRealProdCLM.symm w
  have hwc : w' ∈ closedStrip := symm_mem_closedStrip hw
  have hF : (C.fibre w').Finite := by
    obtain ⟨d, -, -, h, -⟩ := C.isStripMap.exists_degree
    exact (h w' hwc).1
  obtain ⟨U, hU, hUd⟩ := hF.t2_separation
  set K : Finset ι := C.branched.filter fun k => C.value k = w' with hK
  set c : ι → X := fun k => (C.chart k).invFun (C.center k)
  have hcF : ∀ k ∈ K, c k ∈ C.fibre w' := fun k hk => by
    obtain ⟨hk, hv⟩ := Finset.mem_filter.1 hk
    exact ⟨Set.disjoint_left.1 (C.disjoint_punctures k) (C.proj_center hk).1,
      (C.proj_center hk).2.1.trans hv⟩
  set R : Set X := C.fibre w' \ (c '' K)
  obtain ⟨n, e, hinj, he⟩ := (hF.subset sdiff_subset).fin_param (s := R)
  have heR : ∀ j, e j ∈ C.fibre w' ∧ ∀ k ∈ K, e j ≠ c k := fun j =>
    have h : e j ∈ R := he ▸ mem_range_self j
    ⟨h.1, fun k hk heq => h.2 ⟨k, hk, heq.symm⟩⟩
  choose ch hch using fun j => C.covers (e j) (heR j).1.1
  have hreg : ∀ j, ch j ∈ C.branched → (C.chart (ch j)).toFun (e j) ≠ C.center (ch j) := by
    intro j hb heq
    have h : e j = c (ch j) := by rw [← (C.chart (ch j)).left_inv' (hch j), heq]
    refine (heR j).2 (ch j) (Finset.mem_filter.2 ⟨hb, ?_⟩) h
    rw [← (C.proj_center hb).2.1]
    exact (congrArg C.proj h).symm.trans (heR j).1.2
  choose Ws σ N hWs hwWs hN heN hNs hσd hσ hσu using fun j => C.exists_sheet (hch j) (hreg j)
  have hwj : ∀ j, w' ∈ Ws j := fun j => (heR j).1.2 ▸ hwWs j
  have hσw : ∀ j, σ j w' = (C.chart (ch j)).toFun (e j) := fun j => by
    have h := hσu j (e j) (heN j) (hwWs j)
    rw [(heR j).1.2] at h
    conv_rhs => rw [h]
    exact ((C.chart (ch j)).right_inv' (hσ j w' ⟨hwj j, hwc⟩).1).symm
  -- the open sets
  choose O hOcore hO hcO using fun k : K =>
    eventually_nhds_iff.1 (C.core k (Finset.mem_filter.1 k.2).1)
  set nb : Fin n ⊕ K → Set X := Sum.elim
    (fun j => N j ∩ U (e j) ∩ ⋂ k ∈ K, (tsupport (C.psi k))ᶜ)
    fun k => O k ∩ U (c k) ∩ (C.chart k).source
  have hnbo : ∀ a, IsOpen (nb a) := by
    rintro (j | k)
    · exact ((hN j).inter (hU _).2).inter
        (isOpen_biInter_finset fun k _ => (isClosed_tsupport _).isOpen_compl)
    · exact ((hO k).inter (hU _).2).inter (C.chart k).open_source
  have hnbd : Pairwise (Disjoint on nb) := by
    have key : ∀ a, ∃ p ∈ C.fibre w', nb a ⊆ U p ∧
        p = Sum.elim e (fun k : K => c k) a := by
      rintro (j | k)
      · exact ⟨_, (heR j).1, fun q hq => hq.1.2, rfl⟩
      · exact ⟨_, hcF k k.2, fun q hq => hq.1.2, rfl⟩
    intro a b hab
    obtain ⟨p, hp, hpa, rfl⟩ := key a
    obtain ⟨p', hp', hpb, rfl⟩ := key b
    refine (hUd hp hp' fun heq => hab ?_).mono hpa hpb
    rcases a with j | k <;> rcases b with j' | k' <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
    · rw [hinj heq]
    · exact absurd heq ((heR j).2 k' k'.2)
    · exact absurd heq.symm ((heR j').2 k k.2)
    · by_contra hne
      exact C.center_notMem (i := k') (Finset.mem_filter.1 k.2).1
        (fun h => hne (congrArg Sum.inr (Subtype.ext h.symm)))
        (heq ▸ (C.proj_center (Finset.mem_filter.1 k'.2).1).1 : c k ∈ (C.chart k').source)
  have hmem : ∀ j, e j ∈ nb (.inl j) := fun j => by
    refine ⟨⟨heN j, (hU _).1⟩, mem_iInter₂.2 fun k hk hts => (heR j).2 k hk ?_⟩
    obtain ⟨hkb, hv⟩ := Finset.mem_filter.1 hk
    exact C.eq_center hkb ((C.support_branched k hkb).1 hts) ((heR j).1.2.trans hv.symm)
  have hmemc : ∀ k : K, c k ∈ nb (.inr k) := fun k =>
    ⟨⟨hcO k, (hU _).1⟩, (C.proj_center (Finset.mem_filter.1 k.2).1).1⟩
  -- what holds near the point
  have hto : Tendsto (fun y : ℝ × ℝ => equivRealProdCLM.symm y) (𝓝[strip] w) (𝓝[closedStrip] w') :=
    equivRealProdCLM.symm.continuous.continuousWithinAt.tendsto_nhdsWithin
      fun y hy => symm_mem_closedStrip hy
  have hev1 : ∀ j, ∀ᶠ z in 𝓝[closedStrip] w', z ∈ Ws j ∧
      (C.chart (ch j)).invFun (σ j z) ∈ nb (.inl j) ∧
      (ch j ∈ C.branched → σ j z ≠ C.center (ch j)) := by
    intro j
    have hσc : ContinuousWithinAt (σ j) closedStrip w' :=
      ((hσd j).continuousOn.continuousAt ((hWs j).mem_nhds (hwj j))).continuousWithinAt
    have hWm : Ws j ∈ 𝓝[closedStrip] w' :=
      mem_nhdsWithin_of_mem_nhds ((hWs j).mem_nhds (hwj j))
    have ht : Tendsto (σ j) (𝓝[closedStrip] w') (𝓝[(C.chart (ch j)).target] σ j w') :=
      tendsto_nhdsWithin_iff.2 ⟨hσc, by
        filter_upwards [hWm, self_mem_nhdsWithin] with z hz hz' using (hσ j z ⟨hz, hz'⟩).1⟩
    have hinv : ContinuousWithinAt (C.chart (ch j)).invFun (C.chart (ch j)).target (σ j w') :=
      (C.chart (ch j)).continuousOn_invFun _ (hσ j w' ⟨hwj j, hwc⟩).1
    have hN' : nb (.inl j) ∈ 𝓝 ((C.chart (ch j)).invFun (σ j w')) := (hnbo _).mem_nhds (by
      rw [hσw, (C.chart (ch j)).left_inv' (hch j)]
      exact hmem j)
    refine Filter.Eventually.and hWm
      (Filter.Eventually.and ((hinv.tendsto.comp ht).eventually hN') ?_)
    · by_cases hb : ch j ∈ C.branched
      · exact (hσc.eventually (isOpen_ne.mem_nhds
          (show σ j w' ≠ C.center (ch j) by rw [hσw]; exact hreg j hb))).mono fun z hz _ => hz
      · exact .of_forall fun z h => absurd h hb
  have hev2 : ∀ k : K, ∀ᶠ z in 𝓝[closedStrip] w', ∀ x, C.read k x = z →
      x ∈ (C.chart k).target ∧ (C.chart k).invFun x ∈ nb (.inr k) := by
    intro k
    obtain ⟨hkb, hv⟩ := Finset.mem_filter.1 k.2
    obtain ⟨ha, hs, -⟩ := C.region_branched k hkb
    have hin := (C.chart k).isOpen_inner.1.mem_nhds ⟨ha, hs ha⟩
    refine mem_nhdsWithin_of_mem_nhds (hv ▸ (C.eventually_roots hkb (inter_mem hin
      (((C.chart k).continuousOn_invFun.mono (C.chart k).isOpen_inner.2).continuousAt hin
        ((hnbo _).mem_nhds (hmemc k))))).mono fun z hz x hx => ?_)
    exact ⟨(C.chart k).isOpen_inner.2 (hz x hx).1, (hz x hx).2⟩
  have hev3 : ∀ᶠ z in 𝓝[closedStrip] w', C.fibre z ⊆ ⋃ a, nb a := by
    refine C.eventually_fibre_subset hwc (isOpen_iUnion hnbo) fun q hq => ?_
    by_cases h : q ∈ c '' K
    · obtain ⟨k, hk, rfl⟩ := h
      exact mem_iUnion.2 ⟨.inr ⟨k, hk⟩, hmemc ⟨k, hk⟩⟩
    · obtain ⟨j, rfl⟩ : q ∈ range e := he.symm ▸ ⟨hq, h⟩
      exact mem_iUnion.2 ⟨.inl j, hmem j⟩
  obtain ⟨W, hW, hwW, hWsub⟩ := mem_nhdsWithin.1
    (hto.eventually ((eventually_all.2 hev1).and ((eventually_all.2 hev2).and hev3)))
  refine ⟨W, hwW, {
    isOpen := hW
    count := n
    sheetChart := ch
    sheet := fun j y => equivRealProdCLM (σ j (equivRealProdCLM.symm y))
    smooth := fun j => equivRealProdCLM.contDiff.comp_contDiffOn
      ((((hσd j).contDiffOn (hWs j)).restrict_scalars ℝ).comp
        equivRealProdCLM.symm.contDiff.contDiffOn fun y hy => ((hWsub hy).1 j).1)
    centres := K
    centres_subset := Finset.filter_subset _ _
    nbhd := nb
    nbhd_open := hnbo
    nbhd_disjoint := hnbd
    sheet_mem := fun j y hy => ?_
    core := fun k q hq => ⟨(hOcore k q hq.1.1).1, hq.2, (hOcore k q hq.1.1).2⟩
    roots := fun k y hy => (hWsub hy).2.1 k
    off := fun k j y hy => ?_
    cover := fun y hy q hq => ?_ }, fun k hk => (Finset.mem_filter.1 hk).2⟩
  · obtain ⟨h1, h2, h3⟩ := (hWsub hy).1 j
    obtain ⟨ht, hr, -⟩ := hσ j _ ⟨h1, symm_mem_closedStrip hy.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dom, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
      exact ht
    · rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, hr,
        ContinuousLinearEquiv.apply_symm_apply]
    · rw [point, ContinuousLinearEquiv.symm_apply_apply]
      exact h2
    · rw [ContinuousLinearEquiv.symm_apply_apply]
      exact h3
  · have h := mem_iInter₂.1 ((hWsub hy).1 j).2.1.2 k k.2
    rw [point, ContinuousLinearEquiv.symm_apply_apply]
    exact image_eq_zero_of_notMem_tsupport h
  · obtain ⟨a, ha⟩ := mem_iUnion.1 ((hWsub hy).2.2 hq)
    rcases a with j | k
    · refine .inl ⟨j, ?_⟩
      have h := hσu j q ha.1.1 (hq.2 ▸ ((hWsub hy).1 j).1)
      rw [h, hq.2, point, ContinuousLinearEquiv.symm_apply_apply]
    · exact .inr ⟨k, ha⟩

end BranchedCharts

namespace BranchedSystem

variable {S S' : Linear.GluingSystem ι 1} (D : BranchedSystem X g S S') {W : Set (ℝ × ℝ)}
  (M : D.toBranchedCharts.Sheets W) [DecidableEq ι]

/-- The rows about a branch point are the powers of the coordinate. -/
theorem row_core {k : M.centres} {x : ℝ × ℝ}
    (hq : D.toBranchedCharts.point k x ∈ M.nbhd (.inr k))
    (hx : x ∈ D.toBranchedCharts.dom k) (n : D.Column) :
    D.row k x n = if n.1 = (k : ι) then
      (equivRealProdCLM.symm x - D.center k) ^ (n.2 : ℕ) else 0 := by
  obtain ⟨hpsi, hsrc, honly⟩ := M.core k _ hq
  split_ifs with hn
  · obtain ⟨i, l⟩ := n
    obtain rfl : i = (k : ι) := hn
    have hz : (D.chart k).toFun (D.toBranchedCharts.point k x) = equivRealProdCLM.symm x :=
      (D.chart k).right_inv' hx
    rw [row, coef, if_pos hsrc, D.factor_self hsrc, hpsi, hz]
    simp
  · simp [row, coef, honly n.1 hn]

/-- **The matrix of sheets:** the rows of the sheets and unit rows at the branch points. -/
def sheetMatrix (y : ℝ × ℝ) :
    Matrix (Fin M.count ⊕ Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) D.Column ℂ :=
  Matrix.of <| Sum.elim (fun j n => D.row (M.sheetChart j) (M.sheet j y) n)
    fun kl n => if n = ⟨kl.1, kl.2⟩ then 1 else 0

/-- It is smooth. -/
theorem smooth_sheetMatrix (a : Fin M.count ⊕ Σ k : M.centres, Fin (D.toBranchedCharts.mult k))
    (n : D.Column) : ContDiffOn ℝ ∞ (fun y => D.sheetMatrix M y a n) (W ∩ strip) := by
  rcases a with j | kl
  · exact (D.smooth_row _ n).comp (M.smooth j) fun y hy => (M.sheet_mem j y hy).1
  · exact contDiffOn_const

/-- A block row reads off a coefficient. -/
theorem sheetMatrix_mulVec_inr (y : ℝ × ℝ) (v : D.Column → ℂ)
    (kl : Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) :
    (D.sheetMatrix M y *ᵥ v) (.inr kl) = v ⟨kl.1, kl.2⟩ := by
  simp [sheetMatrix, Matrix.mulVec, dotProduct]

/-- A row in a core is a polynomial in the coefficients. -/
theorem sum_row_core {k : M.centres} {x : ℝ × ℝ}
    (hq : D.toBranchedCharts.point k x ∈ M.nbhd (.inr k))
    (hx : x ∈ D.toBranchedCharts.dom k) (v : D.Column → ℂ) :
    ∑ n, D.row k x n * v n =
      ∑ l : Fin (D.toBranchedCharts.mult k),
        v ⟨k, l⟩ * (equivRealProdCLM.symm x - D.center k) ^ (l : ℕ) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem (k : ι) (Finset.mem_univ _) fun i _ hi =>
    Finset.sum_eq_zero fun l _ => by rw [D.row_core M hq hx, if_neg hi, zero_mul]]
  exact Finset.sum_congr rfl fun l _ => by rw [D.row_core M hq hx, if_pos rfl, mul_comm]

/-- The rows over a point are multiples of those of its sheets, or lie about a branch point. -/
theorem row_cases {y x : ℝ × ℝ} (hy : y ∈ W ∩ strip) {k : ι}
    (hx : x ∈ D.toBranchedCharts.dom k) (he : holoMap (D.toBranchedCharts.read k) x = y) :
    (∃ j, ∀ n, D.row k x n = D.factor k (M.sheetChart j) (D.toBranchedCharts.point k x) *
      D.row (M.sheetChart j) (M.sheet j y) n) ∨
      ∃ k' : M.centres, k = k' ∧ D.toBranchedCharts.point k x ∈ M.nbhd (.inr k') := by
  have hproj : D.toBranchedCharts.point k x ∈ D.toBranchedCharts.fibre (equivRealProdCLM.symm y) :=
    ⟨D.toBranchedCharts.point_notMem hx, by
      rw [D.toBranchedCharts.proj_point hx, ← he, holoMap,
        ContinuousLinearEquiv.symm_apply_apply]⟩
  rcases M.cover y hy _ hproj with ⟨j, hj⟩ | ⟨k', hk'⟩
  · obtain ⟨hd, -, -, -⟩ := M.sheet_mem j y hy
    have hsrc : D.toBranchedCharts.point k x ∈ (D.chart (M.sheetChart j)).source :=
      hj ▸ D.toBranchedCharts.point_mem_source hd
    refine .inl ⟨j, fun n => ?_⟩
    rw [D.row_eq_factor_mul hx hsrc, hj, D.toBranchedCharts.coords_point hd]
  · refine .inr ⟨k', ?_, hk'⟩
    by_contra hne
    exact (M.core k' _ hk').2.2 k hne (D.toBranchedCharts.point_mem_source hx)

/-- **The kernel of the matrix** over a regular value is the kernel of all rows over it. -/
theorem sheetMatrix_mulVec_eq_zero_iff {y : ℝ × ℝ} (hy : y ∈ W ∩ strip)
    (hys : y ∉ D.toBranchedCharts.sing) (v : D.Column → ℂ) :
    D.sheetMatrix M y *ᵥ v = 0 ↔ D.IsKernel y v := by
  refine ⟨fun h k x hx he => ?_, fun h => funext fun a => ?_⟩
  · rcases D.row_cases M hy hx he with ⟨j, hj⟩ | ⟨k', rfl, hk'⟩
    · simp only [hj, mul_assoc, ← Finset.mul_sum]
      refine mul_eq_zero_of_right _ ?_
      exact congrFun h (.inl j)
    · rw [D.sum_row_core M hk' hx]
      refine Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ?_ _
      rw [← D.sheetMatrix_mulVec_inr M y v ⟨k', l⟩, h]
      rfl
  rcases a with j | ⟨k, l⟩
  · obtain ⟨hd, hr, -, -⟩ := M.sheet_mem j y hy
    exact h _ _ hd hr
  rw [D.sheetMatrix_mulVec_inr, Pi.zero_apply]
  obtain ⟨hm, hc⟩ := D.nondegenerate k (M.centres_subset k.2)
  set m := D.toBranchedCharts.mult k with hmdef
  have hmo : m = D.order k := D.toBranchedCharts.mult_branched (M.centres_subset k.2)
  have hu : (equivRealProdCLM.symm y - D.value k) / D.scale k ≠ 0 := fun h0 => hys <| by
    rw [div_eq_zero_iff, or_iff_left hc, sub_eq_zero] at h0
    exact Finset.mem_image.2 ⟨k, M.centres_subset k.2, by
      rw [← h0, ContinuousLinearEquiv.apply_symm_apply]⟩
  set s : ℂ := ((equivRealProdCLM.symm y - D.value k) / D.scale k) ^ ((m : ℂ)⁻¹)
  have hs : s ^ m = (equivRealProdCLM.symm y - D.value k) / D.scale k :=
    Complex.cpow_nat_inv_pow _ (by omega)
  have hζ := Complex.isPrimitiveRoot_exp m (by omega)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  set f : Fin m → ℂ := fun i => ζ ^ (i : ℕ) * s
  have hinj : Injective f := fun i i' hii => Fin.ext (hζ.pow_inj i.2 i'.2
    (mul_right_cancel₀ (fun h0 => hu (by rw [← hs, h0, zero_pow (by omega)])) hii))
  have key : ∀ i, ∑ l : Fin m, v ⟨k, l⟩ * f i ^ (l : ℕ) = 0 := fun i => by
    have hread : D.toBranchedCharts.read k (D.center k + f i) = equivRealProdCLM.symm y := by
      rw [BranchedCharts.read, if_pos (M.centres_subset k.2), powerMap, add_sub_cancel_left,
        mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul, ← hmo, hζ.pow_eq_one, one_pow, one_mul, hs,
        mul_div_cancel₀ _ hc, add_sub_cancel]
    obtain ⟨ht, hn⟩ := M.roots k y hy _ hread
    set x := equivRealProdCLM (D.center k + f i) with hxdef
    have hx : x ∈ D.toBranchedCharts.dom k := by
      rw [BranchedCharts.dom, mem_preimage, hxdef, ContinuousLinearEquiv.symm_apply_apply]
      exact ht
    have hpt : D.toBranchedCharts.point k x ∈ M.nbhd (.inr k) := by
      rw [BranchedCharts.point, hxdef, ContinuousLinearEquiv.symm_apply_apply]
      exact hn
    have h0 := h k x hx (by rw [hxdef, holoMap, ContinuousLinearEquiv.symm_apply_apply, hread,
      ContinuousLinearEquiv.apply_symm_apply])
    rw [D.sum_row_core M hpt hx, hxdef, ContinuousLinearEquiv.symm_apply_apply] at h0
    simpa using h0
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (v := fun l : Fin m => v ⟨k, l⟩) hinj key) _

/-- **The rows of the matrix are independent.** -/
theorem det_sheetMatrix_ne_zero {y : ℝ × ℝ} (hy : y ∈ W ∩ strip) :
    (D.sheetMatrix M y * (D.sheetMatrix M y)ᴴ).det ≠ 0 := by
  classical
  refine RowProjection.det_gram_ne_zero fun u hu => ?_
  have hcol : ∀ n : D.Column, (∑ j, u (.inl j) * D.row (M.sheetChart j) (M.sheet j y) n) +
      ∑ kl : Σ k : M.centres, Fin (D.toBranchedCharts.mult k),
        (if n = ⟨kl.1, kl.2⟩ then u (.inr kl) else 0) = 0 := fun n => by
    simpa [sheetMatrix, Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using congrFun hu n
  set P : Fin M.count → X := fun j =>
    D.toBranchedCharts.point (M.sheetChart j) (M.sheet j y)
  have hP : ∀ j, P j ∈ (D.chart (M.sheetChart j)).source ∧ P j ∈ M.nbhd (.inl j) := fun j =>
    ⟨D.toBranchedCharts.point_mem_source (M.sheet_mem j y hy).1, (M.sheet_mem j y hy).2.2.1⟩
  have hblock : ∀ kl, u (.inr kl) = 0 := fun kl => by
    have h := hcol ⟨kl.1, kl.2⟩
    have h1 : ∀ j, u (.inl j) *
        D.row (M.sheetChart j) (M.sheet j y) ⟨kl.1, kl.2⟩ = 0 := fun j => by
      simp [row, coef, M.off kl.1 j y hy]
    rw [Finset.sum_eq_zero fun j _ => h1 j, zero_add,
      Finset.sum_eq_single kl (fun kl' _ hne => if_neg fun he => hne ?_) (by simp), if_pos rfl] at h
    · exact h
    · obtain ⟨k, l⟩ := kl
      obtain ⟨k', l'⟩ := kl'
      obtain ⟨he, hl⟩ := Sigma.mk.inj he
      obtain rfl : k = k' := Subtype.ext he
      cases eq_of_heq hl
      rfl
  have hsheet : ∀ k, k ∉ M.centres → ∀ j, u (.inl j) * D.psi k (P j) = 0 := by
    intro k hk j
    by_cases hj : P j ∈ (D.chart k).source
    swap
    · have hnt : P j ∉ tsupport (D.psi k) := fun h => hj ((D.support_subset k).1
        ⟨h, Set.disjoint_left.1 (D.disjoint_punctures _) (hP j).1⟩)
      simp [image_eq_zero_of_notMem_tsupport hnt]
    set J : Finset (Fin M.count) := Finset.univ.filter fun j => P j ∈ (D.chart k).source
    set z : Fin M.count → ℂ := fun j => (D.chart k).toFun (P j)
    have hz : InjOn z J := fun a ha b hb hab => by
      by_contra hne
      have he : P a = P b := by
        rw [← (D.chart k).left_inv' (Finset.mem_filter.1 ha).2,
          ← (D.chart k).left_inv' (Finset.mem_filter.1 hb).2]
        exact congrArg (D.chart k).invFun hab
      exact Set.disjoint_left.1 (M.nbhd_disjoint fun h => hne (Sum.inl_injective h))
        (hP a).2 (he ▸ (hP b).2)
    have hcard : J.card ≤ D.toBranchedCharts.mult k := by
      rw [← Finset.card_image_of_injOn hz]
      refine D.toBranchedCharts.card_le_mult (w := equivRealProdCLM.symm y) fun z' hz' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz'
      obtain ⟨hd, hr, -, -⟩ := M.sheet_mem a y hy
      rw [← D.toBranchedCharts.proj_eq_read (Finset.mem_filter.1 ha).2,
        D.toBranchedCharts.proj_point hd]
      exact equivRealProdCLM.injective (hr.trans (equivRealProdCLM.apply_symm_apply y).symm)
    set e := J.equivFin
    have hz0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun i => z (e.symm i) - D.center k)
      (v := fun i => u (.inl (e.symm i : Fin M.count)) *
        D.factor (M.sheetChart (e.symm i : Fin M.count)) k (P (e.symm i)) * D.psi k (P (e.symm i)))
      (fun a b h => e.symm.injective
        (Subtype.ext (hz (e.symm a).2 (e.symm b).2 (sub_left_injective h))))
      fun l => ?_
    · have h := congrFun hz0 (e ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩)
      simp only [Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero,
        D.factor_ne_zero (hP j).1 hj, or_false] at h
      exact mul_eq_zero.2 h
    have h := hcol ⟨k, ⟨l, l.2.trans_le hcard⟩⟩
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Σ k : M.centres, _))) fun kl _ =>
      if_neg fun he => hk (by
        have hfst : k = kl.1 := congrArg (fun n : D.Column => n.1) he
        exact hfst ▸ kl.1.2), add_zero] at h
    refine Eq.trans ?_ h
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => P j ∈ (D.chart k).source),
      Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ P j ∈ (D.chart k).source) fun a ha =>
        mul_eq_zero_of_right _ (by simp [row, coef, (Finset.mem_filter.1 ha).2, P]), add_zero]
    refine Eq.trans ?_ (Finset.sum_coe_sort J _)
    refine Fintype.sum_equiv e.symm _ _ fun i => ?_
    have hi := (Finset.mem_filter.1 (e.symm i).2).2
    simp only [row, coef, P, z] at hi ⊢
    rw [if_pos hi]
    ring
  funext a
  rcases a with j | kl
  swap
  · exact hblock kl
  by_contra h0
  have hzero : ∀ k, D.psi k (P j) = 0 := fun k => by
    by_cases hk : k ∈ M.centres
    · exact M.off ⟨k, hk⟩ j y hy
    · exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 (hsheet k hk j)).resolve_left h0)
  have := D.sum_psi _ (Set.disjoint_left.1 (D.disjoint_punctures _) (hP j).1)
  simp [hzero] at this

end BranchedSystem

end BorderedFloer.Strips.Index
