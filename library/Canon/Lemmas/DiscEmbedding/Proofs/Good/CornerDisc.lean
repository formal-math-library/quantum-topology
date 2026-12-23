/-
Discs on the circles of corners.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyChildren
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Gathered
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Positive
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.General
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.Immersed

/-!
# A disc on the circle of a corner

Let `X` be closed, hold the discs and the filled corners and be nothing else near a gathered
circle.  Off the interval of the corner the middle surface of the circle lies in `X`, and there
and elsewhere the cone round the positive ray is free.  So when the small push of the circle is
null-homotopic in `W \ X` and the middle surface has meridian discs there, the circle bounds a
plumbed disc with collar turned at most once and open disc in `W \ X`.  The same holds off a
closed set negligible in `W \ X` which misses the line of the circle, as the small pushes stay
null-homotopic there.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_cornerDisc`: the disc.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_cornerDisc_diff`: the disc off a negligible set.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] [SecondCountableTopology M] {ι : Type*} [Finite ι]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {η : ℝ}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [SecondCountableTopology M] [Finite ι] in
/-- A gathered circle stays thinly in an open set holding its line. -/
theorem exists_gatheredCircle_mem_of_line (htube : IsTube J circlePeriods (P.circle η pq))
    {U : Set M} (hU : IsOpen U) (hline : ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∈ U) :
    ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| ≤ r → ‖w‖ ≤ r → P.gatheredCircle η pq (z, w) ∈ U := by
  have hA := P.isTube_gatheredCircle htube
  have hc : Continuous fun u : (ℝ × ℂ) × ℝ =>
      P.gatheredCircle η pq ((u.2 : ℂ) + (u.1.1 : ℂ) * Complex.I, u.1.2) :=
    hA.contMDiff.continuous.comp (by fun_prop)
  have key : ∀ᶠ q : ℝ × ℂ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
      P.gatheredCircle η pq ((s : ℂ) + (q.1 : ℂ) * Complex.I, q.2) ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      hc.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hline s))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 key
  refine ⟨r / 2, half_pos hr, fun z w hz hw => ?_⟩
  have := hball (z.im, w) (mem_ball_zero_iff.2 (max_lt
    (by rw [Real.norm_eq_abs]; linarith) (by linarith)))
    _ ⟨Int.fract_nonneg z.re, (Int.fract_lt_one _).le⟩
  convert this using 1
  refine (hA.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨-⌊z.re⌋, ?_⟩⟩
  refine Complex.ext ?_ ?_ <;> simp [← Int.self_sub_floor]

/-- **A disc on the circle of a corner.**  The collar is turned at most once. -/
theorem exists_cornerDisc (hdim : finrank ℝ EM = 4) (hC : C.PreservesOrientation ν o)
    (h : pq ∈ C.pairs) (hη : 0 < η) (hηt : η ≤ P.scale)
    (htube : IsTube J circlePeriods (P.circle η pq)) {W X Y : Set M} (hW : IsOpen W)
    (hWi : W ⊆ J.interior M) (hX : IsClosed X) (hXS : C.support ∪ P.fins ⊆ X)
    (hXY : X ⊆ C.support ∪ P.fins ∪ Y) (hY : IsClosed Y)
    (hline : ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∈ W \ Y)
    (hnull : ∃ᶠ r : ℝ in 𝓝[>] 0, IsNullIn (W \ X) (P.gatheredCircle η pq) 0 1 (r : ℂ))
    (hmer : ∃ᶠ t : ℝ in 𝓝[>] 0,
      HasMeridianDiscs J (W \ X) (P.gatheredCircle η pq) ⟨1 / 2, t⟩) :
    ∃ (D : PlumbedDiscs J M Unit) (j : ℤ), (j = 0 ∨ j = 1 ∨ j = -1) ∧
      D.PreservesOrientation ν o ∧ D.AttachedTo X ∧
      D.HasCollar () (turnCircle j (P.gatheredCircle η pq)) ∧
      ∀ x : ℂ, ‖x‖ < 1 → D.toFun () (x, 0) ∈ W \ X := by
  set A := P.gatheredCircle η pq with hAdef
  have hA : IsTube J circlePeriods A := P.isTube_gatheredCircle htube
  obtain ⟨r₁, hr₁, hcone⟩ := P.exists_gatheredCircle_notMem h hη hηt htube
  obtain ⟨r₂, hr₂, hmid⟩ := P.exists_gatheredCircle_mem h hη hηt
  obtain ⟨r₃, hr₃, hnear⟩ := P.exists_gatheredCircle_mem_of_line htube (hW.sdiff hY) hline
  obtain ⟨r₀, hnull₀, hr₀, hr₀'⟩ := (hnull.and_eventually
    (Ioo_mem_nhdsGT (lt_min hr₁ (lt_min hr₂ hr₃)))).exists
  obtain ⟨h1, h2, h3⟩ : r₀ < r₁ ∧ r₀ < r₂ ∧ r₀ < r₃ := by
    simpa [lt_min_iff] using hr₀'
  obtain ⟨t, hmer₀, ht⟩ := (hmer.and_eventually (Ioo_mem_nhdsGT hr₀)).exists
  obtain ⟨j, g, hj, hloc, hcol, hopen⟩ := exists_immersedDisc_turned hdim hA
    (O := W \ X) (hW.sdiff hX) (fun y hy => hWi hy.1) hr₀ (κ := 3 / 32) (by norm_num)
    (fun z w hz hw hw' hn => by
      obtain ⟨hzW, hzY⟩ := hnear z w (by linarith) (by linarith)
      exact ⟨hzW, fun hm => (hXY hm).elim (hcone z w (by linarith) hw (by linarith) hn) hzY⟩)
    (fun z hre hz hm => hm.2 (hXS (Or.inl (hmid z (by linarith) (by
      rw [Int.fract_eq_self.2 ⟨by linarith [hre.1], by linarith [hre.2]⟩]
      linarith [hre.2])))))
    hnull₀ (z₁ := ⟨1 / 2, t⟩) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ ht hmer₀
  have hlineX : ∀ s : ℝ, A ((s : ℂ), 0) ∈ X := fun s => hXS (by
    rw [hAdef, gatheredCircle_line]
    exact P.loop_line_mem h _)
  have hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (A ∘ collarSwap) 0 := by
    refine (P.preservesAt_circle hC h hη hηt).congr_of_eventuallyEq ?_
    filter_upwards [((Complex.continuous_re.comp (continuous_fst.comp
      collarSwap.continuous)).abs.continuousAt (x := (0 : ℂ × ℂ))).eventually_lt_const
        (show |(collarSwap (0 : ℂ × ℂ)).1.re| < 1 / 16 by simp)] with p hp
    exact (P.gatheredCircle_eq_circle η (n := 0) (p := collarSwap p) (by simpa using hp.le)).symm
  obtain ⟨D, hDor, hDX, hDc, hDO⟩ := exists_plumbedDisc_turned hdim hA hpos (hW.sdiff hX)
    disjoint_sdiff_left hlineX hloc hcol hopen
  exact ⟨D, j, hj, hDor, hDX, hDc, hDO⟩

/-- **A disc on the circle of a corner off a negligible set.**  The small pushes die also off a
set negligible in `W \ X` which misses the line of the circle. -/
theorem exists_cornerDisc_diff (hdim : finrank ℝ EM = 4) (hC : C.PreservesOrientation ν o)
    (h : pq ∈ C.pairs) (hη : 0 < η) (hηt : η ≤ P.scale)
    (htube : IsTube J circlePeriods (P.circle η pq)) {W X Y E : Set M} (hW : IsOpen W)
    (hWi : W ⊆ J.interior M) (hX : IsClosed X) (hXS : C.support ∪ P.fins ⊆ X)
    (hXY : X ⊆ C.support ∪ P.fins ∪ Y) (hY : IsClosed Y)
    (hline : ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∈ W \ Y)
    (hnull : ∃ᶠ r : ℝ in 𝓝[>] 0, IsNullIn (W \ X) (P.gatheredCircle η pq) 0 1 (r : ℂ))
    (hE : IsClosed E) (hneg : IsNegligible (W \ X) E)
    (hlineE : ∀ s : ℝ, P.gatheredCircle η pq ((s : ℂ), 0) ∉ E)
    (hmer : ∃ᶠ t : ℝ in 𝓝[>] 0,
      HasMeridianDiscs J (W \ (X ∪ E)) (P.gatheredCircle η pq) ⟨1 / 2, t⟩) :
    ∃ (D : PlumbedDiscs J M Unit) (j : ℤ), (j = 0 ∨ j = 1 ∨ j = -1) ∧
      D.PreservesOrientation ν o ∧ D.AttachedTo (X ∪ E) ∧
      D.HasCollar () (turnCircle j (P.gatheredCircle η pq)) ∧
      ∀ x : ℂ, ‖x‖ < 1 → D.toFun () (x, 0) ∈ W \ (X ∪ E) := by
  obtain ⟨r, hr, hnear⟩ := P.exists_gatheredCircle_mem_of_line htube hE.isOpen_compl hlineE
  refine P.exists_cornerDisc hdim hC h hη hηt htube hW hWi (hX.union hE)
    (hXS.trans subset_union_left)
    (show X ∪ E ⊆ C.support ∪ P.fins ∪ (Y ∪ E) from union_subset
      (hXY.trans (union_subset_union_right _ subset_union_left))
      (subset_union_right.trans subset_union_right))
    (hY.union hE) (fun s => ⟨(hline s).1, fun hm => hm.elim (hline s).2 (hlineE s)⟩) ?_ hmer
  refine (hnull.and_eventually (Ioo_mem_nhdsGT hr)).mono fun s hs => ?_
  obtain ⟨hs, hs0, hs1⟩ := hs
  exact (hs.of_isNegligible hneg fun u => hnear _ _ (by simp [hr.le]) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact hs1.le)).mono Set.sdiff_sdiff.subset

end DiscEmbedding.PlumbedDiscs.CornerPlan
