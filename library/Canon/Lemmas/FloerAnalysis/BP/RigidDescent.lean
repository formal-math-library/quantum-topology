/-
Rigidity of a free stabilisation descends to the smaller diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.BP.Rigid
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts

/-!
# Rigidity descends from free stabilisations

A periodic domain of a diagram, less its value at the stabilised point times the disc of the new
lower circle, is a periodic domain of the free stabilisation.  It has the same total at the
further points, so rigidity of the stabilisation gives that of the diagram.

## Main results

* `FloerAnalysis.BP.IsRigid.of_stabilised`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The sum of two split functions is split. -/
theorem isSplit_add {X : Type*} [TopologicalSpace X] {A B : Set X} {φ ψ : X → ℤ}
    (h : IsSplit A B φ) (h' : IsSplit A B ψ) : IsSplit A B (φ + ψ) := fun q => by
  obtain ⟨U, hU, hqU, f, g, hf, hg, hfg⟩ := h q
  obtain ⟨V, hV, hqV, f', g', hf', hg', hfg'⟩ := h' q
  refine ⟨U ∩ V, hU.inter hV, ⟨hqU, hqV⟩, f + f', g + g',
    (hf.mono (sdiff_subset_sdiff_left inter_subset_left)).add
      (hf'.mono (sdiff_subset_sdiff_left inter_subset_right)),
    (hg.mono (sdiff_subset_sdiff_left inter_subset_left)).add
      (hg'.mono (sdiff_subset_sdiff_left inter_subset_right)), fun x hx => ?_⟩
  simp only [Pi.add_apply, hfg x ⟨hx.1.1, hx.2⟩, hfg' x ⟨hx.1.2, hx.2⟩]
  ring

variable {D : PointedDiagram} {z : Finset D.Surface} {p : D.Surface} {ψ : ℂ → D.Surface}
  {O : Set ℂ}

/-- **Rigidity descends.**  A diagram with a rigid free stabilisation is rigid. -/
theorem IsRigid.of_stabilised (h : IsFreeDisc D (z : Set D.Surface) p ψ O) (hp : p ∈ z)
    {z' : Finset D.Surface} (hz' : (z' : Set D.Surface) = newPoints ψ (z : Set D.Surface) p)
    (hR : IsRigid h.stabilised z') : IsRigid D z := by
  classical
  set A : Set D.Surface := Manifold3.circleSet D.lower
  set B : Set D.Surface := Manifold3.circleSet D.upper
  set E : Set D.Surface := ψ '' ball (-(1 / 2)) 1 with hE
  have hball : ball (-(1 / 2) : ℂ) 1 ⊆ closedBall (0 : ℂ) 2 :=
    ball_subset_closedBall.trans (ball_half_subset (by simp)).2.2
  have hdisc : ψ '' closedBall (0 : ℂ) 2 ⊆ (A ∪ B)ᶜ := fun x hx hx' =>
    disjoint_left.1 h.avoids hx (Or.inl (Or.inl hx'))
  have hEo : IsOpen E := h.isDisc.isOpen_image isOpen_ball (hball.trans h.subset)
  have hmem : ∀ u ∈ closedBall (0 : ℂ) 2, ψ u ∈ E ↔ u ∈ ball (-(1 / 2) : ℂ) 1 := fun u hu =>
    ⟨fun ⟨v, hv, he⟩ => h.isDisc.injOn (h.subset (hball hv)) (h.subset hu) he ▸ hv,
      mem_image_of_mem ψ⟩
  have h0 : ψ 0 ∈ E := (hmem 0 (by simp)).2 (by norm_num [mem_ball, dist_eq_norm])
  have hm1 : ψ (-1) ∈ E := (hmem (-1) (by simp)).2 (by norm_num [mem_ball, dist_eq_norm])
  have h1 : ψ 1 ∉ E := fun hh => by
    have := (hmem 1 (by simp)).1 hh
    norm_num [mem_ball, dist_eq_norm] at this
  have hold : ∀ x ∈ range D.w ∪ ((z : Set D.Surface) \ {p}), x ∉ E := by
    rintro x hx ⟨u, hu, rfl⟩
    exact h.notMem (hball hu) (hx.imp Or.inr id)
  -- the adjusted domain of the stabilisation
  have key : ∀ P : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ A B (range D.w) P →
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet h.stabilised.lower)
        (Manifold3.circleSet h.stabilised.upper) (range h.stabilised.w)
        (P + (-P p) • E.indicator 1) ∧
      ∀ u ∈ closedBall (0 : ℂ) 2, P (ψ u) = P p := by
    intro P hP
    have hloc : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    have hPd : ∀ u ∈ closedBall (0 : ℂ) 2, P (ψ u) = P p := fun u hu => by
      refine hP.1 p ⟨mem_univ p, hdisc ⟨0, by simp, h.centre⟩⟩ _ ?_
      rw [← compl_eq_univ_sdiff]
      refine ((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
        (h.isDisc.contMDiffOn.continuousOn.mono h.subset)).subset_connectedComponentIn
        ⟨0, by simp, h.centre⟩ hdisc (mem_image_of_mem ψ hu)
    refine ⟨isPeriodicDomain_of_isSplit (isSplit_add ?_ ?_) ?_, hPd⟩
    · refine fun q => ?_
      obtain ⟨U, hU, hqU, f, g, hf, hg, hfg⟩ := isSplit_of_isPeriodicDomain
        (isClosed_iUnion_of_finite fun i =>
          (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed)
        (isClosed_iUnion_of_finite fun i =>
          (isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous).isClosed)
        (fun p hp => D.exists_isCrossingChart hp) hP q
      have hA' : A ⊆ Manifold3.circleSet h.stabilised.lower :=
        iUnion_subset fun i x hx => mem_iUnion.2 ⟨i.succ, by simpa using hx⟩
      have hB' : B ⊆ Manifold3.circleSet h.stabilised.upper :=
        iUnion_subset fun i x hx => mem_iUnion.2 ⟨i.succ, by simpa using hx⟩
      exact ⟨U, hU, hqU, f, g, hf.mono (sdiff_subset_sdiff_right hA'),
        hg.mono (sdiff_subset_sdiff_right hB'),
        fun x hx => hfg x ⟨hx.1, fun hx' => hx.2 (union_subset_union hA' hB' hx')⟩⟩
    · refine fun q => ⟨univ, isOpen_univ, mem_univ q, (-P p) • E.indicator 1, 0, ?_,
        continuousOn_const, fun x _ => by simp⟩
      intro x hx
      have hK : IsClosed (ψ '' closedBall (-(1 / 2) : ℂ) 1) :=
        ((isCompact_closedBall _ 1).image_of_continuousOn (h.isDisc.contMDiffOn.continuousOn.mono
          ((ball_half_subset (by simp)).2.2.trans h.subset))).isClosed
      refine (continuousWithinAt_const (b := ((-P p) • E.indicator (1 : D.Surface → ℤ)) x))
        |>.congr_of_eventuallyEq (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_) rfl
      by_cases hxE : x ∈ E
      · filter_upwards [hEo.mem_nhds hxE] with y hy
        simp [hy, hxE]
      · have hxK : x ∉ ψ '' closedBall (-(1 / 2) : ℂ) 1 := by
          rintro ⟨u, hu, rfl⟩
          rw [← ball_union_sphere] at hu
          refine hu.elim (fun hu => hxE ⟨u, hu, rfl⟩) fun hu => hx.2 ?_
          refine mem_iUnion.2 ⟨0, ?_⟩
          rw [show h.stabilised.lower 0 = discCircle ψ (-(1 / 2)) from rfl, range_discCircle]
          exact mem_image_of_mem ψ hu
        filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
        have hyE : y ∉ E := fun hh => hy (image_mono ball_subset_closedBall hh)
        simp [hyE, hxE]
    · intro y hy
      rw [h.range_w] at hy
      rcases hy with rfl | hy
      · simp [hPd 0 (by simp), h0]
      · simp [hP.2.1 y hy, hold y (Or.inl hy)]
  have hd : ψ 1 ≠ ψ (-1) := fun he => by
    have := h.isDisc.injOn (h.subset (by simp)) (h.subset (by simp)) he
    norm_num at this
  have hne : ∀ u ∈ closedBall (0 : ℂ) 2, ψ u ∉ (z : Set D.Surface) \ {p} := fun u hu hx =>
    h.notMem hu (Or.inr hx)
  have hz'' : z' = insert (ψ 1) (insert (ψ (-1)) (z.erase p)) := by
    apply Finset.coe_injective
    simp [hz', newPoints, insert_union]
  refine ⟨fun P hP => ?_, fun P hP hz y hy => ?_⟩
  · obtain ⟨hP', hPd⟩ := key P hP
    have := hR.vanishes _ hP'
    have hn1 : ψ 1 ∉ insert (ψ (-1)) (z.erase p) := by
      simp only [Finset.mem_insert, hd, Finset.mem_erase, false_or, not_and]
      exact fun hx hx' => hne 1 (by simp) ⟨hx', hx⟩
    have hn2 : ψ (-1) ∉ z.erase p := by
      simp only [Finset.mem_erase, not_and]
      exact fun hx hx' => hne (-1) (by simp) ⟨hx', hx⟩
    rw [hz'', Finset.sum_insert hn1, Finset.sum_insert hn2] at this
    simp only [Pi.add_apply, Pi.smul_apply, h1, not_false_eq_true, indicator_of_notMem,
      hm1, indicator_of_mem, Pi.one_apply, hPd 1 (by simp), hPd (-1) (by simp),
      smul_eq_mul, mul_one, add_neg_cancel, zero_add] at this
    rw [← Finset.add_sum_erase z P hp]
    simp only [mul_zero, add_zero] at this
    refine (congrArg (P p + ·) (Finset.sum_congr rfl fun x hx => ?_)).trans this
    simp [hold x (Or.inr (by simpa [and_comm] using hx))]
  · obtain ⟨hP', hPd⟩ := key P hP
    have hp0 : P p = 0 := hz p hp
    simp only [hp0, neg_zero, zero_smul, add_zero] at hP'
    by_cases hyd : y ∈ ψ '' closedBall (0 : ℂ) 2
    · obtain ⟨u, hu, rfl⟩ := hyd
      rw [hPd u hu, hp0]
    refine hR.eq_zero P hP' (fun x hx => ?_) y ?_
    · rw [hz''] at hx
      simp only [Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨-, hx⟩
      exacts [(hPd 1 (by simp)).trans hp0, (hPd (-1) (by simp)).trans hp0, hz x hx]
    · rintro (hy' | hy') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hy' <;>
        induction i using Fin.cases with
        | zero =>
          refine hyd ?_
          obtain ⟨u, hu, rfl⟩ := (range_discCircle ψ _).subset hi
          exact mem_image_of_mem ψ ((ball_half_subset (by simp)).2.1 hu)
        | succ i => first
          | exact hy (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
          | exact hy (Or.inr (mem_iUnion.2 ⟨i, hi⟩))

end FloerAnalysis.BP

end
