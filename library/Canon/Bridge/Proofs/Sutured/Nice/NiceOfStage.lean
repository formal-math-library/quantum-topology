/-
The nice picture of a stage whose map has bigons and squares only.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Admissible
import Canon.Bridge.Proofs.Sutured.Nice.StageCovering

/-!
# The nice picture of a stage

When the unmarked faces of the map of a polygonal stage have at most two pairs, the unmarked
regions are discs with two or four corners, and the stage is a nice picture of its diagram.

## Main results

* `Sutured.Nice.Stage.IsPolygonal.isNice`.
* `Sutured.Nice.Stage.IsPolygonal.nonempty_nicePicture`.
-/

noncomputable section

open Set Filter Metric Topology FloerAnalysis.Cells
open scoped Manifold ContDiff

namespace Sutured.Nice

/-- A map that is complex analytic is smooth over the reals. -/
theorem contMDiff_real_of_complex {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : X → Y} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := by
  intro x
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.1 (hf x)
  refine contMDiffAt_iff.2 ⟨hc, ?_⟩
  simp only [mfld_simps] at hd ⊢
  exact ((contDiffWithinAt_univ.1 hd).restrict_scalars ℝ).of_le le_top |>.contDiffWithinAt

namespace Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop} {s : Stage F Q}

/-- A region off the boundary has a corner. -/
theorem IsPolygonal.exists_corner (hs : s.IsPolygonal) {y : F.Closed} (hy : y ∈ s.fine.off)
    (hsub : closure (s.fine.regionOf y) ⊆ F.surface) :
    ∃ e, s.fine.cornerRegion e = s.fine.regionOf y := by
  set R := s.fine.regionOf y
  have hyR : y ∈ R := mem_connectedComponentIn hy
  obtain ⟨z, hzR, hz⟩ : ∃ z ∈ closure R, z ∉ R := by
    by_contra! hcon
    have hR : R = univ := IsClopen.eq_univ
      ⟨isClosed_of_closure_subset hcon, s.fine.isOpen_regionOf y⟩ ⟨y, hyR⟩
    obtain ⟨w, -, hw⟩ := s.exists_notMem_of_union false (s.fine.mem_off_iff.1 hy false)
    exact hw (hsub (by rw [hR, closure_univ]; trivial))
  by_cases hcr : z ∈ s.fine.crossings
  · obtain ⟨j, hj⟩ := s.fine.exists_corner_of_mem_frontier (p := ⟨z, hcr⟩) hzR
    exact ⟨_, hj⟩
  · obtain ⟨c, hzc⟩ : ∃ c, z ∈ s.fine.union c := by
      rcases s.fine.mem_union_of_mem_closure_regionOf hzR hz with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨i, θ, rfl⟩ := s.fine.exists_path_eq hzc
    obtain ⟨φ, hφ⟩ := hs.exists_crossing c i
    obtain ⟨e, he⟩ := CurvePair.exists_covers (θ := θ) hcr hφ true
    obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1 (he.eventually_regionOf_eq hcr)
    obtain ⟨r, hrW, hrR⟩ := mem_closure_iff.1 hzR W hWo hzW
    have hr : s.fine.regionOf r = R := (connectedComponentIn_eq hrR).symm
    rcases hW r hrW (connectedComponentIn_subset _ _ hrR) with h | h
    exacts [⟨_, h.symm.trans hr⟩, ⟨_, h.symm.trans hr⟩]

/-- Bigons and squares on the map give bigons and squares on the surface. -/
theorem IsPolygonal.isNice (hs : s.IsPolygonal)
    (hhalf : ∀ x : s.fine.Dart, ¬ s.fine.IsMarked s.marked x → s.lineMap.toMap.half x ≤ 2) :
    s.fine.IsNice s.marked := by
  classical
  intro y hy hdis
  have hyoff : y ∈ s.fine.off := hy.2
  have hcomp : connectedComponentIn
      (univ \ (Manifold3.circleSet (s.fine.curve false) ∪ Manifold3.circleSet (s.fine.curve true)))
      y = s.fine.regionOf y := by
    rw [← Set.compl_eq_univ_sdiff]; rfl
  rw [hcomp] at hdis ⊢
  have hsub : closure (s.fine.regionOf y) ⊆ F.surface := by
    by_contra h
    exact Set.disjoint_left.1 hdis (mem_connectedComponentIn hyoff) ⟨hyoff, h⟩
  obtain ⟨e, he⟩ := hs.exists_corner hyoff hsub
  have hdisc := hs.disc y hyoff hsub
  have hfour := next_pow_two_or_four s.fine.dartMap (s.fine.IsMarked s.marked)
    (s.fine.isMarked_next_iff s.marked)
    (hhalf e (by rw [CurvePair.IsMarked, not_not, he]; exact hdis))
  -- the corners are the orbit of one of them
  set nx := s.fine.dartMap.next
  have horbit : {a : s.fine.Dart | s.fine.cornerRegion a = s.fine.regionOf y} = s.fine.face e := by
    ext a
    refine ⟨fun ha => s.fine.sameCycle_of_isDisc hdisc he ha, fun ha => ?_⟩
    exact (s.fine.cornerRegion_eq_of_mem_face ha).trans he
  have hcol : ∀ a, s.fine.family (nx a) = !s.fine.family a := s.fine.dartMap.colour_next
  have hne : nx e ≠ e := fun h => by simpa [h] using hcol e
  have hcount : {a : s.fine.Dart | s.fine.cornerRegion a = s.fine.regionOf y}.ncard = 2 ∨
      {a : s.fine.Dart | s.fine.cornerRegion a = s.fine.regionOf y}.ncard = 4 := by
    rw [horbit]
    by_cases h2 : nx (nx e) = e
    · refine Or.inl ?_
      have : s.fine.face e = {e, nx e} := by
        ext a
        refine ⟨fun ha => ?_, ?_⟩
        · obtain ⟨k, -, rfl⟩ := (ha : nx.SameCycle e a).exists_pow_eq'
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih (Equiv.Perm.SameCycle.pow_right (Equiv.Perm.SameCycle.refl _ _)) with
              h | h <;> rw [h]
            exacts [Or.inr rfl, Or.inl h2]
        · rintro (rfl | rfl)
          exacts [Equiv.Perm.SameCycle.refl _ _,
            Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)]
      rw [this, ncard_pair hne.symm]
    · refine Or.inr ?_
      have h4 := hfour.resolve_left h2
      have : s.fine.face e = {e, nx e, nx (nx e), nx (nx (nx e))} := by
        ext a
        refine ⟨fun ha => ?_, ?_⟩
        · obtain ⟨k, -, rfl⟩ := (ha : nx.SameCycle e a).exists_pow_eq'
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih (Equiv.Perm.SameCycle.pow_right (Equiv.Perm.SameCycle.refl _ _)) with
              h | h | h | h <;> rw [h]
            exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
              Or.inr (Or.inr (Or.inr rfl)), Or.inl h4]
        · have h1 : nx.SameCycle e (nx e) :=
            Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
          rintro (rfl | rfl | rfl | rfl)
          exacts [Equiv.Perm.SameCycle.refl _ _, h1, Equiv.Perm.sameCycle_apply_right.2 h1,
            Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.sameCycle_apply_right.2 h1)]
      have h13 : nx e ≠ nx (nx (nx e)) := fun h => h2 (nx.injective h).symm
      have h01 := hne.symm
      have h12 : nx e ≠ nx (nx e) := fun h => hne (nx.injective h).symm
      have h23 : nx (nx e) ≠ nx (nx (nx e)) := fun h => h12 (nx.injective h)
      have h03 : e ≠ nx (nx (nx e)) := fun h => hne ((congrArg nx h).trans h4)
      rw [this, ncard_insert_of_notMem (by simp [h01, Ne.symm h2, h03]),
        ncard_insert_of_notMem (by simp [h12, h13]), ncard_pair h23]
  -- read the count in the charts of the frames
  let c : (s.fine.union false ∩ s.fine.union true : Set F.Closed) →
      OpenPartialHomeomorph (univ : Set F.Closed) ℂ :=
    fun p => FloerAnalysis.CornerChart.onUniv (s.fine.frame p).chart
  have hset : {d : (s.fine.union false ∩ s.fine.union true : Set F.Closed) × ZMod 4 |
      HeegaardFloer.cornerSet (c d.1) d.2 ⊆ s.fine.regionOf y} =
        {a : s.fine.Dart | s.fine.cornerRegion a = s.fine.regionOf y} := by
    refine Set.ext fun (a : s.fine.Dart) => ?_
    have hq : HeegaardFloer.cornerSet (c a.1) a.2 = s.fine.quarter a := by
      rw [HeegaardFloer.cornerSet, CurvePair.quarter]
      rfl
    show HeegaardFloer.cornerSet (c a.1) a.2 ⊆ _ ↔ _ = _
    rw [hq, ← s.fine.cornerPoint_mem_regionOf_iff]
    refine ⟨fun h => h (s.fine.cornerPoint_mem_quarter a), fun h r hr => ?_⟩
    rw [CurvePair.regionOf, connectedComponentIn_eq h]
    exact s.fine.quarter_subset_cornerRegion a hr
  have hmk : ∀ n : ℕ, n ≠ 0 →
      {a : s.fine.Dart | s.fine.cornerRegion a = s.fine.regionOf y}.ncard = n →
      Manifold3.IsPolygonRegion univ (Manifold3.circleSet (s.fine.curve false))
        (Manifold3.circleSet (s.fine.curve true)) n (s.fine.regionOf y) := fun n hn0 hn =>
    ⟨⟨y, hy, hcomp.symm⟩, hdisc, c, fun p => s.fine.isCrossingChart_frame p,
      (congrArg Set.encard hset).trans
        ((finite_of_ncard_ne_zero (hn ▸ hn0)).cast_ncard_eq.symm.trans
          (congrArg Nat.cast hn))⟩
  exact hcount.imp (hmk 2 two_ne_zero) (hmk 4 four_ne_zero)

/-- The circles and the completed edges of a stage are smooth. -/
theorem contMDiff_path (s : Stage F Q) (c : Bool) (i : Fin (s.diagram.size + F.num)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (s.fine.path c i) := by
  show ContMDiff _ _ _ fun θ => s.fine.curve c i (Circle.exp θ)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have hincl : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s.inclusion :=
      contMDiff_real_of_complex s.isLocalDiffeomorph.contMDiff
    cases c
    · simp only [s.fine_lower]
      exact hincl.comp ((s.diagram.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp)
    · simp only [s.fine_upper]
      exact hincl.comp ((s.diagram.upper_isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp)
  · simp only [s.fine_added]
    exact F.contMDiff_added c i

/-- A stage of bigons and squares is a nice picture of its diagram. -/
theorem IsPolygonal.nonempty_nicePicture (hs : s.IsPolygonal)
    (hhalf : ∀ x : s.fine.Dart, ¬ s.fine.IsMarked s.marked x → s.lineMap.toMap.half x ≤ 2) :
    Nonempty (s.diagram.NicePicture s.cut) := by
  set d := s.diagram.size
  set P := s.fine
  let coarse : CurvePair F.Closed d :=
    { curve := fun c i => P.curve c (Fin.castAdd F.num i)
      isCurveFamily := fun c =>
        ⟨fun i => (P.isCurveFamily c).injective _,
          fun i j hij => (P.isCurveFamily c).disjoint
            ((Fin.castAdd_injective d F.num).ne hij),
          fun i => (P.isCurveFamily c).contMDiff _,
          fun i t => (P.isCurveFamily c).velocity_ne_zero _ t⟩
      crosses := fun i j => P.crosses _ _ }
  have hold : ∀ {c q}, q ∈ coarse.union c → q ∈ s.inclusion '' s.circles c := by
    intro c q hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    cases c
    · exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, (s.fine_lower i t).symm⟩
    · exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, (s.fine_upper i t).symm⟩
  have hnew : ∀ {c q}, q ∈ s.addedUnion c → q ∉ coarse.union c := by
    intro c q hq hq'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq'
    rw [← s.range_natAdd] at hi
    refine Set.disjoint_left.1 ((P.isCurveFamily c).disjoint
      (i := Fin.castAdd F.num j) (j := Fin.natAdd d i) ?_) hj hi
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hcases : ∀ {c q}, q ∈ P.union c → q ∈ coarse.union c ∨ q ∈ s.addedUnion c := by
    intro c q hq
    rw [s.union_eq] at hq
    rcases hq with ⟨p, hp, rfl⟩ | h
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      refine Or.inl (mem_iUnion.2 ⟨i, t, ?_⟩)
      cases c
      exacts [s.fine_lower i t, s.fine_upper i t]
    · exact Or.inr h
  let R : coarse.Refinement P s.marked :=
    { index := fun _ => ⟨Fin.castAdd F.num, Fin.castAdd_injective _ _⟩
      curve_eq := fun _ _ => rfl
      pad := (List.ofFn F.pad : Multiset F.Closed)
      exists_extension := fun x hx => by
        obtain ⟨u, hu, hu'⟩ := hx.1
        obtain ⟨v, hv, hv'⟩ := hx.2
        have happ : ∀ (c : Bool) (w : Fin d → F.Closed),
            (∀ k, w k ∈ range (coarse.curve c k)) →
              SymmetricProductSpace.mk (Fin.append w F.pad) ∈
                HeegaardFloer.torus (P.circles c) := fun c w hw =>
          ⟨Fin.append w F.pad, fun k => by
            refine Fin.addCases (fun i => ?_) (fun i => ?_) k
            · rw [Fin.append_left]; exact hw i
            · rw [Fin.append_right]
              show F.pad i ∈ range (P.curve c (Fin.natAdd d i))
              rw [s.range_natAdd]; exact F.pad_mem c i, rfl⟩
        have hpts : ∀ w : Fin d → F.Closed, SymmetricProductSpace.mk w = x →
            SymmetricProductSpace.points (SymmetricProductSpace.mk (Fin.append w F.pad)) =
              SymmetricProductSpace.points x + (List.ofFn F.pad : Multiset F.Closed) := by
          intro w hw
          rw [← hw, SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk,
            List.ofFn_fin_append, ← Multiset.coe_add]
        refine ⟨_, ⟨happ false u hu, ?_⟩, hpts u hu'⟩
        rw [SymmetricProductSpace.ext ((hpts u hu').trans (hpts v hv').symm)]
        exact happ true v hv
      marked_pad := fun e he => by
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 he)
        exact s.isMarked_of_notMem (hi ▸ F.pad_notMem i) }
  refine ⟨{
    Closed := F.Closed
    inclusion := s.inclusion
    injective := s.injective
    isLocalDiffeomorph := s.isLocalDiffeomorph
    num := d + F.num
    coarse := coarse
    coarse_false := s.fine_lower
    coarse_true := s.fine_upper
    fine := P
    contMDiff_fine := fun c i => ?_
    marked := s.marked
    marked_subset_off := fun _ h => h.1
    refinement := R
    isBounded := ?_
    edgeA_subset := s.image_edgeA.le.trans (inter_subset_right.trans
      (subset_union_right.trans (s.union_eq true).ge))
    edgeB_subset := s.image_edgeB.le.trans (inter_subset_right.trans
      (subset_union_right.trans (s.union_eq false).ge))
    isNice := hs.isNice hhalf
    exists_marked := fun c q hq => s.exists_marked c hq
    marked_of_leaves := fun q hq h => ⟨q, mem_connectedComponentIn hq, hq, s.range_inclusion ▸ h⟩
    mem_outerRegions := fun p hp => ?_ }⟩
  · exact s.contMDiff_path c i
  · rw [s.closure_region]
    refine
      { isClosed := F.isClosed_region
        subset_closure_interior := F.subset_closure_interior
        frontier_added := fun q hq => ?_
        interior_old := fun q hq c hqc => ?_
        marked_of_crossing := fun e he => ?_
        exists_crossing := hs.exists_crossing }
    · obtain ⟨c, hc⟩ := mem_iUnion.1 (F.frontier_region hq)
      exact ⟨c, s.union_eq c ▸ Or.inr hc, hnew hc⟩
    · refine (hcases hqc).resolve_right fun h => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (F.disjoint_interior c i) hq hi
    · have hf := (hcases e.1.2.1).resolve_left (he false)
      have ht := (hcases e.1.2.2).resolve_left (he true)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hf
      obtain ⟨j, hj⟩ := mem_iUnion.1 ht
      exact s.isMarked_of_notMem (F.crossing_notMem i j _ ⟨hi, hj⟩)
  · by_contra hout
    refine hp.2 (s.range_inclusion ▸ (subset_image_component s.diagram s.isOpenEmbedding_inclusion
      isPreconnected_connectedComponentIn (fun z hz => ?_) (mem_connectedComponentIn hp.1) hout).2)
    have hzo := P.mem_off_iff.1 (connectedComponentIn_subset P.off _ hz)
    rintro (h | h)
    exacts [hzo false (s.union_eq false ▸ Or.inl ⟨z, h, rfl⟩),
      hzo true (s.union_eq true ▸ Or.inl ⟨z, h, rfl⟩)]

end Stage

end Sutured.Nice
