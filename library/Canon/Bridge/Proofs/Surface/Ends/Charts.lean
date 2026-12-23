/-
End charts of a surface whose loops lie in a compact set.
-/
import Canon.Bridge.Proofs.Surface.Ends.Sides
import Canon.Lemmas.Skein.FiniteGeneration.EndPiece
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveExhaustion

/-!
# End charts of a surface whose loops lie in a compact set

Let a connected oriented surface have a compact set such that maps constant on it kill all loops.
The circles of a regular level around a compact connected set containing it cut off sides on
which no loop is seen.  Each side is compact or an end (`Canon.SideBand.isCompact_or_exists_end`),
the sides are disjoint, and with the piece above the level they fill the surface.  So the
coordinates of the ends are end charts.

## Main results

* `Canon.exists_isEndCharts_of_killsLoops`: the end charts, which are local diffeomorphisms.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A map of the punctured plane which is injective and a local diffeomorphism gives an open
partial homeomorphism. -/
theorem exists_openPartialHomeomorph_puncturedPlane {q : ℂ → M}
    (hd : ∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ q z) (hi : InjOn q {0}ᶜ) :
    ∃ φ : OpenPartialHomeomorph ℂ M, ⇑φ = q ∧ φ.source = {0}ᶜ := by
  have ho : IsOpenMap (({0}ᶜ : Set ℂ).domRestrict q) := by
    intro V hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨z, hz⟩, hzV, rfl⟩
    obtain ⟨Φ, hzΦ, hΦ⟩ := hd z hz
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have hopen : IsOpen (Φ '' (Φ.source ∩ (W ∩ {0}ᶜ))) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_source_inter (hW.inter isOpen_compl_singleton)
    refine mem_of_superset (hopen.mem_nhds ⟨z, ⟨hzΦ, hzV, hz⟩, (hΦ hzΦ).symm⟩) ?_
    rintro _ ⟨w, ⟨hwΦ, hwW, hw0⟩, rfl⟩
    exact ⟨⟨w, hw0⟩, hwW, hΦ hwΦ⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv
    (fun z hz => ((hd z hz).contMDiffAt.continuousAt).continuousWithinAt) ho
    isOpen_compl_singleton, rfl, rfl⟩

variable [T2Space M] [IsManifold (𝓡 2) ∞ M] [SecondCountableTopology M] [ConnectedSpace M]

/-- **End charts.**  A connected oriented surface without boundary with a compact set `K` such
that maps which are constant on `K` kill all loops has finitely many ends, with smooth end
charts. -/
theorem exists_isEndCharts_of_killsLoops (o : ManifoldOrientation (𝓡 2) M) {K : Set M}
    (hK : IsCompact K)
    (hkill : ∀ {Y : Type} [TopologicalSpace Y] (f : C(M, Y)) (y : Y), (∀ x ∈ K, f x = y) →
      ∀ (x : M) (q : Path x x), (q.map f.continuous).Homotopic (Path.refl (f x))) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → OpenPartialHomeomorph ℂ M),
      _root_.Surface.IsEndCharts e ∧
        ∀ j, ∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e j) z := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨L, hL, hLc, hKL, -⟩ := exists_isCompact_isConnected_superset isOpen_univ
    isConnected_univ hK (subset_univ K)
  obtain ⟨L', hL', hLL', -⟩ := exists_compact_between hL isOpen_univ (subset_univ L)
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 2) hL.isClosed hLL'
  obtain ⟨t, ht, hreg⟩ := exists_regularValue f.contMDiff
  have hpos : ∀ y, t ≤ f y → y ∈ L' := fun y hy => by_contra fun hyL =>
    (ht.1.trans_le hy).ne' (hf0 y hyL)
  have hcrit : ∀ y, f y = t → ¬IsCriticalPoint (𝓡 2) f y := fun y hy =>
    let ⟨_, hyw, hne⟩ := hreg y hy
    not_isCriticalPoint_of_fderiv_chart hyw hne
  have hlev : IsCompact (f ⁻¹' {t}) := hL'.of_isClosed_subset
    (isClosed_singleton.preimage f.contMDiff.continuous) fun y hy => hpos y (le_of_eq (Eq.symm hy))
  obtain ⟨n, γ, hdisj, hlevel⟩ := exists_levelCurves o f.contMDiff hlev hcrit
  have hγlev : ∀ i, ∀ y ∈ (γ i).range, f y = t := fun i y hy =>
    hlevel.symm.subset (mem_iUnion.2 ⟨i, hy⟩)
  set P : Set M := {y | t < f y}
  have hP : IsOpen P := isOpen_lt continuous_const f.contMDiff.continuous
  have hLP : L ⊆ P := fun y hy => show t < f y by rw [hf1.self_of_nhdsSet y hy]; exact ht.2
  obtain ⟨k, hk⟩ := hLc.nonempty
  set D := connectedComponentIn P k
  have hLD : L ⊆ D := hLc.isPreconnected.subset_connectedComponentIn hk hLP
  have hDP : D ⊆ P := connectedComponentIn_subset _ _
  have hclD' : closure D ⊆ {y | t ≤ f y} := closure_minimal (fun w hw => show t ≤ f w from le_of_lt (hDP hw))
    (isClosed_le continuous_const f.contMDiff.continuous)
  have hclDc : IsCompact (closure D) :=
    hL'.of_isClosed_subset isClosed_closure fun y hy => hpos y (hclD' hy)
  have hγP : ∀ i, Disjoint (γ i).range P := fun i => disjoint_left.2 fun y hy hyP =>
    (show t < f y from hyP).ne' (hγlev i y hy)
  -- disjoint neighbourhoods of the circles, off the compact connected set
  have hsep : ∀ i j, i ≠ j → SeparatedNhds (γ i).range (γ j).range := fun i j hij =>
    SeparatedNhds.of_isCompact_isCompact (γ i).isCompact_range (γ j).isCompact_range (hdisj hij)
  choose A B hA hB hγA hγB hAB using hsep
  let U : Fin n → Set M := fun i =>
    (⋂ (j) (h : i ≠ j), A i j h ∩ B j i h.symm) \ (L ∪ ⋃ (j) (_ : j ≠ i), (γ j).range)
  have hUo : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h =>
      (hA i j h).inter (hB j i h.symm)).sdiff
      (hL.isClosed.union (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        (γ j).isCompact_range.isClosed))
  have hγU : ∀ i, (γ i).range ⊆ U i := fun i y hy => by
    refine ⟨mem_iInter₂.2 fun j h => ⟨hγA i j h hy, hγB j i h.symm hy⟩, ?_⟩
    rintro (hyL | hyj)
    · exact disjoint_left.1 (hγP i) hy (hLP hyL)
    · obtain ⟨j, hji, hyj⟩ := mem_iUnion₂.1 hyj
      exact disjoint_left.1 (hdisj hji) hyj hy
  have hUU : ∀ i j, i ≠ j → Disjoint (U i) (U j) := fun i j hij => disjoint_left.2 fun y hi hj =>
    disjoint_left.1 (hAB i j hij) (mem_iInter₂.1 hi.1 j hij).1 (mem_iInter₂.1 hj.1 i hij.symm).2
  have hUγ : ∀ i j, j ≠ i → Disjoint (U i) (γ j).range := fun i j hji =>
    disjoint_left.2 fun y hy hyj => hy.2 (.inr (mem_iUnion₂.2 ⟨j, hji, hyj⟩))
  have hUL : ∀ i, Disjoint (U i) L := fun i => disjoint_left.2 fun y hy hyL => hy.2 (.inl hyL)
  choose c z hz hcU hcore hlow hQL hside hpiece using fun i =>
    (γ i).exists_sideBand o (fun g hg => hkill g 1 fun x hx => hg x (hKL hx)) hLc.isPreconnected
      (hUo i) (hγU i) (hUL i)
  set Q : Fin n → Set M := fun i => connectedComponentIn (γ i).rangeᶜ (z i)
  have hQo : ∀ i, IsOpen (Q i) := fun i =>
    (γ i).isCompact_range.isClosed.isOpen_compl.connectedComponentIn
  have hQsub : ∀ i, Q i ⊆ (γ i).rangeᶜ := fun i => connectedComponentIn_subset _ _
  have hband : ∀ i, IsAnnularBand (𝓡 2) (c i).band := fun i => (c i).isAnnularBand_band
  have hγe : ∀ i, (γ i).range ⊆ range (c i).band := fun i => by
    rw [IsAnnularBand.range_core (hcore i)]
    exact image_subset_range _ _
  have hγc : ∀ i, IsPreconnected (γ i).range := fun i => by
    rw [IsAnnularBand.range_core (hcore i)]
    exact ((hband i).isConnected_image_prod isConnected_singleton).isPreconnected
  -- a connected set off a circle which meets its side lies in the side
  have habsorb : ∀ (i : Fin n) (S : Set M), IsPreconnected S → Disjoint S (γ i).range →
      (S ∩ Q i).Nonempty → S ⊆ Q i := fun i S hS hd ⟨y, hyS, hyQ⟩ => by
    show S ⊆ connectedComponentIn (γ i).rangeᶜ (z i)
    rw [connectedComponentIn_eq hyQ]
    exact hS.subset_connectedComponentIn hyS fun w hw => disjoint_left.1 hd hw
  have hDQ : ∀ i, Disjoint D (Q i) := fun i => disjoint_left.2 fun y hyD hyQ =>
    disjoint_left.1 (hQL i) (habsorb i D isPreconnected_connectedComponentIn
      ((hγP i).symm.mono_left hDP) ⟨y, hyD, hyQ⟩ (hLD hk)) hk
  have hclQ : ∀ i, Disjoint (closure D) (Q i) := fun i => (hDQ i).closure_left (hQo i)
  set I := {i : Fin n | ((γ i).range ∩ closure D).Nonempty}
  have hγQ : ∀ i j, j ∈ I → i ≠ j → Disjoint (γ j).range (Q i) := fun i j hj hij => by
    by_contra hne
    obtain ⟨p, hp, hpD⟩ := hj
    exact disjoint_left.1 (hclQ i) hpD
      (habsorb i _ (hγc j) (hdisj hij.symm) (not_disjoint_iff_nonempty_inter.1 hne) hp)
  have hQQ : ∀ i j, i ∈ I → j ∈ I → i ≠ j → Disjoint (Q i) (Q j) := fun i j hi hj hij => by
    by_contra hne
    have hsub : Q i ⊆ Q j := habsorb j (Q i) isPreconnected_connectedComponentIn
      (hγQ i j hj hij).symm (not_disjoint_iff_nonempty_inter.1 hne)
    have hclj : IsClosed (Q j ∪ (γ j).range) := (γ j).isClosed_connectedComponentIn_union (z j)
    have hi' := hi
    obtain ⟨p, hp, -⟩ := hi
    have hp' : p ∈ closure (Q i) := closure_mono (hlow i)
      ((hband i).range_core_subset_closure (hcore i) (by simp) hp)
    rcases closure_minimal (hsub.trans subset_union_left) hclj hp' with h | h
    · exact disjoint_left.1 (hγQ j i hi' hij.symm) hp h
    · exact disjoint_left.1 (hdisj hij) hp h
  have hbQ : ∀ i j, i ∈ I → j ∈ I → i ≠ j → Disjoint (range (c i).band) (Q j) := fun i j hi _ hij => by
    by_contra hne
    obtain ⟨p, hp, hpD⟩ := hi
    have hsub := habsorb j (range (c i).band)
      (isPreconnected_range (hband i).contMDiff.continuous)
      ((hUγ i j hij.symm).mono_left (hcU i)) (not_disjoint_iff_nonempty_inter.1 hne)
    exact disjoint_left.1 (hclQ j) hpD (hsub (hγe i hp))
  have hpieces : ∀ i j, i ∈ I → j ∈ I → i ≠ j →
      Disjoint ((c i).piece : Set M) ((c j).piece : Set M) := fun i j hi hj hij =>
    (((hQQ i j hi hj hij).union_right ((hbQ j i hj hi hij.symm).symm)).union_left
      ((hbQ i j hi hj hij).union_right ((hUU i j hij).mono (hcU i) (hcU j)))).mono
      (hpiece i) (hpiece j)
  -- the sides and the piece above the level fill the surface
  set W := D ∪ ⋃ i ∈ I, (Q i ∪ (γ i).range)
  have hbandW : ∀ i ∈ I, range (c i).band ⊆ W := by
    intro i hi
    have hQW : Q i ∪ (γ i).range ⊆ W :=
      (subset_biUnion_of_mem (u := fun j => Q j ∪ (γ j).range) hi).trans subset_union_right
    obtain ⟨p, hp, hpD⟩ := hi
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 hpD _ (hband i).isLocalDiffeomorph.isOpen_range
      (hγe i hp)
    set S := (c i).band '' (univ ×ˢ Ioi 0)
    have hyS : y ∈ S := by
      rcases IsAnnularBand.range_subset_sides (hcore i) hy with (h | h) | h
      · exact h
      · exact absurd (hDP hyD) (disjoint_left.1 (hγP i) h)
      · exact absurd (hlow i h) (disjoint_left.1 (hDQ i) hyD)
    have hSt : ∀ w ∈ S, f w ≠ t := fun w hw hwt => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hlevel.subset hwt)
      rcases eq_or_ne j i with rfl | hji
      · exact (hband j).image_prod_subset_compl (hcore j) self_notMem_Ioi hw hj
      · exact disjoint_left.1 (hUγ i j hji) (hcU i (image_subset_range _ _ hw)) hj
    have hS : IsPreconnected S :=
      ((hband i).isConnected_image_prod isConnected_Ioi).isPreconnected
    have hSP : S ⊆ P := fun w hw => show t < f w by
      refine lt_of_not_ge fun hwt => ?_
      obtain ⟨v, hv, hvt⟩ := hS.intermediate_value₂ hw hyS f.contMDiff.continuous.continuousOn
        continuousOn_const hwt (le_of_lt (hDP hyD))
      exact hSt v hv hvt
    have hSD : S ⊆ D := by
      show S ⊆ connectedComponentIn P k
      rw [connectedComponentIn_eq hyD]
      exact hS.subset_connectedComponentIn hyS hSP
    exact (IsAnnularBand.range_subset_sides (hcore i)).trans (union_subset (union_subset
      (hSD.trans subset_union_left) (subset_union_right.trans hQW))
      ((hlow i).trans (subset_union_left.trans hQW)))
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    rcases hy with hy | hy
    · exact mem_of_superset (hP.connectedComponentIn.mem_nhds hy) subset_union_left
    obtain ⟨i, hi, hy | hy⟩ := mem_iUnion₂.1 hy
    · exact mem_of_superset ((hQo i).mem_nhds hy) fun w hw =>
        .inr (mem_iUnion₂.2 ⟨i, hi, .inl hw⟩)
    · exact mem_of_superset ((hband i).isLocalDiffeomorph.isOpen_range.mem_nhds (hγe i hy))
        (hbandW i hi)
  have hclD : closure D ⊆ W := fun y hy => by
    rcases lt_or_eq_of_le (show t ≤ f y from hclD' hy) with hlt | heq
    · refine .inl ?_
      obtain ⟨w, hwy, hwD⟩ := mem_closure_iff.1 hy _ hP.connectedComponentIn
        (mem_connectedComponentIn (F := P) hlt)
      show y ∈ connectedComponentIn P k
      rw [connectedComponentIn_eq hwD, ← connectedComponentIn_eq hwy]
      exact mem_connectedComponentIn hlt
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hlevel.subset heq.symm)
      exact .inr (mem_iUnion₂.2 ⟨i, ⟨y, hi, hy⟩, .inr hi⟩)
  have hWeq : W = closure D ∪ ⋃ i ∈ I, (Q i ∪ (γ i).range) :=
    Subset.antisymm (union_subset_union_left _ subset_closure)
      (union_subset hclD subset_union_right)
  have hWuniv : W = univ := by
    refine IsClopen.eq_univ ⟨?_, hWo⟩ ⟨k, .inl (hLD hk)⟩
    rw [hWeq]
    exact isClosed_closure.union ((toFinite I).isClosed_biUnion fun i _ =>
      (γ i).isClosed_connectedComponentIn_union (z i))
  -- the ends
  set J := {i : Fin n | i ∈ I ∧ ¬IsCompact {x | (c i).level x ≤ 0}}
  have hend : ∀ j : J, ∃ φ : OpenPartialHomeomorph ℂ M, φ.source = {0}ᶜ ∧
      (∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ z) ∧
      φ.target = ((c j).piece : Set M) ∧
      (∀ R : ℝ, IsClosed (φ '' {w | w ≠ 0 ∧ ‖w‖ ≤ R})) ∧
      ∀ r > 0, IsCompact (φ '' {w | r ≤ ‖w‖} ∩ {x | (c j).level x ≤ 0}) := by
    intro j
    obtain ⟨q, hqd, hqi, hqr, hqc, hqk⟩ := ((c j).isCompact_or_exists_end o fun g ⟨y, hy⟩ =>
      hkill g y fun x hx => hy x fun hxc => by
        rcases hpiece j hxc with h | h
        · exact disjoint_left.1 (hQL j) h (hKL hx)
        · exact disjoint_left.1 (hUL j) (hcU j h) (hKL hx)).resolve_left j.2.2
    obtain ⟨φ, hφ, hφs⟩ := exists_openPartialHomeomorph_puncturedPlane hqd hqi
    refine ⟨φ, hφs, hφ ▸ hqd, ?_, ?_, ?_⟩
    · rw [← φ.image_source_eq_target, hφs, hφ, hqr]
    · rw [hφ]; exact hqc
    · rw [hφ]; exact hqk
  choose φ hφs hφd hφt hφc hφk using hend
  refine ⟨J, inferInstance, φ, ⟨hφs, fun i j hij => ?_, fun r hr => ?_, fun S hS => ?_⟩, hφd⟩
  · show Disjoint (φ i).target (φ j).target
    rw [hφt, hφt]
    exact hpieces _ _ i.2.1 j.2.1 (fun h => hij (Subtype.ext h))
  · have hcl : IsClosed (⋃ j : J, φ j '' (ball 0 r \ {0}))ᶜ :=
      (isOpen_iUnion fun j => (φ j).isOpen_image_of_subset_source
        (isOpen_ball.sdiff isClosed_singleton)
        ((hφs j).symm ▸ fun w hw => hw.2)).isClosed_compl
    have hbig : IsCompact ((closure D ∪ ⋃ i ∈ {i ∈ I | i ∉ J}, {x | (c i).level x ≤ 0}) ∪
        ⋃ j : J, φ j '' {w | r ≤ ‖w‖} ∩ {x | (c j).level x ≤ 0}) :=
      (hclDc.union ((toFinite _).isCompact_biUnion fun i hi => by
        by_contra hnc
        exact hi.2 ⟨hi.1, hnc⟩)).union (isCompact_iUnion fun j => hφk j r hr)
    refine hbig.of_isClosed_subset hcl fun x hx => ?_
    rcases (hWuniv.symm ▸ mem_univ x : x ∈ W) with hxD | hxS
    · exact .inl (.inl (subset_closure hxD))
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxS
    rw [← hside i] at hxi
    by_cases hiJ : i ∈ J
    · refine .inr (mem_iUnion.2 ⟨⟨i, hiJ⟩, ?_, hxi⟩)
      have hxt : x ∈ (φ ⟨i, hiJ⟩).target := by
        rw [hφt]
        exact lt_of_le_of_lt (show (c i).level x ≤ 0 from hxi) zero_lt_one
      rw [← (φ ⟨i, hiJ⟩).image_source_eq_target] at hxt
      obtain ⟨w, hw, rfl⟩ := hxt
      rw [hφs] at hw
      refine ⟨w, le_of_not_gt fun hlt => hx (mem_iUnion.2 ⟨⟨i, hiJ⟩, w,
        ⟨mem_ball_zero_iff.2 hlt, hw⟩, rfl⟩), rfl⟩
    · exact .inl (.inr (mem_iUnion₂.2 ⟨i, ⟨hi, hiJ⟩, hxi⟩))
  · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, Disjoint S (φ j '' (ball 0 r \ {0})) := by
      refine eventually_all.2 fun j => ?_
      set T := S ∩ φ j '' {w | w ≠ 0 ∧ ‖w‖ ≤ 1}
      have hT : IsCompact T := hS.inter_right (hφc j 1)
      have hTt : T ⊆ (φ j).target := by
        rintro _ ⟨-, w, hw, rfl⟩
        exact (φ j).map_source ((hφs j).symm ▸ hw.1)
      have hT0 : (0 : ℂ) ∉ (φ j).symm '' T := by
        rintro ⟨x, hx, hx0⟩
        have := (φ j).map_target (hTt hx)
        rw [hx0, hφs] at this
        exact this rfl
      obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1
        (hT.image_of_continuousOn ((φ j).continuousOn_symm.mono hTt)).isClosed.isOpen_compl 0 hT0
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with r hr
      refine disjoint_left.2 ?_
      rintro _ hxS ⟨w, ⟨hwr, hw0⟩, rfl⟩
      rw [mem_ball_zero_iff] at hwr
      refine hεT (a := w) (mem_ball_zero_iff.2 (hwr.trans (hr.2.trans_le (min_le_left _ _))))
        ⟨φ j w, ⟨hxS, w, ⟨hw0, (hwr.trans (hr.2.trans_le (min_le_right _ _))).le⟩, rfl⟩,
          (φ j).left_inv ((hφs j).symm ▸ hw0)⟩
    exact (hev.and self_mem_nhdsWithin).exists.imp fun r hr => ⟨hr.2, hr.1⟩

end Canon

end
