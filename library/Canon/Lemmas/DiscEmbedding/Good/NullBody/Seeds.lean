/-
The roots of the levels as good stages in a thin open set.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Down
import Canon.Lemmas.DiscEmbedding.Good.NullBody.FlatBody
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Parallel
import Canon.Lemmas.DiscEmbedding.Grope.GoodStage
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleUnion
import Canon.Lemmas.DiscEmbedding.Grope.SocketOrientation
import Canon.Lemmas.DiscEmbedding.Grope.StoreyChildren
import Canon.Lemmas.DiscEmbedding.Grope.StoreySurfaces

/-!
# The roots of the levels as good stages

In a connected open set round the body of three levels, in which the small imaginary pushes of
the sockets of the third level die off the body, each root is a good stage over all that lies
outside the set, the rest of the body and a set built negligibly off the body. Its dual tori are
the thin tori round parallels on the tori of the second stages, which die as the pushed sockets
of those do.

## Main results

* `DiscEmbedding.StoreyLevels.isGoodStage_root`: the roots are good stages.
* `DiscEmbedding.StoreyLevels.isPathConnected_root_compl`: with connected complements.
-/

open Set Filter Complex Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Small null pushes of a framed circle die off a negligible closed set missing the circle. -/
private theorem eventually_isNullIn_sdiff {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    {Y Z : Set M} (hZc : IsClosed Z) (hZ : IsNegligible Y Z) (hcore : ∀ t : ℝ, C ((t : ℂ), 0) ∉ Z)
    (hnull : ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn Y C 0 1 ((η : ℂ) * I)) :
    ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn (Y \ Z) C 0 1 ((η : ℂ) * I) := by
  obtain ⟨r, hr, hout⟩ := hC.exists_circle_mem hZc.isOpen_compl hcore
  filter_upwards [hnull, (eventually_abs_sub_lt 0 hr).filter_mono nhdsWithin_le_nhds] with η hη hηr
  refine hη.of_isNegligible hZ fun t => hout _ _ ?_ ?_
  · simpa using hr
  · simpa using hηr

omit [TopologicalSpace M] [ChartedSpace HM M] in
/-- The part of the interior outside `Uᶜ` and two further sets. -/
private theorem sdiff_compl_union₂ {I U E Z : Set M} (hU : U ⊆ I) :
    I \ (Uᶜ ∪ E ∪ Z) = U \ (E ∪ Z) := by
  ext y
  simp only [Set.mem_sdiff, mem_union, mem_compl_iff, not_or, not_not]
  exact ⟨fun h => ⟨h.2.1.1, h.2.1.2, h.2.2⟩, fun h => ⟨hU h.1, ⟨h.1, h.2.1⟩, h.2.2⟩⟩

omit [TopologicalSpace M] [ChartedSpace HM M] in
/-- A set is left by two sets one after the other. -/
private theorem sdiff_union_eq (U E Z : Set M) : U \ (E ∪ Z) = (U \ E) \ Z :=
  Set.sdiff_sdiff.symm

/-- The bulges of tubed discs form a closed set. -/
private theorem isClosed_bulges [T2Space M] {ι : Type*} (T : TubedDiscs J M ι) :
    IsClosed T.bulges :=
  isClosed_biUnion_finset fun _ h =>
    ((T.isCompact_tube h).union (T.isCompact_punctured h)).isClosed

namespace StoreyLevels

variable {κ : Type} {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M} (L : StoreyLevels J X C S)

/-- **The body is covered by surfaces.** -/
theorem isSurfaceCovered_body [Finite κ] : IsSurfaceCovered J L.body :=
  ((IsSurfaceCovered.iUnion fun i => L.first.isSurfaceCovered_stage i).union
    (IsSurfaceCovered.iUnion fun h => IsSurfaceCovered.iUnion fun i =>
      (L.second h).isSurfaceCovered_stage i)).union
    (IsSurfaceCovered.iUnion fun h => IsSurfaceCovered.iUnion fun h' =>
      IsSurfaceCovered.iUnion fun i => (L.node h h').root.isSurfaceCovered_stage i)

/-- The rest of the body, split off the second stages under the root. -/
private theorem otherBody_eq (h h' : Bool) :
    L.otherBody h h' = L.first.stages ∪ (L.second (!h)).stages ∪
      ((L.node h (!h')).root.stages ∪ ⋃ d', (L.node (!h) d').root.stages) ∪
        (L.second h).stages := by
  ext y
  simp only [otherBody, mem_union]
  tauto

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [LocallyPathConnectedSpace M]
  [Finite κ] {U Z : Set M} (hdim : 3 < finrank ℝ EM) (hU : IsOpen U) (hUi : U ⊆ J.interior M \ X)
  (hGU : L.body \ X ⊆ U)
  (hnull : ∀ h h' t pq, ∀ᶠ η : ℝ in 𝓝[≠] 0,
    IsNullIn (U \ L.body) ((L.node h h').root.socket t pq) 0 1 ((η : ℂ) * I))
  (hZ : IsClosed Z)

include hdim hU hUi hZ in
omit [LocallyPathConnectedSpace M] [T2Space M] in
/-- A part of the body and a set covered by surfaces do not disconnect `U`. -/
private theorem isPathConnected_sdiff (hUc : IsPathConnected U) (hZs : IsSurfaceCovered J Z)
    {E : Set M} (hE : IsClosed E) (hEb : E ⊆ L.body) : IsPathConnected (U \ (E ∪ Z)) := by
  obtain ⟨T, _, hO, hu, hsub⟩ := ((L.isSurfaceCovered_body.mono hEb).union hZs).exists_family
  exact isPathConnected_diff_surfaces hdim hO hu (hE.union hZ) hsub hU (fun x hx => (hUi hx).1) hUc

include hdim hU hUi hGU hnull hZ in
/-- **The roots are good stages** over what lies outside `U`, the rest of the body and a set
negligible off the body and off the root and its second stages. -/
theorem isGoodStage_root [IsManifold J 1 M] (hUc : IsPathConnected U)
    {o : Manifold.Orientation J M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    (hν : L.first.PreservesOrientation ν o) (hZs : IsSurfaceCovered J Z)
    (hZn : IsNegligible (U \ L.body) Z) (h h' : Bool)
    (hZb : Disjoint Z ((L.node h h').root.stages ∪ (L.second h).stages)) :
    (L.node h h').root.IsGoodStage (Uᶜ ∪ L.otherBody h h' ∪ Z) ν o := by
  have : CompleteSpace EM := FiniteDimensional.complete ℝ EM
  set P := L.second h with hP
  set T := (L.node h h').root with hT
  set O := L.otherBody h h' with hO
  set F := Uᶜ ∪ O ∪ Z with hF
  have hUi' : U ⊆ J.interior M := fun y hy => (hUi hy).1
  have hXU : X ⊆ Uᶜ := fun y hy hyU => (hUi hyU).2 hy
  have hOc : IsClosed O := L.isClosed_otherBody h h'
  have hFc : IsClosed F := (hU.isClosed_compl.union hOc).union hZ
  have hint : J.interior M \ F = U \ (O ∪ Z) := sdiff_compl_union₂ hUi'
  have hbody : L.body = T.stages ∪ O := L.body_eq_union_otherBody h h'
  have hTb : T.stages ⊆ L.body := hbody ▸ subset_union_left
  have hnull' : ∀ d d' pq, ∀ᶠ η : ℝ in 𝓝[≠] 0,
      IsNullIn (U \ L.body) ((L.node d d').root.socket false pq) 0 1 ((η : ℂ) * I) :=
    fun d d' pq => hnull d d' false pq
  -- the root meets the base in its circles alone
  have hmeet : ∀ y ∈ T.stages, y ∈ F → y ∈ X ∪ L.first.stages ∪ P.stages := by
    rintro y hy ((hm | hm) | hm)
    · by_contra hyX
      exact hm (hGU ⟨hTb hy, fun hx => hyX (Or.inl (Or.inl hx))⟩)
    · exact L.root_inter_otherBody_subset h h' ⟨hy, hm⟩
    · exact absurd (Or.inl hy) (disjoint_left.1 hZb hm)
  have hoff : Disjoint T.bulges F := disjoint_left.2 fun y hy hm =>
    disjoint_left.1 (L.bulges_node h h') hy (hmeet y (TubedDiscs.bulges_subset_stages hy) hm)
  have hpair : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) F := fun pq hpq =>
    hoff.mono_left fun _ hy => mem_iUnion₂.2 ⟨pq, hpq, hy⟩
  -- the root and the set built are negligible one off the other
  have hTn₀ : IsNegligible (U \ O) T.stages := by
    have := L.isNegligible_node hU hUi' hGU hnull' h h'
      (D := (L.second (!h)).stages ∪ (L.node h (!h')).root.stages ∪
        ⋃ d', (L.node (!h) d').root.stages)
      (((L.second (!h)).isClosed_stages.union (L.node h (!h')).root.isClosed_stages).union
        (isClosed_iUnion_of_finite fun d' => (L.node (!h) d').root.isClosed_stages)) subset_rfl
    convert this using 2
    ext y
    simp only [hO, otherBody, mem_union]
    tauto
  have hUO : (U \ O) \ T.stages = U \ L.body := by
    rw [hbody, union_comm T.stages O, sdiff_union_eq]
  have hZn₀ : IsNegligible (U \ O) Z :=
    (hTn₀.union (hUO.symm ▸ hZn)).of_union hdim (hU.sdiff hOc) (sdiff_subset.trans hUi')
      T.isClosed_stages (L.isSurfaceCovered_body.mono hTb) hZ
  have hTn : IsNegligible (U \ (O ∪ Z)) T.stages := by
    rw [sdiff_union_eq]
    exact (hTn₀.union (hUO.symm ▸ hZn)).diff_of_union
  -- the pushes of its sockets die off the base
  have hpush : ∀ s (pq : {pq // pq ∈ T.pairs}), ∃ᶠ w : ℂ in 𝓝 0,
      IsNullIn (U \ (O ∪ Z)) (T.socket s pq) 0 1 w := fun s pq => by
    have hev := eventually_isNullIn_sdiff (T.isTube_socket s pq) hZ hZn (fun t hm =>
      disjoint_left.1 hoff (T.socket_core_subset_bulges s pq ⟨t, rfl⟩) (Or.inr hm))
      (hnull h h' s pq)
    have ht : Tendsto (fun η : ℝ => (η : ℂ) * I) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    refine ht.frequently (hev.mono fun η hη => hη.mono ?_).frequently
    rw [sdiff_union_eq]
    exact sdiff_subset_sdiff_left (sdiff_subset_sdiff_right (hbody ▸ subset_union_right))
  have hYo : IsOpen (U \ (O ∪ Z)) := hU.sdiff (hOc.union hZ)
  have hpunct : ∀ pq : {pq // pq ∈ T.pairs}, T.punctured pq.1 ⊆ U \ (O ∪ Z) := fun pq y hy =>
    hint.subset ⟨T.stage_subset_interior _ (T.mem_stage_iff.2 (Or.inr ⟨_, pq.2, rfl, Or.inr hy⟩)),
      disjoint_left.1 (hpair _ pq.2) (Or.inr hy)⟩
  refine ⟨hFc, hint ▸ L.isPathConnected_sdiff hdim hU hUi hZ hUc hZs hOc
      (hbody ▸ subset_union_right), ?_, fun i x hx => ?_, ?_, hpair, fun s pq => ?_,
    fun s pq => ?_, hint ▸ hTn⟩
  · have h2 := (L.first.preservesOrientation_of_socket hν (L.hasCollar_second h) :
      P.PreservesOrientation (-ν) o)
    have h3 := P.preservesOrientation_of_socket h2 (L.hasCollar_node h h')
    convert h3 using 1
    exact (neg_neg ν).symm
  · refine ⟨fun hm => (L.attachedTo_node h h' i x hx).1
      (hmeet _ (mem_iUnion.2 ⟨i, T.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩)⟩) hm), fun hn => ?_⟩
    obtain (hm | hm) | hm := (L.attachedTo_node h h' i x hx).2 hn
    exacts [Or.inl (Or.inl (hXU hm)), Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hm)))),
      Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hm))))]
  · -- dual tori on the tori of the second stages
    set sib := (L.node h (!h')).root with hsib
    set R := ⋃ d', (L.node (!h) d').root.stages with hR
    have hRc : IsClosed R := isClosed_iUnion_of_finite fun d' =>
      (L.node (!h) d').root.isClosed_stages
    set E₁ := L.first.stages ∪ (L.second (!h)).stages ∪ (sib.stages ∪ R) with hE₁
    have hE₁c : IsClosed E₁ := (L.first.isClosed_stages.union
      (L.second (!h)).isClosed_stages).union (sib.isClosed_stages.union hRc)
    have hE₁O : E₁ ⊆ O := fun y hy => (L.otherBody_eq h h').superset (Or.inl hy)
    set Xp := Uᶜ ∪ E₁ ∪ Z with hXp
    have hXpc : IsClosed Xp := (hU.isClosed_compl.union hE₁c).union hZ
    have hintp : J.interior M \ Xp = U \ (E₁ ∪ Z) := sdiff_compl_union₂ hUi'
    have hXpF : (Xp ∪ ⋃ i, P.stage i) ∪ ∅ = F := by
      rw [hF, hO, L.otherBody_eq]
      ext y
      simp only [hXp, hE₁, hsib, hR, hP, TubedDiscs.stages, mem_union, mem_empty_iff_false]
      tauto
    -- on the second stages only the sibling meets the bulges
    have hPbody : P.stages ⊆ L.body :=
      fun y hy => Or.inl (Or.inr (mem_iUnion.2 ⟨h, hy⟩))
    set Av := Uᶜ ∪ L.first.stages ∪ (L.second (!h)).stages ∪ R ∪ Z with hAv
    have hAvc : IsClosed Av := (((hU.isClosed_compl.union L.first.isClosed_stages).union
      (L.second (!h)).isClosed_stages).union hRc).union hZ
    have hav : ∀ y ∈ P.bulges, y ∉ Av := by
      intro y hy
      have hys := TubedDiscs.bulges_subset_stages hy
      have hno := disjoint_left.1 (L.bulges_second h) hy
      rintro ((((hm | hm) | hm) | hm) | hm)
      · exact hm (hGU ⟨hPbody hys, fun hx => hno (Or.inl hx)⟩)
      · exact hno (Or.inr hm)
      · refine hno (Or.inr ?_)
        cases h
        exacts [L.second_inter ⟨hys, hm⟩, L.second_inter ⟨hm, hys⟩]
      · obtain ⟨d', hd⟩ := mem_iUnion.1 hm
        exact disjoint_left.1 (L.whole_below (!h) d') (Or.inl hd)
          (Or.inr (by rwa [Bool.not_not]))
      · exact disjoint_left.1 hZb hm (Or.inr hys)
    have hsplit : Xp ⊆ Av ∪ sib.stages := by
      rintro y ((hy | (hy | hy) | hy | hy) | hy)
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy)))),
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy)))), Or.inl (Or.inl (Or.inl (Or.inr hy))),
        Or.inr hy, Or.inl (Or.inl (Or.inr hy)), Or.inl (Or.inr hy)]
    have hsibline : ∀ (q : {pq // pq ∈ P.pairs}), ∀ y ∈ P.punctured q.1, y ∈ Xp →
        y ∈ range fun t : ℝ => P.socket (!(!h')) q ((t : ℂ), 0) := fun q y hy hm => by
      have hyb : y ∈ P.bulges := mem_iUnion₂.2 ⟨q.1, q.2, Or.inr hy⟩
      have hys := (hsplit hm).resolve_left (hav y hyb)
      obtain ⟨p, hp⟩ := mem_iUnion.1 (L.root_inter_subset h (!h')
        ⟨hys, Or.inr (TubedDiscs.bulges_subset_stages hyb)⟩)
      obtain rfl : p = q := Subtype.ext (P.eq_of_mem_tube_or_punctured p.2 q.2
        (Or.inr (P.core_socket_subset _ p hp).1) (Or.inr hy))
      exact hp
    -- the second stages are negligible there
    set D₀ := (L.second (!h)).stages ∪ R with hD₀
    have hD₀c : IsClosed D₀ := (L.second (!h)).isClosed_stages.union hRc
    have hPn : IsNegligible (J.interior M \ Xp) (⋃ i, P.stage i) := by
      have h1 := L.isNegligible_second hU hUi' hGU hnull' h hD₀c subset_rfl
      have h2 := L.isNegligible_node hU hUi' hGU hnull' h (!h') hD₀c (by
        rintro y (hy | hy)
        exacts [Or.inl (Or.inl hy), Or.inr hy])
      have e1 : (U \ (L.first.stages ∪ D₀)) \ P.stages =
          U \ (L.first.stages ∪ (L.second h).stages ∪ D₀) := by
        rw [Set.sdiff_sdiff, union_right_comm L.first.stages]
      have h3 := (h1.union (e1.symm ▸ h2)).diff_of_union
      have e2 : (U \ (L.first.stages ∪ D₀)) \ sib.stages = U \ E₁ := by
        rw [Set.sdiff_sdiff]
        congr 1
        ext y
        simp only [hE₁, hD₀, mem_union]
        tauto
      rw [e2] at h3
      have e3 : (U \ E₁) \ P.stages = U \ O := by
        rw [Set.sdiff_sdiff, hO, L.otherBody_eq]
      have h4 := (h3.union (e3.symm ▸ hZn₀)).diff_of_union
      rwa [← sdiff_union_eq, ← hintp] at h4
    -- and the parallels die
    have hpar : ∀ q : {pq // pq ∈ P.pairs}, IsNullIn (J.interior M \ Xp) (P.torus q.1)
        ((1 + I) / 2 + (-(1 / 4) : ℝ) * if !h' then 1 else I) (if !h' then I else 1) 0 :=
      fun q => by
      have hqint : ∀ z ∈ puncturedPlane P.tubeRadius, P.torus q.1 (z, 0) ∈ P.punctured q.1 :=
        fun z hz => ⟨z, hz, rfl⟩
      refine P.isNullIn_parallel_of_pushed_socket (!h') q
        ((J.isOpen_interior (n := ∞) (by simp)).sdiff hXpc) (fun x => ?_) ?_ ?_
      · have hz : (1 + I) / 2 + (-(1 / 4) : ℝ) * (if !h' then 1 else I) +
            (if !h' then I else 1) * x ∈ puncturedPlane P.tubeRadius := fun l hl =>
          P.tubeRadius_pos.2.2.le.trans (TubedDiscs.quarter_le_norm_parallel_sub
            (by cases h' <;> simp) x hl)
        refine ⟨(P.isTube_torus _ q.2).mem_interior _, fun hm => ?_⟩
        obtain ⟨t, ht⟩ := hsibline q _ (hqint _ hz) hm
        simp only [P.socket_core_apply] at ht
        obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 (((P.isTube_torus _ q.2).eq_iff _ _).1 ht).2
        have key : ∀ k : ℤ, (k : ℝ) ≠ -(1 / 4) := fun k hk => by
          have h1 : (k : ℝ) * 4 = ((-1 : ℤ) : ℝ) := by push_cast; linarith
          have h2 : k * 4 = -1 := by exact_mod_cast h1
          omega
        cases h'
        · simp at hm
          exact key m (by linarith)
        · simp at hn
          exact key n (by linarith)
      · refine (P.eventually_pushed_punctured_notMem q hXpc fun z hz hm => ?_).mono
          fun η hη z hz => ⟨(P.isTube_torus _ q.2).mem_interior _, hη z hz⟩
        refine ⟨!(!h'), hsibline q _ (hqint z hz) hm, ?_⟩
        obtain ⟨r, hr, hout⟩ := (P.isTube_socket (!(!h')) q).exists_circle_mem hAvc.isOpen_compl
          fun t => hav _ (P.socket_core_subset_bulges _ q ⟨t, rfl⟩)
        exact ((show MeetsInRealFibres (P.socket (!(!h')) q) Av from
          ⟨r, hr, fun z w hz hw hm => absurd hm (hout z w hz hw)⟩).union
          (P.meetsInRealFibres_socket_child (!(!h')) (!(!h')) sib (L.attachedTo_node h (!h'))
            (fun _ hpq => (L.bulges_node h (!h')).mono_left fun _ hy => mem_iUnion₂.2 ⟨_, hpq, hy⟩)
            (L.hasCollar_node h (!h')) subset_union_right q)).mono hsplit
      · refine (eventually_isNullIn_sdiff (P.isTube_socket _ q) hZ hZn (fun t hm => ?_)
          (L.eventually_isNullIn_second hU hUi' hGU hnull' h (!(!h')) q)).mono
          fun η hη => hη.mono ?_
        · exact disjoint_left.1 hZb hm (Or.inr (TubedDiscs.bulges_subset_stages
            (P.socket_core_subset_bulges _ q ⟨t, rfl⟩)))
        · rw [hintp, sdiff_union_eq]
          exact sdiff_subset_sdiff_left
            (sdiff_subset_sdiff_right (hE₁O.trans (hbody ▸ subset_union_right)))
    rw [← hXpF]
    refine P.exists_dualToriOf_socket_of_parallel hXpc (!h') (f := id) hpar hPn isClosed_empty
      (isNegligible_empty _) Function.injective_id (by simp) (D := T.toPlumbedDiscs) (S := T.stage)
      (O := T.bulges) (fun j x hx hxS hxP => ?_) T.isClosed_stage (fun j y hy => ?_)
      (fun j => ⟨T.radius - T.tubeRadius, sub_pos.2 T.tubeRadius_lt_radius, fun y h1 h2 =>
        T.mem_stage_iff.2 (Or.inl ⟨y, T.mem_kept_of_le_norm h1 h2, rfl⟩)⟩)
      (isClosed_bulges T) ((L.bulges_node h h').mono_right fun y hy => Or.inr hy)
      (L.hasCollar_node h h')
    · have hy : T.toFun j (x, 0) ∈ T.rim j := L.root_stage_inter_otherBody h h' j
        ⟨hxS, Or.inl (Or.inl (Or.inr hxP))⟩
      obtain ⟨x', hx', he⟩ := hy
      rw [mem_sphere_zero_iff_norm] at hx'
      have h0 : ‖(0 : ℂ)‖ < T.radius := by simpa using T.radius_pos
      rcases T.toPlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx)
          (mem_closedBall_zero_iff.2 hx'.le) h0 h0 he.symm with
        ⟨-, rfl, -⟩ | ⟨pq, hpq, ⟨-, -, -, e⟩ | ⟨-, -, e, -⟩⟩
      · exact hx'
      · rw [e, sheetFlip_zero, add_zero] at hx'
        linarith [(T.norm_pairs pq hpq).2, T.radius_pos]
      · rw [e, sheetFlip_zero, add_zero] at hx'
        linarith [(T.norm_pairs pq hpq).1, T.radius_pos]
    · obtain ⟨x, hx, rfl⟩ | ⟨pq, hpq, -, hy⟩ := T.mem_stage_iff.1 hy
      · exact Or.inl ⟨x, T.kept_subset_closedBall j hx, rfl⟩
      · exact Or.inr (mem_iUnion₂.2 ⟨pq, hpq, hy⟩)
  · exact hint ▸ T.isNullIn_socket_core_of_frequently s pq hYo (hpunct pq) (hpush s pq)
  · rw [hint]
    refine T.isNullIn_parallel_of_pushed_socket s pq hYo (fun x => hpunct pq ⟨_, ?_, rfl⟩) ?_ ?_
    · exact fun l hl => T.tubeRadius_pos.2.2.le.trans
        (TubedDiscs.quarter_le_norm_parallel_sub (by cases s <;> simp) x hl)
    · rw [← hint]
      exact (T.eventually_pushed_punctured_notMem pq hFc fun z hz hm =>
        absurd hm (disjoint_left.1 (hpair _ pq.2) (Or.inr ⟨z, hz, rfl⟩))).mono
          fun η hη z hz => ⟨(T.isTube_torus _ pq.2).mem_interior _, hη z hz⟩
    · refine (eventually_isNullIn_sdiff (T.isTube_socket (!s) pq) hZ hZn (fun t hm =>
        disjoint_left.1 hoff (T.socket_core_subset_bulges _ pq ⟨t, rfl⟩) (Or.inr hm))
        (hnull h h' (!s) pq)).mono fun η hη => hη.mono ?_
      rw [sdiff_union_eq]
      exact sdiff_subset_sdiff_left (sdiff_subset_sdiff_right (hbody ▸ subset_union_right))

include hdim hU hUi hZ in
omit [LocallyPathConnectedSpace M] in
/-- **The complement of a root in its base is connected.** -/
theorem isPathConnected_root_compl (hUc : IsPathConnected U) (hZs : IsSurfaceCovered J Z)
    (h h' : Bool) :
    IsPathConnected ((J.interior M \ (Uᶜ ∪ L.otherBody h h' ∪ Z)) \
      ⋃ i, (L.node h h').root.stage i) := by
  rw [sdiff_compl_union₂ fun y hy => (hUi hy).1, Set.sdiff_sdiff, union_right_comm,
    union_comm (L.otherBody h h')]
  exact L.body_eq_union_otherBody h h' ▸
    L.isPathConnected_sdiff hdim hU hUi hZ hUc hZs L.isClosed_body subset_rfl

end StoreyLevels

end DiscEmbedding
