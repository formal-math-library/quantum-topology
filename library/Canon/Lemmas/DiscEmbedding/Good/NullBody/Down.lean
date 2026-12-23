/-
The lines and meridians of the lower levels in an open set round a body of three levels.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Levels
import Canon.Lemmas.DiscEmbedding.Grope.ChildMeridian

/-!
# Down the levels of a body

An open set `U` in the interior holds the body of three levels less what it is built on, and small
imaginary pushes of the sockets of the third level die in it off the body. Pushing one family of
stages after another, the pushes of the sockets of the second and first levels die there too. As
the small loops round a family of stages die by a parallel of the other socket below, the second
and third levels are negligible in `U` off what is below them.

## Main results

* `DiscEmbedding.StoreyLevels.eventually_isNullIn_second`, `eventually_isNullIn_first`: the pushed
  sockets of the second and first levels.
-/

open Set Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A framed circle missing a closed set meets it in real fibres. -/
private theorem meetsInRealFibres_of_notMem {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    {A : Set M} (hA : IsClosed A) (h : ∀ t : ℝ, C ((t : ℂ), 0) ∉ A) : MeetsInRealFibres C A := by
  obtain ⟨δ, hδ, hout⟩ := hC.exists_circle_mem hA.isOpen_compl h
  exact ⟨δ, hδ, fun z w hz hw hm => absurd hm (hout z w hz hw)⟩

/-- Tubes and tori missing a set, family by family. -/
private theorem hoff_of_bulges {ι : Type*} {T : TubedDiscs J M ι} {Y : Set M}
    (h : Disjoint T.bulges Y) : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) Y :=
  fun pq hpq => h.mono_left fun _ hz => mem_iUnion₂.2 ⟨pq, hpq, hz⟩

omit [TopologicalSpace M] [ChartedSpace HM M] in
private theorem sdiff_compl_union {I U E : Set M} (hU : U ⊆ I) : I \ (Uᶜ ∪ E) = U \ E := by
  ext y
  simp only [Set.mem_sdiff, mem_union, mem_compl_iff, not_or, not_not]
  exact ⟨fun h => h.2, fun h => ⟨hU h.1, h⟩⟩

/-- A socket circle is in the stages. -/
private theorem socket_mem_stages {ι : Type*} (T : TubedDiscs J M ι) (s : Bool)
    (q : {pq // pq ∈ T.pairs}) (t : ℝ) : T.socket s q ((t : ℂ), 0) ∈ T.stages :=
  TubedDiscs.bulges_subset_stages (T.socket_core_subset_bulges s q ⟨t, rfl⟩)

namespace StoreyLevels

variable {κ : Type} {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M}
  (L : StoreyLevels J X C S) {U : Set M}

/-- The socket circles of the first stages miss the base and the roots. -/
private theorem first_socket_mem (hGU : L.body \ X ⊆ U) (s : Bool)
    (q : {pq // pq ∈ L.first.pairs}) (t : ℝ) :
    L.first.socket s q ((t : ℂ), 0) ∈ U ∧
      ∀ d d', L.first.socket s q ((t : ℂ), 0) ∉ (L.node d d').root.stages :=
  ⟨hGU ⟨Or.inl (Or.inl (socket_mem_stages _ s q t)),
      disjoint_left.1 L.bulges_first (L.first.socket_core_subset_bulges s q ⟨t, rfl⟩)⟩,
    fun d d' hm => disjoint_left.1 (L.whole_below d d') (Or.inl hm)
      (Or.inl (Or.inr (socket_mem_stages _ s q t)))⟩

/-- The socket circles of the second stages miss what is below and the other side. -/
private theorem second_socket_mem (hGU : L.body \ X ⊆ U) (h s : Bool)
    (q : {pq // pq ∈ (L.second h).pairs}) (t : ℝ) :
    (L.second h).socket s q ((t : ℂ), 0) ∈ U ∧
      (L.second h).socket s q ((t : ℂ), 0) ∉ X ∪ L.first.stages ∪ (L.second (!h)).stages ∧
      ∀ d', (L.second h).socket s q ((t : ℂ), 0) ∉ (L.node (!h) d').root.stages := by
  have hs := socket_mem_stages (L.second h) s q t
  have hno := disjoint_left.1 (L.bulges_second h)
    ((L.second h).socket_core_subset_bulges s q ⟨t, rfl⟩)
  refine ⟨hGU ⟨Or.inl (Or.inr (mem_iUnion.2 ⟨h, hs⟩)), fun hX => hno (Or.inl hX)⟩, ?_,
    fun d' hm => disjoint_left.1 (L.whole_below (!h) d') (Or.inl hm)
      (Or.inr (by rwa [Bool.not_not]))⟩
  rintro (hm | hm)
  · exact hno hm
  · cases h
    exacts [hno (Or.inr (L.second_inter ⟨hs, hm⟩)), hno (Or.inr (L.second_inter ⟨hm, hs⟩))]

/-- The socket circles of the roots are in `U` and miss all other pieces of the body. -/
private theorem node_socket_mem (hGU : L.body \ X ⊆ U) (h h' s : Bool)
    (q : {pq // pq ∈ (L.node h h').root.pairs}) (t : ℝ) :
    (L.node h h').root.socket s q ((t : ℂ), 0) ∈ U ∧
      (L.node h h').root.socket s q ((t : ℂ), 0) ∉ X ∪ L.first.stages ∪ (L.second h).stages ∪
        (L.second (!h)).stages ∪ (L.node h (!h')).root.stages ∪
          ⋃ d', (L.node (!h) d').root.stages := by
  have hs := socket_mem_stages (L.node h h').root s q t
  have hno := disjoint_left.1 (L.bulges_node h h')
    ((L.node h h').root.socket_core_subset_bulges s q ⟨t, rfl⟩)
  refine ⟨hGU ⟨Or.inr (mem_iUnion₂.2 ⟨h, h', hs⟩), fun hX => hno (Or.inl (Or.inl hX))⟩, ?_⟩
  rintro (((hm | hm) | hm) | hm)
  · exact hno hm
  · exact disjoint_left.1 (L.whole_below h h') (Or.inl hs) (Or.inr hm)
  · exact hno (Or.inr (L.whole_inter h h' ⟨Or.inl hs, Or.inl hm⟩))
  · obtain ⟨d', hd⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (L.whole_other h h' d') (Or.inl hs) (Or.inl hd)

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [Finite κ]

/-- **The pushed sockets of the second level die.** -/
theorem eventually_isNullIn_second (hU : IsOpen U) (hUi : U ⊆ J.interior M)
    (hGU : L.body \ X ⊆ U)
    (hnull : ∀ h h' pq, ∀ᶠ η : ℝ in 𝓝[≠] 0,
      IsNullIn (U \ L.body) ((L.node h h').root.socket false pq) 0 1 ((η : ℂ) * I))
    (h s : Bool) (q : {pq // pq ∈ (L.second h).pairs}) :
    ∀ᶠ η : ℝ in 𝓝[≠] 0,
      IsNullIn (U \ L.body) ((L.second h).socket s q) 0 1 ((η : ℂ) * I) := by
  obtain ⟨h', rfl⟩ : ∃ h', s = !h' := ⟨!s, (Bool.not_not s).symm⟩
  set T := (L.node h h').root
  set O := ⋃ d', (L.node (!h) d').root.stages
  set W := Uᶜ ∪ L.first.stages ∪ (L.second h).stages ∪ (L.second (!h)).stages ∪
    (L.node h (!h')).root.stages ∪ O
  have hO : IsClosed O := isClosed_iUnion_of_finite fun d' => (L.node (!h) d').root.isClosed_stages
  have hW : IsClosed W := ((((hU.isClosed_compl.union L.first.isClosed_stages).union
    (L.second h).isClosed_stages).union (L.second (!h)).isClosed_stages).union
      (L.node h (!h')).root.isClosed_stages).union hO
  have hsub : Uᶜ ∪ L.body ⊆ W ∪ T.stages := by
    rintro y (hy | (hy | hy) | hy)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy)))))
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
      obtain rfl | hd' := eq_or_ne d h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hd))))
      · obtain rfl : d = !h := Bool.eq_not.2 hd'
        exact Or.inl (Or.inl (Or.inl (Or.inr hd)))
    · obtain ⟨d, d', hd⟩ := mem_iUnion₂.1 hy
      obtain rfl | hd₁ := eq_or_ne d h
      · obtain rfl | hd₂ := eq_or_ne d' h'
        · exact Or.inr hd
        · obtain rfl : d' = !h' := Bool.eq_not.2 hd₂
          exact Or.inl (Or.inl (Or.inr hd))
      · obtain rfl : d = !h := Bool.eq_not.2 hd₁
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨d', hd⟩))
  have hsup : W ∪ T.stages ⊆ Uᶜ ∪ L.body := by
    rintro y ((((((hy | hy) | hy) | hy) | hy) | hy) | hy)
    exacts [Or.inl hy, Or.inr (Or.inl (Or.inl hy)),
      Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hy⟩))),
      Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hy⟩))),
      Or.inr (Or.inr (mem_iUnion₂.2 ⟨_, _, hy⟩)),
      Or.inr (Or.inr (mem_iUnion.2 ⟨_, hy⟩)), Or.inr (Or.inr (mem_iUnion₂.2 ⟨_, _, hy⟩))]
  have heq : J.interior M \ (W ∪ T.stages) = U \ L.body := by
    rw [hsub.antisymm hsup |>.symm, sdiff_compl_union hUi]
  have hC := L.hasCollar_node h h' q
  rw [← heq]
  refine T.eventually_isNullIn_collar (L.attachedTo_node h h') (hoff_of_bulges (L.bulges_node h h'))
    hC hW (fun y hy => Or.inl ?_) ?_ (fun a pq => ?_) fun pq => ?_
  · obtain ⟨((((hy | hy) | hy) | hy) | hy) | hy, hyT⟩ := hy
    · by_contra hyX
      exact hy (hGU ⟨Or.inr (mem_iUnion₂.2 ⟨h, h', hyT⟩), fun hx => hyX (Or.inl (Or.inl hx))⟩)
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy
    · exact absurd (Or.inr hy) (disjoint_left.1 (L.whole_below h h') (Or.inl hyT))
    · exact Or.inr (L.whole_inter h h' ⟨Or.inl hyT, Or.inl hy⟩)
    · obtain ⟨d', hd⟩ := mem_iUnion.1 hy
      exact absurd (Or.inl hd) (disjoint_left.1 (L.whole_other h h' d') (Or.inl hyT))
  · obtain ⟨δ, hδ, hflat⟩ := (L.second h).exists_flat_socket (!h') q
    have hav : MeetsInRealFibres ((L.second h).socket (!h') q)
        (Uᶜ ∪ L.first.stages ∪ (L.second (!h)).stages ∪ O) := by
      refine meetsInRealFibres_of_notMem ((L.second h).isTube_socket _ q)
        (((hU.isClosed_compl.union L.first.isClosed_stages).union
          (L.second (!h)).isClosed_stages).union hO) fun t hm => ?_
      obtain ⟨h1, h2, h3⟩ := L.second_socket_mem hGU h (!h') q t
      obtain ((hm | hm) | hm) | hm := hm
      exacts [hm h1, h2 (Or.inl (Or.inr hm)), h2 (Or.inr hm),
        (mem_iUnion.1 hm).elim fun d' hd => h3 d' hd]
    refine ((hav.union (show MeetsInRealFibres _ (L.second h).stages from
      ⟨δ, hδ, fun z w hz hw hm => by simp [hflat z w hz hw hm]⟩)).union
      ((L.second h).meetsInRealFibres_socket_child (!(!h')) (!h') (L.node h (!h')).root
        (L.attachedTo_node h (!h')) (hoff_of_bulges (L.bulges_node h (!h')))
        (L.hasCollar_node h (!h')) subset_union_right q)).mono ?_
    rintro y (((((hy | hy) | hy) | hy) | hy) | hy)
    exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy)))),
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy)))), Or.inl (Or.inr hy),
      Or.inl (Or.inl (Or.inl (Or.inr hy))), Or.inr hy, Or.inl (Or.inl (Or.inr hy))]
  · refine meetsInRealFibres_of_notMem (T.isTube_socket a pq) hW fun t hm => ?_
    obtain ⟨h1, h2⟩ := L.node_socket_mem hGU h h' a pq t
    obtain ((((hm | hm) | hm) | hm) | hm) | hm := hm
    exacts [hm h1, h2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))),
      h2 (Or.inl (Or.inl (Or.inl (Or.inr hm)))), h2 (Or.inl (Or.inl (Or.inr hm))),
      h2 (Or.inl (Or.inr hm)), h2 (Or.inr hm)]
  · exact (hnull h h' pq).mono fun η hη => heq.symm ▸ hη

/-- **The pushed sockets of the first level die.** -/
theorem eventually_isNullIn_first (hU : IsOpen U)
    (hUi : U ⊆ J.interior M) (hGU : L.body \ X ⊆ U)
    (hnull : ∀ h h' pq, ∀ᶠ η : ℝ in 𝓝[≠] 0,
      IsNullIn (U \ L.body) ((L.node h h').root.socket false pq) 0 1 ((η : ℂ) * I))
    (s : Bool) (q : {pq // pq ∈ L.first.pairs}) :
    ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn (U \ L.body) (L.first.socket s q) 0 1 ((η : ℂ) * I) := by
  obtain ⟨h, rfl⟩ : ∃ h, s = !h := ⟨!s, (Bool.not_not s).symm⟩
  set T := L.second h
  set O := ⋃ d', (L.node (!h) d').root.stages
  set R := (L.node h true).root.stages ∪ (L.node h false).root.stages
  set W := Uᶜ ∪ L.first.stages ∪ (L.second (!h)).stages ∪ O ∪ R
  have hO : IsClosed O := isClosed_iUnion_of_finite fun d' => (L.node (!h) d').root.isClosed_stages
  have hR : IsClosed R := (L.node h true).root.isClosed_stages.union
    (L.node h false).root.isClosed_stages
  have hA : IsClosed (Uᶜ ∪ L.first.stages ∪ (L.second (!h)).stages ∪ O) :=
    ((hU.isClosed_compl.union L.first.isClosed_stages).union
      (L.second (!h)).isClosed_stages).union hO
  have heq : J.interior M \ (W ∪ T.stages) = U \ L.body := by
    have : W ∪ T.stages = Uᶜ ∪ L.body := by
      refine Subset.antisymm ?_ ?_
      · rintro y (((((hy | hy) | hy) | hy) | (hy | hy)) | hy)
        exacts [Or.inl hy, Or.inr (Or.inl (Or.inl hy)),
          Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hy⟩))),
          Or.inr (Or.inr (mem_iUnion.2 ⟨_, hy⟩)), Or.inr (Or.inr (mem_iUnion₂.2 ⟨_, _, hy⟩)),
          Or.inr (Or.inr (mem_iUnion₂.2 ⟨_, _, hy⟩)),
          Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hy⟩)))]
      · rintro y (hy | (hy | hy) | hy)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy))))
        · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
          obtain rfl | hd' := eq_or_ne d h
          · exact Or.inr hd
          · obtain rfl : d = !h := Bool.eq_not.2 hd'
            exact Or.inl (Or.inl (Or.inl (Or.inr hd)))
        · obtain ⟨d, d', hd⟩ := mem_iUnion₂.1 hy
          obtain rfl | hd' := eq_or_ne d h
          · cases d'
            exacts [Or.inl (Or.inr (Or.inr hd)), Or.inl (Or.inr (Or.inl hd))]
          · obtain rfl : d = !h := Bool.eq_not.2 hd'
            exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d', hd⟩)))
    rw [this, sdiff_compl_union hUi]
  rw [← heq]
  refine T.eventually_isNullIn_collar (L.attachedTo_second h) (hoff_of_bulges (L.bulges_second h))
    (L.hasCollar_second h q) (hA.union hR) (fun y hy => ?_) ?_ (fun a pq => ?_) fun pq => ?_
  · obtain ⟨((((hy | hy) | hy) | hy) | hy), hyT⟩ := hy
    · refine Or.inl ?_
      by_contra hyX
      exact hy (hGU ⟨Or.inl (Or.inr (mem_iUnion.2 ⟨h, hyT⟩)), fun hx => hyX (Or.inl hx)⟩)
    · exact Or.inl (Or.inr hy)
    · refine Or.inl (Or.inr ?_)
      cases h
      exacts [L.second_inter ⟨hyT, hy⟩, L.second_inter ⟨hy, hyT⟩]
    · obtain ⟨d', hd⟩ := mem_iUnion.1 hy
      exact absurd (Or.inr (by rwa [Bool.not_not]))
        (disjoint_left.1 (L.whole_below (!h) d') (Or.inl hd))
    · refine Or.inr ?_
      obtain hy | hy := hy
      exacts [mem_iUnion.2 ⟨_, L.root_inter_subset h true ⟨hy, Or.inr hyT⟩⟩,
        mem_iUnion.2 ⟨_, L.root_inter_subset h false ⟨hy, Or.inr hyT⟩⟩]
  · obtain ⟨δ, hδ, hflat⟩ := L.first.exists_flat_socket (!h) q
    have hav : MeetsInRealFibres (L.first.socket (!h) q) (Uᶜ ∪ O ∪ R) := by
      refine meetsInRealFibres_of_notMem (L.first.isTube_socket _ q)
        ((hU.isClosed_compl.union hO).union hR) fun t hm => ?_
      obtain ⟨h1, h2⟩ := L.first_socket_mem hGU (!h) q t
      obtain (hm | hm) | (hm | hm) := hm
      exacts [hm h1, (mem_iUnion.1 hm).elim fun d' hd => h2 _ d' hd, h2 _ _ hm, h2 _ _ hm]
    refine ((hav.union (show MeetsInRealFibres _ L.first.stages from
      ⟨δ, hδ, fun z w hz hw hm => by simp [hflat z w hz hw hm]⟩)).union
      (L.first.meetsInRealFibres_socket_child (!(!h)) (!h) (L.second (!h))
        (L.attachedTo_second (!h)) (hoff_of_bulges (L.bulges_second (!h)))
        (L.hasCollar_second (!h)) subset_union_right q)).mono ?_
    rintro y ((((hy | hy) | hy) | hy) | hy)
    exacts [Or.inl (Or.inl (Or.inl (Or.inl hy))), Or.inl (Or.inr hy), Or.inr hy,
      Or.inl (Or.inl (Or.inl (Or.inr hy))), Or.inl (Or.inl (Or.inr hy))]
  · have hroot : ∀ d', MeetsInRealFibres (T.socket a pq) (L.node h d').root.stages := fun d' =>
      T.meetsInRealFibres_socket_child (!d') a (L.node h d').root (L.attachedTo_node h d')
        (hoff_of_bulges (L.bulges_node h d')) (L.hasCollar_node h d') subset_union_right pq
    refine (meetsInRealFibres_of_notMem (T.isTube_socket a pq) hA fun t hm => ?_).union
      ((hroot true).union (hroot false))
    obtain ⟨h1, h2, h3⟩ := L.second_socket_mem hGU h a pq t
    obtain ((hm | hm) | hm) | hm := hm
    exacts [hm h1, h2 (Or.inl (Or.inr hm)), h2 (Or.inr hm),
      (mem_iUnion.1 hm).elim fun d' hd => h3 d' hd]
  · exact (L.eventually_isNullIn_second hU hUi hGU hnull h false pq).mono fun η hη => heq.symm ▸ hη

section Negligible

variable [LocallyPathConnectedSpace M] (hU : IsOpen U) (hUi : U ⊆ J.interior M)
  (hGU : L.body \ X ⊆ U)
  (hnull : ∀ h h' pq, ∀ᶠ η : ℝ in 𝓝[≠] 0,
    IsNullIn (U \ L.body) ((L.node h h').root.socket false pq) 0 1 ((η : ℂ) * I))

include hU hUi hGU hnull

omit [LocallyPathConnectedSpace M] in
/-- What the meridian lemma for a root needs of what is removed. -/
private theorem node_setting (h h' : Bool) {D : Set M}
    (hsub : D ⊆ (L.second (!h)).stages ∪ (L.node h (!h')).root.stages ∪
      ⋃ d', (L.node (!h) d').root.stages) :
    (Uᶜ ∪ (L.first.stages ∪ (L.second h).stages ∪ D)) ∩ (L.node h h').root.stages ⊆
        X ∪ L.first.stages ∪ (L.second h).stages ∧
      (∀ q, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
        (L.second h).socket (!(!h')) q (z, w) ∈ Uᶜ ∪ (L.first.stages ∪ (L.second h).stages ∪ D) →
          w = 0 ∨ (z.im = 0 ∧ w.im = 0)) ∧
      ∀ q, ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn (J.interior M \ (Uᶜ ∪ (L.first.stages ∪
        (L.second h).stages ∪ D) ∪ (L.node h h').root.stages))
          ((L.second h).socket (!(!h')) q) 0 1 ((η : ℂ) * I) := by
  refine ⟨fun y hy => ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨hy | (hy | hy) | hy, hyT⟩ := hy
    · by_contra hyX
      exact hy (hGU ⟨Or.inr (mem_iUnion₂.2 ⟨h, h', hyT⟩), fun hx => hyX (Or.inl (Or.inl hx))⟩)
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy
    · obtain (hy | hy) | hy := hsub hy
      · exact absurd (Or.inr hy) (disjoint_left.1 (L.whole_below h h') (Or.inl hyT))
      · exact Or.inr (L.whole_inter h h' ⟨Or.inl hyT, Or.inl hy⟩)
      · obtain ⟨d', hd⟩ := mem_iUnion.1 hy
        exact absurd (Or.inl hd) (disjoint_left.1 (L.whole_other h h' d') (Or.inl hyT))
  · obtain ⟨δ, hδ, hflat⟩ := (L.second h).exists_flat_socket (!(!h')) q
    obtain ⟨δ₁, hδ₁, hcol⟩ := (L.node h (!h')).root.exists_collar_stage (L.attachedTo_node h (!h'))
      (hoff_of_bulges (L.bulges_node h (!h'))) ((L.second h).isTube_socket _ q)
      (L.hasCollar_node h (!h') q)
    obtain ⟨δ₂, hδ₂, hout⟩ := ((L.second h).isTube_socket (!(!h')) q).exists_circle_mem
      (U := (Uᶜ ∪ L.first.stages ∪ (L.second (!h)).stages ∪
        ⋃ d', (L.node (!h) d').root.stages)ᶜ)
      (((hU.isClosed_compl.union L.first.isClosed_stages).union (L.second (!h)).isClosed_stages
        ).union (isClosed_iUnion_of_finite fun d' => (L.node (!h) d').root.isClosed_stages)
        ).isOpen_compl fun t hm => by
      obtain ⟨h1, h2, h3⟩ := L.second_socket_mem hGU h (!(!h')) q t
      obtain ((hm | hm) | hm) | hm := hm
      exacts [hm h1, h2 (Or.inl (Or.inr hm)), h2 (Or.inr hm),
        (mem_iUnion.1 hm).elim fun d' hd => h3 d' hd]
    refine ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂), fun z w hz hw hm => ?_⟩
    simp only [lt_min_iff] at hz hw
    have hno := hout z w hz.2.2 hw.2.2
    obtain hm | (hm | hm) | hm := hm
    · exact absurd (Or.inl (Or.inl (Or.inl hm))) hno
    · exact absurd (Or.inl (Or.inl (Or.inr hm))) hno
    · exact Or.inl (hflat z w hz.1 hw.1 hm)
    · obtain (hm | hm) | hm := hsub hm
      · exact absurd (Or.inl (Or.inr hm)) hno
      · exact Or.inr ⟨((hcol z w hz.2.1 hw.2.1).1 hm).1, ((hcol z w hz.2.1 hw.2.1).1 hm).2.1⟩
      · exact absurd (Or.inr hm) hno
  · refine (L.eventually_isNullIn_second hU hUi hGU hnull h (!(!h')) q).mono fun η hη => hη.mono ?_
    refine fun y hy => ⟨hUi hy.1, fun hm => ?_⟩
    obtain (hm | (hm | hm) | hm) | hm := hm
    · exact hm hy.1
    · exact hy.2 (Or.inl (Or.inl hm))
    · exact hy.2 (Or.inl (Or.inr (mem_iUnion.2 ⟨h, hm⟩)))
    · obtain (hm | hm) | hm := hsub hm
      exacts [hy.2 (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hm⟩))),
        hy.2 (Or.inr (mem_iUnion₂.2 ⟨_, _, hm⟩)), hy.2 (Or.inr (mem_iUnion.2 ⟨_, hm⟩))]
    · exact hy.2 (Or.inr (mem_iUnion₂.2 ⟨h, h', hm⟩))

/-- **The roots are negligible** in `U` off what is below them and any other part of the levels. -/
theorem isNegligible_node (h h' : Bool) {D : Set M} (hD : IsClosed D)
    (hsub : D ⊆ (L.second (!h)).stages ∪ (L.node h (!h')).root.stages ∪
      ⋃ d', (L.node (!h) d').root.stages) :
    IsNegligible (U \ (L.first.stages ∪ (L.second h).stages ∪ D))
      (L.node h h').root.stages := by
  obtain ⟨h1, h2, h3⟩ := L.node_setting hU hUi hGU hnull h h' hsub
  rw [← sdiff_compl_union hUi]
  exact (L.second h).isNegligible_child (!h') (L.node h h').root (L.attachedTo_node h h')
    (hoff_of_bulges (L.bulges_node h h')) (L.hasCollar_node h h') subset_union_right
    (fun y hy => Or.inr (Or.inl (Or.inr hy)))
    (hU.isClosed_compl.union ((L.first.isClosed_stages.union (L.second h).isClosed_stages).union
      hD)) h1 h2 h3

omit [LocallyPathConnectedSpace M] in
/-- What the meridian lemma for a second stage needs of what is removed. -/
private theorem second_setting (h : Bool) {D : Set M}
    (hsub : D ⊆ (L.second (!h)).stages ∪ ⋃ d', (L.node (!h) d').root.stages) :
    (Uᶜ ∪ (L.first.stages ∪ D)) ∩ (L.second h).stages ⊆ X ∪ L.first.stages ∧
      (∀ q, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
        L.first.socket (!(!h)) q (z, w) ∈ Uᶜ ∪ (L.first.stages ∪ D) →
          w = 0 ∨ (z.im = 0 ∧ w.im = 0)) ∧
      ∀ q, ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn (J.interior M \ (Uᶜ ∪ (L.first.stages ∪ D) ∪
        (L.second h).stages)) (L.first.socket (!(!h)) q) 0 1 ((η : ℂ) * I) := by
  refine ⟨fun y hy => ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨hy | hy | hy, hyT⟩ := hy
    · by_contra hyX
      exact hy (hGU ⟨Or.inl (Or.inr (mem_iUnion.2 ⟨h, hyT⟩)), fun hx => hyX (Or.inl hx)⟩)
    · exact Or.inr hy
    · obtain hy | hy := hsub hy
      · refine Or.inr ?_
        cases h
        exacts [L.second_inter ⟨hyT, hy⟩, L.second_inter ⟨hy, hyT⟩]
      · obtain ⟨d', hd⟩ := mem_iUnion.1 hy
        exact absurd (Or.inr (by rwa [Bool.not_not]))
          (disjoint_left.1 (L.whole_below (!h) d') (Or.inl hd))
  · obtain ⟨δ, hδ, hflat⟩ := L.first.exists_flat_socket (!(!h)) q
    obtain ⟨δ₁, hδ₁, hcol⟩ := (L.second (!h)).exists_collar_stage (L.attachedTo_second (!h))
      (hoff_of_bulges (L.bulges_second (!h))) (L.first.isTube_socket _ q)
      (L.hasCollar_second (!h) q)
    obtain ⟨δ₂, hδ₂, hout⟩ := (L.first.isTube_socket (!(!h)) q).exists_circle_mem
      (U := (Uᶜ ∪ ⋃ d', (L.node (!h) d').root.stages)ᶜ)
      (hU.isClosed_compl.union
        (isClosed_iUnion_of_finite fun d' => (L.node (!h) d').root.isClosed_stages)).isOpen_compl
      fun t hm => by
      obtain ⟨h1, h2⟩ := L.first_socket_mem hGU (!(!h)) q t
      exact hm.elim (fun hm => hm h1) fun hm => (mem_iUnion.1 hm).elim fun d' hd => h2 _ d' hd
    refine ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂), fun z w hz hw hm => ?_⟩
    simp only [lt_min_iff] at hz hw
    have hno := hout z w hz.2.2 hw.2.2
    obtain hm | hm | hm := hm
    · exact absurd (Or.inl hm) hno
    · exact Or.inl (hflat z w hz.1 hw.1 hm)
    · obtain hm | hm := hsub hm
      · exact Or.inr ⟨((hcol z w hz.2.1 hw.2.1).1 hm).1, ((hcol z w hz.2.1 hw.2.1).1 hm).2.1⟩
      · exact absurd (Or.inr hm) hno
  · refine (L.eventually_isNullIn_first hU hUi hGU hnull (!(!h)) q).mono fun η hη => hη.mono ?_
    refine fun y hy => ⟨hUi hy.1, fun hm => ?_⟩
    obtain (hm | hm | hm) | hm := hm
    · exact hm hy.1
    · exact hy.2 (Or.inl (Or.inl hm))
    · obtain hm | hm := hsub hm
      exacts [hy.2 (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hm⟩))),
        hy.2 (Or.inr (mem_iUnion.2 ⟨_, hm⟩))]
    · exact hy.2 (Or.inl (Or.inr (mem_iUnion.2 ⟨h, hm⟩)))

/-- **The second stages are negligible** in `U` off the first and any part of the other side. -/
theorem isNegligible_second (h : Bool) {D : Set M} (hD : IsClosed D)
    (hsub : D ⊆ (L.second (!h)).stages ∪ ⋃ d', (L.node (!h) d').root.stages) :
    IsNegligible (U \ (L.first.stages ∪ D)) (L.second h).stages := by
  obtain ⟨h1, h2, h3⟩ := L.second_setting hU hUi hGU hnull h hsub
  rw [← sdiff_compl_union hUi]
  exact L.first.isNegligible_child (!h) (L.second h) (L.attachedTo_second h)
    (hoff_of_bulges (L.bulges_second h)) (L.hasCollar_second h) subset_union_right
    (fun y hy => Or.inr (Or.inl hy))
    (hU.isClosed_compl.union (L.first.isClosed_stages.union hD)) h1 h2 h3

end Negligible

end StoreyLevels

end DiscEmbedding
