/-
The body of a storey: its parallels die, and it is negligible.
-/
import Canon.Lemmas.DiscEmbedding.Grope.CollarParallels
import Canon.Lemmas.DiscEmbedding.Grope.StoreyMeridian
import Canon.Lemmas.DiscEmbedding.Grope.StoreySet

/-!
# The body of a storey

Push a storey a little in the imaginary fibre direction. The pushed stages miss all stages and the
pushed caps miss the stages, and the pieces still fit, so each imaginary parallel of a circle of
the storey bounds a disc off the stages: it is null-homotopic there, whatever the double point
loops of the caps. So the small loops round each child die by the parallel of the other socket,
and the body is negligible level by level once those round the first stages die. Taking the
complement of a neighbourhood of the storey into the base gives this in thin neighbourhoods.

## Main results

* `DiscEmbedding.HasDyingBody`: parallels die off a body and it is negligible.
* `DiscEmbedding.TubedDiscs.isNegligible_children`: bodies on sockets are negligible.
* `DiscEmbedding.IsStorey.storeyBody_spec`: the body of a storey is closed and dies.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

omit [ChartedSpace HM M] in
/-- A set outside `Y` is negligible in `Y`. -/
theorem isNegligible_of_disjoint {Y C : Set M} (h : Disjoint Y C) : IsNegligible Y C :=
  fun _ hγ => hγ.comp_right (ContinuousMap.inclusion
    (fun _ hy => ⟨hy, disjoint_left.1 h hy⟩ : Y ⊆ Y \ C))

/-- The body of two families and a stage whose open caps miss the stage and the other body. -/
private theorem storeyBody_union {L A B : Set M} {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)}
    (hA : ∀ y ∈ ⋃ d ∈ PA, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1,
      y ∉ L ∪ storeyBody PB B)
    (hB : ∀ y ∈ ⋃ d ∈ PB, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1,
      y ∉ L ∪ storeyBody PA A) :
    storeyBody (PA ∪ PB) (L ∪ A ∪ B) = L ∪ storeyBody PA A ∪ storeyBody PB B := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨(h | h) | h, hno⟩
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr ⟨h, fun h' => hno (biUnion_subset_biUnion_left
      subset_union_left h')⟩), Or.inr ⟨h, fun h' => hno (biUnion_subset_biUnion_left
      subset_union_right h')⟩]
  · intro y hy
    refine ⟨union_subset_union (union_subset_union_right _ sdiff_subset) sdiff_subset hy,
      fun h => ?_⟩
    rw [biUnion_union] at h
    obtain h | h := h <;> obtain (hy | hy) | hy := hy
    exacts [hA y h (Or.inl hy), hy.2 h, hA y h (Or.inr hy), hB y h (Or.inl hy),
      hB y h (Or.inr hy), hy.2 h]

/-- What a family of framed circles sees of the body `G` of a storey `S` on them: near each, `G`
is the circles or their collar; imaginary parallels die off `G`; and `G` is negligible once small
loops round it die near the circles. -/
structure HasDyingBody (J : ModelWithCorners ℝ EM HM) {κ : Type*} (C : κ → ℂ × ℂ → M)
    (S G : Set M) : Prop where
  /-- Near the circles the body is their cores or their collar. -/
  near : G ⊆ (⋃ k, range fun s : ℝ => C k ((s : ℂ), 0)) ∨
    ∀ k, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      (C k (z, w) ∈ G ↔ z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re)
  /-- The imaginary parallels die off the body and sets meeting the storey in the circles only. -/
  null : ∀ Z : Set M, IsClosed Z → Z ∩ S ⊆ (⋃ k, range fun s : ℝ => C k ((s : ℂ), 0)) →
    (∀ k, MeetsInRealFibres (C k) Z) →
    ∀ k, ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn (J.interior M \ (Z ∪ G)) (C k) 0 1 ((η : ℂ) * I)
  /-- The body is negligible off such a set through the circles when its small loops die near
  them. -/
  negligible : ∀ Z : Set M, IsClosed Z → Z ∩ S ⊆ (⋃ k, range fun s : ℝ => C k ((s : ℂ), 0)) →
    (∀ k, (range fun s : ℝ => C k ((s : ℂ), 0)) ⊆ Z) →
    (∀ k, ∀ δ > (0 : ℝ), ∃ x ρ : ℝ, |x| < δ ∧ 0 < ρ ∧ ρ < δ ∧
      (C k ((x : ℂ), (ρ : ℂ)) ∈ G →
        HasNullMeridianAt (J.interior M \ Z) G (C k ((x : ℂ), (ρ : ℂ))))) →
    IsNegligible (J.interior M \ Z) G

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M]

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- The sockets of a kind meet the punctured torus of a pair in its own socket. -/
theorem TubedDiscs.mem_core_socket_of_mem_punctured {ι : Type*} (T : TubedDiscs J M ι) {s : Bool}
    {q : {pq // pq ∈ T.pairs}} {y : M} (hy : y ∈ T.punctured q.1)
    (hyq : y ∈ ⋃ q, range fun t : ℝ => T.socket s q ((t : ℂ), 0)) :
    y ∈ range fun t : ℝ => T.socket s q ((t : ℂ), 0) := by
  obtain ⟨q', hq'⟩ := mem_iUnion.1 hyq
  obtain rfl : q' = q := Subtype.ext (T.eq_of_mem_tube_or_punctured q'.2 q.2
    (Or.inr (T.core_socket_subset s q' hq').1) (Or.inr hy))
  exact hq'

omit [LocallyPathConnectedSpace M] in
/-- A storey on the sockets of a kind meets the tori in these sockets, in real fibres. -/
theorem IsStorey.mem_core_of_mem_torus {Y : Set M} {κ : Type u} [Finite κ] {T : TubedDiscs J M κ}
    {s : Bool} {n : ℕ} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {A : Set M}
    (h : IsStorey J Y (T.socket s) n P A) (hY : (⋃ j, T.stage j) ⊆ Y)
    (q : {pq // pq ∈ T.pairs}) (z : ℂ) (hz : z ∈ puncturedPlane T.tubeRadius)
    (hm : T.torus q.1 (z, 0) ∈ A) :
    ∃ s', T.torus q.1 (z, 0) ∈ (range fun t : ℝ => T.socket s' q ((t : ℂ), 0)) ∧
      MeetsInRealFibres (T.socket s' q) A := by
  obtain ⟨δ, hδ, hδA⟩ := h.exists_collar (fun q => T.isTube_socket s q) q
  refine ⟨s, T.mem_core_socket_of_mem_punctured ⟨z, hz, rfl⟩ (h.inter_eq_cores.subset ⟨hm, hY ?_⟩),
    δ, hδ, fun a b ha hb hab => (hδA a b ha hb hab).2.1⟩
  exact mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl, Or.inr ⟨z, hz, rfl⟩⟩)⟩

omit [LocallyPathConnectedSpace M] in
/-- **Bodies on the sockets of a stage are negligible** off the stage, and off any closed set
missing both sub-storeys: the small loops round each die with a parallel of the other socket. -/
theorem TubedDiscs.isNegligible_children {κ : Type u} [Finite κ] (T : TubedDiscs J M κ)
    {X : Set M}
    {n : ℕ} {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {A B GA GB : Set M}
    (hA : IsStorey J (X ∪ ⋃ j, T.stage j) (T.socket true) n PA A)
    (hB : IsStorey J ((X ∪ ⋃ j, T.stage j) ∪ A) (T.socket false) n PB B)
    (hGAc : IsClosed GA) (hGBc : IsClosed GB) (hGAS : GA ⊆ A) (hGBS : GB ⊆ B)
    (hAG : HasDyingBody J (T.socket true) A GA) (hBG : HasDyingBody J (T.socket false) B GB)
    {Z : Set M} (hZ : IsClosed Z) (hdisj : Disjoint Z (A ∪ B)) :
    IsNegligible (J.interior M \ (Z ∪ ⋃ j, T.stage j)) GA ∧
      IsNegligible (J.interior M \ (Z ∪ (⋃ j, T.stage j) ∪ GA)) GB := by
  have hstages : IsClosed (⋃ j, T.stage j) := isClosed_iUnion_of_finite fun j => T.isClosed_stage j
  have hAtorus := hA.mem_core_of_mem_torus subset_union_right
  have hBtorus := hB.mem_core_of_mem_torus (subset_union_right.trans subset_union_left)
  have hAc := hA.isCompact.isClosed
  have hBc := hB.isCompact.isClosed
  have hstage : ∀ {q}, q ∈ T.pairs → ∀ {y}, y ∈ T.tube q ∪ T.punctured q →
      y ∈ ⋃ j, T.stage j := fun hq y hy =>
    mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, hq, rfl, hy⟩)⟩
  have hsockAB : ∀ (s : Bool) (q : {pq // pq ∈ T.pairs}),
      (range fun t : ℝ => T.socket s q ((t : ℂ), 0)) ⊆ A ∪ B := fun s q y hy => by
    cases s
    exacts [Or.inr (hB.inter_eq_cores.superset (mem_iUnion.2 ⟨q, hy⟩)).1,
      Or.inl (hA.inter_eq_cores.superset (mem_iUnion.2 ⟨q, hy⟩)).1]
  have hAs : A ∩ (⋃ j, T.stage j) ⊆ ⋃ q, range fun t : ℝ => T.socket true q ((t : ℂ), 0) :=
    fun y hy => hA.inter_eq_cores.subset ⟨hy.1, Or.inr hy.2⟩
  have hBs : B ∩ (⋃ j, T.stage j) ⊆ ⋃ q, range fun t : ℝ => T.socket false q ((t : ℂ), 0) :=
    fun y hy => hB.inter_eq_cores.subset ⟨hy.1, Or.inl (Or.inr hy.2)⟩
  have hZsock : ∀ (s : Bool) (q : {pq // pq ∈ T.pairs}), ∃ δ > (0 : ℝ), ∀ z w : ℂ,
      |z.im| < δ → ‖w‖ < δ → T.socket s q (z, w) ∉ Z := fun s q => by
    obtain ⟨δ, hδ, hout⟩ := (T.isTube_socket s q).exists_circle_mem hZ.isOpen_compl
      fun t ht => disjoint_left.1 hdisj ht (hsockAB s q ⟨t, rfl⟩)
    exact ⟨δ, hδ, hout⟩
  have hfib : ∀ (s : Bool) (q : {pq // pq ∈ T.pairs}),
      MeetsInRealFibres (T.socket s q) (Z ∪ ⋃ j, T.stage j) := fun s q => by
    obtain ⟨δ, hδ, hout⟩ := hZsock s q
    obtain ⟨δ', hδ', hflat⟩ := T.exists_flat_socket s q
    exact MeetsInRealFibres.union ⟨δ, hδ, fun z w hz hw hm => absurd hm (hout z w hz hw)⟩
      ⟨δ', hδ', fun z w hz hw hm => by simp [hflat z w hz hw hm]⟩
  have hcores : ∀ (s : Bool) (q : {pq // pq ∈ T.pairs}),
      (range fun t : ℝ => T.socket s q ((t : ℂ), 0)) ⊆ ⋃ j, T.stage j := fun s q y hy =>
    hstage q.2 (Or.inr (T.core_socket_subset s q hy).1)
  have hlow : ∀ (s : Bool) (q : {pq // pq ∈ T.pairs}) {G : Set M} {Q : M → Prop},
      G ⊆ (⋃ q, range fun t : ℝ => T.socket s q ((t : ℂ), 0)) → ∀ δ > (0 : ℝ), ∃ x ρ : ℝ,
        |x| < δ ∧ 0 < ρ ∧ ρ < δ ∧ (T.socket s q ((x : ℂ), (ρ : ℂ)) ∈ G →
          Q (T.socket s q ((x : ℂ), (ρ : ℂ)))) := fun s q {G Q} hsub δ hδ => by
    obtain ⟨δ', hδ', hflat⟩ := T.exists_flat_socket s q
    have hm : 0 < min δ δ' / 2 := half_pos (lt_min hδ hδ')
    refine ⟨0, min δ δ' / 2, by simpa using hδ, hm,
      (half_lt_self (lt_min hδ hδ')).trans_le (min_le_left _ _), fun h => ?_⟩
    obtain ⟨q', hq'⟩ := mem_iUnion.1 (hsub h)
    have h0 := hflat _ _ (by simpa using hδ') (by
      rw [norm_real, Real.norm_of_nonneg hm.le]
      exact (half_lt_self (lt_min hδ hδ')).trans_le (min_le_right _ _)) (hcores s q' hq')
    rw [ofReal_eq_zero] at h0
    exact absurd h0 hm.ne'
  have hA' : IsNegligible (J.interior M \ (Z ∪ ⋃ j, T.stage j)) GA := by
    refine hAG.negligible _ (hZ.union hstages) ?_
      (fun q => (hcores true q).trans subset_union_right) fun q δ hδ => ?_
    · rintro y ⟨hy | hy, hyA⟩
      exacts [absurd (Or.inl hyA) (disjoint_left.1 hdisj hy),
        hA.inter_eq_cores.subset ⟨hyA, Or.inr hy⟩]
    obtain hsub | hflat := hAG.near
    · exact hlow true q hsub δ hδ
    obtain ⟨x, ρ, hx, hρ, hρδ, hnull⟩ := T.exists_hasNullMeridianAt_socket true q
      (hZ.union hstages) hGAc (hflat q) (fun t ht => T.socket_not_crossing true q
        (T.mem_core_socket_of_mem_punctured
        (T.core_socket_subset false q ⟨t, rfl⟩).1 (hAs ⟨hGAS ht, hcores false q ⟨t, rfl⟩⟩)))
      (by
        obtain ⟨δ, hδ, hout⟩ := hZsock false q
        obtain ⟨δ', hδ', hflat⟩ := T.exists_flat_socket false q
        refine ⟨min δ δ', lt_min hδ hδ', fun z w hz hw hm => Or.inl ?_⟩
        obtain hm | hm := hm
        · exact absurd hm
            (hout z w (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)))
        · exact hflat z w (hz.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) hm)
      ((hBG.null (Z ∪ (⋃ j, T.stage j) ∪ GA) ((hZ.union hstages).union hGAc) (by
          rintro y ⟨(hy | hy) | hy, hyB⟩
          exacts [absurd (Or.inr hyB) (disjoint_left.1 hdisj hy),
            hB.inter_eq_cores.subset ⟨hyB, Or.inl (Or.inr hy)⟩,
            hB.inter_eq_cores.subset ⟨hyB, Or.inr (hGAS hy)⟩])
        (fun q => (hfib false q).union
          ((T.meetsInRealFibres_socket_of_torus false q hAc (hAtorus q)).mono hGAS)) q).mono
          fun η h => h.mono (sdiff_subset_sdiff_right subset_union_left))
      hδ
    exact ⟨x, ρ, hx, hρ, hρδ, fun _ => hnull⟩
  have hB' : IsNegligible (J.interior M \ (Z ∪ (⋃ j, T.stage j) ∪ GA)) GB := by
    refine hBG.negligible _ ((hZ.union hstages).union hGAc) ?_
      (fun q => ((hcores false q).trans subset_union_right).trans subset_union_left)
      fun q δ hδ => ?_
    · rintro y ⟨(hy | hy) | hy, hyB⟩
      exacts [absurd (Or.inr hyB) (disjoint_left.1 hdisj hy),
        hB.inter_eq_cores.subset ⟨hyB, Or.inl (Or.inr hy)⟩,
        hB.inter_eq_cores.subset ⟨hyB, Or.inr (hGAS hy)⟩]
    obtain hsub | hflat := hBG.near
    · exact hlow false q hsub δ hδ
    obtain ⟨x, ρ, hx, hρ, hρδ, hnull⟩ := T.exists_hasNullMeridianAt_socket false q
      ((hZ.union hstages).union hGAc) hGBc (hflat q) (fun t ht => T.socket_not_crossing false q
        (T.mem_core_socket_of_mem_punctured
        (T.core_socket_subset true q ⟨t, rfl⟩).1 (hBs ⟨hGBS ht, hcores true q ⟨t, rfl⟩⟩)))
      (by
        obtain ⟨δ, hδ, hout⟩ := hZsock true q
        obtain ⟨δ', hδ', hflat⟩ := T.exists_flat_socket true q
        obtain ⟨δ'', hδ'', hcA⟩ := hA.exists_collar (fun q => T.isTube_socket true q) q
        refine ⟨min δ (min δ' δ''), lt_min hδ (lt_min hδ' hδ''), fun z w hz hw hm => ?_⟩
        simp only [lt_min_iff] at hz hw
        obtain (hm | hm) | hm := hm
        · exact absurd hm (hout z w hz.1 hw.1)
        · exact Or.inl (hflat z w hz.2.1 hw.2.1 hm)
        · obtain ⟨h1, h2, -⟩ := hcA z w hz.2.2 hw.2.2 (hGAS hm)
          exact Or.inr ⟨h1, h2⟩)
      ((hAG.null (Z ∪ (⋃ j, T.stage j) ∪ GB) ((hZ.union hstages).union hGBc) (by
          rintro y ⟨(hy | hy) | hy, hyA⟩
          · exact absurd (Or.inl hyA) (disjoint_left.1 hdisj hy)
          · exact hA.inter_eq_cores.subset ⟨hyA, Or.inr hy⟩
          · obtain ⟨q', hq'⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hGBS hy, Or.inr hyA⟩)
            exact hA.inter_eq_cores.subset ⟨hyA, Or.inr (hcores false q' hq')⟩)
        (fun q => (hfib true q).union
          ((T.meetsInRealFibres_socket_of_torus true q hBc (hBtorus q)).mono hGBS)) q).mono
          fun η h => h.mono (sdiff_subset_sdiff_right (by
            rintro y ((hy | hy) | hy)
            exacts [Or.inl (Or.inl hy), Or.inr hy, Or.inl (Or.inr hy)])))
      hδ
    exact ⟨x, ρ, hx, hρ, hρδ, fun _ => hnull⟩
  exact ⟨hA', hB'⟩

omit [LocallyPathConnectedSpace M] in
/-- **The body over a stage** is the stage with the bodies of the two sub-storeys, when the caps
are attached to these. -/
theorem TubedDiscs.storeyBody_stage {κ : Type u} (T : TubedDiscs J M κ) {X : Set M} {n : ℕ}
    {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {A B : Set M}
    (hB : IsStorey J ((X ∪ ⋃ j, T.stage j) ∪ A) (T.socket false) n PB B)
    (hAcaps : ∀ d ∈ PA, d.2.AttachedTo ((X ∪ ⋃ j, T.stage j) ∪ storeyBody PA A) ∧
      d.2.support ⊆ A)
    (hBcaps : ∀ d ∈ PB, d.2.AttachedTo (((X ∪ ⋃ j, T.stage j) ∪ A) ∪ storeyBody PB B) ∧
      d.2.support ⊆ B) :
    storeyBody (PA ∪ PB) ((⋃ j, T.stage j) ∪ A ∪ B) =
      (⋃ j, T.stage j) ∪ storeyBody PA A ∪ storeyBody PB B := by
  set GA := storeyBody PA A
  set GB := storeyBody PB B
  have hGAS : GA ⊆ A := sdiff_subset
  have hGBS : GB ⊆ B := sdiff_subset
  have hGBA : GB ∩ A ⊆ ⋃ j, T.stage j := fun y hy => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hGBS hy.1, Or.inr hy.2⟩)
    exact mem_iUnion.2 ⟨_, T.mem_stage_iff.2
      (Or.inr ⟨_, q.2, rfl, Or.inr (T.core_socket_subset false q hq).1⟩)⟩
  set O : Set (Σ ι : Type u, PlumbedDiscs J M ι) → Set M := fun P =>
    ⋃ d ∈ P, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1
  have hopenA : ∀ {y}, y ∈ O PA → y ∈ A ∧ y ∉ X ∪ (⋃ j, T.stage j) ∪ GA ∪ GB := fun {y} hy => by
    simp only [O, mem_iUnion] at hy
    obtain ⟨d, hd, i, x, hx, rfl⟩ := hy
    obtain ⟨hatt, hsub⟩ := hAcaps d hd
    have hxA := hsub (mem_iUnion.2 ⟨i, x, ball_subset_closedBall hx, rfl⟩)
    have hno := fun h => (mem_ball_zero_iff.1 hx).ne
      ((hatt i x (ball_subset_closedBall hx)).1 h)
    refine ⟨hxA, ?_⟩
    rintro (h | h)
    exacts [hno (h.imp_left id), hno (Or.inl (Or.inr (hGBA ⟨h, hxA⟩)))]
  have hopenB : ∀ {y}, y ∈ O PB → y ∈ B ∧ y ∉ X ∪ (⋃ j, T.stage j) ∪ GA ∪ GB := fun {y} hy => by
    simp only [O, mem_iUnion] at hy
    obtain ⟨d, hd, i, x, hx, rfl⟩ := hy
    obtain ⟨hatt, hsub⟩ := hBcaps d hd
    have hno := fun h => (mem_ball_zero_iff.1 hx).ne
      ((hatt i x (ball_subset_closedBall hx)).1 h)
    refine ⟨hsub (mem_iUnion.2 ⟨i, x, ball_subset_closedBall hx, rfl⟩), ?_⟩
    rintro ((h | h) | h)
    exacts [hno (Or.inl (Or.inl h)), hno (Or.inl (Or.inr (hGAS h))), hno (Or.inr h)]
  refine storeyBody_union (fun y h1 h2 => ?_) fun y h1 h2 => ?_
  · exact (hopenA h1).2 (h2.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr)
  · exact (hopenB h1).2
      (h2.elim (fun h => Or.inl (Or.inl (Or.inr h))) fun h => Or.inl (Or.inr h))

/-- **The body of a storey.** The body is closed, the caps are attached to it, and near the
circles it is the circles alone or their collar. The small imaginary parallels of the circles are
null-homotopic off it and off any closed set which meets the storey only in the circles, in real
fibre coordinates; off such a set containing the circles it is negligible when its small loops die
near the circles. -/
theorem IsStorey.storeyBody_spec {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k)) :
    IsClosed (storeyBody P S) ∧ P.Finite ∧
      (∀ d ∈ P, d.2.IsBalancedSelf ∧ d.2.AttachedTo (X ∪ storeyBody P S) ∧ d.2.support ⊆ S) ∧
      HasDyingBody J C S (storeyBody P S) := by
  induction h with
  | @caps X κ _ C D hX hcol hD =>
    set S := D.support
    have hG : storeyBody {⟨κ, D⟩} S = ⋃ i, D.rim i := by
      ext y
      simp only [storeyBody, mem_singleton_iff, iUnion_iUnion_eq_left, Set.mem_sdiff, mem_iUnion,
        mem_image, not_exists, not_and]
      constructor
      · rintro ⟨hy, hno⟩
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
        obtain h1 | h1 := (mem_closedBall_zero_iff.1 hx).lt_or_eq
        exacts [absurd rfl (hno i x (mem_ball_zero_iff.2 h1)),
          ⟨i, x, mem_sphere_zero_iff_norm.2 h1, rfl⟩]
      · rintro ⟨i, x, hx, rfl⟩
        refine ⟨mem_iUnion.2 ⟨i, x, sphere_subset_closedBall hx, rfl⟩, fun j x' hx' he => ?_⟩
        have h1 := (hX i x (sphere_subset_closedBall hx)).2 (mem_sphere_zero_iff_norm.1 hx)
        beta_reduce at he
        rw [← he] at h1
        exact ((mem_ball_zero_iff.1 hx').ne) ((hX j x' (ball_subset_closedBall hx')).1 h1)
    have hrimX : (⋃ i, D.rim i) ⊆ X := iUnion_subset fun i => by
      rintro _ ⟨x, hx, rfl⟩
      exact (hX i x (sphere_subset_closedBall hx)).2 (mem_sphere_zero_iff_norm.1 hx)
    have hcores : storeyBody {⟨κ, D⟩} S = ⋃ k, range fun s : ℝ => C k ((s : ℂ), 0) := by
      rw [hG]; exact iUnion_congr fun i => (hcol i).rim_eq
    have hGc : IsClosed (storeyBody {⟨κ, D⟩} S) := by
      rw [hG]
      exact isClosed_iUnion_of_finite fun i => ((isCompact_sphere 0 1).image_of_continuousOn
        ((D.contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx =>
          ⟨closedBall_subset_ball one_lt_two (sphere_subset_closedBall hx),
            mem_ball_self D.radius_pos⟩)).isClosed
    refine ⟨?_, finite_singleton _, fun d hd => ?_, ⟨Or.inl hcores.subset,
      fun Z hZ hZS hZC k => ?_, fun Z _ _ hcore _ => isNegligible_of_disjoint ?_⟩⟩
    · exact hGc
    · obtain rfl : d = ⟨κ, D⟩ := hd
      exact ⟨hD, by rw [hG, union_eq_left.2 hrimX]; exact hX, subset_rfl⟩
    · -- the pushed caps
      rw [hcores]
      have hfull : ∀ k, MeetsInRealFibres (C k) S := fun k => by
        obtain ⟨δ, hδ, hc⟩ := D.exists_collar (hC k) (hcol k)
        exact ⟨δ, hδ, fun z w hz hw hm => (hc z w hz hw hm).2.1⟩
      have hclosed : IsClosed (Z ∪ ⋃ k, range fun s : ℝ => C k ((s : ℂ), 0)) :=
        hZ.union (hcores ▸ hGc)
      have hZS' : (Z ∪ ⋃ k, range fun s : ℝ => C k ((s : ℂ), 0)) ∩ S ⊆
          ⋃ k, range fun s : ℝ => C k ((s : ℂ), 0) := fun y ⟨hy, hyS⟩ =>
        hy.elim (fun h => hZS ⟨h, hyS⟩) id
      have hZC' := (hZC k).union ((hfull k).mono (hcores.superset.trans sdiff_subset))
      clear hZS hZC hfull hcores
      generalize hW : (Z ∪ ⋃ k, range fun s : ℝ => C k ((s : ℂ), 0)) = W at hclosed hZS' hZC' ⊢
      obtain ⟨δ, hδ, hnull⟩ := (hcol k).isNullIn_core
      have hmeet : ∀ x ∈ closedBall (0 : ℂ) 1, D.toFun k (x, 0) ∈ W → ‖x‖ = 1 := fun x hx hxZ => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hZS' ⟨hxZ, mem_iUnion.2 ⟨k, x, hx, rfl⟩⟩)
        rw [← (hcol j).rim_eq] at hj
        obtain ⟨y, hy, hye⟩ := hj
        refine (hX k x hx).1 ?_
        rw [← hye]
        exact (hX j y (sphere_subset_closedBall hy)).2 (mem_sphere_zero_iff_norm.1 hy)
      filter_upwards [D.eventually_pushed_disc_notMem (hcol k) (isCompact_closedBall 0 1) subset_rfl
        hclosed hmeet hZC',
        nhdsWithin_le_nhds ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
          ((gt_mem_nhds hδ).and (gt_mem_nhds D.radius_pos)))] with η hη hηs
      have hdom : ∀ x : closedBall (0 : ℂ) 1,
          ((x : ℂ), (η : ℂ) * I) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun x =>
        ⟨closedBall_subset_ball one_lt_two x.2, by simpa using hηs.2⟩
      refine hnull η hηs.1 ⟨fun x => ⟨D.toFun k (x, (η : ℂ) * I),
        D.mem_interior k _ (hdom x), by simpa using hη x x.2⟩,
          ((D.contMDiffOn k).continuousOn.comp_continuous (by fun_prop) hdom).subtype_mk _⟩
        fun x => rfl
    · rw [disjoint_right]
      exact fun y hy hy' => hy'.2 (iUnion_subset hcore (hcores.subset hy))
  | @stage X κ _ C n A B PA PB T hX hcol hoff hself hA hB ihA ihB =>
    have hAtorus := hA.mem_core_of_mem_torus subset_union_right
    have hBtorus := hB.mem_core_of_mem_torus (subset_union_right.trans subset_union_left)
    obtain ⟨hGAc, hAfin, hAcaps, hAG⟩ :=
      ihA fun q => T.isTube_socket true q
    obtain ⟨hGBc, hBfin, hBcaps, hBG⟩ :=
      ihB fun q => T.isTube_socket false q
    set GA := storeyBody PA A with hGA
    set GB := storeyBody PB B with hGB
    have hGAS : GA ⊆ A := sdiff_subset
    have hGBS : GB ⊆ B := sdiff_subset
    have hstages : IsClosed (⋃ j, T.stage j) :=
      isClosed_iUnion_of_finite fun j => T.isClosed_stage j
    have hsockX : ∀ (s : Bool) {y : M},
        y ∈ (⋃ q, range fun t : ℝ => T.socket s q ((t : ℂ), 0)) → y ∉ X := fun s y hy hyX => by
      obtain ⟨q, hy⟩ := mem_iUnion.1 hy
      exact disjoint_left.1 (hoff _ q.2) (Or.inr (T.core_socket_subset s q hy).1) hyX
    have hstage : ∀ {q}, q ∈ T.pairs → ∀ {y}, y ∈ T.tube q ∪ T.punctured q →
        y ∈ ⋃ j, T.stage j := fun hq y hy =>
      mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, hq, rfl, hy⟩)⟩
    have hAs : A ∩ (⋃ j, T.stage j) ⊆ ⋃ q, range fun t : ℝ => T.socket true q ((t : ℂ), 0) :=
      fun y hy => hA.inter_eq_cores.subset ⟨hy.1, Or.inr hy.2⟩
    have hBs : B ∩ (⋃ j, T.stage j) ⊆ ⋃ q, range fun t : ℝ => T.socket false q ((t : ℂ), 0) :=
      fun y hy => hB.inter_eq_cores.subset ⟨hy.1, Or.inl (Or.inr hy.2)⟩
    have hAc := hA.isCompact.isClosed
    have hBc := hB.isCompact.isClosed
    have hGBA : GB ∩ A ⊆ ⋃ j, T.stage j := fun y hy => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hGBS hy.1, Or.inr hy.2⟩)
      exact hstage q.2 (Or.inr (T.core_socket_subset false q hq).1)
    have hbody := T.storeyBody_stage hB (fun d hd => (hAcaps d hd).2)
      fun d hd => (hBcaps d hd).2
    rw [hbody]
    refine ⟨(hstages.union hGAc).union hGBc, hAfin.union hBfin, ?_,
      ⟨Or.inr fun k => ?_, fun Z hZ hZS hZC k => ?_, fun Z hZ hZS hZcore hmer => ?_⟩⟩
    · rintro d (hd | hd)
      · obtain ⟨hbal, hatt, hsub⟩ := hAcaps d hd
        refine ⟨hbal, fun i x hx => ⟨fun hm => ?_, fun h1 => ?_⟩,
          hsub.trans (subset_union_right.trans subset_union_left)⟩
        · by_contra hne
          have hxA := hsub (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
          obtain hm | (hm | hm) | hm := hm
          · exact hne ((hatt i x hx).1 (Or.inl (Or.inl hm)))
          · exact hne ((hatt i x hx).1 (Or.inl (Or.inr hm)))
          · exact hne ((hatt i x hx).1 (Or.inr hm))
          · exact hne ((hatt i x hx).1 (Or.inl (Or.inr (hGBA ⟨hm, hxA⟩))))
        · obtain (hm | hm) | hm := (hatt i x hx).2 h1
          exacts [Or.inl hm, Or.inr (Or.inl (Or.inl hm)), Or.inr (Or.inl (Or.inr hm))]
      · obtain ⟨hbal, hatt, hsub⟩ := hBcaps d hd
        refine ⟨hbal, fun i x hx => ⟨fun hm => (hatt i x hx).1 ?_, fun h1 => ?_⟩,
          hsub.trans subset_union_right⟩
        · obtain hm | (hm | hm) | hm := hm
          exacts [Or.inl (Or.inl (Or.inl hm)), Or.inl (Or.inl (Or.inr hm)),
            Or.inl (Or.inr (hGAS hm)), Or.inr hm]
        · have hxB := hsub (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
          obtain ((hm | hm) | hm) | hm := (hatt i x hx).2 h1
          · exact Or.inl hm
          · exact Or.inr (Or.inl (Or.inl hm))
          · obtain ⟨q, hq⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hxB, Or.inr hm⟩)
            exact Or.inr (Or.inl (Or.inl (hstage q.2 (Or.inr (T.core_socket_subset false q hq).1))))
          · exact Or.inr (Or.inr hm)
    · -- near a circle the body is the collar
      obtain ⟨δ, hδ, hS⟩ := (IsStorey.stage T hX hcol hoff hself hA hB).exists_collar hC k
      obtain ⟨δ', hδ', hc⟩ := T.exists_collar_stage hX hoff (hC k) (hcol k)
      exact ⟨min δ δ', lt_min hδ hδ', fun z w hz hw => ⟨fun hm => hS z w
        (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
        (union_subset_union (union_subset_union_right _ hGAS) hGBS hm), fun h => Or.inl (Or.inl
          ((hc z w (hz.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _))).2 h))⟩⟩
    · -- the parallels die
      -- where `Z` and the two sub-storeys meet the stages
      have hZX : ∀ y ∈ Z, y ∈ (⋃ j, T.stage j) ∪ A ∪ B → y ∈ X := fun y hy hyS => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hZS ⟨hy, hyS⟩)
        rw [← (hcol j).rim_eq, ← T.stage_inter_eq_rim hX hoff j] at hj
        exact hj.2
      -- the pushed stage misses everything
      have hWs : (Z ∪ A ∪ GB) ∩ (⋃ j, T.stage j) ⊆
          X ∪ ⋃ (s : Bool) (q), range fun t : ℝ => T.socket s q ((t : ℂ), 0) := by
        rintro y ⟨(hy | hy) | hy, hys⟩
        exacts [Or.inl (hZX y hy (Or.inl (Or.inl hys))),
          Or.inr (mem_iUnion.2 ⟨true, hAs ⟨hy, hys⟩⟩),
          Or.inr (mem_iUnion.2 ⟨false, hBs ⟨hGBS hy, hys⟩⟩)]
      have hZsock : ∀ s q, MeetsInRealFibres (T.socket s q) Z := fun s q => by
        obtain ⟨δ, hδ, hout⟩ := (T.isTube_socket s q).exists_circle_mem hZ.isOpen_compl
          fun t ht => hsockX s (mem_iUnion.2 ⟨q, t, rfl⟩)
            (hZX _ ht (Or.inl (Or.inl (hstage q.2 (Or.inr (T.core_socket_subset s q ⟨t, rfl⟩).1)))))
        exact ⟨δ, hδ, fun z w hz hw hm => absurd hm (hout z w hz hw)⟩
      have hABC : MeetsInRealFibres (C k) (A ∪ GB) := by
        have hno : ∀ t : ℝ, C k ((t : ℂ), 0) ∉ A ∪ GB := fun t hm => by
          have hk : C k ((t : ℂ), 0) ∈ T.rim k := (hcol k).rim_eq.superset ⟨t, rfl⟩
          rw [← T.stage_inter_eq_rim hX hoff k] at hk
          obtain hm | hm := hm
          exacts [hsockX true (hAs ⟨hm, mem_iUnion.2 ⟨k, hk.1⟩⟩) hk.2,
            hsockX false (hBs ⟨hGBS hm, mem_iUnion.2 ⟨k, hk.1⟩⟩) hk.2]
        obtain ⟨δ, hδ, hout⟩ := (hC k).exists_circle_mem (hAc.union hGBc).isOpen_compl hno
        exact ⟨δ, hδ, fun z w hz hw hm => absurd hm (hout z w hz hw)⟩
      -- the second sub-storey sees only real fibres in what is below it
      have hBbase : ∀ q, MeetsInRealFibres (T.socket false q) (Z ∪ (⋃ j, T.stage j) ∪ A) :=
          fun q => by
        refine ((hZsock false q).union ?_).union ?_
        · obtain ⟨δ, hδ, hflat⟩ := T.exists_flat_socket false q
          exact ⟨δ, hδ, fun z w hz hw hm => by simp [hflat z w hz hw hm]⟩
        · exact T.meetsInRealFibres_socket_of_torus false q hAc (hAtorus q)
      have hBnull' := hBG.null (Z ∪ (⋃ j, T.stage j) ∪ A) ((hZ.union hstages).union hAc) (by
        rintro y ⟨(hy | hy) | hy, hyB⟩
        · exact hB.inter_eq_cores.subset ⟨hyB, Or.inl (Or.inl (hZX y hy (Or.inr hyB)))⟩
        · exact hB.inter_eq_cores.subset ⟨hyB, Or.inl (Or.inr hy)⟩
        · exact hB.inter_eq_cores.subset ⟨hyB, Or.inr hy⟩) hBbase
      refine (T.eventually_isNullIn_collar hX hoff (hcol k) ((hZ.union hAc).union hGBc) hWs
        (((hZC k).union hABC).mono (union_assoc _ _ _).subset)
        (fun s q => ((hZsock s q).union
          (T.meetsInRealFibres_socket_of_torus s q hAc (hAtorus q))).union
            ((T.meetsInRealFibres_socket_of_torus s q hBc (hBtorus q)).mono hGBS))
        fun q => (hBnull' q).mono fun η h => h.mono ?_).mono fun η h => h.mono ?_
      all_goals refine sdiff_subset_sdiff_right ?_
      · exact fun y hy => hy.elim
          (fun h => (h.elim (fun h => h.elim (Or.inl ∘ Or.inl ∘ Or.inl) (Or.inl ∘ Or.inr)) Or.inr))
          (fun h => Or.inl (Or.inl (Or.inr h)))
      · rintro y (hy | (hy | hy) | hy)
        exacts [Or.inl (Or.inl (Or.inl hy)), Or.inr hy, Or.inl (Or.inl (Or.inr (hGAS hy))),
          Or.inl (Or.inr hy)]
    · -- the levels are negligible, the stages first
      have hZX : ∀ y ∈ Z, y ∈ (⋃ j, T.stage j) ∪ A ∪ B → y ∈ X := fun y hy hyS => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hZS ⟨hy, hyS⟩)
        rw [← (hcol j).rim_eq, ← T.stage_inter_eq_rim hX hoff j] at hj
        exact hj.2
      have hdisj : Disjoint Z (A ∪ B) := disjoint_left.2 fun y hy hyAB => by
        have hyX := hZX y hy (hyAB.elim (fun h => Or.inl (Or.inr h)) Or.inr)
        obtain h | h := hyAB
        exacts [hsockX true (hA.inter_eq_cores.subset ⟨h, Or.inl hyX⟩) hyX,
          hsockX false (hB.inter_eq_cores.subset ⟨h, Or.inl (Or.inl hyX)⟩) hyX]
      obtain ⟨hA', hB'⟩ := T.isNegligible_children hA hB hGAc hGBc hGAS hGBS hAG hBG hZ hdisj
      -- the stages
      have hW : IsOpen (J.interior M \ Z) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hZ
      have hrim : ∀ i, T.rim i ⊆ Z := fun i => (hcol i).rim_eq ▸ hZcore i
      have hstageW : ∀ i, T.stage i \ T.rim i ⊆ (J.interior M \ Z) ∩ ⋃ j, T.stage j := fun i y hy =>
        ⟨⟨T.stage_subset_interior i hy.1, fun hyZ => hy.2 (by
          rw [← T.stage_inter_eq_rim hX hoff i]
          exact ⟨hy.1, hZX y hyZ (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hy.1⟩)))⟩)⟩,
          mem_iUnion.2 ⟨i, hy.1⟩⟩
      have hflatS : ∀ i, ∀ y ∈ T.stage i \ T.rim i, IsFlatAt (⋃ j, T.stage j) y := fun i y hy =>
        T.isFlatAt_stage hy.1 hy.2
      refine IsNegligible.union_children (isNegligible_of_hasNullMeridianAt hW
        (hstages.preimage continuous_subtype_val) (fun y hy => ?_) fun y hy => ?_) hA' hB'
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy.2
        exact hflatS i y ⟨hi, fun hr => hy.1.2 (hrim i hr)⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy.2
      obtain ⟨δ, hδ, hc⟩ := T.exists_mem_stage_diff_rim hX hoff (hcol i)
      obtain ⟨x, ρ, -, hρ, hρδ, hnull⟩ := hmer i δ hδ
      obtain ⟨hy₀, u, hukept, hu⟩ := hc x ρ hρ hρδ
      rw [← hu] at hnull hy₀
      obtain ⟨V, hV, hVnull⟩ := hnull (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hy₀.1⟩)))
      have hyAB : T.toFun i (u, 0) ∉ GA ∪ GB := by
        have hsk : ∀ {s : Bool}, T.toFun i (u, 0) ∈
            (⋃ q, range fun t : ℝ => T.socket s q ((t : ℂ), 0)) → False := fun {s} hm => by
          obtain ⟨q, hq⟩ := mem_iUnion.1 hm
          obtain ⟨z, hz, he⟩ := (T.core_socket_subset s q hq).1
          exact T.kept_ne_punctured q.2 hukept hz he.symm
        rintro (hm | hm)
        exacts [hsk (hAs ⟨hGAS hm, mem_iUnion.2 ⟨i, hy₀.1⟩⟩),
          hsk (hBs ⟨hGBS hm, mem_iUnion.2 ⟨i, hy₀.1⟩⟩)]
      have hstart : HasNullMeridianAt (J.interior M \ Z) (⋃ j, T.stage j) (T.toFun i (u, 0)) := by
        refine ⟨V ∩ (GA ∪ GB)ᶜ,
          Filter.inter_mem hV ((hGAc.union hGBc).isOpen_compl.mem_nhds hyAB), fun γ hγ => ?_⟩
        have hmem : ∀ t, (γ t : M) ∈ (J.interior M \ Z) \ ((⋃ j, T.stage j) ∪ GA ∪ GB) := fun t =>
          ⟨(γ t).2.1, by
            rintro ((h | h) | h)
            exacts [(γ t).2.2 h, (hγ t).2 (Or.inl h), (hγ t).2 (Or.inr h)]⟩
        have h := (hVnull ⟨fun t => ⟨γ t, hmem t⟩, by fun_prop⟩ fun t => (hγ t).1).comp_right
          (ContinuousMap.inclusion (sdiff_subset_sdiff_right
            (subset_union_left.trans subset_union_left) :
            (J.interior M \ Z) \ ((⋃ j, T.stage j) ∪ GA ∪ GB) ⊆
              (J.interior M \ Z) \ ⋃ j, T.stage j))
        exact h
      exact hasNullMeridianAt_of_isPreconnected (T.isPreconnected_stage_diff_rim i) (hstageW i) hW
        (hflatS i) hy₀ hstart ⟨hi, fun hr => hy.1.2 (hrim i hr)⟩

end DiscEmbedding
