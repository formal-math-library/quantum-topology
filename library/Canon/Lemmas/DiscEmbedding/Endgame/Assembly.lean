/-
The design of the handle laid in `ℂ × ℂ` from finite stages of a skyscraper.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.DesignFilling
import Canon.Lemmas.DiscEmbedding.Endgame.LevelEnds
import Canon.Lemmas.DiscEmbedding.Endgame.StageLimit

/-!
# From finite stages to a filled design

The input of the endgame from the tower side is given by finite stages: for every word length
compact small regions of `ℂ × ℂ` over the pieces of that length, the map of the design off the
ends, and for every hole the open set that the stage knows of its gap. Two conditions tie the
tori to this: they all lie over the open half disc, and there are none for the word `[true]`, so
that the skyscrapers keep away from the top level, where the design is a collar of the side of
the handle holding the first tower. From such stages we construct a `DesignFilling`.

## Main results

* `DiscEmbedding.exists_designFilling`: stages give a filling of the design, the map extended
  over the ends and the gaps united.
-/

open Set Metric Filter Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

variable (T : LevelTori ℂ (SolidTorus ℂ))

/-- The ends of the design of the handle. -/
def handleEnds : Set (ℂ × ℂ) := polar '' T.designEnds

/-- A piece of the design of the handle. -/
def handlePiece {n : ℕ} (k : T.StageIndex n) : Set (ℂ × ℂ) := polar '' T.piece k.1.1 k.2

/-- Finite stages of a skyscraper side. Stage `n` has regions over the pieces of the words of
length `n + 1`. -/
structure FillingStages (T : LevelTori ℂ (SolidTorus ℂ)) where
  /-- The map of the design off the ends. -/
  toFun : ℂ × ℂ → ℂ × ℂ
  continuousOn : ContinuousOn toFun (handleDesign T \ handleEnds T)
  injOn : InjOn toFun (handleDesign T \ handleEnds T)
  eqOn_collar : EqOn toFun id collar
  /-- The region over a piece. -/
  region : ∀ n, T.StageIndex (n + 1) → Set (ℂ × ℂ)
  isCompact_region : ∀ n k, IsCompact (region n k)
  disjoint_region : ∀ n, Pairwise (Disjoint on region n)
  nested_region : ∀ n k, region (n + 1) k ⊆ interior (⋃ l, region n l)
  region_null : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k, diam (region n k) < ε
  mapsTo_piece : ∀ n (k : T.StageIndex (n + 1)),
    MapsTo toFun (handlePiece T k \ handleEnds T) (region n k)
  exists_notMem_region : ∀ z ∈ handleDesign T \ handleEnds T, ∃ n, ∀ k, toFun z ∉ region n k
  /-- The part of a gap that a stage knows. -/
  gapAt : ℕ → HoleIndex T → Set (ℂ × ℂ)
  isOpen_gapAt : ∀ n k, IsOpen (gapAt n k)
  disjoint_gapAt : ∀ n, Pairwise (Disjoint on gapAt n)
  gapAt_mono : ∀ n k, gapAt n k ⊆ gapAt (n + 1) k
  gapAt_stable : ∀ n k, gapAt (n + 1) k \ ⋃ l, region n l ⊆ gapAt n k
  gapAt_avoid : ∀ n k, Disjoint (gapAt n k) (⋃ l, region n l)
  gapAt_toFun : ∀ n k, Disjoint (gapAt n k) (toFun '' (handleDesign T \ handleEnds T))
  cover : ∀ n z, (∀ l, z ∉ region n l) →
    z ∈ toFun '' (handleDesign T \ handleEnds T) ∨ ∃ k, z ∈ gapAt n k
  frontier_gapAt : ∀ n k, frontier (gapAt n k) ⊆
    toFun '' ((worldHole T k ∩ handleDesign T) \ handleEnds T) ∪ ⋃ l, region n l
  meets_hole : ∀ n (l : T.StageIndex (n + 1)) m k, (gapAt m k ∩ region n l).Nonempty →
    (handlePiece T l ∩ worldHole T k).Nonempty
  inside : ∀ n, ∀ᶠ k in cofinite, ∀ m, ∃ l, gapAt m k ⊆ region n l
  bounded : ∃ R, ∀ n k, gapAt n (some k) ⊆ closedBall 0 R

variable {T}

/-- A point of the closed levels is the position of a level. -/
theorem mem_range_polar {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) (h2 : 1 / 4 ≤ ‖z.2‖) (h3 : ‖z.2‖ ≤ 3 / 4) :
    z ∈ range polar := by
  have hne : z.2 ≠ 0 := fun h => by rw [h, norm_zero] at h2; linarith
  have hm : 2 * (‖z.2‖ - 1 / 4) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨((intoDisc z.1, angleOf z.2), ⟨2 * (‖z.2‖ - 1 / 4), hm⟩), Prod.ext ?_ ?_⟩
  · show (intoDisc z.1 : ℂ) = z.1
    rw [intoDisc, dif_pos h1]
  · show (1 / 4 + 2 * (‖z.2‖ - 1 / 4) / 2) • (AddCircle.toCircle (angleOf z.2) : ℂ) = z.2
    rw [toCircle_angleOf hne, show 1 / 4 + 2 * (‖z.2‖ - 1 / 4) / 2 = ‖z.2‖ by ring,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]

/-- The position of a level in the design is in the design of the handle. -/
theorem polar_mem_handleDesign {x : SolidTorus ℂ × unitInterval} (hx : x ∈ T.design) :
    polar x ∈ handleDesign T := by
  refine ⟨⟨mem_closedBall_zero_iff.2 ((norm_polar_fst_le x).trans one_le_two),
    mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
  · rw [norm_polar_snd]; linarith [x.2.2.2]
  · rintro (⟨-, h⟩ | ⟨y, hy, he⟩)
    · rw [mem_ball_zero_iff, norm_polar_snd] at h
      linarith [x.2.2.1]
    · exact hy (injective_polar he ▸ hx)

variable (hsub : ∀ j, range (T.chart [] j) ⊆ {y | ‖(y.1 : ℂ)‖ < 1 / 2})
  (hempty : IsEmpty (T.Index [true]))

include hsub in
theorem norm_lt_half_of_openTorus {w : List Bool} (i : T.Index w) {y : SolidTorus ℂ}
    (hy : y ∈ T.openTorus w i) : ‖(y.1 : ℂ)‖ < 1 / 2 := by
  rcases eq_or_ne w [] with rfl | hw
  · exact hsub i (image_subset_range _ _ hy)
  have key : ∀ w' : List Bool, w' = w ++ [] → ∀ i', y ∈ T.openTorus w' i' → ‖(y.1 : ℂ)‖ < 1 / 2 := by
    rintro _ rfl i' hi'
    obtain ⟨j, hj⟩ := T.exists_openTorus w hw [] i'
    exact hsub j (image_subset_range _ _ (hj (image_subset_range _ _ hi')))
  exact key w (List.append_nil w).symm i hy

include hempty in
/-- A word with tori, other than the empty one, lies in the lower third. -/
theorem le_third_of_mem_levelInterval {w : List Bool} (i : T.Index w) (hw : w ≠ []) {s : ℝ}
    (hs : s ∈ levelInterval w) : s ≤ 1 / 3 := by
  obtain ⟨y, x, rfl⟩ : ∃ y x, w = y ++ [x] :=
    ⟨_, _, (List.dropLast_append_getLast hw).symm⟩
  cases x
  · have h := (levelInterval_append_subset y [false] hs).2
    simpa [levelAt] using h
  · rcases eq_or_ne y [] with rfl | hy
    · exact (hempty.false i).elim
    · obtain ⟨j, -⟩ := T.exists_openTorus y hy [true] i
      exact (hempty.false j).elim

include hsub hempty in
/-- The pieces of non-empty words are open in the design of the handle. -/
theorem exists_isOpen_handlePiece {n : ℕ} (k : T.StageIndex (n + 1)) :
    ∃ O : Set (ℂ × ℂ), IsOpen O ∧ O ∩ handleDesign T = handlePiece T k := by
  obtain ⟨O, hO, hOe⟩ := T.exists_isOpen_piece k.1.1 k.2
  obtain ⟨V, hV, hVO⟩ := (continuous_polar.isClosedEmbedding injective_polar).isInducing.isOpen_iff.1 hO
  refine ⟨V ∩ {z | ‖z.1‖ < 1 / 2 ∧ ‖z.2‖ < 3 / 4}, hV.inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)), ?_⟩
  ext z
  refine ⟨fun ⟨⟨hzV, h1, h2⟩, hz⟩ => ?_, ?_⟩
  · have h3 : 1 / 4 ≤ ‖z.2‖ := not_lt.1 fun h => hz.2
      (Or.inl ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h⟩)
    obtain ⟨x, rfl⟩ := mem_range_polar (h1.le.trans (by norm_num)) h3 h2.le
    have hxd : x ∈ T.design := by_contra fun h => hz.2 (Or.inr ⟨x, h, rfl⟩)
    exact ⟨x, hOe.subset ⟨hVO.subset hzV, hxd⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨hVO.symm.subset (hOe.symm.subset hx).1, ?_, ?_⟩, polar_mem_handleDesign hx.1⟩
    · exact norm_lt_half_of_openTorus hsub k.2 hx.2.1
    · rw [norm_polar_snd]
      have hne : k.1.1 ≠ [] := fun h => by simpa [h] using k.1.2
      linarith [le_third_of_mem_levelInterval hempty k.2 hne hx.2.2]

include hsub hempty in
/-- **Stages give a filling of the design.** Its map extends that of the stages over the ends and
its gaps are the unions of theirs. -/
theorem exists_designFilling (S : FillingStages T) : ∃ F : DesignFilling T,
    EqOn F.toFun S.toFun (handleDesign T \ handleEnds T) ∧
      ∀ k, F.gap k = ⋃ n, S.gapAt n k := by
  classical
  have hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ := fun j y hy => by
    have : ‖(y.1 : ℂ)‖ < 1 / 2 := hsub j hy
    show ‖(y.1 : ℂ)‖ < 1
    linarith
  let D := handleDesign T
  have : CompactSpace D := isCompact_iff_compactSpace.1
    (((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      (isClosed_handleDesign hroot) sdiff_subset)
  let A : ∀ n, T.StageIndex (n + 1) → Set D := fun n k => Subtype.val ⁻¹' handlePiece T k
  have hAopen : ∀ n k, IsOpen (A n k) := fun n k => by
    obtain ⟨O, hO, hOe⟩ := exists_isOpen_handlePiece hsub hempty k
    convert hO.preimage (continuous_subtype_val (p := (· ∈ D))) using 1
    ext z
    exact ⟨fun hz => (hOe.symm.subset hz).1, fun hz => hOe.subset ⟨hz, z.2⟩⟩
  have hmem : ∀ {x : SolidTorus ℂ × unitInterval}, x ∈ T.design →
      ∃ z : D, (z : ℂ × ℂ) = polar x := fun hx => ⟨⟨_, polar_mem_handleDesign hx⟩, rfl⟩
  have hcompl : ((Subtype.val : D → ℂ × ℂ) ⁻¹' handleEnds T)ᶜ =
      Subtype.val ⁻¹' (D \ handleEnds T) := by ext z; simp [D]
  have himg : ∀ s : Set (ℂ × ℂ), (fun z : D => S.toFun z) '' (Subtype.val ⁻¹' s) =
      S.toFun '' (D ∩ s) := fun s => by
    rw [← Subtype.image_preimage_coe, image_image]
  let G : GapStages (fun n => T.StageIndex (n + 1)) (HoleIndex T) D (ℂ × ℂ) :=
  { ends := Subtype.val ⁻¹' handleEnds T
    toFun := fun z => S.toFun z
    upper := A
    region := S.region
    rim := fun k => Subtype.val ⁻¹' worldHole T k
    gapAt := S.gapAt
    isClosed_ends :=
      ((T.isClosed_designEnds.isCompact).image continuous_polar).isClosed.preimage
        continuous_subtype_val
    dense_compl_ends := fun z => by
      by_cases hz : (z : ℂ × ℂ) ∈ handleEnds T
      · obtain ⟨x, hx, hxz⟩ := hz
        rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage, hcompl,
          Subtype.image_preimage_coe, ← hxz]
        refine closure_mono ?_ (mem_closure_image continuous_polar.continuousAt
          (T.designEnds_subset_closure hx))
        rintro _ ⟨y, ⟨hyd, hye⟩, rfl⟩
        exact ⟨polar_mem_handleDesign hyd, polar_mem_handleDesign hyd,
          fun ⟨y', hy', he⟩ => hye (injective_polar he ▸ hy')⟩
      · exact subset_closure hz
    ends_subset := fun n z hz => by
      obtain ⟨x, hx, hxz⟩ := hz
      obtain ⟨k, hk⟩ := hx (n + 1)
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [(hAopen n k).interior_eq]
      exact ⟨x, hk, hxz⟩
    interior_upper := fun n k => by
      rw [(hAopen n k).interior_eq]
      obtain ⟨x, hx⟩ := T.piece_nonempty k.1.1 k.2
      obtain ⟨z, hz⟩ := hmem hx.1
      exact ⟨z, x, hx, hz.symm⟩
    upper_null := fun ε hε => by
      obtain ⟨η, hη, hη'⟩ := DecompositionSpace.BallToBall.exists_diam_image_lt isCompact_univ
        continuous_polar.continuousOn hε
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (T.piece_null hη)] with n hn k
      refine lt_of_le_of_lt ?_ (hη' _ (subset_univ _) (hn k))
      rw [← (isometry_subtype_coe).diam_image]
      exact diam_mono (image_subset_iff.2 fun z hz => hz)
        ((isCompact_univ.image continuous_polar).isBounded.subset (image_mono (subset_univ _)))
    region_null := S.region_null
    isCompact_region := S.isCompact_region
    disjoint_region := S.disjoint_region
    nested_region := S.nested_region
    continuousOn_toFun := S.continuousOn.comp continuous_subtype_val.continuousOn
      fun z hz => ⟨z.2, hz⟩
    injOn_toFun := fun z hz z' hz' he => Subtype.ext (S.injOn ⟨z.2, hz⟩ ⟨z'.2, hz'⟩ he)
    mapsTo_toFun := fun n k z hz => S.mapsTo_piece n k ⟨interior_subset (s := A n k) hz.1, hz.2⟩
    exists_notMem_region := fun z hz => S.exists_notMem_region z ⟨z.2, hz⟩
    isClosed_rim := fun k => (isClosed_worldHole k).preimage continuous_subtype_val
    isOpen_gapAt := S.isOpen_gapAt
    disjoint_gapAt := S.disjoint_gapAt
    gapAt_mono := S.gapAt_mono
    gapAt_stable := S.gapAt_stable
    gapAt_avoid := S.gapAt_avoid
    gapAt_toFun := fun n k => by
      rw [hcompl, himg, inter_eq_right.2 sdiff_subset]
      exact S.gapAt_toFun n k
    cover := fun n z hz => by
      rw [hcompl, himg, inter_eq_right.2 sdiff_subset]
      exact S.cover n z hz
    frontier_gapAt := fun n k => (S.frontier_gapAt n k).trans (union_subset_union_left _ (by
      rintro _ ⟨z, ⟨⟨hzk, hzD⟩, hze⟩, rfl⟩
      exact ⟨⟨z, hzD⟩, ⟨hzk, hze⟩, rfl⟩))
    meets_rim := fun n l m k h => by
      obtain ⟨z, ⟨x, hx, rfl⟩, hzk⟩ := S.meets_hole n l m k h
      obtain ⟨z', hz'⟩ := hmem hx.1
      exact ⟨z', ⟨x, hx, hz'.symm⟩, show (z' : ℂ × ℂ) ∈ worldHole T k from hz' ▸ hzk⟩
    inside := S.inside }
  obtain ⟨g, hg, hge, -, hopen, hdisj, hrange, hcover, hfr, hnull⟩ := exists_embedding_and_gaps G
  let f : ℂ × ℂ → ℂ × ℂ := fun z => if h : z ∈ D then g ⟨z, h⟩ else z
  have hf : ∀ z : D, f z = g z := fun z => dif_pos z.2
  have hrg : f '' handleDesign T = range g := by
    ext y
    exact ⟨fun ⟨z, hz, he⟩ => ⟨⟨z, hz⟩, (hf ⟨z, hz⟩).symm.trans he⟩,
      fun ⟨z, he⟩ => ⟨z, z.2, (hf z).trans he⟩⟩
  have hcollar : collar ⊆ D := fun z hz => mem_handleDesign hroot hz.2.1 hz.2.2 (Or.inl hz.1)
  refine ⟨{
    toFun := f
    continuousOn := continuousOn_iff_continuous_domRestrict.2
      (hg.continuous.congr fun z => (hf z).symm)
    injOn := fun z hz z' hz' he => congrArg Subtype.val
      (hg.injective (((hf ⟨z, hz⟩).symm.trans he).trans (hf ⟨z', hz'⟩)))
    eqOn_collar := fun z hz => ?_
    gap := G.gap
    isOpen_gap := hopen
    pairwise_disjoint_gap := hdisj
    compl_image := ?_
    frontier_gap := fun k => ?_
    isBounded_gap := fun k => ?_
    finite_big_gap := fun δ hδ => Set.Finite.preimage (f := some)
      (s := {k | δ ≤ diam (G.gap k)}) (Option.some_injective _).injOn (hnull δ hδ) },
    fun z hz => (hf ⟨z, hz.1⟩).trans (hge (show (⟨z, hz.1⟩ : D) ∈ G.endsᶜ from hz.2)),
    fun k => rfl⟩
  · rw [show f z = g ⟨z, hcollar hz⟩ from dif_pos (hcollar hz), hge (show (⟨z, hcollar hz⟩ : D) ∈
      G.endsᶜ from ?_)]
    · exact S.eqOn_collar hz
    · rintro ⟨x, hx, he⟩
      obtain ⟨k, -, hk, -⟩ := hx 1
      have h : ‖(polar x).1‖ < 1 / 2 := norm_lt_half_of_openTorus hsub k.2 hk
      rw [he] at h
      linarith [hz.1]
  · ext y
    rw [hrg, mem_compl_iff, mem_iUnion]
    exact ⟨hcover y, fun ⟨k, hk⟩ => disjoint_left.1 (hrange k) hk⟩
  · refine (hfr k).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz, z.2⟩, hf z⟩
  · obtain ⟨R, hR⟩ := S.bounded
    exact (isBounded_closedBall).subset (iUnion_subset fun n => hR n k)

end DiscEmbedding
