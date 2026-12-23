/-
Juxtaposed tangles present sums.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumBoundary
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TangleLoops
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsUnique

/-!
# Juxtaposed tangles present sums

A tangle `R` is `T` beside `T'` when the manifolds of `T` and `T'` cover that of `R` as in a sum
along the side, the seam of the faces being placed as in the sum of `F_g`, `F_h` and of `F_f`,
`F_k`, and the tubes of `R` are those of the two.  Then `R` presents the sum of the cobordisms
which the two present.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.IsJuxtaposition.presents`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k : ℕ}

/-- The left summand is a summand map. -/
theorem isSummandMap_sumLeft (g h : ℕ) :
    IsSummandMap (sumLeft g h) ⟨leftCoord g h, continuous_leftCoord g h⟩ (Fin.castAdd h) where
  mapsTo x hx := abs_le.1 (abs_leftCoord_le (abs_le.2 hx))
  coe_apply _ := rfl
  handle i X y z hX := by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    have hg : ((g : ℝ) + 1) ≠ 0 := by positivity
    have e : ((g : ℝ) + 1) / 2 * (handlePoint i X y z 0 + 1) = (i : ℕ) + 1 + X := by
      simp [handlePoint]; field_simp
    show leftCoord g h (handlePoint i X y z 0) = _
    rw [leftCoord, e, leftStretch_of_le (by linarith [(abs_le.1 hX).2])]
    simp [handlePoint]

/-- The right summand is a summand map. -/
theorem isSummandMap_sumRight (g h : ℕ) :
    IsSummandMap (sumRight g h) ⟨rightCoord g h, continuous_rightCoord g h⟩ (Fin.natAdd g) where
  mapsTo x hx := abs_le.1 (abs_rightCoord_le (abs_le.2 hx))
  coe_apply _ := rfl
  handle i X y z hX := by
    have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hh : ((h : ℝ) + 1) ≠ 0 := by positivity
    have e : ((h : ℝ) + 1) / 2 * (handlePoint i X y z 0 + 1) = (i : ℕ) + 1 + X := by
      simp [handlePoint]; field_simp
    show rightCoord g h (handlePoint i X y z 0) = _
    rw [rightCoord, e, rightStretch_of_ge g (by linarith [(abs_le.1 hX).1])]
    simp [handlePoint]
    ring

namespace BottomTopTangle

variable (T : BottomTopTangle g f) (T' : BottomTopTangle h k) (R : BottomTopTangle (g + h) (f + k))

/-- `R` is `T` **beside** `T'`, through the maps `ι`, `κ`. -/
structure IsJuxtaposition (ι : C(T.carrier, R.carrier)) (κ : C(T'.carrier, R.carrier)) : Prop where
  /-- The first manifold is embedded. -/
  injective_left : Function.Injective ι
  /-- The second manifold is embedded. -/
  injective_right : Function.Injective κ
  /-- The two cover. -/
  range_union : range ι ∪ range κ = univ
  /-- They meet in facing sides. -/
  meet : ∀ a b, ι a = κ b ↔ ∃ y z, a = T.side (rightFace y z) ∧ b = T'.side (leftFace y z)
  /-- The top face of the first. -/
  top_left : ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
    R.param (facePoint true (leftCoord g h x) y) = ι (T.param (facePoint true x y))
  /-- The top face of the second. -/
  top_right : ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
    R.param (facePoint true (rightCoord g h x) y) = κ (T'.param (facePoint true x y))
  /-- The bottom face of the first. -/
  bottom_left : ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
    R.param (facePoint false (leftCoord f k x) y) = ι (T.param (facePoint false x y))
  /-- The bottom face of the second. -/
  bottom_right : ∀ x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
    R.param (facePoint false (rightCoord f k x) y) = κ (T'.param (facePoint false x y))
  /-- The side of the first. -/
  side_left : ∀ p q : sideFaces,
    (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) →
    (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 → R.side p = ι (T.side q)
  /-- The side of the second. -/
  side_right : ∀ p q : sideFaces,
    (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) →
    (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 → R.side p = κ (T'.side q)
  /-- The tubes of the first. -/
  tube_left : ∀ a p, R.tube (a.map (Fin.castAdd h) (Fin.castAdd k)) p = ι (T.tube a p)
  /-- The tubes of the second. -/
  tube_right : ∀ a p, R.tube (a.map (Fin.natAdd g) (Fin.natAdd f)) p = κ (T'.tube a p)

variable {T T' R} {ι : C(T.carrier, R.carrier)} {κ : C(T'.carrier, R.carrier)}

/-- A component of the sum is one of the two. -/
theorem arcIndex_cases (b : ArcIndex (g + h) (f + k)) :
    (∃ a : ArcIndex g f, b = a.map (Fin.castAdd h) (Fin.castAdd k)) ∨
      ∃ a : ArcIndex h k, b = a.map (Fin.natAdd g) (Fin.natAdd f) := by
  rcases b with j | j
  · induction j using Fin.addCases with
    | left i => exact Or.inl ⟨.inl i, rfl⟩
    | right i => exact Or.inr ⟨.inl i, rfl⟩
  · induction j using Fin.addCases with
    | left i => exact Or.inl ⟨.inr i, rfl⟩
    | right i => exact Or.inr ⟨.inr i, rfl⟩

/-- The coordinates of a point of the square. -/
theorem coe_squarePoint {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    (squarePoint x y : Space) = !₂[x, y, 0] := by
  simp [squarePoint, projIcc_of_mem _ hx, projIcc_of_mem _ hy]

/-- A point of the top face is one in coordinates. -/
theorem exists_eq_facePoint {q : modelSurface 0 0} (hq : (q : Space) 2 = 1) :
    ∃ x y, x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-1 : ℝ) 1 ∧ q = facePoint true x y := by
  obtain ⟨hx, hy, -⟩ := modelSurface_bounds q
  refine ⟨_, _, abs_le.1 hx, abs_le.1 hy, Subtype.ext ?_⟩
  rw [coe_facePoint true (abs_le.1 hx) (abs_le.1 hy)]
  exact space_ext rfl rfl (by simp [hq, faceHeight])

/-- On the front edge the parametrisation of a dug top is that of the face. -/
theorem apply_top_edge {n m : ℕ} {S : BottomTopTangle n m} {M : Cobordism n m}
    {j : C(M.carrier, S.carrier)} (hs : ∀ p, j (M.side p) = S.side p) (q : standardSurface n)
    (hq : (q : Space) 1 = -1) :
    j (M.top q) = S.param (facePoint true ((q : Space) 0) (-1)) := by
  have hx := abs_le.1 q.2.1
  let p : sideFaces := ⟨!₂[(q : Space) 0, -1, 1],
    le_antisymm (max_le q.2.1 (by simp)) (le_max_of_le_right (by simp)), by simp⟩
  rw [show M.top q = M.side p from congrArg M.param
    (modelTop_eq_modelSide_iff.2 ⟨rfl, hq, rfl⟩), hs]
  refine congrArg S.param (Subtype.ext ?_)
  rw [coe_facePoint true hx (by norm_num)]
  rfl

namespace IsJuxtaposition

variable (H : IsJuxtaposition T T' R ι κ)
include H

theorem mapsTo_exterior_left : MapsTo ι T.exterior R.exterior := fun x hx hc => by
  obtain ⟨b, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 hc
  rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [H.tube_left a (t, w)] at e
    exact hx (mem_iUnion.2 ⟨a, _, hw, H.injective_left e⟩)
  · rw [H.tube_right a (t, w)] at e
    obtain ⟨y, z, -, hb⟩ := (H.meet _ _).1 e.symm
    exact T'.side_mem_exterior (leftFace y z) (mem_iUnion.2 ⟨a, _, hw, hb⟩)

theorem mapsTo_exterior_right : MapsTo κ T'.exterior R.exterior := fun x hx hc => by
  obtain ⟨b, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 hc
  rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [H.tube_left a (t, w)] at e
    obtain ⟨y, z, ha, -⟩ := (H.meet _ _).1 e
    exact T.side_mem_exterior (rightFace y z) (mem_iUnion.2 ⟨a, _, hw, ha⟩)
  · rw [H.tube_right a (t, w)] at e
    exact hx (mem_iUnion.2 ⟨a, _, hw, H.injective_right e⟩)

theorem image_exterior : ι '' T.exterior ∪ κ '' T'.exterior = R.exterior := by
  refine Subset.antisymm (union_subset H.mapsTo_exterior_left.image_subset
    H.mapsTo_exterior_right.image_subset) fun y hy => ?_
  rcases H.range_union.symm.subset (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · refine Or.inl ⟨x, fun hx => hy ?_, rfl⟩
    obtain ⟨a, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨_, _, hw, H.tube_left a (t, w)⟩
  · refine Or.inr ⟨x, fun hx => hy ?_, rfl⟩
    obtain ⟨a, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨_, _, hw, H.tube_right a (t, w)⟩

theorem image_dugFace : ι '' T.dugFace true ∪ κ '' T'.dugFace true = R.dugFace true := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rcases hx with ⟨⟨q, hq, rfl⟩, hext⟩ | hx
      · refine Or.inl ⟨?_, H.mapsTo_exterior_left hext⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_facePoint hq
        exact ⟨_, facePoint_apply_two true _ _, H.top_left a b ha hb⟩
      · obtain ⟨a, ha, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion₂.1 hx
        refine Or.inr (mem_iUnion₂.2 ⟨_, ?_, _, hw, H.tube_left a (t, w)⟩)
        cases a <;> exact ha
    · rcases hx with ⟨⟨q, hq, rfl⟩, hext⟩ | hx
      · refine Or.inl ⟨?_, H.mapsTo_exterior_right hext⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_facePoint hq
        exact ⟨_, facePoint_apply_two true _ _, H.top_right a b ha hb⟩
      · obtain ⟨a, ha, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion₂.1 hx
        refine Or.inr (mem_iUnion₂.2 ⟨_, ?_, _, hw, H.tube_right a (t, w)⟩)
        cases a <;> exact ha
  · rcases hy with ⟨⟨q, hq, rfl⟩, hext⟩ | hy
    · obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_facePoint hq
      rcases le_total a (leftCoord g h 1) with hs | hs
      · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          (continuous_leftCoord g h).continuousOn
          (show a ∈ Icc _ _ from ⟨by rw [leftCoord_neg_one]; exact ha.1, hs⟩)
        refine Or.inl ⟨_, Or.inl ⟨⟨_, facePoint_apply_two true x b, rfl⟩, ?_⟩,
          (H.top_left x b hx hb).symm⟩
        by_contra hc
        obtain ⟨c, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 (not_not.1 hc)
        refine hext (mem_iUnion.2 ⟨_, _, hw, (H.tube_left c (t, w)).trans ?_⟩)
        rw [e]
        exact (H.top_left x b hx hb).symm
      · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          (continuous_rightCoord g h).continuousOn
          (show a ∈ Icc _ _ from
            ⟨by rw [← leftCoord_one_eq]; exact hs, by rw [rightCoord_one]; exact ha.2⟩)
        refine Or.inr ⟨_, Or.inl ⟨⟨_, facePoint_apply_two true x b, rfl⟩, ?_⟩,
          (H.top_right x b hx hb).symm⟩
        by_contra hc
        obtain ⟨c, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 (not_not.1 hc)
        refine hext (mem_iUnion.2 ⟨_, _, hw, (H.tube_right c (t, w)).trans ?_⟩)
        rw [e]
        exact (H.top_right x b hx hb).symm
    · obtain ⟨b, hb, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion₂.1 hy
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨_, Or.inr (mem_iUnion₂.2 ⟨a, by cases a <;> exact hb, _, hw, rfl⟩),
          (H.tube_left a (t, w)).symm⟩
      · exact Or.inr ⟨_, Or.inr (mem_iUnion₂.2 ⟨a, by cases a <;> exact hb, _, hw, rfl⟩),
          (H.tube_right a (t, w)).symm⟩

/-- **Juxtaposed tangles present sums.** -/
theorem presents {M : Cobordism g f} {N : Cobordism h k} {P : Cobordism (g + h) (f + k)}
    (hT : T.Presents M) (hT' : T'.Presents N) (hP : Cobordism.IsTensor M N P) : R.Presents P := by
  obtain ⟨jM, hjM, hrM, hsM, hbM, htM, htopM, hloopM⟩ := hT
  obtain ⟨jN, hjN, hrN, hsN, hbN, htN, htopN, hloopN⟩ := hT'
  obtain ⟨i, j, hi, hj, hc, hm, t1, t2, b1, b2, s1, s2⟩ := hP
  have := M.compactSpace
  have := N.compactSpace
  have := P.compactSpace
  have := P.isTopologicalManifold.t2Space
  obtain ⟨J, hJi, hJj⟩ := exists_map_of_two_pieces hi.injective hj.injective hc (ι.comp jM)
    (κ.comp jN) fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hm a b).1 e
      exact (H.meet _ _).2 ⟨y, z, hsM _, hsN _⟩
  have hmix : ∀ a b, ι (jM a) = κ (jN b) → i a = j b := fun a b e => by
    obtain ⟨y, z, ha, hb⟩ := (H.meet _ _).1 e
    exact (hm a b).2 ⟨y, z, hjM.injective (ha.trans (hsM _).symm),
      hjN.injective (hb.trans (hsN _).symm)⟩
  have hinj : Function.Injective J := fun u v e => by
    rcases hc.symm.subset (mem_univ u) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hc.symm.subset (mem_univ v) with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [hJi, hJj, ContinuousMap.comp_apply] at e
    · rw [hjM.injective (H.injective_left e)]
    · exact hmix a b e
    · exact (hmix b a e.symm).symm
    · rw [hjN.injective (H.injective_right e)]
  have hJr : range J = R.exterior := by
    rw [← H.image_exterior, ← hrM, ← hrN, ← range_comp, ← range_comp]
    refine Subset.antisymm (fun y => ?_) ?_
    · rintro ⟨u, rfl⟩
      rcases hc.symm.subset (mem_univ u) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨a, (hJi a).symm⟩
      · exact Or.inr ⟨a, (hJj a).symm⟩
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨i a, hJi a⟩
      · exact ⟨j a, hJj a⟩
  have htop : range (J.comp P.top) = R.dugFace true := by
    rw [← H.image_dugFace, ← htopM, ← htopN, ← range_comp, ← range_comp]
    refine Subset.antisymm (fun y => ?_) ?_
    · rintro ⟨u, rfl⟩
      rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ u) with
        ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨a, ((congrArg J (t1 a)).trans (hJi _)).symm⟩
      · exact Or.inr ⟨a, ((congrArg J (t2 a)).trans (hJj _)).symm⟩
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨sumLeft g h a, (congrArg J (t1 a)).trans (hJi _)⟩
      · exact ⟨sumRight g h a, (congrArg J (t2 a)).trans (hJj _)⟩
  have hside : ∀ p, J (P.side p) = R.side p := fun p => by
    rcases exists_sideLeftCoord_or_sideRightCoord g f h k p with
      ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
    · rw [s1 p q h0 h1 h2, hJi, H.side_left p q h0 h1 h2]
      exact congrArg ι (hsM q)
    · rw [s2 p q h0 h1 h2, hJj, H.side_right p q h0 h1 h2]
      exact congrArg κ (hsN q)
  have hedge : ∀ q : standardSurface (g + h), (q : Space) 1 = -1 →
      J (P.top q) = R.param (facePoint true ((q : Space) 0) (-1)) := apply_top_edge hside
  have hflat : ∀ (q' : standardSurface 0), q' = squarePoint ((q' : Space) 0) ((q' : Space) 1) :=
    fun q' => Subtype.ext ((coe_squarePoint (abs_le.1 q'.2.1) (abs_le.1 q'.2.2.1)).symm ▸
      space_ext rfl rfl (apply_two_eq_zero_of_square q'))
  refine ⟨J, (J.continuous.isClosedEmbedding hinj).isEmbedding, hJr, hside,
    fun q q' e => ?_, fun b t θ q hq => ?_, htop, fun b => ?_⟩
  · have hq : (q : Space) 2 = 0 :=
      (congrArg (fun s : Space => s 2) e).symm.trans (apply_two_eq_zero_of_square q')
    rw [hflat q', show (q' : Space) 0 = (q : Space) 0 by rw [e],
      show (q' : Space) 1 = (q : Space) 1 by rw [e]]
    show _ = R.param (facePoint false _ _)
    rcases (range_sumLeft_union_range_sumRight f k).symm.subset (mem_univ q) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hy : (y : Space) 2 = 0 := hq
      rw [b1, hJi, ContinuousMap.comp_apply, hbM y (squarePoint ((y : Space) 0) ((y : Space) 1))
        ((coe_squarePoint (abs_le.1 y.2.1) (abs_le.1 y.2.2.1)).trans
          (space_ext rfl rfl hy.symm))]
      exact (H.bottom_left _ _ (abs_le.1 y.2.1) (abs_le.1 y.2.2.1)).symm
    · have hy : (y : Space) 2 = 0 := hq
      rw [b2, hJj, ContinuousMap.comp_apply, hbN y (squarePoint ((y : Space) 0) ((y : Space) 1))
        ((coe_squarePoint (abs_le.1 y.2.1) (abs_le.1 y.2.2.1)).trans
          (space_ext rfl rfl hy.symm))]
      exact (H.bottom_right _ _ (abs_le.1 y.2.1) (abs_le.1 y.2.2.1)).symm
  · induction b using Fin.addCases with
    | left a =>
      rw [show q = sumLeft f k ⟨_, handleTubePoint_mem a t θ⟩ from Subtype.ext
        (hq.trans ((isSummandMap_sumLeft f k).handleTubePoint_eq a t θ _ rfl).symm), b1, hJi,
        ContinuousMap.comp_apply, htM a t θ _ rfl]
      exact (H.tube_left (.inr a) (t, _)).symm
    | right a =>
      rw [show q = sumRight f k ⟨_, handleTubePoint_mem a t θ⟩ from Subtype.ext
        (hq.trans ((isSummandMap_sumRight f k).handleTubePoint_eq a t θ _ rfl).symm), b2, hJj,
        ContinuousMap.comp_apply, htN a t θ _ rfl]
      exact (H.tube_right (.inr a) (t, _)).symm
  · have hY : ∀ k' : frontSquare, (k'.1.2 : ℝ) ∈ Icc (-1 : ℝ) 1 := fun k' =>
      ⟨k'.2.2.1, k'.2.2.2.trans (by norm_num)⟩
    induction b using Fin.addCases with
    | left a =>
      exact homotopicWithin_of_summand (isSummandMap_sumLeft g h) R ι
        (fun x hx => H.image_dugFace.subset (Or.inl ⟨x, hx, rfl⟩))
        (fun k' => (H.top_left _ _ k'.2.1 (hY k')).symm)
        (fun b t w hw => (H.tube_left (.inl b) (t, w)).symm) (jM.comp M.top) (J.comp P.top)
        (fun q => htopM.subset ⟨q, rfl⟩) (fun q => htop.subset ⟨q, rfl⟩)
        (fun q => (congrArg J (t1 q)).trans (hJi _)) hedge
        ((apply_top_edge hsM _ (by simp [surfaceBasepoint])).trans
          (by simp [surfaceBasepoint])) a (hloopM a).1 (hloopM a).2
    | right a =>
      exact homotopicWithin_of_summand (isSummandMap_sumRight g h) R κ
        (fun x hx => H.image_dugFace.subset (Or.inr ⟨x, hx, rfl⟩))
        (fun k' => (H.top_right _ _ k'.2.1 (hY k')).symm)
        (fun b t w hw => (H.tube_right (.inl b) (t, w)).symm) (jN.comp N.top) (J.comp P.top)
        (fun q => htopN.subset ⟨q, rfl⟩) (fun q => htop.subset ⟨q, rfl⟩)
        (fun q => (congrArg J (t2 q)).trans (hJj _)) hedge
        ((apply_top_edge hsN _ (by simp [surfaceBasepoint])).trans
          (by simp [surfaceBasepoint])) a (hloopN a).1 (hloopN a).2

end IsJuxtaposition

end BottomTopTangle

end FiniteTypeFoundations

end
