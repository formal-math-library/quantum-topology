/-
The top part of juxtaposed tangles.
-/
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Dig.TopPart
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Juxtaposition
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.RowIsotopy

/-!
# The top part of juxtaposed tangles

The top parts of two tangles side by side present the sum of what they present: the two ways of
parametrising the side and the bottom square differ by a horizontal move, which a collar absorbs.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.IsJuxtaposition.presentsClass_topPart`.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- A sum seen as a row of three pieces, the right summand halved. -/
def pairRow (g f h k : ℕ) : RowCoords where
  coord := ![⟨fun p => sideLeftCoord g f h k p.1 p.2,
      by simp only [sideLeftCoord]; fun_prop⟩,
    ⟨fun p => sideRightCoord g f h k ((p.1 - 1) / 2) p.2,
      by simp only [sideRightCoord]; fun_prop⟩,
    ⟨fun p => sideRightCoord g f h k ((p.1 + 1) / 2) p.2,
      by simp only [sideRightCoord]; fun_prop⟩]
  strictMono i z hz := by
    fin_cases i
    · exact strictMono_sideLeftCoord hz
    · intro a b hab
      exact strictMono_sideRightCoord hz (show (a - 1) / 2 < (b - 1) / 2 by linarith)
    · intro a b hab
      exact strictMono_sideRightCoord hz (show (a + 1) / 2 < (b + 1) / 2 by linarith)
  left_end z := sideLeftCoord_neg_one z
  right_end z := by
    show sideRightCoord g f h k ((1 + 1) / 2) z = 1
    norm_num [sideRightCoord_one]
  meet₀ z := by
    show sideLeftCoord g f h k 1 z = sideRightCoord g f h k ((-1 - 1) / 2) z
    norm_num [sideLeftCoord_one_eq]
  meet₁ z := by
    show sideRightCoord g f h k ((1 - 1) / 2) z = sideRightCoord g f h k ((-1 + 1) / 2) z
    norm_num

/-- A point of the right summand is one of the last two pieces. -/
theorem exists_pairRow_right {u : ℝ} (hu : |u| ≤ 1) : ∃ (i : Fin 3) (x : ℝ), |x| ≤ 1 ∧
    ∀ g f h k z, (pairRow g f h k).coord i (x, z) = sideRightCoord g f h k u z := by
  have hu' := abs_le.1 hu
  rcases le_total u 0 with h0 | h0
  · refine ⟨1, 2 * u + 1, abs_le.2 ⟨by linarith, by linarith⟩, fun g f h k z => ?_⟩
    show sideRightCoord g f h k ((2 * u + 1 - 1) / 2) z = _
    ring_nf
  · refine ⟨2, 2 * u - 1, abs_le.2 ⟨by linarith, by linarith⟩, fun g f h k z => ?_⟩
    show sideRightCoord g f h k ((2 * u - 1 + 1) / 2) z = _
    ring_nf

namespace BottomTopTangle

variable {g f h k : ℕ} {T : BottomTopTangle g f} {T' : BottomTopTangle h k}
  {R : BottomTopTangle (g + h) (f + k)} {ι : C(T.carrier, R.carrier)}
  {κ : C(T'.carrier, R.carrier)}

/-- A juxtaposition carries the top parts' exteriors onto that of the top part. -/
theorem IsJuxtaposition.image_exterior_topPart (H : IsJuxtaposition T T' R ι κ) :
    ι '' T.topPart.exterior ∪ κ '' T'.topPart.exterior =
      (R.topPart.exterior : Set R.carrier) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rcases T.mem_exterior_or_of_mem_topPart hx with hx' | ⟨i, p, -, rfl⟩
      · exact R.exterior_subset_topPart (H.mapsTo_exterior_left hx')
      · exact mem_of_eq_of_mem (H.tube_left (.inr i) p).symm (R.tube_inr_mem_topPart _ p)
    · rcases T'.mem_exterior_or_of_mem_topPart hx with hx' | ⟨i, p, -, rfl⟩
      · exact R.exterior_subset_topPart (H.mapsTo_exterior_right hx')
      · exact mem_of_eq_of_mem (H.tube_right (.inr i) p).symm (R.tube_inr_mem_topPart _ p)
  · rcases H.range_union.symm.subset (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine Or.inl ⟨x, fun hx => hy ?_, rfl⟩
      obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hx
      rcases a with i | i
      · exact mem_iUnion.2 ⟨.inl (i.castAdd h), p, hp, H.tube_left (.inl i) p⟩
      · exact i.elim0
    · refine Or.inr ⟨x, fun hx => hy ?_, rfl⟩
      obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hx
      rcases a with i | i
      · exact mem_iUnion.2 ⟨.inl (i.natAdd g), p, hp, H.tube_right (.inl i) p⟩
      · exact i.elim0

/-- **The top part of juxtaposed tangles presents the sum.** -/
theorem IsJuxtaposition.presentsClass_topPart (H : IsJuxtaposition T T' R ι κ)
    {a : CobordismClass g 0} {b : CobordismClass h 0} (ha : T.topPart.PresentsClass a)
    (hb : T'.topPart.PresentsClass b) :
    R.topPart.PresentsClass (CobordismClass.tensor a b : CobordismClass (g + h) 0) := by
  obtain ⟨M, ⟨jM, hjM, hrM, hsM, hbM, -, htM, hlM⟩, rfl⟩ := ha
  obtain ⟨N, ⟨jN, hjN, hrN, hsN, hbN, -, htN, hlN⟩, rfl⟩ := hb
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
  obtain ⟨Q, hQ⟩ := R.topPart.exists_presents
  refine ⟨Q, hQ, ?_⟩
  refine Eq.trans ?_ (CobordismClass.tensor_mk hP).symm
  obtain ⟨jQ, hjQ, hrQ, hsQ, hbQ, -, htQ, hlQ⟩ := hQ
  obtain ⟨i, j, hi, hj, hc, hm, t1, t2, b1, b2, s1, s2⟩ := hP
  have := M.compactSpace
  have := N.compactSpace
  have := P.compactSpace
  have := Q.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := R.isTopologicalManifold.t2Space
  let uM : C(M.carrier, R.carrier) :=
    ⟨fun x => ι (jM x), ι.continuous.comp jM.continuous⟩
  let uN : C(N.carrier, R.carrier) :=
    ⟨fun x => κ (jN x), κ.continuous.comp jN.continuous⟩
  obtain ⟨J, hJi, hJj⟩ := exists_map_of_two_pieces hi.injective hj.injective hc uM uN
    fun x y e => by
      obtain ⟨y', z, rfl, rfl⟩ := (hm x y).1 e
      exact (H.meet _ _).2 ⟨y', z, hsM _, hsN _⟩
  have hmix : ∀ x y, ι (jM x) = κ (jN y) → i x = j y := fun x y e => by
    obtain ⟨y', z, hx, hy⟩ := (H.meet _ _).1 e
    exact (hm x y).2 ⟨y', z, hjM.injective (hx.trans (hsM _).symm),
      hjN.injective (hy.trans (hsN _).symm)⟩
  have hinj : Injective J := fun u v e => by
    rcases hc.symm.subset (mem_univ u) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases hc.symm.subset (mem_univ v) with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [hJi, hJj] at e
    · rw [hjM.injective (H.injective_left e)]
    · exact hmix x y e
    · exact (hmix y x e.symm).symm
    · rw [hjN.injective (H.injective_right e)]
  have hJr : range J = (R.topPart.exterior : Set R.carrier) := by
    rw [← H.image_exterior_topPart]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rcases hc.symm.subset (mem_univ u) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨jM x, hrM.subset ⟨x, rfl⟩, (hJi x).symm⟩
      · exact Or.inr ⟨jN x, hrN.subset ⟨x, rfl⟩, (hJj x).symm⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨y, rfl⟩ := hrM.symm.subset hx
        exact ⟨i y, hJi y⟩
      · obtain ⟨y, rfl⟩ := hrN.symm.subset hx
        exact ⟨j y, hJj y⟩
  have hJemb : IsEmbedding J := (J.continuous.isClosedEmbedding hinj).isEmbedding
  have hd : IsEmbedding (J.comp P.top) := hJemb.comp (P.isEmbedding_param.comp
    ((modelTop (g + h) (0 + 0)).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  have htop : range (J.comp P.top) = R.dugFace true := by
    rw [← H.image_dugFace]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ u) with
        ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨jM (M.top x), (htM.trans T.dugFace_topPart).subset ⟨x, rfl⟩,
          ((congrArg J (t1 x)).trans (hJi _)).symm⟩
      · exact Or.inr ⟨jN (N.top x), (htN.trans T'.dugFace_topPart).subset ⟨x, rfl⟩,
          ((congrArg J (t2 x)).trans (hJj _)).symm⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨y, rfl⟩ := (htM.trans T.dugFace_topPart).symm.subset hx
        exact ⟨sumLeft g h y, (congrArg J (t1 y)).trans (hJi _)⟩
      · obtain ⟨y, rfl⟩ := (htN.trans T'.dugFace_topPart).symm.subset hx
        exact ⟨sumRight g h y, (congrArg J (t2 y)).trans (hJj _)⟩
  -- on the top rim the two sides agree
  have hside : ∀ p : sideFaces, (p : Space) 2 = 1 → J (P.side p) = R.side p := fun p hp => by
    rcases exists_sideLeftCoord_or_sideRightCoord g 0 h 0 p with
      ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
    · rw [s1 p q h0 h1 h2, hJi]
      refine Eq.trans ?_ (H.side_left p q ?_ h1 h2).symm
      · exact congrArg ι (hsM q)
      · rw [h0, ← h2, hp]; simp [sideLeftCoord]
    · rw [s2 p q h0 h1 h2, hJj]
      refine Eq.trans ?_ (H.side_right p q ?_ h1 h2).symm
      · exact congrArg κ (hsN q)
      · rw [h0, ← h2, hp]; simp [sideRightCoord]
  have hedge : ∀ q : standardSurface (g + h), (q : Space) 1 = -1 →
      J (P.top q) = R.param (facePoint true ((q : Space) 0) (-1)) := fun q hq => by
    have hx := abs_le.1 q.2.1
    let p : sideFaces := ⟨!₂[(q : Space) 0, -1, 1],
      le_antisymm (max_le q.2.1 (by simp)) (le_max_of_le_right (by simp)), by simp⟩
    rw [show P.top q = P.side p from congrArg P.param
      (modelTop_eq_modelSide_iff.2 ⟨rfl, hq, rfl⟩), hside p rfl]
    refine congrArg R.param (Subtype.ext ?_)
    rw [coe_facePoint true hx (by norm_num)]
    rfl
  -- the presented cobordism with the top of the sum
  have hl : ∀ c : Fin (g + h),
      HomotopicWithin (R.dugFace true) (R.basePoint (.inl c) : R.carrier)
        (fun s => J (P.top (alphaLoop c s))) (fun s => R.longitude (.inl c) s) ∧
      HomotopicWithin (R.dugFace true) (R.basePoint (.inl c) : R.carrier)
        (fun s => J (P.top (betaLoop c s))) (fun s => R.meridian (.inl c) s) := fun c => by
    have hY : ∀ e : frontSquare, (e.1.2 : ℝ) ∈ Icc (-1 : ℝ) 1 := fun e =>
      ⟨e.2.2.1, e.2.2.2.trans (by norm_num)⟩
    induction c using Fin.addCases with
    | left c =>
      obtain ⟨hα, hβ⟩ := hlM c
      rw [T.dugFace_topPart, funext fun s => (T.loops_topPart c s).1] at hα
      rw [T.dugFace_topPart, funext fun s => (T.loops_topPart c s).2] at hβ
      exact homotopicWithin_of_summand (isSummandMap_sumLeft g h) R ι
        (fun x hx => H.image_dugFace.subset (Or.inl ⟨x, hx, rfl⟩))
        (fun e => (H.top_left _ _ e.2.1 (hY e)).symm)
        (fun b t w hw => (H.tube_left (.inl b) (t, w)).symm)
        (⟨fun x => jM (M.top x), jM.continuous.comp M.top.continuous⟩ :
          C(standardSurface g, T.carrier))
        (J.comp P.top) (fun q => (htM.trans T.dugFace_topPart).subset ⟨q, rfl⟩)
        (fun q => htop.subset ⟨q, rfl⟩) (fun q => (congrArg J (t1 q)).trans (hJi _)) hedge
        ((apply_top_edge hsM _ (by simp [surfaceBasepoint])).trans
          (by simp [surfaceBasepoint]; rfl)) c hα hβ
    | right c =>
      obtain ⟨hα, hβ⟩ := hlN c
      rw [T'.dugFace_topPart, funext fun s => (T'.loops_topPart c s).1] at hα
      rw [T'.dugFace_topPart, funext fun s => (T'.loops_topPart c s).2] at hβ
      exact homotopicWithin_of_summand (isSummandMap_sumRight g h) R κ
        (fun x hx => H.image_dugFace.subset (Or.inr ⟨x, hx, rfl⟩))
        (fun e => (H.top_right _ _ e.2.1 (hY e)).symm)
        (fun b t w hw => (H.tube_right (.inl b) (t, w)).symm)
        (⟨fun x => jN (N.top x), jN.continuous.comp N.top.continuous⟩ :
          C(standardSurface h, T'.carrier))
        (J.comp P.top) (fun q => (htN.trans T'.dugFace_topPart).subset ⟨q, rfl⟩)
        (fun q => htop.subset ⟨q, rfl⟩) (fun q => (congrArg J (t2 q)).trans (hJj _)) hedge
        ((apply_top_edge hsN _ (by simp [surfaceBasepoint])).trans
          (by simp [surfaceBasepoint]; rfl)) c hα hβ
  obtain ⟨K, hKt, hKs, hKb⟩ := Q.exists_homeomorph_top_eq (X := R.carrier) hjQ hd
    (htop.trans (R.dugFace_topPart.symm.trans htQ.symm))
    (fun x hx => by
      let y : sideFaces := ⟨!₂[(x : Space) 0, (x : Space) 1, 1], hx, abs_one.le⟩
      have hy : modelTop (g + h) (0 + 0) x = modelSide (g + h) (0 + 0) y :=
        modelTop_eq_modelSide_iff.2 ⟨rfl, rfl, rfl⟩
      show J (P.param (modelTop (g + h) (0 + 0) x)) = jQ (Q.param (modelTop (g + h) (0 + 0) x))
      rw [hy]
      exact (hside y rfl).trans (hsQ y).symm)
    fun c γ hγ => by
      obtain ⟨hα, hβ⟩ := hlQ c
      rw [R.dugFace_topPart, ← htop, funext fun s => (R.loops_topPart c s).1] at hα
      rw [R.dugFace_topPart, ← htop, funext fun s => (R.loops_topPart c s).2] at hβ
      obtain ⟨hα', hβ'⟩ := hl c
      rw [← htop] at hα' hβ'
      rcases hγ with rfl | rfl
      exacts [⟨_, _, hα', hα⟩, ⟨_, _, hβ', hβ⟩]
  have hjK : IsEmbedding fun z => jQ (K z) := hjQ.comp K.isEmbedding
  have hrK : range (fun z => jQ (K z)) = range J :=
    (K.surjective.range_comp jQ).trans (hrQ.trans hJr.symm)
  let F : P.carrier ≃ₜ Q.carrier :=
    hJemb.toHomeomorph.trans ((Homeomorph.setCongr hrK.symm).trans hjK.toHomeomorph.symm)
  have hF : ∀ z w, jQ (K w) = J z → F z = w := fun z w e =>
    hjK.injective ((congrArg Subtype.val (hjK.toHomeomorph.apply_symm_apply
      ⟨J z, hrK.symm.subset ⟨z, rfl⟩⟩)).trans e.symm)
  symm
  refine Cobordism.mk_eq_of_rowMove (T := g + h) (B := 0 + 0) (T' := g + h) (B' := 0) rfl rfl
    (pairRow g 0 h 0) (pairRow g f h k) (fun c x _ => Or.inl ?_)
    (fun c x _ => Or.inr fun _ e => e.elim0) F (fun q' => ?_) (fun p => ?_) fun q' => ?_
  · fin_cases c <;> simp [pairRow, sideLeftCoord, sideRightCoord]
  · rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ q') with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨0, (y : Space) 0, y.2.1, ?_, fun q e0 e1 e2 => ?_⟩
      · show leftCoord g h _ = sideLeftCoord g f h k _ 1
        simp [sideLeftCoord]
      · obtain rfl : q = sumLeft g h y := Subtype.ext (space_ext (e0.trans (by
          show sideLeftCoord g 0 h 0 _ 1 = leftCoord g h _
          simp [sideLeftCoord])) e1 e2)
        exact hF _ _ ((congrArg jQ (congrArg K rfl)).trans (hKt _))
    · obtain ⟨c, x, hx, hcx⟩ := exists_pairRow_right y.2.1
      refine ⟨c, x, hx, ?_, fun q e0 e1 e2 => ?_⟩
      · rw [hcx]
        show rightCoord g h _ = _
        simp [sideRightCoord]
      · obtain rfl : q = sumRight g h y := Subtype.ext (space_ext (e0.trans (by
          rw [hcx]
          show sideRightCoord g 0 h 0 _ 1 = rightCoord g h _
          simp [sideRightCoord])) e1 e2)
        exact hF _ _ (hKt _)
  · rcases exists_sideLeftCoord_or_sideRightCoord g f h k p with
      ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
    · refine ⟨0, (q : Space) 0, (le_max_left _ _).trans q.2.1.le, ?_, fun p₀ e0 e1 e2 => hF _ _ ?_⟩
      · rw [h0, h2]; rfl
      · rw [s1 p₀ q (e0.trans (by rw [h2]; rfl)) (e1.trans h1) (e2.trans h2), hJi]
        show jQ (K (Q.side p)) = ι (jM (M.side q))
        rw [hKs]
        exact (hsQ p).trans ((H.side_left p q h0 h1 h2).trans (congrArg ι (hsM q)).symm)
    · obtain ⟨c, x, hx, hcx⟩ := exists_pairRow_right ((le_max_left _ _).trans q.2.1.le :
        |(q : Space) 0| ≤ 1)
      refine ⟨c, x, hx, ?_, fun p₀ e0 e1 e2 => hF _ _ ?_⟩
      · rw [hcx, h0, h2]
      · rw [s2 p₀ q (e0.trans (by rw [hcx, h2])) (e1.trans h1) (e2.trans h2), hJj]
        show jQ (K (Q.side p)) = κ (jN (N.side q))
        rw [hKs]
        exact (hsQ p).trans ((H.side_right p q h0 h1 h2).trans (congrArg κ (hsN q)).symm)
  · have hy := abs_le.1 q'.2.2.1
    have hz := apply_two_eq_zero_of_square q'
    have hQ' : jQ (K (Q.bottom q')) =
        R.param (facePoint false ((q' : Space) 0) ((q' : Space) 1)) := by
      rw [hKb]
      refine (hbQ q' q' rfl).trans (congrArg R.param (Subtype.ext ?_))
      obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := 0) q'
      rw [coe_facePoint false (abs_le.1 q'.2.1) hy]
      exact space_ext c0 c1 (c2.trans (by simp [hz, faceHeight]))
    rcases le_total ((q' : Space) 0) (leftCoord f k 1) with hs | hs
    · obtain ⟨x, hx, ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        (continuous_leftCoord f k).continuousOn
        (show (q' : Space) 0 ∈ Icc _ _ from
          ⟨by rw [leftCoord_neg_one]; exact (abs_le.1 q'.2.1).1, hs⟩)
      refine ⟨0, x, abs_le.2 hx, ?_, fun q e0 e1 e2 => hF _ _ ?_⟩
      · show _ = sideLeftCoord g f h k x (-1)
        simp [sideLeftCoord, ex]
      · obtain rfl : q = sumLeft 0 0 (squarePoint x ((q' : Space) 1)) :=
          Subtype.ext (space_ext (e0.trans (by
            show sideLeftCoord g 0 h 0 x (-1) = leftCoord 0 0 _
            rw [coe_squarePoint hx hy]
            simp [sideLeftCoord])) (e1.trans (by
              show _ = (squarePoint x _ : Space) 1
              rw [coe_squarePoint hx hy]; rfl)) (e2.trans (by
              show _ = (squarePoint x _ : Space) 2
              rw [coe_squarePoint hx hy]; exact hz)))
        rw [b1, hJi]
        refine hQ'.trans ?_
        rw [← ex, H.bottom_left x _ hx hy]
        exact (congrArg ι (hbM _ _ rfl)).symm
    · obtain ⟨x, hx, ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        (continuous_rightCoord f k).continuousOn
        (show (q' : Space) 0 ∈ Icc _ _ from
          ⟨by rw [← leftCoord_one_eq]; exact hs,
            by rw [rightCoord_one]; exact (abs_le.1 q'.2.1).2⟩)
      obtain ⟨c, u, hu, hcu⟩ := exists_pairRow_right (abs_le.2 hx)
      refine ⟨c, u, hu, ?_, fun q e0 e1 e2 => hF _ _ ?_⟩
      · rw [hcu]
        simp [sideRightCoord, ex]
      · obtain rfl : q = sumRight 0 0 (squarePoint x ((q' : Space) 1)) :=
          Subtype.ext (space_ext (e0.trans (by
            rw [hcu]
            show sideRightCoord g 0 h 0 x (-1) = rightCoord 0 0 _
            rw [coe_squarePoint hx hy]
            simp [sideRightCoord])) (e1.trans (by
              show _ = (squarePoint x _ : Space) 1
              rw [coe_squarePoint hx hy]; rfl)) (e2.trans (by
              show _ = (squarePoint x _ : Space) 2
              rw [coe_squarePoint hx hy]; exact hz)))
        rw [b2, hJj]
        refine hQ'.trans ?_
        rw [← ex, H.bottom_right x _ hx hy]
        exact (congrArg κ (hbN _ _ rfl)).symm

end BottomTopTangle

end FiniteTypeFoundations

end
