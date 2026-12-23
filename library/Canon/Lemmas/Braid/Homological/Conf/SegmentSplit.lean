import Canon.Lemmas.Braid.Homological.Conf.PieceMoves

/-!
# The segment between two punctures as the difference of two rays

A segment between two neighbouring punctures, with the coordinate `Im z`, has the intersection
class of a ray from the left puncture minus that of a ray from the right puncture, whatever the
other slots are and with the branches restricted.

## Main results

* `Braid.Config.IsPieceInvariant`: a function of the pieces inside a set that is invariant under
  shrinking and under changes of the coordinate with the same signs, odd and additive.
* `Braid.Config.IsPieceInvariant.cutPiece_eq`, `Braid.Config.TwistSetting.classOf_cutPiece`.
-/

open Set Metric

namespace Braid

namespace Config

variable {n m : ℕ}

namespace ActivePair

variable {i : Fin (n - 1)}

/-- Replace the first piece by one on a smaller region. -/
noncomputable def withFst (X : ActivePair i) (A : Piece n) (h : A.region ⊆ X.fst.region) :
    ActivePair i where
  fst := A
  snd := X.snd
  fst_subset := h.trans X.fst_subset
  snd_subset := X.snd_subset
  disjoint_regions := X.disjoint_regions.mono_left h
  sep := X.sep
  isSepBranch_sep := X.isSepBranch_sep.mono h subset_rfl

end ActivePair

variable (i : Fin (n - 1))

/-- A left window inside a cut region. -/
theorem leftRegion_subset_cutDomain {a b m' : ℝ} (hm : -Real.pi ≤ m')
    (hmb : m' ≤ b) (hb : b ≤ 0) : leftRegion n i a m' ⊆ cutDomain i a b := by
  rintro z ⟨⟨him, hr, h1, h2⟩, hact⟩
  refine ⟨Or.inr ⟨him, h1, ?_⟩, hact⟩
  rw [Ray.side_neg_iff (Ray.leftGraph_mem hm _).1
    (by linarith [(Ray.leftGraph_mem hm ‖twistCoord n i z‖).2]) him] at h2
  rw [Ray.side_neg_iff (by linarith [(Ray.rightGraph_mem hb ‖twistCoord n i z‖).1])
    (Ray.rightGraph_mem hb _).2 him]
  exact h2.trans_le (leftGraph_le_rightGraph hmb _)

/-- A right window inside a cut region. -/
theorem rightRegion_subset_cutDomain {a b m' : ℝ} (ha : -Real.pi ≤ a) (ham : a ≤ m')
    (hm : m' ≤ 0) : rightRegion n i m' b ⊆ cutDomain i a b := by
  rintro z ⟨⟨him, hr, h1, h2⟩, hact⟩
  refine ⟨Or.inr ⟨him, ?_, h2⟩, hact⟩
  rw [Ray.side_pos_iff (by linarith [(Ray.rightGraph_mem hm ‖twistCoord n i z‖).1])
    (Ray.rightGraph_mem hm _).2 him] at h1
  rw [Ray.side_pos_iff (Ray.leftGraph_mem ha _).1
    (by linarith [(Ray.leftGraph_mem ha ‖twistCoord n i z‖).2]) him]
  exact (leftGraph_le_rightGraph ham _).trans_lt h1

/-- In the left window the cut function has the sign of the left side. -/
theorem cutFun_sign_left {a m' c₁ c₂ : ℝ} (hm : -Real.pi ≤ m') (hm2 : m' ≤ c₂) (hc₂ : c₂ ≤ 0)
    {z : ℂ} (hz : z ∈ leftRegion n i a m') :
    (0 < Ray.cutFun c₁ c₂ (twistCoord n i z) ↔ 0 < leftSide n i c₁ z) ∧
      (Ray.cutFun c₁ c₂ (twistCoord n i z) < 0 ↔ leftSide n i c₁ z < 0) := by
  obtain ⟨⟨him, hr, -, h2⟩, -⟩ := hz
  rw [Ray.side_neg_iff (Ray.leftGraph_mem hm _).1
    (by linarith [(Ray.leftGraph_mem hm ‖twistCoord n i z‖).2]) him] at h2
  have hR : Ray.side (Ray.rightGraph c₂ ‖twistCoord n i z‖) (twistCoord n i z) < 0 := by
    rw [Ray.side_neg_iff (by linarith [(Ray.rightGraph_mem hc₂ ‖twistCoord n i z‖).1])
      (Ray.rightGraph_mem hc₂ _).2 him]
    exact h2.trans_le (leftGraph_le_rightGraph hm2 _)
  obtain ⟨h3, h4⟩ := Ray.cutFun_sign_of_one_lt (c₁ := c₁) (c₂ := c₂) hr
  exact ⟨h3.trans ⟨And.left, fun h => ⟨h, hR⟩⟩,
    h4.trans ⟨fun h => h.resolve_right hR.le.not_gt, Or.inl⟩⟩

/-- In the right window the cut function has the opposite sign of the right side. -/
theorem cutFun_sign_right {b m' c₁ c₂ : ℝ} (hc₁ : -Real.pi ≤ c₁) (hm1 : c₁ ≤ m') (hm : m' ≤ 0)
    {z : ℂ} (hz : z ∈ rightRegion n i m' b) :
    (0 < Ray.cutFun c₁ c₂ (twistCoord n i z) ↔ rightSide n i c₂ z < 0) ∧
      (Ray.cutFun c₁ c₂ (twistCoord n i z) < 0 ↔ 0 < rightSide n i c₂ z) := by
  obtain ⟨⟨him, hr, h1, -⟩, -⟩ := hz
  rw [Ray.side_pos_iff (by linarith [(Ray.rightGraph_mem hm ‖twistCoord n i z‖).1])
    (Ray.rightGraph_mem hm _).2 him] at h1
  have hL : 0 < Ray.side (Ray.leftGraph c₁ ‖twistCoord n i z‖) (twistCoord n i z) := by
    rw [Ray.side_pos_iff (Ray.leftGraph_mem hc₁ _).1
      (by linarith [(Ray.leftGraph_mem hc₁ ‖twistCoord n i z‖).2]) him]
    exact (leftGraph_le_rightGraph hm1 _).trans_lt h1
  obtain ⟨h3, h4⟩ := Ray.cutFun_sign_of_one_lt (c₁ := c₁) (c₂ := c₂) hr
  exact ⟨h3.trans ⟨And.right, fun h => ⟨hL, h⟩⟩,
    h4.trans ⟨fun h => h.resolve_left hL.le.not_gt, Or.inr⟩⟩

/-- A function of the pieces inside `U` that does not change when a piece shrinks around its zero
set or its coordinate keeps its signs, is odd in the coordinate and is additive on two disjoint
pieces, as the class of slots is in each of its slots. -/
structure IsPieceInvariant {G : Type*} [AddCommGroup G] (U : Set ℂ)
    (Φ : ∀ A : Piece n, A.region ⊆ U → G) : Prop where
  /-- Shrinking a piece changes nothing. -/
  map_shrinks : ∀ (A' A : Piece n) (h' : A'.region ⊆ U) (h : A.region ⊆ U),
    A'.Shrinks A → Φ A' h' = Φ A h
  /-- A coordinate with the same signs changes nothing. -/
  map_sameSign : ∀ (A' A : Piece n) (h' : A'.region ⊆ U) (h : A.region ⊆ U),
    A'.SameSign A → Φ A' h' = Φ A h
  /-- The opposite coordinate changes the sign. -/
  map_neg : ∀ (A : Piece n) (h : A.region ⊆ U), Φ A.neg h = -Φ A h
  /-- Two disjoint pieces add up. -/
  map_union : ∀ (A B : Piece n) (f : ℂ → ℝ) (hf : Continuous f)
    (hA : ∀ z ∈ A.region, f z = 0 ↔ A.height z = 0)
    (hB : ∀ z ∈ B.region, f z = 0 ↔ B.height z = 0) (h : (A.union B f hf hA hB).region ⊆ U),
    Disjoint A.region B.region → Φ (A.union B f hf hA hB) h =
      Φ (A.withHeight f hf hA) (subset_union_left.trans h) +
        Φ (B.withHeight f hf hB) (subset_union_right.trans h)

/-- **The segment is the left ray minus the right ray.** -/
theorem IsPieceInvariant.cutPiece_eq {G : Type*} [AddCommGroup G] {U : Set ℂ}
    {Φ : ∀ A : Piece n, A.region ⊆ U → G} (hΦ : IsPieceInvariant U Φ) {a b m' c₁ c₂ : ℝ}
    (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c₁) (hcm : c₁ < m') (hmc : m' < c₂)
    (hcb : c₂ < b) (hb : b ≤ -(Real.pi / 2) + angleTol n) (hX : (cutPiece i a b).region ⊆ U)
    (hL : (leftPiece i a m' c₁ ha hac hcm (by linarith)).region ⊆ U)
    (hR : (rightPiece i m' b c₂ (by linarith) hmc hcb hb).region ⊆ U) :
    Φ (cutPiece i a b) hX = Φ (leftPiece i a m' c₁ ha hac hcm (by linarith)) hL -
      Φ (rightPiece i m' b c₂ (by linarith) hmc hcb hb) hR := by
  have htol := angleTol_lt n
  set L := leftPiece i a m' c₁ ha hac hcm (by linarith) with hLdef
  set Rp := rightPiece i m' b c₂ (by linarith) hmc hcb hb with hRdef
  let f : ℂ → ℝ := fun z => Ray.cutFun c₁ c₂ (twistCoord n i z)
  have hf : Continuous f := (Ray.continuous_cutFun c₁ c₂).comp (continuous_twistCoord n i)
  have sL : ∀ z ∈ L.region, (0 < f z ↔ 0 < L.height z) ∧ (f z < 0 ↔ L.height z < 0) :=
    fun z hz => cutFun_sign_left i (by linarith) hmc.le (by linarith) hz
  have sR : ∀ z ∈ Rp.region, (0 < f z ↔ Rp.height z < 0) ∧ (f z < 0 ↔ 0 < Rp.height z) :=
    fun z hz => cutFun_sign_right i (by linarith) hcm.le (by linarith) hz
  have zL : ∀ z ∈ L.region, f z = 0 ↔ L.height z = 0 := fun z hz => by
    obtain ⟨h1, h2⟩ := sL z hz
    constructor <;> intro h <;> by_contra h' <;> rcases lt_or_gt_of_ne h' with h3 | h3
    · linarith [h2.2 h3]
    · linarith [h1.2 h3]
    · linarith [h2.1 h3]
    · linarith [h1.1 h3]
  have zR : ∀ z ∈ Rp.region, f z = 0 ↔ Rp.height z = 0 := fun z hz => by
    obtain ⟨h1, h2⟩ := sR z hz
    constructor <;> intro h <;> by_contra h' <;> rcases lt_or_gt_of_ne h' with h3 | h3
    · linarith [h1.2 h3]
    · linarith [h2.2 h3]
    · linarith [h2.1 h3]
    · linarith [h1.1 h3]
  let C := cutRaysPiece i a b c₁ c₂ ha hac (by linarith) (by linarith) hcb hb
  have hC : C.region ⊆ U := hX
  let V := Piece.union L Rp f hf zL zR
  have hV : V.region ⊆ U := union_subset hL hR
  let L' := L.withHeight f hf zL
  let R' := Rp.withHeight f hf zR
  have e1 : Φ C hC = Φ (cutPiece i a b) hX := hΦ.map_sameSign _ _ _ _
    (cutRaysPiece_sameSign i ha hac (by linarith) (by linarith) hcb hb)
  have e2 : Φ V hV = Φ C hC :=
    hΦ.map_shrinks _ _ _ _
      (show V.Shrinks C from ⟨fun z _ _ hz => ⟨by
          rcases hz with h | h
          · exact leftRegion_subset_cutDomain i (by linarith) (by linarith)
              (by linarith) h
          · exact rightRegion_subset_cutDomain i (by linarith) (by linarith) (by linarith) h,
          rfl⟩, fun z hn hp hz h0 => by
        have hu : 1 < ‖twistCoord n i z‖ := by
          by_contra hle
          exact (Ray.cutFun_pos_of_norm_le_one (not_lt.1 hle)
            (hz.1.imp id fun h' => h'.1)).ne' h0
        obtain ⟨him, hl, hr⟩ := hz.1.resolve_left fun h => absurd h hu.le.not_gt
        obtain ⟨h3, h4⟩ := Ray.cutFun_sign_of_one_lt (c₁ := c₁) (c₂ := c₂) hu
        have hn3 : ¬(0 < leftSide n i c₁ z ∧ rightSide n i c₂ z < 0) := fun h =>
          absurd h0 (h3.2 h).ne'
        have hn4 : ¬(leftSide n i c₁ z < 0 ∨ 0 < rightSide n i c₂ z) := fun h =>
          absurd h0 (h4.2 h).ne
        obtain ⟨g1, g2⟩ := not_or.1 hn4
        have him' := ((twistCoord_im_neg_iff n i z).1 him).le
        rcases not_and_or.1 hn3 with h | h
        · refine Or.inl ?_
          have hm := between_mem_leftWindow i (z := z) (a := a) (b := m') (by linarith) hac
            (by linarith) (by linarith) hcm (by linarith)
            ⟨him', hu.le, not_lt.1 g1, not_lt.1 h⟩ hp
          exact ⟨hm, hz.2⟩
        · refine Or.inr ?_
          have hm := between_mem_rightWindow i (z := z) (a := m') (b := b) (by linarith) hmc
            (by linarith) (by linarith) hcb (by linarith)
            ⟨him', hu.le, not_lt.1 h, not_lt.1 g2⟩ hp
          exact ⟨hm, hz.2⟩⟩)
  have e3 : Φ V hV = Φ L' hL + Φ R' hR := hΦ.map_union L Rp f hf zL zR hV
    (disjoint_leftRegion_rightRegion i (by linarith) le_rfl (by linarith))
  have e4 : Φ L' hL = Φ L hL := hΦ.map_sameSign _ _ _ _
    (Piece.SameSign.of_iff rfl (fun z hz h => (sL z hz).1.2 h) fun z hz h => (sL z hz).2.2 h)
  have e5 : Φ R' hR = Φ Rp.neg hR := hΦ.map_sameSign _ _ _ _
    (Piece.SameSign.of_iff rfl (fun z hz h => (sR z hz).1.2 (neg_pos.1 h))
      fun z hz h => (sR z hz).2.2 (neg_lt_zero.1 h))
  rw [← e1, ← e2, e3, e4, e5, hΦ.map_neg, sub_eq_add_neg]

namespace TwistSetting

variable (S : TwistSetting n m) (R : Type) [CommRing R]

/-- The class of a pair is invariant in its first piece. -/
theorem isPieceInvariant_classOf (X : ActivePair S.left) :
    IsPieceInvariant X.fst.region fun A h => S.classOf (X.withFst A h) R where
  map_shrinks _ _ _ _ h :=
    S.classOf_eq_of_shrinks R h (Piece.Shrinks.refl _) fun _ _ _ _ _ _ => rfl
  map_sameSign _ _ _ _ h :=
    S.classOf_eq_of_sameSign R h (Piece.SameSign.refl _) fun _ _ _ _ _ _ => rfl
  map_neg _ _ := S.classOf_neg_fst R rfl rfl (fun _ _ _ _ _ _ => rfl) fun _ _ => rfl
  map_union _ _ _ _ _ _ _ hd :=
    S.classOf_add_fst R rfl rfl (fun _ _ _ hz => ⟨Or.inl hz, rfl⟩)
      (fun _ _ _ hz => ⟨Or.inr hz, rfl⟩) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ hz => hz) hd

/-- **The segment is the left ray minus the right ray**, beside any other piece. -/
theorem classOf_cutPiece (X : ActivePair S.left) {a b m' c₁ c₂ : ℝ}
    (hX : X.fst = cutPiece S.left a b) (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c₁)
    (hcm : c₁ < m') (hmc : m' < c₂) (hcb : c₂ < b) (hb : b ≤ -(Real.pi / 2) + angleTol n)
    (hL : (leftPiece S.left a m' c₁ ha hac hcm (by linarith)).region ⊆ X.fst.region)
    (hR : (rightPiece S.left m' b c₂ (by linarith) hmc hcb hb).region ⊆ X.fst.region) :
    S.classOf X R =
      S.classOf (X.withFst (leftPiece S.left a m' c₁ ha hac hcm (by linarith)) hL) R -
        S.classOf (X.withFst (rightPiece S.left m' b c₂ (by linarith) hmc hcb hb) hR) R := by
  obtain ⟨A, B, hA, hB, hd, T, hT⟩ := X
  subst hX
  exact (S.isPieceInvariant_classOf R ⟨cutPiece S.left a b, B, hA, hB, hd, T, hT⟩).cutPiece_eq
    S.left ha hac hcm hmc hcb hb subset_rfl hL hR

end TwistSetting

end Config

end Braid
