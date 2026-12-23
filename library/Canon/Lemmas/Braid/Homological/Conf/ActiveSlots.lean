import Canon.Lemmas.Braid.Homological.Conf.HalfPieces
import Canon.Lemmas.Braid.Homological.Conf.RaySlots

/-!
# Two moving slots next to two neighbouring punctures

Fix neighbouring punctures `i`, `i + 1` and rays below other punctures.  A pair of pieces near
`i`, `i + 1`, with a branch of the logarithm of the squared difference, completes the rays to slots
on the configurations; a single piece is the pair with an empty second piece.  The relations between
the classes of such slots reduce to conditions on the pieces, and the lift of the half twist pulls
them back to each other.

## Main definitions and results

* `Braid.Config.TwistSetting`, `Braid.Config.ActivePair`, `Braid.Config.TwistSetting.classOf`.
* `Braid.Config.TwistSetting.classOf_eq_of_subset`, `Braid.Config.TwistSetting.classOf_eq_of_sign`,
  `Braid.Config.TwistSetting.classOf_neg_fst`, `Braid.Config.TwistSetting.classOf_add_fst`,
  `Braid.Config.TwistSetting.classOf_swap`, `Braid.Config.TwistSetting.lift_comp_classOf`.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace

namespace Braid

namespace Config

variable {n m : ℕ}

/-- The piece without points. -/
def emptyPiece (n : ℕ) : Piece n where
  region := ∅
  isOpen_region := isOpen_empty
  region_subset := empty_subset _
  height := 0
  continuous_height := continuous_const
  isClosed_zero := by simp

/-- The strip below a puncture other than `i`, `i + 1` is away from the active strip. -/
theorem five_halves_lt_of_mem_stripPiece {i : Fin (n - 1)} {j : Fin n} (h : (j : ℕ) ≠ i)
    (h' : (j : ℕ) ≠ i + 1) {z : ℂ} (hz : z ∈ (stripPiece j).region) :
    5 / 2 < |(twistCoord n i z).re| := by
  have h3 := three_le_abs_re_twistCoord n h h'
  have e := congrArg Complex.re (twistCoord_sub i z (standardCoord n j : ℂ))
  rw [Complex.re_mul_ofReal, Complex.sub_re, Complex.sub_re, Complex.ofReal_re] at e
  have h2 : |(twistCoord n i z).re - (twistCoord n i (standardCoord n j : ℂ)).re| < 1 / 2 := by
    rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    exact hz.2
  have h4 := abs_sub_abs_le_abs_sub (twistCoord n i (standardCoord n j : ℂ)).re
    (twistCoord n i z).re
  rw [abs_sub_comm] at h2
  linarith

/-- Pieces for the two moving slots next to the punctures `i`, `i + 1`, with the branch at the
pair. -/
structure ActivePair (i : Fin (n - 1)) where
  /-- A pair from its parts. -/
  ofData ::
  /-- The first piece. -/
  fst : Piece n
  /-- The second piece. -/
  snd : Piece n
  /-- The first piece is in the active strip. -/
  fst_subset : fst.region ⊆ activeStrip n i
  /-- The second piece is in the active strip. -/
  snd_subset : snd.region ⊆ activeStrip n i
  /-- The pieces are disjoint. -/
  disjoint_regions : Disjoint fst.region snd.region
  /-- The branch at the pair. -/
  sep : ℂ → ℂ → ℂ
  /-- It is a branch. -/
  isSepBranch_sep : IsSepBranch fst.region snd.region sep

/-- A single piece, as a pair with an empty second piece. -/
noncomputable def ActivePair.single {i : Fin (n - 1)} (A : Piece n)
    (hA : A.region ⊆ activeStrip n i) : ActivePair i where
  fst := A
  snd := emptyPiece n
  fst_subset := hA
  snd_subset := empty_subset _
  disjoint_regions := disjoint_empty _
  sep := lowerSep
  isSepBranch_sep := isSepBranch_lowerSep fun _ _ w hw => (hw : w ∈ (∅ : Set ℂ)).elim

/-- Punctures below the moving points, all but those of the indices `k₀ ≤ k₁` different from
`i` and `i + 1`. -/
structure TwistSetting (n m : ℕ) where
  /-- A setting from its parts. -/
  ofData ::
  /-- The punctures below the points. -/
  strand : Fin m → Fin n
  /-- They are different. -/
  injective_strand : Function.Injective strand
  /-- The left of the two punctures. -/
  left : Fin (n - 1)
  /-- The index of the first active slot. -/
  fstIdx : Fin m
  /-- The index of the second active slot. -/
  sndIdx : Fin m
  /-- The first is not after the second. -/
  fstIdx_le : fstIdx ≤ sndIdx
  /-- The other rays are elsewhere. -/
  far : ∀ k, k ≠ fstIdx → k ≠ sndIdx →
    (strand k : ℕ) ≠ left ∧ (strand k : ℕ) ≠ left + 1

namespace TwistSetting

variable (S : TwistSetting n m) (X : ActivePair S.left)

/-- The pieces of all slots. -/
noncomputable def pieces (k : Fin m) : Piece n :=
  if k = S.fstIdx then X.fst else if k = S.sndIdx then X.snd else stripPiece (S.strand k)

/-- The branches at all pairs. -/
noncomputable def seps (k l : Fin m) : ℂ → ℂ → ℂ :=
  if k = S.fstIdx ∧ l = S.sndIdx then X.sep else lowerSep

/-- The first active slot has the first piece. -/
theorem pieces_fst : S.pieces X S.fstIdx = X.fst :=
  if_pos rfl

/-- The second active slot has the second piece, if it is another one. -/
theorem pieces_snd (h : S.sndIdx ≠ S.fstIdx) : S.pieces X S.sndIdx = X.snd := by
  simp [pieces, h]

/-- The other slots have strips. -/
theorem pieces_of_ne {k : Fin m} (h : k ≠ S.fstIdx) (h' : k ≠ S.sndIdx) :
    S.pieces X k = stripPiece (S.strand k) := by
  simp [pieces, h, h']

/-- An active slot lies in the active strip, another one beside it. -/
theorem region_pieces (k : Fin m) :
    ((k = S.fstIdx ∨ k = S.sndIdx) ∧ (S.pieces X k).region ⊆ activeStrip n S.left) ∨
      (k ≠ S.fstIdx ∧ k ≠ S.sndIdx ∧
        ∀ z ∈ (S.pieces X k).region, 5 / 2 < |(twistCoord n S.left z).re|) := by
  by_cases h : k = S.fstIdx
  · subst h
    exact Or.inl ⟨Or.inl rfl, by rw [S.pieces_fst]; exact X.fst_subset⟩
  by_cases h' : k = S.sndIdx
  · subst h'
    exact Or.inl ⟨Or.inr rfl, by rw [S.pieces_snd X h]; exact X.snd_subset⟩
  refine Or.inr ⟨h, h', fun z hz => ?_⟩
  rw [S.pieces_of_ne X h h'] at hz
  exact five_halves_lt_of_mem_stripPiece (S.far k h h').1 (S.far k h h').2 hz

/-- Points of two slots that are not the two active ones have different real parts. -/
theorem re_ne {k l : Fin m} (h : k ≠ l) (hne : ¬(k = S.fstIdx ∧ l = S.sndIdx))
    (hne' : ¬(k = S.sndIdx ∧ l = S.fstIdx)) :
    ∀ z ∈ (S.pieces X k).region, ∀ w ∈ (S.pieces X l).region, w.re ≠ z.re := by
  intro z hz w hw e
  have e' : (twistCoord n S.left w).re = (twistCoord n S.left z).re := by
    rw [twistCoord_re, twistCoord_re, e]
  rcases S.region_pieces X k with ⟨hk, hk'⟩ | ⟨hk0, hk1, hk'⟩ <;>
    rcases S.region_pieces X l with ⟨hl, hl'⟩ | ⟨hl0, hl1, hl'⟩
  · rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · exact h rfl
    · exact hne ⟨rfl, rfl⟩
    · exact hne' ⟨rfl, rfl⟩
    · exact h rfl
  · have h1 : |(twistCoord n S.left z).re| < 5 / 2 := hk' hz
    have h2 := hl' w hw
    rw [e'] at h2
    linarith
  · have h1 : |(twistCoord n S.left w).re| < 5 / 2 := hl' hw
    have h2 := hk' z hz
    rw [← e'] at h2
    linarith
  · rw [S.pieces_of_ne X hk0 hk1] at hz
    rw [S.pieces_of_ne X hl0 hl1] at hw
    exact re_ne_of_mem_stripPiece (S.injective_strand.ne h) hz hw e

/-- The slots are disjoint. -/
theorem disjoint_pieces :
    Pairwise (Function.onFun Disjoint fun k => (S.pieces X k).region) := by
  intro k l h
  by_cases h1 : k = S.fstIdx ∧ l = S.sndIdx
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [Function.onFun, S.pieces_fst, S.pieces_snd X h.symm]
    exact X.disjoint_regions
  by_cases h2 : k = S.sndIdx ∧ l = S.fstIdx
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [Function.onFun, S.pieces_fst, S.pieces_snd X h]
    exact X.disjoint_regions.symm
  exact Set.disjoint_left.2 fun z hz hz' => S.re_ne X h h1 h2 z hz z hz' rfl

/-- The branches at the pairs are branches. -/
theorem isSepBranch_seps (k l : Fin m) (h : k < l) :
    IsSepBranch (S.pieces X k).region (S.pieces X l).region (S.seps X k l) := by
  by_cases h1 : k = S.fstIdx ∧ l = S.sndIdx
  · obtain ⟨rfl, rfl⟩ := h1
    rw [seps, if_pos ⟨rfl, rfl⟩, S.pieces_fst, S.pieces_snd X h.ne']
    exact X.isSepBranch_sep
  · rw [seps, if_neg h1]
    refine isSepBranch_lowerSep (S.re_ne X h.ne h1 ?_)
    rintro ⟨rfl, rfl⟩
    exact h.not_ge S.fstIdx_le

/-- The slots of the pair. -/
noncomputable def slots : PlanarSlots (standardPunctures n) m :=
  slotsOfPieces (S.pieces X) (S.disjoint_pieces X) (S.seps X) (S.isSepBranch_seps X)

/-- The heights of the slots. -/
@[simp]
theorem slots_height (k : Fin m) : (S.slots X).height k = (S.pieces X k).height :=
  rfl

variable (R : Type) [CommRing R]

/-- The class of the pair. -/
noncomputable def classOf :
    (singularChainComplexB R
        (LogCover.Total (funs (P := standardPunctures n) (n := m)))).homology m ⟶
      relativeHomology R (univ : Set (Fin m → ℝ)) ({0}ᶜ : Set (Fin m → ℝ)) (subset_univ _) m :=
  (S.slots X).toSlotData.chart.localClass R m

variable {X}

/-- An inclusion inside the disc for both pieces gives it for all slots. -/
theorem restricts {X' : ActivePair S.left}
    (hA : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ X'.fst.region →
      z ∈ X.fst.region)
    (hB : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ X'.snd.region →
      z ∈ X.snd.region)
    (hS : ∀ z ∈ X'.fst.region, ∀ w ∈ X'.snd.region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      X'.sep z w = X.sep z w) : PlanarSlots.Restricts (S.slots X') (S.slots X) := by
  refine restricts_slotsOfPieces (fun k z hn hp hz => ?_) fun k l h z hz w hw hnz hnw => ?_
  · unfold pieces at hz ⊢
    split_ifs at hz ⊢
    exacts [hA z hn hp hz, hB z hn hp hz, hz]
  · unfold seps
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := h1
      rw [S.pieces_fst] at hz
      rw [S.pieces_snd X' h.ne'] at hw
      exact hS z hz w hw hnz hnw
    · rfl

/-- **Shrinking the pieces.** -/
theorem classOf_eq_of_subset {X' : ActivePair S.left}
    (hA : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ X'.fst.region →
      z ∈ X.fst.region ∧ X'.fst.height z = X.fst.height z)
    (hB : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ X'.snd.region →
      z ∈ X.snd.region ∧ X'.snd.height z = X.snd.height z)
    (hS : ∀ z ∈ X'.fst.region, ∀ w ∈ X'.snd.region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      X'.sep z w = X.sep z w)
    (hA0 : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ X.fst.region →
      X.fst.height z = 0 → z ∈ X'.fst.region)
    (hB0 : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ X.snd.region →
      X.snd.height z = 0 → z ∈ X'.snd.region) :
    S.classOf X' R = S.classOf X R := by
  refine PlanarSlots.localClass_eq_of_restricts R
    (S.restricts (fun z h1 h2 h3 => (hA z h1 h2 h3).1) (fun z h1 h2 h3 => (hB z h1 h2 h3).1) hS)
    (fun k z hz => ?_) (fun k z hz h0 => ?_) m
  · have hn := mem_closedBall_zero_iff.1 z.1.2
    change (z.1 : ℂ) ∈ (S.pieces X' k).region at hz
    simp only [slots_height]
    unfold pieces at hz ⊢
    split_ifs at hz ⊢
    exacts [(hA _ hn z.2 hz).2, (hB _ hn z.2 hz).2, rfl]
  · have hn := mem_closedBall_zero_iff.1 z.1.2
    change (z.1 : ℂ) ∈ (S.pieces X k).region at hz
    show (z.1 : ℂ) ∈ (S.pieces X' k).region
    simp only [slots_height] at h0
    unfold pieces at hz h0 ⊢
    split_ifs at hz h0 ⊢
    exacts [hA0 _ hn z.2 hz h0, hB0 _ hn z.2 hz h0, hz]

/-- **Coordinates of the same sign** outside closed sets inside the pieces. -/
theorem classOf_eq_of_sign {X' : ActivePair S.left} (hA : X'.fst.region = X.fst.region)
    (hB : X'.snd.region = X.snd.region)
    (hS : ∀ z ∈ X'.fst.region, ∀ w ∈ X'.snd.region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      X'.sep z w = X.sep z w)
    (KA KB : Set (UnmarkedPoint (standardPunctures n))) (hKA : IsClosed KA) (hKB : IsClosed KB)
    (hA' : ∀ z, (z ∈ KA → (z.1 : ℂ) ∈ X.fst.region) ∧
      ((z.1 : ℂ) ∈ X.fst.region → z ∉ KA → 0 < X.fst.height z.1 * X'.fst.height z.1))
    (hB' : ∀ z, (z ∈ KB → (z.1 : ℂ) ∈ X.snd.region) ∧
      ((z.1 : ℂ) ∈ X.snd.region → z ∉ KB → 0 < X.snd.height z.1 * X'.snd.height z.1)) :
    S.classOf X' R = S.classOf X R := by
  refine PlanarSlots.localClass_eq_of_height R
    (S.restricts (fun z _ _ h => hA ▸ h) (fun z _ _ h => hB ▸ h) hS) (fun k z hz => ?_)
    (fun k => if k = S.fstIdx then KA
      else if k = S.sndIdx then KB
      else {z | (z.1 : ℂ) ∈ (S.pieces X k).region ∧ (S.pieces X k).height z.1 = 0})
    (fun k => ?_) (fun k => ?_) (fun k z hz hzK => ?_) m
  · change (z.1 : ℂ) ∈ (S.pieces X k).region at hz
    show (z.1 : ℂ) ∈ (S.pieces X' k).region
    unfold pieces at hz ⊢
    split_ifs at hz ⊢
    exacts [hA ▸ hz, hB ▸ hz, hz]
  · split_ifs
    exacts [hKA, hKB, (S.pieces X k).isClosed_zero]
  · intro z hz
    show (z.1 : ℂ) ∈ (S.pieces X k).region
    split_ifs at hz with h h'
    · rw [pieces, if_pos h]
      exact (hA' z).1 hz
    · rw [pieces, if_neg h, if_pos h']
      exact (hB' z).1 hz
    · exact hz.1
  · change (z.1 : ℂ) ∈ (S.pieces X k).region at hz
    simp only [slots_height]
    split_ifs at hzK with h h'
    · simp only [pieces, if_pos h] at hz ⊢
      exact (hA' z).2 hz hzK
    · simp only [pieces, if_neg h, if_pos h'] at hz ⊢
      exact (hB' z).2 hz hzK
    · have e : S.pieces X' k = S.pieces X k := by rw [S.pieces_of_ne X' h h', S.pieces_of_ne X h h']
      rw [e]
      exact mul_self_pos.2 fun h0 => hzK ⟨hz, h0⟩

/-- **The opposite coordinate on the first piece.** -/
theorem classOf_neg_fst {X' : ActivePair S.left} (hA : X'.fst.region = X.fst.region)
    (hB : X'.snd = X.snd)
    (hS : ∀ z ∈ X'.fst.region, ∀ w ∈ X'.snd.region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      X'.sep z w = X.sep z w)
    (hneg : ∀ z ∈ X.fst.region, X'.fst.height z = -X.fst.height z) :
    S.classOf X' R = -S.classOf X R := by
  refine PlanarSlots.localClass_eq_neg R
    (S.restricts (fun z _ _ h => hA ▸ h) (fun z _ _ h => hB ▸ h) hS) (fun k z hz => ?_) S.fstIdx
    (fun z hz => ?_) (fun k hk z _ => ?_)
  · change (z.1 : ℂ) ∈ (S.pieces X k).region at hz
    show (z.1 : ℂ) ∈ (S.pieces X' k).region
    unfold pieces at hz ⊢
    split_ifs at hz ⊢
    exacts [hA ▸ hz, hB ▸ hz, hz]
  · change (z.1 : ℂ) ∈ (S.pieces X S.fstIdx).region at hz
    simp only [slots_height, S.pieces_fst] at hz ⊢
    exact hneg _ hz
  · simp [pieces, hk, hB]

/-- **Splitting the first piece.** -/
theorem classOf_add_fst {Y Z : ActivePair S.left} (hY : Y.snd = X.snd) (hZ : Z.snd = X.snd)
    (hYA : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ Y.fst.region →
      z ∈ X.fst.region ∧ Y.fst.height z = X.fst.height z)
    (hZA : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ Z.fst.region →
      z ∈ X.fst.region ∧ Z.fst.height z = X.fst.height z)
    (hYS : ∀ z ∈ Y.fst.region, ∀ w ∈ Y.snd.region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → Y.sep z w = X.sep z w)
    (hZS : ∀ z ∈ Z.fst.region, ∀ w ∈ Z.snd.region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → Z.sep z w = X.sep z w)
    (hu : ∀ z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ X.fst.region →
      z ∈ Y.fst.region ∨ z ∈ Z.fst.region)
    (hd : Disjoint Y.fst.region Z.fst.region) :
    S.classOf X R = S.classOf Y R + S.classOf Z R := by
  refine PlanarSlots.localClass_eq_add R
    (S.restricts (fun z h1 h2 h3 => (hYA z h1 h2 h3).1) (fun z _ _ h => hY ▸ h) hYS)
    (S.restricts (fun z h1 h2 h3 => (hZA z h1 h2 h3).1) (fun z _ _ h => hZ ▸ h) hZS)
    (fun k z hz => ?_) (fun k z hz => ?_) S.fstIdx (fun k hk => ?_) (fun k hk => ?_)
    (fun z hz => ?_) ?_ m
  · have hn := mem_closedBall_zero_iff.1 z.1.2
    change (z.1 : ℂ) ∈ (S.pieces Y k).region at hz
    simp only [slots_height]
    unfold pieces at hz ⊢
    split_ifs at hz ⊢
    exacts [(hYA _ hn z.2 hz).2, by rw [hY], rfl]
  · have hn := mem_closedBall_zero_iff.1 z.1.2
    change (z.1 : ℂ) ∈ (S.pieces Z k).region at hz
    simp only [slots_height]
    unfold pieces at hz ⊢
    split_ifs at hz ⊢
    exacts [(hZA _ hn z.2 hz).2, by rw [hZ], rfl]
  · intro z hz
    change (z.1 : ℂ) ∈ (S.pieces X k).region at hz
    show (z.1 : ℂ) ∈ (S.pieces Y k).region
    simpa [pieces, hk, hY] using hz
  · intro z hz
    change (z.1 : ℂ) ∈ (S.pieces X k).region at hz
    show (z.1 : ℂ) ∈ (S.pieces Z k).region
    simpa [pieces, hk, hZ] using hz
  · change (z.1 : ℂ) ∈ (S.pieces X S.fstIdx).region at hz
    rw [S.pieces_fst] at hz
    rcases hu _ (mem_closedBall_zero_iff.1 z.1.2) z.2 hz with h | h
    · exact Or.inl (show (z.1 : ℂ) ∈ (S.pieces Y S.fstIdx).region by rwa [S.pieces_fst])
    · exact Or.inr (show (z.1 : ℂ) ∈ (S.pieces Z S.fstIdx).region by rwa [S.pieces_fst])
  · refine Disjoint.preimage (fun z : UnmarkedPoint (standardPunctures n) => (z.1 : ℂ)) ?_
    show Disjoint (S.pieces Y S.fstIdx).region (S.pieces Z S.fstIdx).region
    rwa [S.pieces_fst, S.pieces_fst]

/-- A sum over pairs of indices does not change when two indices with none between them are
exchanged in all pairs but their own. -/
theorem sum_pairs_swap {A : Type*} [AddCommMonoid A] {k₀ k₁ : Fin m} (h : k₀ < k₁)
    (hbet : ∀ k, ¬(k₀ < k ∧ k < k₁)) (f : Fin m → Fin m → A) :
    ∑ k, ∑ l ∈ Finset.Ioi k, f k l =
      ∑ k, ∑ l ∈ Finset.Ioi k, if k = k₀ ∧ l = k₁ then f k l
        else f (Equiv.swap k₀ k₁ k) (Equiv.swap k₀ k₁ l) := by
  let φ : (Σ _ : Fin m, Fin m) → Σ _ : Fin m, Fin m := fun q =>
    if q.1 = k₀ ∧ q.2 = k₁ then q else ⟨Equiv.swap k₀ k₁ q.1, Equiv.swap k₀ k₁ q.2⟩
  have hord : ∀ k l, k < l → ¬(k = k₀ ∧ l = k₁) →
      Equiv.swap k₀ k₁ k < Equiv.swap k₀ k₁ l := fun k l hkl hne => by
    have h1 := hbet k
    have h2 := hbet l
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, not_and] at * <;> omega
  have hφ : ∀ q : Σ _ : Fin m, Fin m, q ∈ Finset.univ.sigma (fun k => Finset.Ioi k) →
      φ q ∈ Finset.univ.sigma (fun k => Finset.Ioi k) ∧ φ (φ q) = q := fun ⟨k, l⟩ hq => by
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq ⊢
    by_cases hc : k = k₀ ∧ l = k₁
    · simp [φ, hc, h]
    · have h1 := hord k l hq hc
      refine ⟨by simpa [φ, hc] using h1, ?_⟩
      have hc' : ¬(Equiv.swap k₀ k₁ k = k₀ ∧ Equiv.swap k₀ k₁ l = k₁) := by
        rintro ⟨e, e'⟩
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e'
        omega
      simp [φ, hc, hc']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' φ φ (fun q hq => (hφ q hq).1) (fun q hq => (hφ q hq).1)
    (fun q hq => (hφ q hq).2) (fun q hq => (hφ q hq).2) fun q hq => ?_
  by_cases hc : q.1 = k₀ ∧ q.2 = k₁
  · simp [φ, hc]
  · have hc2 := (hφ q hq).2
    simp only [φ, if_neg hc] at hc2 ⊢
    have hc' : ¬((Equiv.swap k₀ k₁) q.1 = k₀ ∧ (Equiv.swap k₀ k₁) q.2 = k₁) := fun h' => by
      rw [if_pos h'] at hc2
      exact hc ⟨(congrArg Sigma.fst hc2).symm.trans h'.1,
        (congrArg Sigma.snd hc2).symm.trans h'.2⟩
    simp [if_neg hc']

/-- **Exchanging the two active slots.** -/
theorem classOf_swap {X' : ActivePair S.left} (hne : S.fstIdx ≠ S.sndIdx)
    (hbet : ∀ k, ¬(S.fstIdx < k ∧ k < S.sndIdx)) (hA : X'.fst = X.snd) (hB : X'.snd = X.fst)
    (b : ℤ) (hS : ∀ z ∈ X'.fst.region, ∀ w ∈ X'.snd.region,
      X'.sep z w = X.sep w z + b * (2 * Real.pi * Complex.I)) :
    S.classOf X' R = -(HomologicalComplex.homologyMap (singularChainMap R
      (LogCover.deckMap (g := funs (P := standardPunctures n) (n := m)) (-![0, b]))) m ≫
        S.classOf X R) := by
  have hlt : S.fstIdx < S.sndIdx := lt_of_le_of_ne S.fstIdx_le hne
  have hp : ∀ k, S.pieces X' k = S.pieces X (Equiv.swap S.fstIdx S.sndIdx k) := fun k => by
    rcases eq_or_ne k S.fstIdx with rfl | h
    · rw [Equiv.swap_apply_left, S.pieces_fst, S.pieces_snd X hne.symm, hA]
    rcases eq_or_ne k S.sndIdx with rfl | h'
    · rw [Equiv.swap_apply_right, S.pieces_fst, S.pieces_snd X' hne.symm, hB]
    rw [Equiv.swap_apply_of_ne_of_ne h h', S.pieces_of_ne X h h', S.pieces_of_ne X' h h']
  refine PlanarSlots.localClass_swap R hne b (fun k => ?_) (fun k z _ => ?_) (fun _ _ _ => rfl)
    fun w hw => ?_
  · ext z
    show _ ∈ (S.pieces X' k).region ↔ _ ∈ (S.pieces X _).region
    rw [hp]
  · simp only [slots_height, hp]
  · rw [sum_pairs_swap hlt hbet fun k l => (S.slots X).sepLog k l
      (point w (Equiv.swap S.fstIdx S.sndIdx k)) (point w (Equiv.swap S.fstIdx S.sndIdx l))]
    have hb : (b : ℂ) * (2 * Real.pi * Complex.I) = ∑ k, ∑ l ∈ Finset.Ioi k,
        if k = S.fstIdx ∧ l = S.sndIdx then (b : ℂ) * (2 * Real.pi * Complex.I) else 0 := by
      rw [Finset.sum_eq_single S.fstIdx (fun k _ hk => Finset.sum_eq_zero fun l _ => if_neg
        fun e => hk e.1) (by simp), Finset.sum_eq_single S.sndIdx
        (fun l _ hl => if_neg fun e => hl e.2) (by simp [hlt])]
      simp
    rw [hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    show S.seps X' k l _ _ = _
    by_cases hc : k = S.fstIdx ∧ l = S.sndIdx
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, if_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
      show S.seps X' _ _ _ _ = S.seps X _ _ _ _ + _
      rw [seps, seps, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      have h1 : point w S.fstIdx ∈ (S.pieces X' S.fstIdx).region := hw _
      have h2 : point w S.sndIdx ∈ (S.pieces X' S.sndIdx).region := hw _
      rw [S.pieces_fst] at h1
      rw [S.pieces_snd X' hne.symm] at h2
      exact hS _ h1 _ h2
    · rw [if_neg hc, if_neg hc, add_zero]
      show S.seps X' k l _ _ = S.seps X _ _ _ _
      rw [seps, seps, if_neg hc, if_neg ?_, Equiv.swap_apply_self, Equiv.swap_apply_self]
      rintro ⟨e, e'⟩
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e'
      subst e; subst e'
      exact (Finset.mem_Ioi.1 hl).not_gt hlt

/-- **The lift of the half twist** pulls the class of a pair back to that of its preimage, with
the given number `a` of turns at the first piece. -/
theorem lift_comp_classOf {X' : ActivePair S.left}
    {F : C(LogCover.Total (funs (P := standardPunctures n) (n := m)),
      LogCover.Total (funs (P := standardPunctures n) (n := m)))}
    (hFp : ∀ x, LogCover.proj (F x) = mapFun (halfTwist n S.left) (LogCover.proj x))
    (hFd : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    {x₀ : LogCover.Total (funs (P := standardPunctures n) (n := m))}
    {w₀ : Tuples (standardPunctures n) m} (hw₀ : ∀ k, ‖point w₀ k‖ = 1)
    (hx₀ : LogCover.proj x₀ = mk w₀) (hFx : F x₀ = x₀) (a : ℤ)
    (hA : ∀ z : UnmarkedPoint (standardPunctures n), (z.1 : ℂ) ∈ X.fst.region →
      ((pointMap (halfTwist n S.left) z).1 : ℂ) ∈ X'.fst.region ∧
      X.fst.height z.1 = X'.fst.height (pointMap (halfTwist n S.left) z).1 ∧
      ∑ p ∈ standardPunctures n, Complex.logChange (fun s =>
          twistPath n S.left s z.1 - markedImage (twistPath n S.left s) p) =
        rayLog n (pointMap (halfTwist n S.left) z).1 - rayLog n z.1 +
          a * (2 * Real.pi * Complex.I))
    (hA0 : ∀ z : UnmarkedPoint (standardPunctures n),
      ((pointMap (halfTwist n S.left) z).1 : ℂ) ∈ X'.fst.region →
        X'.fst.height (pointMap (halfTwist n S.left) z).1 = 0 → (z.1 : ℂ) ∈ X.fst.region)
    (hB : ∀ z : UnmarkedPoint (standardPunctures n), (z.1 : ℂ) ∈ X.snd.region →
      ((pointMap (halfTwist n S.left) z).1 : ℂ) ∈ X'.snd.region ∧
      X.snd.height z.1 = X'.snd.height (pointMap (halfTwist n S.left) z).1 ∧
      ∑ p ∈ standardPunctures n, Complex.logChange (fun s =>
          twistPath n S.left s z.1 - markedImage (twistPath n S.left s) p) =
        rayLog n (pointMap (halfTwist n S.left) z).1 - rayLog n z.1)
    (hB0 : ∀ z : UnmarkedPoint (standardPunctures n),
      ((pointMap (halfTwist n S.left) z).1 : ℂ) ∈ X'.snd.region →
        X'.snd.height (pointMap (halfTwist n S.left) z).1 = 0 → (z.1 : ℂ) ∈ X.snd.region)
    (hS : S.fstIdx ≠ S.sndIdx → ∀ z w : UnmarkedPoint (standardPunctures n),
      (z.1 : ℂ) ∈ X.fst.region → (w.1 : ℂ) ∈ X.snd.region →
      X.sep z.1 w.1 + 2 * Complex.logChange (fun s =>
          twistPath n S.left s z.1 - twistPath n S.left s w.1) =
        X'.sep (pointMap (halfTwist n S.left) z).1 (pointMap (halfTwist n S.left) w).1) :
    HomologicalComplex.homologyMap (singularChainMap R F) m ≫
      HomologicalComplex.homologyMap (singularChainMap R (LogCover.deckMap (-![a, 0]))) m ≫
        S.classOf X' R = S.classOf X R := by
  set h := halfTwist n S.left with hh
  have hfix : ∀ k, k ≠ S.fstIdx → k ≠ S.sndIdx → ∀ z : UnmarkedPoint (standardPunctures n),
      (z.1 : ℂ) ∈ (stripPiece (S.strand k)).region → h.1 z.1 = z.1 := fun k hk hk' z hz =>
    halfTwist_eq_self S.left z.1
      ((by linarith [five_halves_lt_of_mem_stripPiece (S.far k hk hk').1 (S.far k hk hk').2 hz] :
        (2 : ℝ) ≤ |(twistCoord n S.left z.1).re|).trans (Complex.abs_re_le_norm _))
  have hmaps : ∀ k, MapsTo (pointMap h) ((S.slots X).slot k) ((S.slots X').slot k) := by
    intro k z hz
    change (z.1 : ℂ) ∈ (S.pieces X k).region at hz
    show ((pointMap h z).1 : ℂ) ∈ (S.pieces X' k).region
    unfold pieces at hz ⊢
    split_ifs at hz ⊢ with h1 h2
    · exact (hA z hz).1
    · exact (hB z hz).1
    · show ((h.1 z.1 : closedBall (0 : ℂ) 1) : ℂ) ∈ _
      rwa [hfix k h1 h2 z hz]
  have ha : ∀ k, ∀ z : UnmarkedPoint (standardPunctures n), (z.1 : ℂ) ∈ (S.pieces X k).region →
      rayLog n z.1 + ∑ p ∈ standardPunctures n, Complex.logChange (fun s =>
          twistPath n S.left s z.1 - markedImage (twistPath n S.left s) p) =
        rayLog n (pointMap h z).1 +
          (if k = S.fstIdx then a else 0 : ℤ) * (2 * Real.pi * Complex.I) := by
    intro k z hz
    unfold pieces at hz
    split_ifs at hz ⊢ with h1 h2
    · rw [(hA z hz).2.2]
      ring
    · rw [(hB z hz).2.2]
      simp
    · have h5 : 2 ≤ ‖twistCoord n S.left z.1‖ :=
        (by linarith [five_halves_lt_of_mem_stripPiece (S.far k h1 h2).1 (S.far k h1 h2).2 hz] :
          (2 : ℝ) ≤ |(twistCoord n S.left z.1).re|).trans (Complex.abs_re_le_norm _)
      have him := (twistCoord_im_neg_iff n S.left z.1).2 hz.1
      rw [logChange_twistPath_prod_of_im_neg S.left z.1 him
        (by rwa [Ray.halfTurn_of_two_le_norm h5]) (by linarith)]
      show _ = rayLog n (h.1 z.1) + _
      rw [hh]
      simp
  have hb : ∀ k l, k < l → ∀ z w : UnmarkedPoint (standardPunctures n),
      (z.1 : ℂ) ∈ (S.pieces X k).region → (w.1 : ℂ) ∈ (S.pieces X l).region →
      S.seps X k l z.1 w.1 + 2 * Complex.logChange (fun s =>
          twistPath n S.left s z.1 - twistPath n S.left s w.1) =
        S.seps X' k l (pointMap h z).1 (pointMap h w).1 +
          ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    intro k l hkl z w hz hw
    rw [Int.cast_zero, zero_mul, add_zero]
    by_cases hc : k = S.fstIdx ∧ l = S.sndIdx
    · obtain ⟨rfl, rfl⟩ := hc
      rw [S.pieces_fst] at hz
      rw [S.pieces_snd X hkl.ne'] at hw
      simp only [seps, and_self, if_true]
      exact hS hkl.ne z w hz hw
    have hne' : ¬(k = S.sndIdx ∧ l = S.fstIdx) := fun ⟨e, e'⟩ => by
      subst e; subst e'
      exact hkl.not_ge S.fstIdx_le
    simp only [seps, if_neg hc, lowerSep]
    have hzw : z.1 ≠ w.1 := fun e => S.re_ne X hkl.ne hc hne' _ hz _ hw (by rw [e])
    rw [logChange_twistPath_comm S.left z.1 w.1 hzw]
    show _ = 2 * LKCover.lowerLog ((h.1 w.1 : ℂ) - h.1 z.1)
    rcases S.region_pieces X k with ⟨hk, hk'⟩ | ⟨hk0, hk1, hk'⟩
    · rcases S.region_pieces X l with ⟨hl, -⟩ | ⟨-, -, hl'⟩
      · exfalso
        rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
        exacts [hkl.ne rfl, hc ⟨rfl, rfl⟩, hne' ⟨rfl, rfl⟩, hkl.ne rfl]
      · rw [(logChange_twistPath_far S.left z.1 w.1 (hk' hz) (hl' _ hw)).2]
        rw [hh]
        ring
    · rcases S.region_pieces X l with ⟨-, hl'⟩ | ⟨hl0, hl1, hl'⟩
      · rw [(logChange_twistPath_far S.left w.1 z.1 (hl' hw) (hk' _ hz)).1]
        rw [hh]
        ring
      · rw [S.pieces_of_ne X hk0 hk1] at hz
        rw [S.pieces_of_ne X hl0 hl1] at hw
        have ez := hfix k hk0 hk1 z hz
        have ew := hfix l hl0 hl1 w hw
        have e : (fun s => twistPath n S.left s w.1 - twistPath n S.left s z.1) =
            fun _ => (w.1 : ℂ) - z.1 := by
          funext s
          have hf : ∀ {k' : Fin m} {u : UnmarkedPoint (standardPunctures n)},
              k' ≠ S.fstIdx → k' ≠ S.sndIdx → (u.1 : ℂ) ∈ (stripPiece (S.strand k')).region →
              twistPath n S.left s u.1 = u.1 := fun {k'} {u} h1 h2 hu => by
            refine twistCoord_injective n S.left ?_
            rw [twistCoord_twistPath, turn_of_two_le_norm]
            exact (by linarith
              [five_halves_lt_of_mem_stripPiece (S.far k' h1 h2).1 (S.far k' h1 h2).2 hu] :
              (2 : ℝ) ≤ |(twistCoord n S.left u.1).re|).trans (Complex.abs_re_le_norm _)
          rw [hf hl0 hl1 hw, hf hk0 hk1 hz]
        rw [e, Complex.logChange_const (sub_ne_zero.2 fun e' => hzw (Subtype.ext e').symm), ez,
          ew]
        ring
  have hbd : ∀ k, ‖((w₀.1 k).1 : ℂ)‖ = 1 := hw₀
  have hAz : Complex.logChange (fun s => movedProd (twistPath n S.left s) (LogCover.proj x₀)) =
      ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hx₀, logChange_movedProd (continuous_twistPath S.left) (twistPath_injective S.left) w₀]
    simp only [Int.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun k _ =>
      logChange_twistPath_prod_of_norm_eq_one S.left _ (hbd k)
  have hBz : Complex.logChange (fun s => movedSep (twistPath n S.left s) (LogCover.proj x₀)) =
      ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hx₀, logChange_movedSep_of_boundary
      (fun s z hz => twistPath_of_norm_eq_one S.left s z hz) w₀ hw₀]
    simp
  refine PlanarSlots.lift_comp_localClass R (h := h) (D := S.slots X) (D' := S.slots X') hFp hFd
    hmaps ![a, 0] (fun w hw => ?_) (fun k z hz => ?_) (fun k z hz h0 => ?_) m
  · refine ((S.slots X).lift_sheet (S.slots X') (continuous_twistPath S.left)
      (twistPath_injective S.left) (twistPath_zero S.left) (twistPath_one S.left) F.continuous
      hFp hFd hFx hmaps (fun k => if k = S.fstIdx then a else 0) (fun _ _ => 0) 0 0 ha hb hAz hBz
      w hw).trans ?_
    simp
    rfl
  · change (z.1 : ℂ) ∈ (S.pieces X k).region at hz
    simp only [slots_height]
    unfold pieces at hz ⊢
    split_ifs at hz ⊢ with h1 h2
    · exact (hA z hz).2.1
    · exact (hB z hz).2.1
    · show _ = _
      show (stripPiece (S.strand k)).height (z.1 : ℂ) =
        (stripPiece (S.strand k)).height (h.1 z.1 : ℂ)
      rw [hfix k h1 h2 z hz]
  · change ((pointMap h z).1 : ℂ) ∈ (S.pieces X' k).region at hz
    show (z.1 : ℂ) ∈ (S.pieces X k).region
    simp only [slots_height] at h0
    unfold pieces at hz h0 ⊢
    split_ifs at hz h0 ⊢ with h1 h2
    · exact hA0 z hz h0
    · exact hB0 z hz h0
    · have e := hfix k h1 h2 (pointMap h z) hz
      have e' : (pointMap h z).1 = z.1 := h.1.injective e
      rwa [e'] at hz

end TwistSetting

end Config

end Braid
