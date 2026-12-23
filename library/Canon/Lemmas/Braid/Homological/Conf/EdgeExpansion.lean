import Canon.Lemmas.Braid.Homological.Conf.RayExchange

/-!
# The segments between the punctures as sums of rays

For `2 m` standard punctures, the slots of the `m` segments between the punctures `2 k` and
`2 k + 1` have as class the signed sum of the classes of the rays below one puncture of each
pair, with one sign for each right puncture chosen.

## Main definitions and results

* `Braid.Config.piecesClass`: the class of pieces whose points have different real parts.
* `Braid.Config.IsPieceInvariant.discPiece_eq`: a segment is the difference of two rays.
* `Braid.Config.edgeSlots`, `Braid.Config.chosenPuncture`.
* `Braid.Config.localClass_edgeSlots`: the expansion.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace

namespace Braid.Config

variable {n m : ℕ}

/-- Two neighbouring punctures: a segment in the disc of them is the difference of the straight
rays below them, for every invariant function of the pieces in the active strip. -/
theorem IsPieceInvariant.discPiece_eq (i : Fin (n - 1)) {G : Type*} [AddCommGroup G]
    {Φ : ∀ A : Piece n, A.region ⊆ activeStrip n i → G}
    (hΦ : IsPieceInvariant (activeStrip n i) Φ) {a b : Fin n} (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) :
    Φ (discPiece i) (discPiece_subset_activeStrip i) =
      Φ (stripPiece a) (stripPiece_subset_activeStrip_left ha) -
        Φ (stripPiece b) (stripPiece_subset_activeStrip_right hb) := by
  have hmono := rayAngle_strictMono n
  have hB : ∀ k : ℝ, -8 ≤ k → k ≤ 8 → _ := fun k h h' => rayAngle_bounds n h h'
  have hzero := rayAngle_zero n
  rw [hΦ.map_shrinks _ _ _ (cutPiece_subset_activeStrip _ _)
      (discPiece_shrinks_cutPiece i (rayAngle n (-7)) (rayAngle n 7)),
    hΦ.cutPiece_eq i (hB (-7) (by norm_num) (by norm_num)).1
      (hmono (show (-7 : ℝ) < -6 by norm_num)) (hmono (show (-6 : ℝ) < 0 by norm_num))
      (hmono (show (0 : ℝ) < 6 by norm_num)) (hmono (show (6 : ℝ) < 7 by norm_num))
      (hB 7 (by norm_num) (by norm_num)).2 _ (leftPiece_subset_activeStrip _ _ _ _)
      (rightPiece_subset_activeStrip _ _ _ _)]
  congr 1
  · refine (hΦ.map_shrinks _ _ _ (leftHalfRegion_subset_activeStrip i)
      (leftPiece_shrinks_leftHalfRayPiece i _ _ _ _ hzero.le)).trans ?_
    refine (hΦ.map_sameSign _ _ _ (leftHalfRegion_subset_activeStrip i)
      (leftHalfRayPiece_sameSign i _ _)).trans ?_
    exact (hΦ.map_shrinks _ _ _ _ (stripPiece_shrinks_leftHalfPiece i ha)).symm
  · refine (hΦ.map_shrinks _ _ _ (rightHalfRegion_subset_activeStrip i)
      (rightPiece_shrinks_rightHalfRayPiece i _ _ _ _ hzero.ge)).trans ?_
    refine (hΦ.map_sameSign _ _ _ (rightHalfRegion_subset_activeStrip i)
      (rightHalfRayPiece_sameSign i _ _)).trans ?_
    exact (hΦ.map_shrinks _ _ _ _ (stripPiece_shrinks_rightHalfPiece i hb)).symm

/-- Pieces for the slots whose points in different slots have different real parts. -/
def ReSeparated (L : Fin m → Piece n) : Prop :=
  ∀ k l, k ≠ l → ∀ z ∈ (L k).region, ∀ w ∈ (L l).region, w.re ≠ z.re

/-- The slots of such pieces, with the branches `lowerLog`. -/
noncomputable def reSeparatedSlots (L : Fin m → Piece n) (hL : ReSeparated L) :
    PlanarSlots (standardPunctures n) m :=
  slotsOfPieces L (fun k l h => Set.disjoint_left.2 fun z hz hz' => hL k l h z hz z hz' rfl)
    (fun _ _ => lowerSep) fun k l h => isSepBranch_lowerSep (hL k l h.ne)

/-- Their coordinates. -/
@[simp]
theorem reSeparatedSlots_height (L : Fin m → Piece n) (hL : ReSeparated L) (k : Fin m) :
    (reSeparatedSlots L hL).height k = (L k).height :=
  rfl

variable (R : Type) [CommRing R]

/-- The class of such pieces. -/
noncomputable def piecesClass (L : Fin m → Piece n) (hL : ReSeparated L) :
    (singularChainComplexB R
        (LogCover.Total (funs (P := standardPunctures n) (n := m)))).homology m ⟶
      relativeHomology R (univ : Set (Fin m → ℝ)) ({0}ᶜ : Set (Fin m → ℝ)) (subset_univ _) m :=
  (reSeparatedSlots L hL).toSlotData.chart.localClass R m

/-- The class depends on the pieces only. -/
theorem piecesClass_congr {L L' : Fin m → Piece n} (h : L = L') (hL : ReSeparated L)
    (hL' : ReSeparated L') : piecesClass R L hL = piecesClass R L' hL' := by
  subst h
  rfl

/-- Restriction of separated pieces. -/
theorem restricts_reSeparatedSlots {L L' : Fin m → Piece n} {hL : ReSeparated L}
    {hL' : ReSeparated L'}
    (h : ∀ k z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ (L' k).region →
      z ∈ (L k).region) :
    PlanarSlots.Restricts (reSeparatedSlots L' hL') (reSeparatedSlots L hL) :=
  restricts_slotsOfPieces h fun _ _ _ _ _ _ _ _ _ => rfl

/-- Shrinking all pieces keeps the class. -/
theorem piecesClass_eq_of_shrinks {L L' : Fin m → Piece n} (hL : ReSeparated L)
    (hL' : ReSeparated L') (h : ∀ k, (L' k).Shrinks (L k)) :
    piecesClass R L' hL' = piecesClass R L hL :=
  PlanarSlots.localClass_eq_of_restricts R
    (restricts_reSeparatedSlots fun k z h1 h2 h3 => ((h k).subset z h1 h2 h3).1)
    (fun k z hz => ((h k).subset _ (mem_closedBall_zero_iff.1 z.1.2) z.2 hz).2)
    (fun k z hz h0 => (h k).zero_mem _ (mem_closedBall_zero_iff.1 z.1.2) z.2 hz h0) m

/-- Coordinates of the same signs keep the class. -/
theorem piecesClass_eq_of_sameSign {L L' : Fin m → Piece n} (hL : ReSeparated L)
    (hL' : ReSeparated L') (h : ∀ k, (L' k).SameSign (L k)) :
    piecesClass R L' hL' = piecesClass R L hL := by
  choose K hK hK' using fun k => (h k).exists_closed
  exact PlanarSlots.localClass_eq_of_height R
    (restricts_reSeparatedSlots fun k _ _ _ hz => (h k).region_eq ▸ hz)
    (fun k z hz => show (z.1 : ℂ) ∈ (L' k).region from (h k).region_eq ▸ hz) K hK
    (fun k z hz => (hK' k z).1 hz) (fun k z hz hzK => (hK' k z).2 hz hzK) m

/-- The class as a function of one of the pieces. -/
theorem isPieceInvariant_update {L : Fin m → Piece n} (k₀ : Fin m) {U : Set ℂ}
    (hL : ∀ A : Piece n, A.region ⊆ U → ReSeparated (update L k₀ A)) :
    IsPieceInvariant U fun A h => piecesClass R (update L k₀ A) (hL A h) where
  map_shrinks A' A h' h hA := piecesClass_eq_of_shrinks R _ _ fun k => by
    rcases eq_or_ne k k₀ with rfl | hk
    · simpa using hA
    · simpa [hk] using Piece.Shrinks.refl (L k)
  map_sameSign A' A h' h hA := piecesClass_eq_of_sameSign R _ _ fun k => by
    rcases eq_or_ne k k₀ with rfl | hk
    · simpa using hA
    · simpa [hk] using Piece.SameSign.refl (L k)
  map_neg A h := by
    refine PlanarSlots.localClass_eq_neg R (restricts_reSeparatedSlots fun k z _ _ hz => ?_)
      (fun k z hz => ?_) k₀ (fun z _ => ?_) (fun k hk z _ => ?_)
    · rcases eq_or_ne k k₀ with rfl | hk
      · simpa [Piece.neg] using hz
      · simpa [hk] using hz
    · change (z.1 : ℂ) ∈ (update L k₀ A k).region at hz
      show (z.1 : ℂ) ∈ (update L k₀ A.neg k).region
      rcases eq_or_ne k k₀ with rfl | hk
      · simpa [Piece.neg] using hz
      · simpa [hk] using hz
    · simp [Piece.neg]
    · simp [hk]
  map_union A B f hf hA hB h hd := by
    refine PlanarSlots.localClass_eq_add R
      (restricts_reSeparatedSlots fun k z _ _ hz => ?_)
      (restricts_reSeparatedSlots fun k z _ _ hz => ?_) (fun k z _ => ?_) (fun k z _ => ?_) k₀
      (fun k hk z hz => ?_) (fun k hk z hz => ?_) (fun z hz => ?_) ?_ m
    · rcases eq_or_ne k k₀ with rfl | hk
      · simp only [update_self] at hz ⊢
        exact Or.inl hz
      · simpa [hk] using hz
    · rcases eq_or_ne k k₀ with rfl | hk
      · simp only [update_self] at hz ⊢
        exact Or.inr hz
      · simpa [hk] using hz
    · rcases eq_or_ne k k₀ with rfl | hk
      · simp [Piece.union, Piece.withHeight]
      · simp [hk]
    · rcases eq_or_ne k k₀ with rfl | hk
      · simp [Piece.union, Piece.withHeight]
      · simp [hk]
    · change (z.1 : ℂ) ∈ (update L k₀ _ k).region at hz
      show (z.1 : ℂ) ∈ (update L k₀ _ k).region
      simpa [hk] using hz
    · change (z.1 : ℂ) ∈ (update L k₀ _ k).region at hz
      show (z.1 : ℂ) ∈ (update L k₀ _ k).region
      simpa [hk] using hz
    · change (z.1 : ℂ) ∈ (update L k₀ _ k₀).region at hz
      rw [update_self] at hz
      refine Or.imp (fun h1 => ?_) (fun h1 => ?_) hz
      · show (z.1 : ℂ) ∈ (update L k₀ _ k₀).region
        rw [update_self]
        exact h1
      · show (z.1 : ℂ) ∈ (update L k₀ _ k₀).region
        rw [update_self]
        exact h1
    · refine Disjoint.preimage (fun z : UnmarkedPoint (standardPunctures n) => (z.1 : ℂ)) ?_
      show Disjoint (update L k₀ _ k₀).region (update L k₀ _ k₀).region
      rw [update_self, update_self]
      exact hd

/-- A function of choices in which an undecided choice is the difference of the two decided ones
is a signed sum over all decisions. -/
theorem eq_sum_choices {G : Type*} [AddCommGroup G] : ∀ {m : ℕ} (F : (Fin m → Option Bool) → G),
    (∀ c k, c k = none →
      F c = F (update c k (some false)) - F (update c k (some true))) →
      F (fun _ => none) = ∑ b : Fin m → Bool,
        (∏ k, if b k then (-1 : ℤ) else 1) • F (fun k => some (b k))
  | 0, F, _ => by
    rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    exact congrArg F (Subsingleton.elim _ _)
  | m + 1, F, h => by
    have hx : ∀ x, F (Fin.cons (some x) fun _ => none) = ∑ b : Fin m → Bool,
        (∏ k, if b k then (-1 : ℤ) else 1) • F (Fin.cons (some x) fun k => some (b k)) := fun x =>
      eq_sum_choices (fun c => F (Fin.cons (some x) c)) fun c k hk => by
        rw [Fin.cons_update, Fin.cons_update]
        exact h _ k.succ (by simpa using hk)
    have hu : ∀ x, update (fun _ : Fin (m + 1) => (none : Option Bool)) 0 (some x) =
        Fin.cons (some x) fun _ => none := fun x => by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp [Fin.succ_ne_zero]
    rw [h _ 0 rfl, hu, hu, hx, hx,
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => Bool), Fintype.sum_prod_type,
      Fintype.sum_bool]
    have e : ∀ (x : Bool) (b : Fin m → Bool),
        (fun k => some (Fin.cons (α := fun _ => Bool) x b k)) =
          Fin.cons (some x) fun k => some (b k) := fun x b => by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, e]
    simp [Finset.sum_neg_distrib, neg_smul, sub_eq_neg_add]

/-- The left puncture of the pair `k`, as an index of two neighbouring punctures. -/
def pairLeft (k : Fin m) : Fin (2 * m - 1) :=
  ⟨2 * k, by omega⟩

/-- The left (`false`) or right (`true`) puncture of each pair. -/
def chosenPuncture (b : Fin m → Bool) (k : Fin m) : Fin (2 * m) :=
  ⟨2 * k + (if b k then 1 else 0), by split_ifs <;> omega⟩

/-- The chosen punctures increase with the pair. -/
theorem strictMono_chosenPuncture (b : Fin m → Bool) : StrictMono (chosenPuncture b) :=
  fun k l h => by
  have : (k : ℕ) < l := h
  simp only [chosenPuncture, Fin.mk_lt_mk]
  split_ifs <;> omega

/-- The set of the chosen punctures has one for each pair. -/
theorem card_image_chosenPuncture (b : Fin m → Bool) :
    (Finset.univ.image (chosenPuncture b)).card = m := by
  rw [Finset.card_image_of_injective _ (strictMono_chosenPuncture b).injective, Finset.card_fin]

/-- The piece of a pair: its segment, or the ray below one of its punctures. -/
noncomputable def pairPiece (k : Fin m) : Option Bool → Piece (2 * m)
  | none => discPiece (pairLeft k)
  | some b => stripPiece (chosenPuncture (fun _ => b) k)

/-- The coordinates of two pairs differ by four for each pair between them. -/
theorem twistCoord_re_pairLeft (k l : Fin m) (z : ℂ) :
    (twistCoord (2 * m) (pairLeft l) z).re =
      (twistCoord (2 * m) (pairLeft k) z).re + 4 * ((k : ℕ) - (l : ℕ) : ℝ) := by
  simp only [twistCoord_re, pairLeft, standardMid]
  push_cast
  field_simp
  ring

/-- The piece of a pair is near it. -/
theorem abs_re_lt_of_mem_pairPiece (k : Fin m) (o : Option Bool) {z : ℂ}
    (hz : z ∈ (pairPiece k o).region) : |(twistCoord (2 * m) (pairLeft k) z).re| < 3 / 2 := by
  rcases o with _ | b
  · exact (Complex.abs_re_le_norm _).trans_lt
      ((hz : ‖twistCoord (2 * m) (pairLeft k) z‖ < 1).trans (by norm_num))
  · set p := chosenPuncture (fun _ => b) k with hp
    have e := twistCoord_re_sub (pairLeft k) p z
    have h := hz.2
    rw [← abs_of_pos (show (0 : ℝ) < ((2 * m : ℕ) : ℝ) + 1 by positivity), ← abs_mul,
      ← e] at h
    have hv : |(twistCoord (2 * m) (pairLeft k) (standardCoord (2 * m) p : ℂ)).re| = 1 := by
      rcases b with _ | _
      · rw [show (p : ℕ) = (pairLeft k : ℕ) by simp [hp, chosenPuncture, pairLeft],
          twistCoord_left]
        simp
      · rw [show (p : ℕ) = (pairLeft k : ℕ) + 1 by simp [hp, chosenPuncture, pairLeft],
          twistCoord_right]
        simp
    have := abs_sub_abs_le_abs_sub (twistCoord (2 * m) (pairLeft k) z).re
      (twistCoord (2 * m) (pairLeft k) (standardCoord (2 * m) p : ℂ)).re
    linarith

/-- The piece of another pair is outside the active strip of a pair. -/
theorem five_halves_lt_of_mem_pairPiece {k l : Fin m} (h : k ≠ l) (o : Option Bool) {z : ℂ}
    (hz : z ∈ (pairPiece k o).region) :
    5 / 2 < |(twistCoord (2 * m) (pairLeft l) z).re| := by
  have h1 := abs_lt.1 (abs_re_lt_of_mem_pairPiece k o hz)
  rw [twistCoord_re_pairLeft k l]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h2 | h2
  · have h3 : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h2
    exact lt_abs.2 (Or.inr (by linarith))
  · have h3 : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h2
    exact lt_abs.2 (Or.inl (by linarith))

/-- The pieces of the pairs are separated, also when one of them is moved in its active strip. -/
theorem reSeparated_update (c : Fin m → Option Bool) (k₀ : Fin m) (A : Piece (2 * m))
    (hA : A.region ⊆ activeStrip (2 * m) (pairLeft k₀)) :
    ReSeparated (update (fun k => pairPiece k (c k)) k₀ A) := by
  have key : ∀ k l : Fin m, k ≠ l → ∀ z w : ℂ, |(twistCoord (2 * m) (pairLeft k) z).re| < 5 / 2 →
      5 / 2 < |(twistCoord (2 * m) (pairLeft k) w).re| → w.re ≠ z.re := fun k l _ z w hz hw e => by
    simp only [twistCoord_re, e] at hw hz
    linarith
  intro k l hkl z hz w hw
  rcases eq_or_ne k k₀ with rfl | hk
  · rw [update_self] at hz
    rw [update_of_ne hkl.symm] at hw
    exact key k l hkl z w (hA hz) (five_halves_lt_of_mem_pairPiece hkl.symm _ hw)
  rcases eq_or_ne l k₀ with rfl | hl
  · rw [update_self] at hw
    rw [update_of_ne hkl] at hz
    exact (key l k hkl.symm w z (hA hw) (five_halves_lt_of_mem_pairPiece hkl _ hz)).symm
  rw [update_of_ne hk] at hz
  rw [update_of_ne hl] at hw
  exact key k l hkl z w ((abs_re_lt_of_mem_pairPiece k _ hz).trans (by norm_num))
    (five_halves_lt_of_mem_pairPiece hkl.symm _ hw)

/-- The pieces of the pairs are separated. -/
theorem reSeparated_pairPiece (c : Fin m → Option Bool) :
    ReSeparated fun k => pairPiece k (c k) := by
  intro k l hkl z hz w hw e
  have h1 := abs_re_lt_of_mem_pairPiece k (c k) hz
  have h2 := five_halves_lt_of_mem_pairPiece hkl.symm (c l) hw
  simp only [twistCoord_re, e] at h2 h1
  linarith

/-- **The slots of the segments** between the punctures `2 k` and `2 k + 1`, with the coordinate
`Im z` and the branches `lowerLog`. -/
noncomputable def edgeSlots (m : ℕ) : PlanarSlots (standardPunctures (2 * m)) m :=
  reSeparatedSlots (fun k => pairPiece k none) (reSeparated_pairPiece fun _ => none)

/-- **The segments as a signed sum of rays.** -/
theorem localClass_edgeSlots (m : ℕ) :
    (edgeSlots m).toSlotData.chart.localClass R m = ∑ b : Fin m → Bool,
      (∏ k, if b k then (-1 : ℤ) else 1) •
        rayClass R (chosenPuncture b) (strictMono_chosenPuncture b).injective := by
  show piecesClass R (fun k => pairPiece k none) (reSeparated_pairPiece fun _ => none) = _
  refine (eq_sum_choices (fun c => piecesClass R (fun k => pairPiece k (c k))
    (reSeparated_pairPiece c)) fun c k hk => ?_).trans ?_
  · have h := (isPieceInvariant_update R k (reSeparated_update c k)).discPiece_eq (pairLeft k)
      (a := chosenPuncture (fun _ => false) k) (b := chosenPuncture (fun _ => true) k)
      (by simp [chosenPuncture, pairLeft]) (by simp [chosenPuncture, pairLeft])
    have hu : ∀ o, update (fun l => pairPiece l (c l)) k (pairPiece k o) =
        fun l => pairPiece l (update c k o l) := fun o => by
      funext l
      rcases eq_or_ne l k with rfl | hl
      · simp
      · simp [hl]
    calc piecesClass R (fun l => pairPiece l (c l)) (reSeparated_pairPiece c)
        = piecesClass R (update (fun l => pairPiece l (c l)) k (discPiece (pairLeft k)))
            (reSeparated_update c k _ (discPiece_subset_activeStrip _)) := by
          refine piecesClass_congr R ?_ _ _
          rw [show discPiece (pairLeft k) = pairPiece k (c k) by rw [hk]; rfl, update_eq_self]
      _ = _ := h.trans (congrArg₂ (· - ·) (piecesClass_congr R (hu (some false)) _ _)
          (piecesClass_congr R (hu (some true)) _ _))
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1

end Braid.Config
