import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Euler

/-!
# Stable maps given by their slices

The points whose first coordinate with sign is fixed form a slice. A stable map is given by its
restrictions to the slices, and a continuous family of restrictions over the interval `[-1, 1]` that
vanishes at both ends gives a stable map.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {T A B : Type*} [TopologicalSpace T] [TopologicalSpace A] [TopologicalSpace B]

/-- Two continuous families that agree where two functions agree can be glued. -/
lemma isFamily_ite {F G : T → BasedMap A B} (hF : IsFamily F) (hG : IsFamily G) {u v : T → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ t, u t = v t → F t = G t) :
    IsFamily fun t => if u t ≤ v t then F t else G t := by
  have : Continuous fun p : T × OnePoint A =>
      if u p.1 ≤ v p.1 then (F p.1).extend p.2 else (G p.1).extend p.2 :=
    Continuous.if_le hF hG (hu.comp continuous_fst) (hv.comp continuous_fst)
      fun p hp => by rw [h _ hp]
  refine this.congr fun p => ?_
  change _ = (if u p.1 ≤ v p.1 then F p.1 else G p.1).extend p.2
  split_ifs <;> rfl

lemma IsStable.ite {g : Bool} {d : ℤ × ℤ} {H K : T → BasedMap Coordinates Coordinates}
    (hH : IsStable g d H) (hK : IsStable g d K) {u v : T → ℝ} (hu : Continuous u)
    (hv : Continuous v) (h : ∀ t, u t = v t → H t = K t) :
    IsStable g d fun t => if u t ≤ v t then H t else K t where
  family := isFamily_ite hH.family hK.family hu hv h
  level := by
    obtain ⟨P, N, hd, hP⟩ := hH.commonLevel hK
    refine ⟨P, N, hd, fun t => ?_⟩
    split_ifs
    exacts [(hP t).1, (hP t).2]
  equivariant hg t := by
    split_ifs
    exacts [hH.equivariant hg t, hK.equivariant hg t]

/-- The closed interval over which the slices lie. -/
abbrev Interval := Icc (-1 : ℝ) 1

/-- The coordinate of the line in the closed interval. -/
noncomputable def squashI (s : ℝ) : Interval := ⟨squash s, abs_le.1 (abs_squash_lt s).le⟩

lemma isInducing_squashI : IsInducing squashI :=
  IsInducing.of_comp (continuous_squash.subtype_mk _) continuous_subtype_val
    isOpenEmbedding_squash.isInducing

/-- The map whose restriction to the slice of a coordinate `s` is the map at the point of the
interval that corresponds to `s`. -/
noncomputable def spread (H : Interval → BasedMap Coordinates Coordinates) :
    BasedMap Coordinates Coordinates :=
  ⟨fun e => H (squashI (signDir.symm e).1) (signDir.symm e).2⟩

lemma spread_mul_place (H : Interval → BasedMap Coordinates Coordinates) (s : ℝ) :
    spread H * place true s = H (squashI s) := BasedMap.ext fun e => by
  change H (squashI (signDir.symm (signDir (s, e))).1) (signDir.symm (signDir (s, e))).2 = _
  rw [signDir.symm_apply_apply]

lemma isFamily_spread [T2Space T] [CompactSpace T]
    {H : T → Interval → BasedMap Coordinates Coordinates}
    (hH : IsFamily fun p : T × Interval => H p.1 p.2)
    (h : ∀ t (w : Interval), |(w : ℝ)| = 1 → H t w = 0) : IsFamily fun t => spread (H t) := by
  let φ : T × Coordinates → (T × Interval) × Coordinates := fun p =>
    ((p.1, squashI (signDir.symm p.2).1), (signDir.symm p.2).2)
  have hφ : IsInducing φ := by
    have h1 : IsInducing fun p : T × (ℝ × Coordinates) => ((p.1, squashI p.2.1), p.2.2) :=
      (Homeomorph.prodAssoc T Interval Coordinates).symm.isInducing.comp
        (IsInducing.id.prodMap (isInducing_squashI.prodMap IsInducing.id))
    exact h1.comp (IsInducing.id.prodMap signDir.symm.isInducing)
  rw [isFamily_iff] at hH ⊢
  refine ⟨fun U hU => (hH.1 U hU).preimage hφ.continuous, fun K hK => ?_⟩
  refine (hφ.isCompact_preimage_iff ?_).2 (hH.2 K hK)
  rintro ⟨⟨t, w⟩, e⟩ he
  have hw : |(w : ℝ)| < 1 := by
    refine lt_of_le_of_ne (abs_le.2 w.2) fun hw => ?_
    simp only [mem_ofPred_eq, h t w hw, BasedMap.zero_apply] at he
    simp at he
  exact ⟨(t, signDir (unsquash w, e)), by
    simp only [φ, Homeomorph.symm_apply_apply]
    exact Prod.ext (Prod.ext rfl (Subtype.ext (squash_unsquash hw))) rfl⟩

/-- If the slices have a level, then so has the map, with one more coordinate with sign in the
source. -/
lemma isLevel_spread {P N : ℕ × ℕ} {H : Interval → BasedMap Coordinates Coordinates}
    (h : ∀ w, IsLevel P N (H w)) : IsLevel (unit true + P) N (spread H) := fun K => by
  refine ext_place true fun s => ?_
  rw [tail_add, tail_unit, mul_assoc, shift_mul_place, ← mul_assoc, spread_mul_place, h, mul_assoc,
    spread_mul_place]

lemma isStable_spread {g : Bool} {d e : ℤ × ℤ} [T2Space T] [CompactSpace T]
    {H : T → Interval → BasedMap Coordinates Coordinates}
    (hH : IsStable false e fun p : T × Interval => H p.1 p.2) (he : e + (0, 1) = d)
    (h : ∀ t (w : Interval), |(w : ℝ)| = 1 → H t w = 0)
    (hg : g = true → ∀ t s, flip * H t (squashI s) = H t (squashI (-s)) * flip) :
    IsStable g d fun t => spread (H t) where
  family := isFamily_spread hH.family h
  level := by
    obtain ⟨P, N, ⟨h1, h2⟩, hP⟩ := hH.level
    refine ⟨unit true + P, N, ?_, fun t => isLevel_spread fun w => hP (t, w)⟩
    subst he
    simp only [unit, Prod.fst_add, Prod.snd_add, Nat.cast_add]
    constructor <;> push_cast <;> linarith
  equivariant h' t := ext_place true fun s => by
    rw [mul_assoc, spread_mul_place, hg h', mul_assoc, flip_place_true, ← mul_assoc,
      spread_mul_place]

/-- The inclusion of the slice over a point of the interval; the constant map at the ends. -/
noncomputable def slice (w : Interval) : BasedMap Coordinates Coordinates :=
  if |(w : ℝ)| < 1 then place true (unsquash w) else 0

lemma slice_squashI (s : ℝ) : slice (squashI s) = place true s :=
  (if_pos (abs_squash_lt s)).trans (congrArg (place true) (unsquash_squash s))

lemma slice_of_eq {w : Interval} (h : |(w : ℝ)| = 1) : slice w = 0 := if_neg h.not_lt

lemma isStable_slice : IsStable false (0, -1) slice where
  family := by
    have e (S : Set Coordinates) : {p : Interval × Coordinates |
        slice p.1 p.2 ∈ ((↑) '' S : Set (OnePoint Coordinates))} =
          {p | |(p.1 : ℝ)| < 1} ∩ {p | signDir (unsquash p.1, p.2) ∈ S} := by
      ext ⟨w, e⟩
      simp only [mem_ofPred_eq, mem_inter_iff, slice]
      split_ifs with h
      · exact (coe_injective.mem_set_image).trans (iff_and_self.2 fun _ => h)
      · exact iff_of_false (by simp [BasedMap.zero_apply]) fun h' => h h'.1
    rw [isFamily_iff]
    refine ⟨fun U hU => ?_, fun K hK => ?_⟩
    · rw [e]
      have h1 : IsOpen {p : Interval × Coordinates | |(p.1 : ℝ)| < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      refine ContinuousOn.isOpen_inter_preimage (f := fun p : Interval × Coordinates =>
        signDir (unsquash p.1, p.2)) ?_ h1 hU
      exact signDir.continuous.comp_continuousOn ((continuousOn_unsquash.comp
        (by fun_prop : Continuous fun p : Interval × Coordinates => (p.1 : ℝ)).continuousOn
          fun p hp => hp).prodMk continuousOn_snd)
    · have : {p | |(p.1 : ℝ)| < 1} ∩
            {p : Interval × Coordinates | signDir (unsquash p.1, p.2) ∈ K} =
          (fun x => (squashI (signDir.symm x).1, (signDir.symm x).2)) '' K := by
        ext ⟨w, e⟩
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨_, h', ?_⟩
          simp only [Homeomorph.symm_apply_apply]
          exact Prod.ext (Subtype.ext (squash_unsquash h)) rfl
        · rintro ⟨x, hx, h⟩
          obtain ⟨⟨s, x⟩, rfl⟩ := signDir.surjective x
          simp only [Homeomorph.symm_apply_apply, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨abs_squash_lt s, by
            simp only [mem_ofPred_eq, squashI, unsquash_squash]; exact hx⟩
      rw [e, this]
      exact hK.image ((isInducing_squashI.continuous.comp (by fun_prop)).prodMk (by fun_prop))
  level := ⟨0, (0, 1), by simp, fun w => by
    unfold slice
    split_ifs
    exacts [isLevel_place _, isLevel_zero _ _]⟩
  equivariant h := by cases h

end ComplementaryLemmas.EquivariantStems
