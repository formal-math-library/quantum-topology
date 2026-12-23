/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedPieces

/-!
# The crossings of the squashed stairs

In the band of a triangle of its layer there is one coupon, four legs go from it to the edges of
the band, at each height the left ones on the left, and the two legs of the line end at the levels.

## Main results

* `FurtherProofs.Orbifold.SquashedPicture.crossing_box`: the coupon of a band.
* `FurtherProofs.Orbifold.SquashedPicture.crossing_shape`: the four legs.
* `FurtherProofs.Orbifold.SquashedPicture.crossing_line`: where a leg ends at the nearest level.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

namespace SquashedPicture

variable {E : Diagram A B} (P : SquashedPicture E.figure T sl R N coupon)

/-- The legs in a band are legs in a band. -/
theorem cornerLeg_isCorner (h : Bool) (x : RegionIndex g) (k : Bool × Bool) :
    P.IsCorner h x (position x) (cornerIndex x h k) (P.cornerLeg h x k) :=
  (P.band_spec h x).2.2.1 _

/-- A leg in a band shows the layer, upper or lower. -/
theorem crossing_shows (h : Bool) (x : RegionIndex g) (k : Bool × Bool) :
    ShowsPath E.figure T k.1 (P.cornerLeg h x k) (Icc 0 1) := by
  have := (P.cornerLeg_isCorner h x k).shows
  rwa [legCorner_cornerIndex] at this

/-- The legs stay in the closed band. -/
theorem cornerLeg_mem (h : Bool) (x : RegionIndex g) (k : Bool × Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    sheetTime h (P.cornerLeg h x k t).2.2 ∈
      Icc (P.levelSheet h (layerOf x) (position x))
        (P.levelSheet h (layerOf x) (position x + 1)) := by
  have hlt := P.levelSheet_lt h (layerOf x) (position x)
  rcases ht.2.eq_or_lt with e | e
  · subst e
    rw [(P.cornerLeg_isCorner h x k).stop]
    split_ifs
    · exact ⟨le_rfl, hlt.le⟩
    · exact ⟨hlt.le, le_rfl⟩
  · have := (P.cornerLeg_isCorner h x k).inside t ⟨ht.1, e⟩
    exact ⟨this.1.le, this.2.le⟩

/-- **One rectangle carries the attachments and is the only coupon in its band.** -/
theorem crossing_box (h : Bool) (x : RegionIndex g) (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) :
    let slo := min (P.stairStep h (layerOf x) m) (P.stairStep h (layerOf x) (m + 1))
    let sup := max (P.stairStep h (layerOf x) m) (P.stairStep h (layerOf x) (m + 1))
    ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      Icc l r ⊆ Ioo (rayPlace (.inl x) - P.gap) (rayPlace (.inl x) + P.gap) ∧
      Icc lo hi ⊆ Ioo slo sup ∧
      let b : (unitSquare → ℝ × ℝ × ℝ) × Arrow C :=
        ((fun a => (((1 : ℝ) / 2 : ℝ), l + (r - l) * a.1.1, lo + (hi - lo) * a.1.2)), coupon x h)
      b ∈ E.figure.2 ∧ (∀ w ∈ E.figure.2, (∃ a, (w.1 a).2.2 ∈ Icc slo sup) → w = b) ∧
        ∀ k : Bool × Bool,
          (∃ u ∈ Ioo l r, P.cornerLeg h x k 0 = (1 / 2, u, bif k.1 then hi else lo)) ∧
            ∀ t ∈ Ioc (0 : ℝ) 1, (P.cornerLeg h x k t).2 ∉ Icc l r ×ˢ Icc lo hi := by
  obtain rfl := eq_position hm
  obtain ⟨hbox, l, r, lo, hi, hlr, hlh, hsub, hfun, hleg⟩ := P.box_mem x h
  intro slo sup
  have hpt : ∀ u ∈ Icc l r, ∀ v ∈ Icc lo hi, ∃ a, P.box x h a = (1 / 2, u, v) := by
    intro u hu v hv
    have hw : 0 < r - l := sub_pos.2 hlr
    have hh : 0 < hi - lo := sub_pos.2 hlh
    refine ⟨⟨((u - l) / (r - l), (v - lo) / (hi - lo)),
      ⟨div_nonneg (by linarith [hu.1]) hw.le, (div_le_one hw).2 (by linarith [hu.2])⟩,
      ⟨div_nonneg (by linarith [hv.1]) hh.le, (div_le_one hh).2 (by linarith [hv.2])⟩⟩, ?_⟩
    rw [hfun]
    simp only [Prod.mk.injEq, true_and]
    constructor <;> field_simp <;> ring
  refine ⟨l, r, lo, hi, hlr, hlh, fun u hu => ?_, fun v hv => ?_, ?_⟩
  · have := hsub hu
    exact ⟨by linarith [this.1, P.room_lt], by linarith [this.2, P.room_lt]⟩
  · obtain ⟨a, ha⟩ := hpt l (left_mem_Icc.2 hlr.le) v hv
    have := P.box_band h (position x) (position_spec x) a
    rw [ha] at this
    exact ((P.band_step h _ (position x) v).1).2 this
  · intro b
    have hb : b = (P.box x h, coupon x h) := by rw [hfun]
    refine ⟨hb ▸ hbox, fun w hw ⟨a, ha⟩ => ?_, fun k => ⟨?_, fun t ht ht' => ?_⟩⟩
    · have ha' := ((P.band_step h _ (position x) (w.1 a).2.2).2.1).1 ha
      rcases P.coupons w hw with hmid | ⟨x', c', rfl⟩
      · exfalso
        have h₁ := ((P.cutTime_zero_le (layerOf x)).trans
          (P.levelSheet_mem h (layerOf x) (position x).2.le).1).trans ha'.1
        have h₂ := P.lev_lt
        have habs := abs_lt.1 (hmid a)
        unfold sheetTime at h₁
        cases h <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h₁ <;>
          linarith [habs.1, habs.2]
      · obtain ⟨rfl, rfl⟩ := P.coupon_alone h c' (position x) (position x') (position_spec x)
          (position_spec x') a ha'
        exact hb.symm
    · obtain ⟨⟨u, hu, e⟩, -⟩ := hleg (cornerIndex x h k)
      rw [legCorner_cornerIndex] at e
      exact ⟨u, hu, by rw [(P.cornerLeg_isCorner h x k).start, e]⟩
    · obtain ⟨a, e⟩ := hpt _ ht'.1 _ ht'.2
      exact (P.cornerLeg_isCorner h x k).off_box t ht a (by rw [e])

/-- **The four legs in a band.** -/
theorem crossing_shape (h : Bool) (x : RegionIndex g) (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) :
    let lo := min (P.stairStep h (layerOf x) m) (P.stairStep h (layerOf x) (m + 1))
    let up := max (P.stairStep h (layerOf x) m) (P.stairStep h (layerOf x) (m + 1))
    let K := P.cornerLeg h x
    (∀ k, (K k 0).2.2 ∈ Ioo lo up ∧
      (K k 1).2.2 = (if k.1 == cornerBent T sl h x k then lo else up)) ∧
    (∀ k, cornerBent T sl h x k = false → ∀ t ∈ Icc (0 : ℝ) 1,
      0 < outward k.1 * (deriv (K k) t).2.2) ∧
    (∀ k, cornerBent T sl h x k = true → ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      (∀ t ∈ Ico 0 t₀, 0 < outward k.1 * (deriv (K k) t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, outward k.1 * (deriv (K k) t).2.2 < 0) ∧
      iteratedDeriv 2 (fun t => (K k t).2.2) t₀ ≠ 0 ∧
      ∀ k', k'.2 = k.2 → ∀ t ∈ Ioc t₀ 1,
        ∀ t' ∈ Icc 0 (if k' = k then t₀ else 1), (K k' t').2.2 = (K k t).2.2 →
          outward k.2 * (K k' t').2.1 < outward k.2 * (K k t).2.1) ∧
    (∀ k k', k.2 = false → k'.2 = true → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (K k t).2.2 = (K k' t').2.2 → (K k t).2.1 < (K k' t').2.1) ∧
    ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (K k t).2.2 ∈ Icc lo up ∧
      (t < 1 → (K k t).2.2 ∈ Ioo lo up) ∧
      (K k t).2.1 < (P.sideLine (layerOf x) true (K k t).2.2).2.1 ∧
      (P.gap ≤ |(K k t).2.1 - rayPlace (.inl x)| →
        layerSide (layerOf x) * (1 / 2 - (K k t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) ∧
      (∀ m' : Fin (regionOrder g).length, m' < m →
        rayPlace (regionOrder g)[m'] + P.gap < (K k t).2.1) ∧
      ∀ m' : Fin (regionOrder g).length, m < m' →
        (K k t).2.1 + P.gap < rayPlace (regionOrder g)[m'] := by
  obtain rfl := eq_position hm
  intro lo up K
  have hK := fun k => P.cornerLeg_isCorner h x k
  refine ⟨fun k => ⟨?_, ?_⟩, fun k hb t ht => ?_, fun k hb => ?_,
    fun k k' hk hk' t ht t' ht' e => ?_, fun k t ht => ⟨?_, fun hlt => ?_, ?_, ?_⟩⟩
  · exact ((P.band_step h _ (position x) _).1).2 ((hK k).inside 0 ⟨le_rfl, one_pos⟩)
  · have hs := (hK k).stop
    rw [legCorner_cornerIndex] at hs
    have hle := P.levelSheet_lt h (layerOf x) (position x)
    simp only [levelSheet] at hs hle
    generalize (k.1 == cornerBent T sl h x k) = b at hs ⊢
    cases h <;> cases b <;>
      simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq] at hs ⊢ <;>
      refine (height_eq_of_sheet hs).trans ?_ <;>
      simp only [sheetTime, outward, Bool.false_eq_true, if_false, if_true] at hle <;>
      simp only [lo, up, stairStep]
    · exact (max_eq_left (by linarith)).symm
    · exact (min_eq_right (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
    · exact (min_eq_left (by linarith)).symm
  · have := (hK k).straight (by rw [legCorner_cornerIndex]; exact hb) t ht
    rwa [legCorner_cornerIndex] at this
  · obtain ⟨t₀, ht₀, hb₁, hb₂, hit, hcl⟩ :=
      (hK k).bent (by rw [legCorner_cornerIndex]; exact hb)
    rw [legCorner_cornerIndex] at hb₁ hb₂ hcl
    refine ⟨t₀, ht₀, hb₁, hb₂, hit, fun k' hk' t ht t' ht' e => ?_⟩
    obtain ⟨hroom, hself, hside⟩ := hcl t ht
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl] at ht'
      exact hself t' ht' e
    rw [if_neg hkk] at ht'
    have hj : cornerIndex x h k = oldLeg x ∨ cornerIndex x h k = freshLeg x := by
      have hbk : cornerBent T sl h x (legCorner x h (cornerIndex x h k)) = true := by
        rw [legCorner_cornerIndex]; exact hb
      rcases crossingLeg_cases x (cornerIndex x h k) with e' | e' | e' | e'
      · exact .inl e'
      · exact .inr e'
      · rw [e', (outLeg_corner T sl x h false).2.1] at hbk; simp at hbk
      · rw [e', (outLeg_corner T sl x h true).2.1] at hbk; simp at hbk
    have hp := (corner_pairs T sl x h).2 _ hj (by rw [legCorner_cornerIndex]; exact hb)
    rw [legCorner_cornerIndex] at hp
    have hk1 : k' = (!k.1, k.2) := by
      obtain ⟨a, b⟩ := k
      obtain ⟨a', b'⟩ := k'
      simp only at hk' hkk ⊢
      subst hk'
      cases a <;> cases a' <;> simp at hkk ⊢
    rw [hk1, ← hp] at e ⊢
    simp only [K, cornerLeg, cornerIndex_legCorner] at e ⊢
    rcases ((P.band_spec h x).2.2.1 (outLeg x !k.2)).cases t' ht' with
      ⟨hn, s, hs, es⟩ | ⟨-, hold, -⟩ | ⟨o, ho, hf, -⟩
    · rw [es] at e hn ⊢
      exact hside s hs (P.mem_range_of_near (hn.le.trans P.room_lt.le)) e
    · exact absurd hold ((leg_ne x).2.1 _).1
    · obtain rfl : o = !k.2 := by
        revert ho
        have := (leg_ne x).2.2
        cases k.2 <;> cases o <;> simp <;>
          first | exact this | exact fun h => this h.symm
      have habs := abs_lt.1 hroom
      simp only [cornerLeg] at habs
      cases hk2 : k.2 <;> simp [hk2, outward] at hf ⊢ <;> linarith [habs.1, habs.2]
  · exact corner_left (P.band_spec h x).2.2.1 (by rw [legCorner_cornerIndex]; exact hk)
      (by rw [legCorner_cornerIndex]; exact hk') ht ht' e
  · exact ((P.band_step h _ (position x) _).2.1).2 (P.cornerLeg_mem h x k ht)
  · exact ((P.band_step h _ (position x) _).1).2 ((hK k).inside t ⟨ht.1, hlt⟩)
  · have hs := P.cornerLeg_mem h x k ht
    have := P.last_lt_side (i := layerOf x) (h := h) (z := (K k t).2.2)
      (m := (position x : ℕ) + 1) (position x).2
      (((P.cutTime_zero_le _).trans (P.levelSheet_mem h _ (position x).2.le).1).trans hs.1) hs.2
    linarith [((hK k).bounds t ht).1]
  · exact ((hK k).bounds t ht).2

/-- **The two legs of the line go to the levels.** -/
theorem crossing_ends (h : Bool) (x : RegionIndex g) (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) (out : Bool) :
    ∃ k : Bool × Bool, k.1 = (out == h) ∧ cornerBent T sl h x k = false ∧
      (k.2 = out ∨ cornerBent T sl h x (k.1, out) = true) ∧
      P.cornerLeg h x k 1 = levelEnd (P.levelPoint h (layerOf x)) m out := by
  obtain rfl := eq_position hm
  obtain ⟨h₁, h₂, h₃⟩ := outLeg_corner T sl x h out
  refine ⟨legCorner x h (outLeg x out), h₁, h₂, h₃, ?_⟩
  rw [cornerLeg, cornerIndex_legCorner, (P.band_spec h x).2.2.2.1 out, levelEnd]
  cases out <;> rfl

/-- **At the nearest level of its layer a leg is the line of the run or goes on as the strand.** -/
theorem crossing_line (h : Bool) (x : RegionIndex g) (k : Bool × Bool)
    (e : (P.cornerLeg h x k 1).2.2 = P.stairStep h (layerOf x) 0) :
    P.cornerLeg h x k 1 = P.levelPoint h (layerOf x) 0 ∨
      P.cornerLeg h x k 1 = P.strandLine (.inl x) h (P.stairStep h (layerOf x) 0) := by
  have hs := (P.cornerLeg_isCorner h x k).stop
  rw [e] at hs
  change P.levelSheet h (layerOf x) 0 = _ at hs
  split_ifs at hs with hc
  · have hm0 : (position x : ℕ) = 0 := by
      by_contra hne
      exact (P.levelSheet_mono h _ (Nat.pos_of_ne_zero hne) (position x).2.le).ne hs
    rcases crossingLeg_cases x (cornerIndex x h k) with ej | ej | ej | ej
    · right
      simp only [cornerLeg, ej] at e ⊢
      have := (P.band_spec h x).2.2.2.2.2.1 false
      simp only [strandLeg, cond_false] at this
      rw [this, e]
      rfl
    · rw [ej, (vertical_corner T sl x h).2.1] at hc
      cases h <;> simp at hc
    · left
      rw [cornerLeg, ej, (P.band_spec h x).2.2.2.1 false]
      simp [hm0]
    · rw [ej, (outLeg_corner T sl x h true).1, (outLeg_corner T sl x h true).2.1] at hc
      cases h <;> simp at hc
  · exact absurd hs (P.levelSheet_mono h _ (Nat.succ_pos _) (position x).2).ne

end SquashedPicture

end FurtherProofs.Orbifold

end
