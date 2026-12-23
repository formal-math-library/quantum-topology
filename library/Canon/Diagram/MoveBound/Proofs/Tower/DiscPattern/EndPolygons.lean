/-
The faces on the band ends of a two-sided pattern of numbers.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.EndSpots

/-!
# The faces on the band ends of a pattern

With one of the two sides of the surface a curve of the pattern gives a polygon on the band ends,
an arc a side and a point a corner, and these are all the faces on the band ends.

## Main results

* `LowDimensionalTopology.Tower.exists_endPolygon`, `LowDimensionalTopology.Tower.exists_eq_endPolygon`.
* `LowDimensionalTopology.Tower.exists_endSide`, `LowDimensionalTopology.Tower.exists_eq_endSide`.
* `LowDimensionalTopology.Tower.exists_eq_singleton`: corners.

This file contains auxiliary lemmas only.
-/

open Set NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate
  NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex StateCircles
open Simplicial (EdgeDart far apex ends_ne ends_flip_rot)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A form with different values at the ends of an edge vanishes at one point of it. -/
theorem edgeZero_eq_edgePoint {l : Fin 4 → ℝ} {a b : Fin 4} {r : ℝ} (hl : l a ≠ l b)
    (hr : (1 - r) * l a + r * l b = 0) : edgeZero l a b = edgePoint a b r := by
  have hd : l b - l a ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  have e : r = -l a / (l b - l a) := by
    rw [eq_div_iff hd]
    linarith
  rw [edgeZero, edgePoint, e]
  congr 2
  field_simp
  ring

section Faces

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}

/-- **Each corner of a face on a band end is itself such a face.** -/
theorem singleton_mem_endFaces (h : IsLabelledNumbers V x) {k : Fin 3} {C : Finset (Fin N → ℝ)}
    (hC : C ∈ endFaces V x k) {w : Fin N → ℝ} (hw : w ∈ C) :
    ({w} : Finset (Fin N → ℝ)) ∈ endFaces V x 0 := by
  classical
  obtain ⟨c, S, q, hq, -, -, rfl⟩ := exists_forms_of_mem_endFaces h hC
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  have hqj : Sum.inr q ∈ positionSides c j := (Finset.mem_filter.1 hj).2 hq
  have hcorners : faceCorners (positionSides c) (positionSides c j) = {j} := by
    ext i
    simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hi => ?_, fun e => e ▸ subset_rfl⟩
    refine (eq_of_positionSides_eq hqj ?_).symm
    exact Finset.eq_of_subset_of_card_le hi (by
      rw [(card_positionSides_of_mem hqj).1, (card_positionSides_of_mem (hi hqj)).1])
  have e : Retriangulate.faceSet positionSides positionPoint
      (fun a : Σ t, Position x t => placeMap V a.1) c (positionSides c j) =
        {placeMap V c.1 (positionPoint c j)} := by
    rw [Retriangulate.faceSet, hcorners, Finset.image_singleton]
  rw [← e]
  exact (faceSet_mem_endFaces_iff h hqj ⟨j, subset_rfl⟩ 0).2 (by
    rw [(card_positionSides_of_mem hqj).1]; rfl)

/-- **A corner on a band end is one point.** -/
theorem exists_eq_singleton (h : IsLabelledNumbers V x) {C : Finset (Fin N → ℝ)}
    (hC : C ∈ endFaces V x 0) : ∃ w, C = {w} := by
  obtain ⟨w, hw⟩ := hC.1.choose_spec.nonempty
  exact ⟨w, ((eq_of_endFaces_subset h (singleton_mem_endFaces h hC hw) hC
    (Finset.singleton_subset_iff.2 hw)).2 rfl).symm⟩

/-- **A side on a band end is two points.** -/
theorem card_eq_two_of_mem_endFaces (h : IsLabelledNumbers V x) {E : Finset (Fin N → ℝ)}
    (hE : E ∈ endFaces V x 1) : E.card = 2 := by
  rw [← ncard_endBelow_side h hE, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun w _ => ({w} : Finset (Fin N → ℝ)))
    (fun w hw => ⟨singleton_mem_endFaces h hE hw, Finset.singleton_subset_iff.2 hw⟩)
    (fun w w' _ _ e => Finset.singleton_injective e) fun C hC => ?_
  obtain ⟨w, rfl⟩ := exists_eq_singleton h hC.1
  exact ⟨w, Finset.singleton_subset_iff.1 hC.2, rfl⟩

end Faces

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} (h : IsStageData V)
  (hx : IsLabelledNumbers V x) {s : Point (h.edgePoints x) → Bool}
  {σ : Fin n → Fin 7 → ℕ → Bool} (hσ : h.sideSign hx σ = s)

include hx hσ

/-- A point of the surface with the level of a plane lies on it. -/
theorem cutForm_spotBary {t : Fin n} {pos : Position x t} {c : PositionSide pos}
    {p : Point (h.edgePoints x)} (ht : (h.dartCoord p.1).1 = t) {k : Fin 7} {j : ℕ}
    (hk : h.pointDisc hx p = (k, j)) {b : Bool} (hck : c.1.1 = k)
    (hlev : (if c.1.2 then ((pos k : ℕ) : ℝ) + 1 / 4 else ((pos k : ℕ) : ℝ) + 1 - 1 / 4) =
      j + 1 + if b = σ t k j then 1 / 4 else -(1 / 4)) :
    cutForm (positionCuts pos) (.inr c) (spotBary h s p b) = 0 := by
  subst ht
  obtain ⟨-, hl⟩ := discLevel_spotBary h hx hσ hk b
  rw [cutForm_positionCuts pos c (spotBary_spec h s p b).1.2, hck, hl]
  split_ifs at hlev ⊢ <;> linarith

/-- **The polygon on a plane of a cell is over one curve.** -/
theorem coe_faceSet_plane {c : Σ t, Position x t} {q : PositionSide c.2}
    {j₀ : CutCorner (positionCuts c.2)} (hj₀ : Sum.inr q ∈ positionSides c j₀)
    {p : Point (h.edgePoints x)} (ht : (h.dartCoord p.1).1 = c.1) {k : Fin 7} {j : ℕ}
    (hk : h.pointDisc hx p = (k, j)) {b : Bool} (hqk : q.1.1 = k)
    (hlev : (if q.1.2 then ((c.2 k : ℕ) : ℝ) + 1 / 4 else ((c.2 k : ℕ) : ℝ) + 1 - 1 / 4) =
      j + 1 + if b = σ c.1 k j then 1 / 4 else -(1 / 4)) :
    (Retriangulate.faceSet positionSides positionPoint
        (fun a : Σ t, Position x t => placeMap V a.1) c {Sum.inr q} : Set (Fin N → ℝ)) =
      (fun r => bandSpot h s r b) '' {r | (h.numbersPattern hx).SameCurve p r} := by
  classical
  obtain ⟨t, pos⟩ := c
  dsimp only at ht hqk hlev q j₀ hj₀ ⊢
  have hsame : ∀ r, (h.numbersPattern hx).SameCurve p r ↔
      (h.dartCoord r.1).1 = t ∧ h.pointDisc hx r = (k, j) := fun r => by
    rw [h.sameCurve_numbersPattern_iff hx, ht, hk]
    exact ⟨fun e => ⟨e.1.symm, e.2.symm⟩, fun e => ⟨e.1.symm, e.2.symm⟩⟩
  have hj : j < x (t, k.castLE (by norm_num)) := by
    have := (h.discLevel_pointDisc hx p).1
    rw [hk, ht] at this
    exact this
  have hs := isLevelSplit_discWeight hx.numbers t k
  -- the sign of the plane at the corners
  have hsign : ∀ a, (a ∈ separatedCorners k → if q.1.2 then positionCuts pos q a < 0
      else 0 < positionCuts pos q a) ∧ (a ∉ separatedCorners k →
        if q.1.2 then 0 < positionCuts pos q a else positionCuts pos q a < 0) := fun a => by
    have h₀ : (0 : ℝ) ≤ (pos k : ℕ) := Nat.cast_nonneg _
    have h₁ : ((pos k : ℕ) : ℝ) ≤ x (t, k.castLE (by norm_num)) := by
      exact_mod_cast Nat.le_of_lt_succ (pos k).isLt
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · have := hs.nonpos a ha
      simp only [positionCuts]
      rw [hqk]
      split_ifs <;> linarith
    · have := hs.le a ha
      simp only [positionCuts]
      rw [hqk]
      split_ifs <;> linarith
  ext w
  simp only [Retriangulate.faceSet, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    faceCorners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨a, a', hp, rfl, hne, ha, ha'⟩ := exists_eq_inr_of_mem hi
    obtain ⟨z, hz₁, hz₂⟩ := exists_edgeDart a a' hne
    set d : Fin h.simplicialComplex.size := (Simplicial.edgeDartEquiv n).symm (t, z) with hd
    have hdd : h.dartCoord d = (t, z) := (Simplicial.edgeDartEquiv n).apply_symm_apply _
    obtain ⟨i', hi'⟩ := h.exists_pointDisc_eq hx d (k := k) (j := j) (by rw [hdd]; exact hj) (by
      rw [hdd, hz₁, hz₂]
      constructor
      · intro h₁ h₂
        have e₁ := (hsign a).1 h₁
        have e₂ := (hsign a').1 h₂
        split_ifs at e₁ e₂ <;> linarith
      · intro h₂
        by_contra h₁
        have e₁ := (hsign a).2 h₁
        have e₂ := (hsign a').2 h₂
        split_ifs at e₁ e₂ <;> linarith)
    have hr : (h.dartCoord (⟨d, i'⟩ : Point (h.edgePoints x)).1).1 = t := congrArg Prod.fst hdd
    refine ⟨⟨d, i'⟩, (hsame _).2 ⟨hr, hi'⟩, ?_⟩
    have hzero := cutForm_spotBary h hx hσ hr hi' hqk hlev
    show bandSpot h s ⟨d, i'⟩ b = placeMap V t (edgeZero (positionCuts pos q) a a')
    simp only [bandSpot, spotBary, hdd, hz₁, hz₂] at hzero ⊢
    refine congrArg _ (edgeZero_eq_edgePoint (fun e => by linarith [e ▸ ha]) ?_).symm
    rw [← sum_edgePoint_mul]
    exact hzero
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨rt, rk⟩ := (hsame r).1 hr
    have hzero := cutForm_spotBary h hx hσ rt rk hqk hlev
    obtain ⟨hmem, -⟩ := spotBary_spec h s r b
    obtain ⟨hj', hlev'⟩ := discLevel_spotBary h hx hσ rk b
    rw [rt] at hlev'
    -- the end is in the cell: the straight path from a corner on the plane avoids the open bands
    obtain ⟨y₀, hy₀, hy₀z⟩ : ∃ y₀, y₀ ∈ cutBody (positionCuts pos) ∧
        cutForm (positionCuts pos) (.inr q) y₀ = 0 :=
      ⟨_, cutPoint_mem_cutBody j₀, (cutForm_cutPoint j₀ _).1 hj₀⟩
    have hbody : spotBary h s r b ∈ cutBody (positionCuts pos) := by
      refine mem_cutBody_of_segment (y := ⟨y₀, mem_stdSimplex_of_mem_cutBody hy₀⟩)
        (z := ⟨_, hmem⟩) hy₀ fun w ρ _ hw => ?_
      have hwl : cutForm (positionCuts pos) (.inr q) (w : Fin 4 → ℝ) = 0 := by
        rw [hw]
        show cutForm (positionCuts pos) (.inr q) ((1 - ρ) • y₀ + ρ • spotBary h s r b) = 0
        rw [isAffineForm_cutForm, hy₀z, hzero]
        simp
      rw [cutForm_positionCuts pos q
        (show ∑ c, (w : Fin 4 → ℝ) c = 1 from w.2.2), hqk] at hwl
      rintro ⟨k', j', hj'', hr'⟩
      rw [Set.mem_ofPred_eq] at hr'
      have hd : |discLevel x t k (w : Fin 4 → ℝ) - (j + 1)| = 1 / 4 := by
        have : discLevel x t k (w : Fin 4 → ℝ) - (j + 1) =
            if b = σ t k j then 1 / 4 else -(1 / 4) := by
          cases hq2 : q.1.2 <;>
            simp only [hq2, Bool.false_eq_true, if_true, if_false] at hwl hlev <;> linarith
        rw [this]
        split_ifs <;> norm_num
      obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj hj'' (y := w) (by rw [hd]; norm_num)
        (by linarith)
      linarith
    -- and it is a corner
    obtain ⟨hab, -, -⟩ := ends_ne (h.dartCoord r.1).2
    obtain ⟨hsep, -⟩ := h.val_add_eq_of_pointDisc hx r
    simp only [rk] at hsep
    set a := (h.dartCoord r.1).2.1 with ha_def
    set a' := far (h.dartCoord r.1).2 with ha'_def
    have hsum : (1 - spotRatio h s r b) * positionCuts pos q a +
        spotRatio h s r b * positionCuts pos q a' = 0 := by
      rw [← sum_edgePoint_mul]
      exact hzero
    suffices key : ∀ (a a' : Fin 4) (ρ : ℝ), spotBary h s r b = edgePoint a a' ρ →
        (1 - ρ) * positionCuts pos q a + ρ * positionCuts pos q a' = 0 →
        positionCuts pos q a < 0 → 0 < positionCuts pos q a' →
        ∃ i : CutCorner (positionCuts pos), Sum.inr q ∈ cutSides (positionCuts pos) i ∧
          placeMap V t (cutPoint (positionCuts pos) i) = bandSpot h s r b by
      by_cases ha : a ∈ separatedCorners k
      · have e₁ := (hsign a).1 ha
        have e₂ := (hsign a').2 (hsep.1 ha)
        cases hq2 : q.1.2 <;> simp only [hq2, Bool.false_eq_true, if_true, if_false] at e₁ e₂
        · exact key a' a _ ((edgePoint_comm _).symm) (by linarith) e₂ e₁
        · exact key a a' _ rfl hsum e₁ e₂
      · have ha' : a' ∈ separatedCorners k := not_not.1 fun g => ha (hsep.2 g)
        have e₁ := (hsign a).2 ha
        have e₂ := (hsign a').1 ha'
        cases hq2 : q.1.2 <;> simp only [hq2, Bool.false_eq_true, if_true, if_false] at e₁ e₂
        · exact key a a' _ rfl hsum e₁ e₂
        · exact key a' a _ ((edgePoint_comm _).symm) (by linarith) e₂ e₁
    intro a a' ρ hy hρ hneg hpos
    have hzp : edgeZero (positionCuts pos q) a a' = spotBary h s r b :=
      (edgeZero_eq_edgePoint (fun e => by linarith [e ▸ hneg]) hρ).trans hy.symm
    refine ⟨.inr ⟨(q, a, a'), hneg, hpos, fun i hi => ?_⟩, by simp [cutSides], ?_⟩
    · rw [hzp]
      exact (hbody.2 _).lt_of_ne' fun g => hi
        ((hx.numbers.isSeparatedCuts_positionCuts pos).eq_of_zero _ hbody _ _ g hzero)
    · show placeMap V t (edgeZero (positionCuts pos q) a a') = bandSpot h s r b
      rw [hzp, bandSpot, rt]

/-- **A curve with a side is a polygon on the band ends.** -/
theorem exists_endPolygon (p : Point (h.edgePoints x)) (b : Bool) :
    ∃ c : Σ t, Position x t, ∃ q : PositionSide c.2,
      c.1 = (h.dartCoord p.1).1 ∧ (∃ j, Sum.inr q ∈ positionSides c j) ∧
      (Retriangulate.faceSet positionSides positionPoint
          (fun a : Σ t, Position x t => placeMap V a.1) c {Sum.inr q} : Set (Fin N → ℝ)) =
        (fun r => bandSpot h s r b) '' {r | (h.numbersPattern hx).SameCurve p r} := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, (h.dartCoord p.1).1 = t := ⟨_, rfl⟩
  obtain ⟨k, j, hk⟩ : ∃ k j, h.pointDisc hx p = (k, j) := ⟨_, _, rfl⟩
  obtain ⟨hj, hl⟩ := discLevel_spotBary h hx hσ hk b
  rw [ht] at hj hl
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, (if b = σ t k j then 1 / 4 else -(1 / 4)) = δ := ⟨_, rfl⟩
  rw [hδe] at hl
  have hδ : |δ| = 1 / 4 := by
    rw [← hδe]
    split_ifs <;> norm_num
  let y : stdSimplex ℝ (Fin 4) := ⟨_, (spotBary_spec h s p b).1⟩
  have hy : discLevel x t k (y : Fin 4 → ℝ) - (j + 1) = δ := by
    show discLevel x t k (spotBary h s p b) - _ = _
    linarith
  obtain ⟨pos, hpos⟩ := exists_position (x := x) (t := t) (y := y) (by
    rintro ⟨k', j', hj', hr⟩
    rw [Set.mem_ofPred_eq] at hr
    obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj hj' (y := y) (by rw [hy, hδ]; norm_num)
      (by linarith)
    rw [hy, hδ] at hr
    exact lt_irrefl _ hr)
  obtain ⟨q, hq⟩ := exists_side_of_mem_flatBand hpos ⟨k, j, hj,
    show |discLevel x t k (y : Fin 4 → ℝ) - (↑j + 1)| ≤ 1 / 4 by rw [hy, hδ]⟩
  rw [cutForm_positionCuts pos q (show ∑ c, (y : Fin 4 → ℝ) c = 1 from y.2.2)] at hq
  obtain ⟨⟨k', up⟩, hup⟩ := q
  -- the plane is at the disc of the point
  obtain ⟨j', hj', hlev⟩ : ∃ j', j' < x (t, k'.castLE (by norm_num)) ∧
      (if up then ((pos k' : ℕ) : ℝ) + 1 / 4 else ((pos k' : ℕ) : ℝ) + 1 - 1 / 4) =
        j' + 1 + if up then 1 / 4 else -(1 / 4) := by
    cases up <;> simp only [Bool.false_eq_true, if_true, if_false] at hup ⊢
    · exact ⟨_, hup, by ring⟩
    · refine ⟨(pos k' : ℕ) - 1, by have := (pos k').isLt; omega, ?_⟩
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by omega))]
      ring
  have hnear : |discLevel x t k' (y : Fin 4 → ℝ) - (j' + 1)| < 1 / 2 := by
    cases up <;> simp only [Bool.false_eq_true, if_true, if_false] at hq hlev <;>
      rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj' hj (y := y) hnear
    (by rw [hy, hδ]; norm_num)
  have hlev' : (if up then ((pos k' : ℕ) : ℝ) + 1 / 4 else ((pos k' : ℕ) : ℝ) + 1 - 1 / 4) =
      (j' : ℝ) + 1 + δ := by
    cases up <;> simp only [Bool.false_eq_true, if_true, if_false] at hq ⊢ <;> linarith
  obtain ⟨i, hi, hiS⟩ : ∃ i : CutCorner (positionCuts pos),
      Sum.inr (⟨(k', up), hup⟩ : PositionSide pos) ∈ cutSides (positionCuts pos) i ∧ True := by
    obtain ⟨i, hi, -⟩ := (hx.numbers.isSeparatedCuts_positionCuts pos).exists_corner_isMaxOn
      (f := fun _ => 0) (fun _ _ _ => by simp) hpos
      (S := {i | cutForm (positionCuts pos) i (y : Fin 4 → ℝ) = 0}) fun i hi => hi
    refine ⟨i, hi _ ?_, trivial⟩
    rw [Set.mem_ofPred_eq, cutForm_positionCuts pos _ (show ∑ c, (y : Fin 4 → ℝ) c = 1 from y.2.2)]
    exact hq
  refine ⟨⟨t, pos⟩, ⟨(k', up), hup⟩, ht.symm, ⟨i, hi⟩, ?_⟩
  refine coe_faceSet_plane h hx hσ (c := ⟨t, pos⟩) hi ht hk rfl ?_
  rw [hδe]
  exact hlev'

/-- **The polygon on every plane with a corner is over a curve with a side.** -/
theorem exists_eq_plane {t : Fin n} {pos : Position x t} {q : PositionSide pos}
    {i : CutCorner (positionCuts pos)} (hqi : Sum.inr q ∈ positionSides ⟨t, pos⟩ i) :
    ∃ p b, (h.dartCoord p.1).1 = t ∧
      (Retriangulate.faceSet positionSides positionPoint
          (fun a : Σ t, Position x t => placeMap V a.1) ⟨t, pos⟩ {Sum.inr q} : Set (Fin N → ℝ)) =
        (fun r => bandSpot h s r b) '' {r | (h.numbersPattern hx).SameCurve p r} := by
  classical
  obtain ⟨a, a', hp, rfl, hne, ha, ha'⟩ := exists_eq_inr_of_mem hqi
  obtain ⟨⟨k, up⟩, hup⟩ := q
  obtain ⟨j, hj, hlev⟩ : ∃ j, j < x (t, k.castLE (by norm_num)) ∧
      (if up then ((pos k : ℕ) : ℝ) + 1 / 4 else ((pos k : ℕ) : ℝ) + 1 - 1 / 4) =
        j + 1 + if up then 1 / 4 else -(1 / 4) := by
    cases up <;> simp only [Bool.false_eq_true, if_true, if_false] at hup ⊢
    · exact ⟨_, hup, by ring⟩
    · refine ⟨(pos k : ℕ) - 1, by have := (pos k).isLt; omega, ?_⟩
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by omega))]
      ring
  obtain ⟨z, hz₁, hz₂⟩ := exists_edgeDart a a' hne
  have hs := isLevelSplit_discWeight hx.numbers t k
  have h₀ : (0 : ℝ) ≤ (pos k : ℕ) := Nat.cast_nonneg _
  have h₁ : ((pos k : ℕ) : ℝ) ≤ x (t, k.castLE (by norm_num)) := by
    exact_mod_cast Nat.le_of_lt_succ (pos k).isLt
  obtain ⟨r, hr⟩ := h.exists_pointDisc_eq hx ((Simplicial.edgeDartEquiv n).symm (t, z))
    (k := k) (j := j) (by simpa [IsStageData.dartCoord] using hj) (by
      simp only [IsStageData.dartCoord, Equiv.apply_symm_apply, hz₁, hz₂]
      simp only [positionCuts] at ha ha'
      constructor
      · intro e₁ e₂
        have := hs.nonpos a e₁
        have := hs.nonpos a' e₂
        split_ifs at ha ha' <;> linarith
      · intro e₂
        by_contra e₁
        have := hs.le a e₁
        have := hs.le a' e₂
        split_ifs at ha ha' <;> linarith)
  have hrt : (h.dartCoord (⟨_, r⟩ : Point (h.edgePoints x)).1).1 = t := by
    simp [IsStageData.dartCoord]
  refine ⟨⟨_, r⟩, if up then σ t k j else !σ t k j, hrt,
    coe_faceSet_plane h hx hσ (c := ⟨t, pos⟩) hqi hrt hr rfl ?_⟩
  simp only
  rw [hlev]
  cases up <;> simp

/-- **Every polygon on the band ends is over a curve with a side.** -/
theorem exists_eq_endPolygon {C : Finset (Fin N → ℝ)} (hC : C ∈ endFaces V x 2) :
    ∃ p b, (C : Set (Fin N → ℝ)) =
      (fun r => bandSpot h s r b) '' {r | (h.numbersPattern hx).SameCurve p r} := by
  obtain ⟨⟨t, pos⟩, S, q, hq, ⟨i, hi⟩, hcard, rfl⟩ := exists_forms_of_mem_endFaces hx hC
  obtain rfl : S = {Sum.inr q} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.2 hq) (by simp at hcard ⊢; omega)).symm
  obtain ⟨p, b, -, hp⟩ := exists_eq_plane h hx hσ (hi hq)
  exact ⟨p, b, hp⟩

omit hσ in
/-- The two ends over an arc on one side are different. -/
theorem bandSpot_arc_ne (hs : (h.numbersPattern hx).IsCoorientation s)
    (p : Point (h.edgePoints x)) (b b' : Bool) :
    bandSpot h s p b ≠ bandSpot h s ((h.numbersPattern hx).arc p) b' := fun g => by
  obtain ⟨hta, hea⟩ := eq_of_sameRegion_simplicial ((h.numbersPattern hx).sameRegion_arc p)
  rcases eq_or_eq_flipPoint h hx hs g hta.symm with g' | g'
  · exact (h.numbersPattern hx).arc_ne p g'
  · have := congrArg (fun r => apex (h.dartCoord r.1).2) g'
    simp only [Pattern.fst_flipPoint, h.dartCoord_flip] at this
    exact apex_flip_ne _ (this.symm.trans hea)

omit hσ in
/-- In a polygon over a curve the ends in one face have its form. -/
theorem exists_corner_of_curve {t : Fin n} {pos : Position x t} {q : PositionSide pos}
    {p r : Point (h.edgePoints x)} {b : Bool}
    (hpoly : (Retriangulate.faceSet positionSides positionPoint
        (fun a : Σ t, Position x t => placeMap V a.1) ⟨t, pos⟩ {Sum.inr q} : Set (Fin N → ℝ)) =
      (fun r => bandSpot h s r b) '' {r | (h.numbersPattern hx).SameCurve p r})
    (hr : (h.numbersPattern hx).SameCurve p r) (hrt : (h.dartCoord r.1).1 = t) :
    ∃ j, Sum.inr q ∈ positionSides ⟨t, pos⟩ j ∧
      Sum.inl (apex (h.dartCoord r.1).2) ∈ positionSides ⟨t, pos⟩ j ∧
        placeMap V t (positionPoint ⟨t, pos⟩ j) = bandSpot h s r b := by
  classical
  obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hpoly.superset ⟨r, hr, rfl⟩))
  refine ⟨j, Finset.singleton_subset_iff.1 (Finset.mem_filter.1 hj).2, by_contra fun g => ?_,
    hje⟩
  refine ((cutForm_cutPoint j (Sum.inl (apex (h.dartCoord r.1).2))).2 g).ne' ?_
  show cutPoint (positionCuts pos) j (apex (h.dartCoord r.1).2) = 0
  have e' := congrFun hje (V t (apex (h.dartCoord r.1).2))
  dsimp only at e'
  rw [bandSpot, hrt, placeMap_apply_label hx.label_injective,
    placeMap_apply_label hx.label_injective] at e'
  exact e'.trans (((spotBary_spec h s r b).2 _).2 ⟨(ends_ne _).2.1.symm, (ends_ne _).2.2.symm⟩)

/-- **An arc with a side is a side on the band ends.** -/
theorem exists_endSide (hs : (h.numbersPattern hx).IsCoorientation s)
    (p : Point (h.edgePoints x)) (b : Bool) :
    ∃ E ∈ endFaces V x 1, (E : Set (Fin N → ℝ)) =
      {bandSpot h s p b, bandSpot h s ((h.numbersPattern hx).arc p) b} := by
  classical
  obtain ⟨⟨t, pos⟩, q, ht, ⟨i, hi⟩, hpoly⟩ := exists_endPolygon h hx hσ p b
  dsimp only at ht
  set P := h.numbersPattern hx
  obtain ⟨hta, hea⟩ := eq_of_sameRegion_simplicial (P.sameRegion_arc p)
  obtain ⟨j₁, hj₁q, hj₁e, hj₁⟩ :=
    exists_corner_of_curve h hx hpoly (r := p) (Setoid.refl' _ _) ht.symm
  obtain ⟨j₂, hj₂q, hj₂e, hj₂⟩ :=
    exists_corner_of_curve h hx hpoly (r := P.arc p) (circleSetoid_left _ _ _) (hta.trans ht.symm)
  rw [show apex (h.dartCoord (P.arc p).1).2 = apex (h.dartCoord p.1).2 from hea] at hj₂e
  set S : Finset (Fin 4 ⊕ PositionSide pos) := {Sum.inr q, Sum.inl (apex (h.dartCoord p.1).2)}
  have hS : S ⊆ positionSides ⟨t, pos⟩ j₁ := by simp [S, Finset.insert_subset_iff, hj₁q, hj₁e]
  have hS' : S ⊆ positionSides ⟨t, pos⟩ j₂ := by simp [S, Finset.insert_subset_iff, hj₂q, hj₂e]
  set E := Retriangulate.faceSet positionSides positionPoint
    (fun a : Σ t, Position x t => placeMap V a.1) ⟨t, pos⟩ S with hEdef
  have hE : E ∈ endFaces V x 1 :=
    (faceSet_mem_endFaces_iff hx (c := ⟨t, pos⟩) (q := q) (by simp [S]) ⟨j₁, hS⟩ 1).2
      (by simp [S])
  refine ⟨E, hE, ?_⟩
  have hmem : ∀ {j}, S ⊆ positionSides ⟨t, pos⟩ j →
      placeMap V t (positionPoint ⟨t, pos⟩ j) ∈ E := fun {j} hj =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  have hne := bandSpot_arc_ne h hx hs p b b
  have hcard : ({bandSpot h s p b, bandSpot h s (P.arc p) b} : Finset (Fin N → ℝ)).card = 2 :=
    Finset.card_pair hne
  have := Finset.eq_of_subset_of_card_le (s := {bandSpot h s p b, bandSpot h s (P.arc p) b})
    (t := E) (by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hj₁ ▸ hmem hS, hj₂ ▸ hmem hS'⟩)
    (by rw [card_eq_two_of_mem_endFaces hx hE, hcard])
  rw [← this]
  simp [P]

/-- **Every side on the band ends is over an arc with a side.** -/
theorem exists_eq_endSide (hs : (h.numbersPattern hx).IsCoorientation s)
    {E : Finset (Fin N → ℝ)} (hE : E ∈ endFaces V x 1) :
    ∃ p b, (E : Set (Fin N → ℝ)) =
      {bandSpot h s p b, bandSpot h s ((h.numbersPattern hx).arc p) b} := by
  classical
  obtain ⟨⟨t, pos⟩, S, q, hq, ⟨i, hi⟩, hcard, rfl⟩ := exists_forms_of_mem_endFaces hx hE
  obtain ⟨i₀, hi₀⟩ : ∃ e, Sum.inl e ∈ S := by
    by_contra g
    have hsub : S ⊆ {Sum.inr q} := fun i' hi' => by
      rcases i' with e | i'
      · exact absurd ⟨e, hi'⟩ g
      · rw [Finset.mem_singleton, (card_positionSides_of_mem (hi hq)).2 i' (hi hi')]
    have := Finset.card_le_card hsub
    simp at hcard this
    omega
  set e := i₀
  obtain ⟨p₀, b, hp₀t, hp₀⟩ := exists_eq_plane h hx hσ (hi hq)
  set E₀ := Retriangulate.faceSet positionSides positionPoint
    (fun a : Σ t, Position x t => placeMap V a.1) ⟨t, pos⟩ S with hE₀
  have hS : S = {Sum.inr q, Sum.inl e} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hq, hi₀]) (by simp at hcard ⊢; omega)).symm
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < E₀.card by
    rw [card_eq_two_of_mem_endFaces hx hE]; norm_num)
  obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hw
  obtain ⟨r, hr, hrw⟩ := hp₀.subset (Finset.mem_coe.2 (Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_univ j,
      Finset.singleton_subset_iff.2 ((Finset.mem_filter.1 hj).2 hq)⟩)))
  have htet : ∀ r, (h.numbersPattern hx).SameCurve p₀ r → (h.dartCoord r.1).1 = t := fun r hr =>
    ((h.sameCurve_numbersPattern_iff hx p₀ r).1 hr).1.symm.trans hp₀t
  have he : spotBary h s r b e = 0 := by
    have := congrFun hrw (V t e)
    simp only at this
    rw [bandSpot, htet r hr, placeMap_apply_label hx.label_injective,
      placeMap_apply_label hx.label_injective] at this
    rw [this]
    exact (cutForm_cutPoint j (Sum.inl e)).1 ((Finset.mem_filter.1 hj).2 hi₀)
  rw [(spotBary_spec h s r b).2] at he
  -- a point of the curve on a dart in the face
  obtain ⟨r', hr', hre⟩ : ∃ r', (h.numbersPattern hx).SameCurve p₀ r' ∧
      apex (h.dartCoord r'.1).2 = e := by
    rcases Simplicial.apex_or_apex_flip _ e he.1.symm he.2.symm with g | g
    · exact ⟨r, hr, g⟩
    · refine ⟨_, Setoid.trans' _ hr (circleSetoid_right _ _ r), ?_⟩
      rw [Pattern.fst_flipPoint, h.dartCoord_flip]
      exact g
  refine ⟨r', b, ?_⟩
  obtain ⟨hta, hea⟩ := eq_of_sameRegion_simplicial ((h.numbersPattern hx).sameRegion_arc r')
  have hin : ∀ r₁, (h.numbersPattern hx).SameCurve p₀ r₁ → apex (h.dartCoord r₁.1).2 = e →
      bandSpot h s r₁ b ∈ E₀ := fun r₁ h₁ h₂ => by
    obtain ⟨j', hq', he', hj'⟩ := exists_corner_of_curve h hx hp₀ h₁ (htet r₁ h₁)
    rw [h₂] at he'
    rw [← hj']
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [hS, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hq', he'⟩⟩)
  have := Finset.eq_of_subset_of_card_le
    (s := {bandSpot h s r' b, bandSpot h s ((h.numbersPattern hx).arc r') b}) (t := E₀) (by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hin r' hr' hre, hin _ (Setoid.trans' _ hr' (circleSetoid_left _ _ r'))
        (hea.trans hre)⟩)
    (by rw [card_eq_two_of_mem_endFaces hx hE, Finset.card_pair (bandSpot_arc_ne h hx hs r' b b)])
  rw [← this]
  simp

end LowDimensionalTopology.Tower
