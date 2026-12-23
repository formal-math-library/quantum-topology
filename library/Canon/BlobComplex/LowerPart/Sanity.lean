import Canon.BlobComplex.LowerPart
import Canon.Lemmas.ChainFactorization.Gluing.IntervalCollar
import Canon.Models.ChainFactorization.Gluing.Prism

/-!
# Tests for the lower part of a collared gluing

* For two intervals with a collar between them, glued to `[0, 3]`, the part up to the level `t`
  is `[0, 1 + t]`, with the two ends for boundary; read from the other side it is `[2 - t, 3]`.
* It grows with the level and contains all of `M` and no point of `M'`.
* For two squares with a collar between them the side is in the boundary, the inside is not.
-/

noncomputable section

namespace BlobComplex.LowerPartSanity

open Set

open ChainFactorization.IntervalCollar

/-- The coordinate of a point of a lower part in `[0, 3]`. -/
abbrev coord {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (x : collared.lower h0 h1) : ℝ :=
  (Subtype.val (p := fun y : ℝ => y ∈ Icc (0 : ℝ) 3) x.1)

/-- The part up to the level `t` is the interval `[0, 1 + t]`. -/
theorem range_coord {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    range (coord h0 h1) = Icc 0 (1 + t) := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨x, ⟨m, rfl⟩ | ⟨q, hq, rfl⟩⟩ := x
    · have hm : (m : unitInterval).1 ∈ Icc (0 : ℝ) 1 := m.2
      exact ⟨hm.1, show (m : unitInterval).1 ≤ 1 + t by linarith [hm.2]⟩
    · have hu : (q.2 : ℝ) ∈ Icc (0 : ℝ) 1 := q.2.2
      have hq : (q.2 : ℝ) ≤ t := hq
      exact ⟨show (0 : ℝ) ≤ 1 + q.2 by linarith [hu.1], show (1 : ℝ) + q.2 ≤ 1 + t by linarith⟩
  · rintro ⟨hr0, hr⟩
    rcases le_total r 1 with h | h
    · exact ⟨⟨_, Or.inl ⟨(⟨r, hr0, h⟩ : unitInterval), rfl⟩⟩, rfl⟩
    · refine ⟨⟨_, Or.inr ⟨(PUnit.unit, ⟨r - 1, by linarith, by linarith⟩), ?_, rfl⟩⟩,
        add_sub_cancel 1 r⟩
      show r - 1 ≤ t
      linarith

/-- Inside `[0, 3]` it is exactly `[0, 1 + t]`. -/
theorem range_lowerIncl : ∀ {t : ℝ} (h0 : 0 < t) (h1 : t < 1),
    range (fun x => Subtype.val (p := fun y : ℝ => y ∈ Icc (0 : ℝ) 3)
      (collared.lowerIncl h0 h1 x)) = Icc 0 (1 + t) :=
  fun h0 h1 => range_coord h0 h1

/-- Its boundary consists of the two ends `0` and `1 + t`. -/
theorem boundary_lower {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (x : collared.lower h0 h1) :
    x ∈ (collared.lower h0 h1).boundarySet ↔ coord h0 h1 x = 0 ∨ coord h0 h1 x = 1 + t := by
  rw [collared.mem_boundarySet_lower h0 h1]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨q, hq | hq, rfl⟩)
    · exact Or.inl rfl
    · exact hq.elim
    · exact Or.inr (congrArg ((1 : ℝ) + ·) hq)
  · rintro (h | h)
    · exact Or.inl ⟨PUnit.unit, Subtype.ext (Subtype.ext h.symm)⟩
    · exact Or.inr ⟨(PUnit.unit, ⟨t, h0.le, le_rfl⟩), Or.inr rfl,
        Subtype.ext (Subtype.ext h.symm)⟩

/-- A higher level contains more. -/
theorem exists_notMem_lower {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    ∃ x : collared.lower (hs.trans hst) ht, ∀ y : collared.lower hs (hst.trans ht),
      coord hs (hst.trans ht) y ≠ coord (hs.trans hst) ht x := by
  obtain ⟨x, hx⟩ : 1 + t ∈ range (coord (hs.trans hst) ht) := by
    rw [range_coord]
    exact ⟨by linarith, le_rfl⟩
  refine ⟨x, fun y h => ?_⟩
  have hy : coord hs (hst.trans ht) y ∈ Icc 0 (1 + s) := range_coord hs (hst.trans ht) ▸ ⟨y, rfl⟩
  linarith [hy.2]

/-- The same part of the gluing read from the other side is `[2 - t, 3]`. -/
theorem range_lower_symm {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    range (fun x : collared.symm.lower h0 h1 =>
      Subtype.val (p := fun y : ℝ => y ∈ Icc (0 : ℝ) 3) x.1) = Icc (2 - t) 3 := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨x, ⟨m, rfl⟩ | ⟨q, hq, rfl⟩⟩ := x
    · have hm : (m : unitInterval).1 ∈ Icc (0 : ℝ) 1 := m.2
      exact ⟨show 2 - t ≤ 3 - (m : unitInterval).1 by linarith [hm.2],
        show 3 - (m : unitInterval).1 ≤ 3 by linarith [hm.1]⟩
    · have hu : (q.2 : ℝ) ∈ Icc (0 : ℝ) 1 := q.2.2
      have hq : (q.2 : ℝ) ≤ t := hq
      exact ⟨show 2 - t ≤ 1 + (1 - (q.2 : ℝ)) by linarith,
        show 1 + (1 - (q.2 : ℝ)) ≤ 3 by linarith [hu.1]⟩
  · rintro ⟨hr, hr3⟩
    rcases le_total 2 r with h | h
    · exact ⟨⟨_, Or.inl ⟨(⟨3 - r, by linarith, by linarith⟩ : unitInterval), rfl⟩⟩,
        sub_sub_cancel 3 r⟩
    · refine ⟨⟨_, Or.inr ⟨(PUnit.unit, ⟨2 - r, by linarith, by linarith⟩), ?_, rfl⟩⟩,
        show 1 + (1 - (2 - r)) = r by ring⟩
      show 2 - r ≤ t
      linarith

/-- With a side: the part up to `1/2` of the collared squares has the point over an end of the
interval in its boundary and the point over the middle inside. -/
theorem boundary_lower_squares :
    let X := PrismModel.collared (p := PrismModel.squareTop) (p' := PrismModel.squareBottom)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    let h0 : (0 : ℝ) < 1 / 2 := by norm_num
    let h1 : (1 / 2 : ℝ) < 1 := by norm_num
    X.collarIncl h0 h1 ((0 : unitInterval), ⟨1 / 4, by norm_num⟩) ∈ (X.lower h0 h1).boundarySet ∧
      X.collarIncl h0 h1 ((⟨1 / 2, by norm_num⟩ : unitInterval), ⟨1 / 4, by norm_num⟩) ∉
        (X.lower h0 h1).boundarySet := by
  intro X h0 h1
  refine ⟨(X.mem_boundarySet_lower h0 h1 _).2
    (Or.inr ⟨_, Or.inl ((PrismModel.mem_rim_interval 0).2 (Or.inl rfl)), rfl⟩), fun h => ?_⟩
  rcases (X.mem_boundarySet_lower h0 h1 _).1 h with ⟨a, ha⟩ | ⟨q, hq, he⟩
  · have := ((X.leftIncl_eq_collarIncl_iff h0 h1 _ _).1 ha).2
    norm_num at this
  · obtain rfl := X.collarIncl_injective h0 h1 he
    rcases hq with hq | hq
    · rcases (PrismModel.mem_rim_interval _).1 hq with hq | hq <;> norm_num at hq
    · norm_num at hq

end BlobComplex.LowerPartSanity

end
