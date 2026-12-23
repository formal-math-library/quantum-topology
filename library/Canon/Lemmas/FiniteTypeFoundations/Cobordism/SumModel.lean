/-
The two summands cover the standard surface and the side of a sum.
-/
import Canon.FiniteTypeFoundations.Cobordism.Tensor

/-!
# The models of a sum along the side

The standard surface `F_(g + h)` is covered by the two summands, which meet in the segment over
the stretched coordinate `g + 1/2`; the side of a sum is covered by the sides of the two pieces,
which meet in the two segments over the seam.

## Main results

* `FiniteTypeFoundations.range_sumLeft_union_range_sumRight`, `sumLeft_eq_sumRight_iff`.
* `FiniteTypeFoundations.exists_sideLeftCoord_or_sideRightCoord`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k : ℕ}

/-- A point of three-space is given by its coordinates. -/
theorem space_ext {p q : Space} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- A point of three-space is the vector of its coordinates. -/
theorem space_eta (p : Space) : !₂[p 0, p 1, p 2] = p :=
  space_ext rfl rfl rfl

/-- The left summand keeps the order of the first coordinates. -/
theorem strictMono_leftCoord (g h : ℕ) : StrictMono (leftCoord g h) := fun a b hab => by
  have := strictMono_leftStretch g
    (show ((g : ℝ) + 1) / 2 * (a + 1) < ((g : ℝ) + 1) / 2 * (b + 1) by gcongr)
  unfold leftCoord
  gcongr

/-- The right summand keeps the order of the first coordinates. -/
theorem strictMono_rightCoord (g h : ℕ) : StrictMono (rightCoord g h) := fun a b hab => by
  have := strictMono_rightStretch g
    (show ((h : ℝ) + 1) / 2 * (a + 1) < ((h : ℝ) + 1) / 2 * (b + 1) by gcongr)
  unfold rightCoord
  gcongr

/-- The left end of the left summand is the left end. -/
theorem leftCoord_neg_one (g h : ℕ) : leftCoord g h (-1) = -1 := by
  simp [leftCoord, leftStretch_zero]

/-- The right end of the right summand is the right end. -/
theorem rightCoord_one (g h : ℕ) : rightCoord g h 1 = 1 := by
  rw [rightCoord, show ((h : ℝ) + 1) / 2 * (1 + 1) = h + 1 by ring, rightStretch_end]
  field_simp
  ring

/-- The two summands share their inner ends. -/
theorem leftCoord_one_eq (g h : ℕ) : leftCoord g h 1 = rightCoord g h (-1) := by
  rw [leftCoord, rightCoord, show ((g : ℝ) + 1) / 2 * (1 + 1) = g + 1 by ring,
    show ((h : ℝ) + 1) / 2 * (-1 + 1) = 0 by ring, leftStretch_end, rightStretch_zero]

/-- Where the two summands meet each is at its inner end. -/
theorem eq_one_of_leftCoord_eq_rightCoord {a b : ℝ} (ha : a ≤ 1) (hb : -1 ≤ b)
    (e : leftCoord g h a = rightCoord g h b) : a = 1 ∧ b = -1 := by
  have h1 := (strictMono_leftCoord g h).monotone ha
  have h2 := (strictMono_rightCoord g h).monotone hb
  rw [← leftCoord_one_eq] at h2
  exact ⟨(strictMono_leftCoord g h).injective (le_antisymm h1 (h2.trans_eq e.symm)),
    (strictMono_rightCoord g h).injective (by
      rw [← leftCoord_one_eq]; exact le_antisymm (e ▸ h1) h2)⟩

/-- The left summand is embedded. -/
theorem sumLeft_injective (g h : ℕ) : Function.Injective (sumLeft g h) := fun p q e => by
  have e' : leftPoint g h p.1 = leftPoint g h q.1 := congrArg Subtype.val e
  exact Subtype.ext (space_ext ((strictMono_leftCoord g h).injective (congrArg (· 0) e'))
    (congrArg (· 1) e' : _) (congrArg (· 2) e' : _))

/-- The right summand is embedded. -/
theorem sumRight_injective (g h : ℕ) : Function.Injective (sumRight g h) := fun p q e => by
  have e' : rightPoint g h p.1 = rightPoint g h q.1 := congrArg Subtype.val e
  exact Subtype.ext (space_ext ((strictMono_rightCoord g h).injective (congrArg (· 0) e'))
    (congrArg (· 1) e' : _) (congrArg (· 2) e' : _))

/-- The two summands meet exactly in their inner edges. -/
theorem sumLeft_eq_sumRight_iff (p : standardSurface g) (q : standardSurface h) :
    sumLeft g h p = sumRight g h q ↔
      (p : Space) 0 = 1 ∧ (q : Space) 0 = -1 ∧ (p : Space) 1 = (q : Space) 1 ∧
        (p : Space) 2 = (q : Space) 2 := by
  constructor
  · intro e
    have e' : leftPoint g h p.1 = rightPoint g h q.1 := congrArg Subtype.val e
    obtain ⟨ha, hb⟩ := eq_one_of_leftCoord_eq_rightCoord (abs_le.1 p.2.1).2 (abs_le.1 q.2.1).1
      (congrArg (· 0) e' : _)
    exact ⟨ha, hb, (congrArg (· 1) e' : _), (congrArg (· 2) e' : _)⟩
  · rintro ⟨ha, hb, h1, h2⟩
    refine Subtype.ext (space_ext ?_ h1 h2)
    show leftCoord g h ((p : Space) 0) = rightCoord g h ((q : Space) 0)
    rw [ha, hb, leftCoord_one_eq]

/-- A point on an outer edge of the square lies at height `0` and off the handles. -/
theorem edge_mem_standardSurface {q : Space} (h0 : |q 0| ≤ 1) (h1 : |q 1| ≤ 1) (h2 : q 2 = 0)
    (hb : |q 0| = 1 ∨ |q 1| = 1) : q ∈ standardSurface g := by
  refine ⟨h0, h1, h2.ge, Or.inl ⟨h2, fun i => ?_⟩⟩
  rcases hb with hb | hb
  · by_contra hc
    have hd := abs_le.1 (abs_handleCoord_le (not_le.1 hc).le)
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [handleCoord] at hd
    rcases (abs_eq zero_le_one).1 hb with e | e <;> rw [e] at hd <;> linarith
  · unfold coreDistSq
    nlinarith [sq_nonneg (√(handleCoord g i q ^ 2 + q 2 ^ 2) - 1 / 4), sq_abs (q 1)]

/-- **The two summands cover `F_(g + h)`.** -/
theorem range_sumLeft_union_range_sumRight (g h : ℕ) :
    range (sumLeft g h) ∪ range (sumRight g h) = univ := by
  refine eq_univ_of_forall fun r => ?_
  obtain ⟨hx, hy, hz, hr⟩ := r.2
  rcases le_total ((r : Space) 0) (leftCoord g h 1) with hs | hs
  · left
    obtain ⟨x, hx', ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (continuous_leftCoord g h).continuousOn
      (show (r : Space) 0 ∈ Icc _ _ from ⟨by rw [leftCoord_neg_one]; exact (abs_le.1 hx).1, hs⟩)
    have e : leftPoint g h !₂[x, (r : Space) 1, (r : Space) 2] = r :=
      space_ext ex rfl rfl
    have hle : ∀ j : Fin (g + h), coreDistSq (g + h) j r ≤ (1 / 12) ^ 2 →
        ∃ i : Fin g, j = i.castAdd h ∧ ((g : ℝ) + 1) / 2 * (x + 1) ≤ g + 11 / 24 := fun j hj => by
      have hd := abs_le.1 (abs_handleCoord_le hj)
      rw [← e, handleCoord_leftPoint] at hd
      simp only [Matrix.cons_val_zero] at hd
      have hend := (strictMono_leftStretch g).monotone
        (show ((g : ℝ) + 1) / 2 * (x + 1) ≤ g + 1 by
          nlinarith [hx'.2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
      rw [leftStretch_end] at hend
      have hjg : (j : ℕ) < g := by
        by_contra hjg
        have : (g : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hjg
        linarith
      refine ⟨⟨j, hjg⟩, Fin.ext rfl, ?_⟩
      by_contra hlt
      have := (strictMono_leftStretch g).monotone (not_le.1 hlt).le
      rw [leftStretch_of_le le_rfl] at this
      have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast hjg
      linarith
    have hmem : !₂[x, (r : Space) 1, (r : Space) 2] ∈ standardSurface g := by
      refine ⟨abs_le.2 hx', hy, hz, ?_⟩
      rcases hr with ⟨h0, hf⟩ | ⟨j, hj⟩
      · refine Or.inl ⟨h0, fun i => ?_⟩
        by_cases hi : ((g : ℝ) + 1) / 2 * (x + 1) ≤ g + 11 / 24
        · rw [← coreDistSq_leftPoint (h := h) i hi, e]
          exact hf _
        · by_contra hc
          have hd := abs_le.1 (abs_handleCoord_le (not_le.1 hc).le)
          simp only [handleCoord, Matrix.cons_val_zero] at hd
          have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
          linarith
      · obtain ⟨i, rfl, hi⟩ := hle j hj.le
        exact Or.inr ⟨i, by rw [← coreDistSq_leftPoint (h := h) i hi, e, hj]⟩
    exact ⟨⟨_, hmem⟩, Subtype.ext e⟩
  · right
    obtain ⟨x, hx', ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (continuous_rightCoord g h).continuousOn
      (show (r : Space) 0 ∈ Icc _ _ from
        ⟨by rw [← leftCoord_one_eq]; exact hs, by rw [rightCoord_one]; exact (abs_le.1 hx).2⟩)
    have e : rightPoint g h !₂[x, (r : Space) 1, (r : Space) 2] = r :=
      space_ext ex rfl rfl
    have hle : ∀ j : Fin (g + h), coreDistSq (g + h) j r ≤ (1 / 12) ^ 2 →
        ∃ i : Fin h, j = i.natAdd g ∧ 13 / 24 ≤ ((h : ℝ) + 1) / 2 * (x + 1) := fun j hj => by
      have hd := abs_le.1 (abs_handleCoord_le hj)
      rw [← e, handleCoord_rightPoint] at hd
      simp only [Matrix.cons_val_zero] at hd
      have hend := (strictMono_rightStretch g).monotone
        (show (0 : ℝ) ≤ ((h : ℝ) + 1) / 2 * (x + 1) by
          nlinarith [hx'.1, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
      rw [rightStretch_zero] at hend
      have hjg : g ≤ (j : ℕ) := by
        by_contra hjg
        have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast Nat.lt_of_not_le hjg
        linarith
      refine ⟨⟨(j : ℕ) - g, by omega⟩, Fin.ext (by simp; omega), ?_⟩
      by_contra hlt
      have := (strictMono_rightStretch g).monotone (not_le.1 hlt).le
      rw [rightStretch_of_ge g le_rfl] at this
      have : (g : ℝ) ≤ (j : ℕ) := by exact_mod_cast hjg
      linarith
    have hmem : !₂[x, (r : Space) 1, (r : Space) 2] ∈ standardSurface h := by
      refine ⟨abs_le.2 hx', hy, hz, ?_⟩
      rcases hr with ⟨h0, hf⟩ | ⟨j, hj⟩
      · refine Or.inl ⟨h0, fun i => ?_⟩
        by_cases hi : 13 / 24 ≤ ((h : ℝ) + 1) / 2 * (x + 1)
        · rw [← coreDistSq_rightPoint (g := g) i hi, e]
          exact hf _
        · by_contra hc
          have hd := abs_le.1 (abs_handleCoord_le (not_le.1 hc).le)
          simp only [handleCoord, Matrix.cons_val_zero] at hd
          have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
          linarith
      · obtain ⟨i, rfl, hi⟩ := hle j hj.le
        exact Or.inr ⟨i, by rw [← coreDistSq_rightPoint (g := g) i hi, e, hj]⟩
    exact ⟨⟨_, hmem⟩, Subtype.ext e⟩

/-- The interpolated coordinate of the left piece increases. -/
theorem strictMono_sideLeftCoord {z : ℝ} (hz : |z| ≤ 1) :
    StrictMono fun x => sideLeftCoord g f h k x z := fun a b hab => by
  rw [abs_le] at hz
  have h1 := strictMono_leftCoord g h hab
  have h2 := strictMono_leftCoord f k hab
  simp only [sideLeftCoord]
  rcases hz.2.eq_or_lt with rfl | hz2
  · linarith
  · nlinarith

/-- The interpolated coordinate of the right piece increases. -/
theorem strictMono_sideRightCoord {z : ℝ} (hz : |z| ≤ 1) :
    StrictMono fun x => sideRightCoord g f h k x z := fun a b hab => by
  rw [abs_le] at hz
  have h1 := strictMono_rightCoord g h hab
  have h2 := strictMono_rightCoord f k hab
  simp only [sideRightCoord]
  rcases hz.2.eq_or_lt with rfl | hz2
  · linarith
  · nlinarith

/-- The left end of the side of the left piece stays. -/
theorem sideLeftCoord_neg_one (z : ℝ) : sideLeftCoord g f h k (-1) z = -1 := by
  simp only [sideLeftCoord, leftCoord_neg_one]
  ring

/-- The right end of the side of the right piece stays. -/
theorem sideRightCoord_one (z : ℝ) : sideRightCoord g f h k 1 z = 1 := by
  simp only [sideRightCoord, rightCoord_one]
  ring

/-- The two pieces of the side share the seam. -/
theorem sideLeftCoord_one_eq (z : ℝ) :
    sideLeftCoord g f h k 1 z = sideRightCoord g f h k (-1) z := by
  simp only [sideLeftCoord, sideRightCoord, leftCoord_one_eq]

/-- The two pieces of the side lie in the interval. -/
theorem abs_sideLeftCoord_le {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |sideLeftCoord g f h k x z| ≤ 1 := by
  have h1 := abs_le.1 (abs_leftCoord_le (g := g) (h := h) hx)
  have h2 := abs_le.1 (abs_leftCoord_le (g := f) (h := k) hx)
  rw [abs_le] at hz ⊢
  simp only [sideLeftCoord]
  constructor <;> nlinarith

/-- The right piece of the side lies in the interval. -/
theorem abs_sideRightCoord_le {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |sideRightCoord g f h k x z| ≤ 1 := by
  have h1 := abs_le.1 (abs_rightCoord_le (g := g) (h := h) hx)
  have h2 := abs_le.1 (abs_rightCoord_le (g := f) (h := k) hx)
  rw [abs_le] at hz ⊢
  simp only [sideRightCoord]
  constructor <;> nlinarith

/-- **The sides of the two pieces cover the side of the sum.** -/
theorem exists_sideLeftCoord_or_sideRightCoord (g f h k : ℕ) (p : sideFaces) :
    (∃ q : sideFaces, (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) ∧
        (p : Space) 1 = (q : Space) 1 ∧ (p : Space) 2 = (q : Space) 2) ∨
      ∃ q : sideFaces, (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) ∧
        (p : Space) 1 = (q : Space) 1 ∧ (p : Space) 2 = (q : Space) 2 := by
  obtain ⟨hb, hz⟩ := p.2
  have hx : |(p : Space) 0| ≤ 1 := (le_max_left _ _).trans hb.le
  have hy : |(p : Space) 1| ≤ 1 := (le_max_right _ _).trans hb.le
  rcases le_total ((p : Space) 0) (sideLeftCoord g f h k 1 ((p : Space) 2)) with hs | hs
  · left
    obtain ⟨x, hx', ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (Continuous.continuousOn (f := fun x => sideLeftCoord g f h k x ((p : Space) 2))
        (by unfold sideLeftCoord; fun_prop))
      (show (p : Space) 0 ∈ Icc _ _ from ⟨by
        show sideLeftCoord g f h k (-1) _ ≤ _
        rw [sideLeftCoord_neg_one]; exact (abs_le.1 hx).1, hs⟩)
    by_cases hy1 : |(p : Space) 1| = 1
    · exact ⟨⟨!₂[x, (p : Space) 1, (p : Space) 2], le_antisymm (max_le (abs_le.2 hx') hy)
        (hy1.ge.trans (le_max_right _ _)), hz⟩, ex.symm, rfl, rfl⟩
    · have h1 : |(p : Space) 0| = 1 := le_antisymm hx (not_lt.1 fun hlt =>
        (max_lt hlt (lt_of_le_of_ne hy hy1)).ne hb)
      rcases (abs_eq zero_le_one).1 h1 with e | e
      · refine ⟨⟨!₂[1, (p : Space) 1, (p : Space) 2], le_antisymm (max_le (by simp) hy)
          (by simp), hz⟩, le_antisymm hs ?_, rfl, rfl⟩
        show sideLeftCoord g f h k 1 _ ≤ _
        rw [e]
        exact (abs_le.1 (abs_sideLeftCoord_le (by simp) hz)).2
      · refine ⟨⟨!₂[-1, (p : Space) 1, (p : Space) 2], le_antisymm (max_le (by simp) hy)
          (by simp), hz⟩, ?_, rfl, rfl⟩
        show _ = sideLeftCoord g f h k (-1) _
        rw [e, sideLeftCoord_neg_one]
  · right
    obtain ⟨x, hx', ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (Continuous.continuousOn (f := fun x => sideRightCoord g f h k x ((p : Space) 2))
        (by unfold sideRightCoord; fun_prop))
      (show (p : Space) 0 ∈ Icc _ _ from ⟨by
        show sideRightCoord g f h k (-1) _ ≤ _
        rw [← sideLeftCoord_one_eq]; exact hs, by
        show _ ≤ sideRightCoord g f h k 1 _
        rw [sideRightCoord_one]; exact (abs_le.1 hx).2⟩)
    by_cases hy1 : |(p : Space) 1| = 1
    · exact ⟨⟨!₂[x, (p : Space) 1, (p : Space) 2], le_antisymm (max_le (abs_le.2 hx') hy)
        (hy1.ge.trans (le_max_right _ _)), hz⟩, ex.symm, rfl, rfl⟩
    · have h1 : |(p : Space) 0| = 1 := le_antisymm hx (not_lt.1 fun hlt =>
        (max_lt hlt (lt_of_le_of_ne hy hy1)).ne hb)
      rcases (abs_eq zero_le_one).1 h1 with e | e
      · refine ⟨⟨!₂[1, (p : Space) 1, (p : Space) 2], le_antisymm (max_le (by simp) hy)
          (by simp), hz⟩, ?_, rfl, rfl⟩
        show _ = sideRightCoord g f h k 1 _
        rw [e, sideRightCoord_one]
      · refine ⟨⟨!₂[-1, (p : Space) 1, (p : Space) 2], le_antisymm (max_le (by simp) hy)
          (by simp), hz⟩, ?_, rfl, rfl⟩
        show _ = sideRightCoord g f h k (-1) _
        rw [← sideLeftCoord_one_eq]
        refine le_antisymm ?_ hs
        rw [e]
        exact (abs_le.1 (abs_sideLeftCoord_le (by simp) hz)).1

end FiniteTypeFoundations

end
