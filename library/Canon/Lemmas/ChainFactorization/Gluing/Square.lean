/-
The three other sides of a square.
-/
import Canon.BlobComplex.CylinderBoundary
import Canon.Lemmas.BlobComplex.CircleGluing

/-!
# The sides of a square

In the boundary of `[0, 1] × [s, t]` the three sides other than the one at a level `e` form an
interval, meeting that side in its two ends.
-/

open Set Topology

noncomputable section

namespace BlobComplex.PrismModel

variable {s t : ℝ}

theorem mem_rim_interval (u : unitInterval) :
    (u : ManifoldSanity.interval) ∈ ManifoldSanity.interval.rim ↔ (u : ℝ) = 0 ∨ (u : ℝ) = 1 := by
  show u ∈ TopManifold.boundary 1 unitInterval ↔ _
  rw [TopManifold.boundary_unitInterval, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
    Subtype.ext_iff]
  exact Iff.rfl

/-- The height along the three other sides of a square. -/
def sidesHeight (u : ℝ) : ℝ := max 0 (max (1 - 3 * u) (3 * u - 2))

theorem sidesHeight_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : sidesHeight u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (max_le (by linarith [hu.1]) (by linarith [hu.2]))⟩

/-- The position along the three other sides of a square. -/
def sidesPosition (u : ℝ) : ℝ := max 0 (min 1 (3 * u - 1))

theorem sidesPosition_mem (u : ℝ) : sidesPosition u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem sides_cases {u : ℝ} (_hu : u ∈ Icc (0 : ℝ) 1) :
    (u ≤ 1 / 3 ∧ sidesPosition u = 0 ∧ sidesHeight u = 1 - 3 * u) ∨
      (1 / 3 < u ∧ u < 2 / 3 ∧ sidesPosition u = 3 * u - 1 ∧ sidesHeight u = 0) ∨
      (2 / 3 ≤ u ∧ sidesPosition u = 1 ∧ sidesHeight u = 3 * u - 2) := by
  unfold sidesPosition sidesHeight
  rcases le_or_gt u (1 / 3) with h₁ | h₁
  · refine Or.inl ⟨h₁, ?_, ?_⟩
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_left (by linarith : 3 * u - 2 ≤ 1 - 3 * u), max_eq_right (by linarith)]
  rcases lt_or_ge u (2 / 3) with h₂ | h₂
  · refine Or.inr (Or.inl ⟨h₁, h₂, ?_, ?_⟩)
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · exact max_eq_left (max_le (by linarith) (by linarith))
  · refine Or.inr (Or.inr ⟨h₂, ?_, ?_⟩)
    · rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · rw [max_eq_right (by linarith : (1 : ℝ) - 3 * u ≤ 3 * u - 2), max_eq_right (by linarith)]

/-- At the two ends the sides meet the remaining one. -/
theorem sides_ends {v : ℝ} (hv : v = 0 ∨ v = 1) : sidesPosition v = v ∧ sidesHeight v = 1 := by
  rcases hv with rfl | rfl <;> norm_num [sidesPosition, sidesHeight]

theorem eq_other (e o x : Icc s t) (he : (e : ℝ) = s ∨ (e : ℝ) = t)
    (ho : (o : ℝ) = s ∨ (o : ℝ) = t) (hne : (e : ℝ) ≠ o) (hx : (x : ℝ) = s ∨ (x : ℝ) = t)
    (hxe : (x : ℝ) ≠ e) : (x : ℝ) = o := by
  rcases he with he | he <;> rcases ho with ho | ho <;> rcases hx with hx | hx <;>
    first
    | exact hx.trans ho.symm
    | exact absurd (he.trans ho.symm) hne
    | exact absurd (hx.trans he.symm) hxe

/-- A level of `[s, t]` in terms of the two ends. -/
theorem exists_height (h : s < t) (e o x : Icc s t) (he : (e : ℝ) = s ∨ (e : ℝ) = t)
    (ho : (o : ℝ) = s ∨ (o : ℝ) = t) (hne : (e : ℝ) ≠ o) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ (x : ℝ) = o + (e - o) * w := by
  have hx1 := x.2.1
  have hx2 := x.2.2
  refine ⟨((x : ℝ) - o) / ((e : ℝ) - o), ?_, ?_, by
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne)]; ring⟩ <;>
  rcases he with he | he <;> rcases ho with ho | ho
  · exact absurd (he.trans ho.symm) hne
  · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · exact div_nonneg (by linarith) (by linarith)
  · exact absurd (he.trans ho.symm) hne
  · exact absurd (he.trans ho.symm) hne
  · rw [div_le_one_of_neg (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith
  · exact absurd (he.trans ho.symm) hne

/-- The coordinates of a point in the boundary of the square. -/
def coords (h : s < t) (x : (ManifoldSanity.interval.cylinder h).boundary) : ℝ × ℝ :=
  ((show unitInterval from x.1.1).1, (x.1.2 : Icc s t).1)

theorem coords_injective (h : s < t) : Function.Injective (coords h) := by
  intro x y hxy
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
  exact Subtype.ext (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))

theorem coords_mem (h : s < t) (x : (ManifoldSanity.interval.cylinder h).boundary) :
    (coords h x).1 ∈ Icc (0 : ℝ) 1 ∧
      ((coords h x).1 = 0 ∨ (coords h x).1 = 1 ∨ (coords h x).2 = s ∨ (coords h x).2 = t) := by
  refine ⟨(show unitInterval from x.1.1).2, ?_⟩
  rcases (ManifoldSanity.interval.mem_boundarySet_cylinder h _).1 x.2 with hy | hy
  · rcases (mem_rim_interval x.1.1).1 hy with hy | hy
    exacts [Or.inl hy, Or.inr (Or.inl hy)]
  · exact Or.inr (Or.inr hy)

/-- The other three sides of the square, from `(0, e)` through the level `o` to `(1, e)`. -/
def sidesIncl (h : s < t) (e o : Icc s t) (ho : (o : ℝ) = s ∨ (o : ℝ) = t) :
    C(ManifoldSanity.interval, (ManifoldSanity.interval.cylinder h).boundary) :=
  ⟨fun u : unitInterval =>
    ⟨((⟨sidesPosition u, sidesPosition_mem _⟩ : unitInterval),
        ⟨o + (e - o) * sidesHeight u, by
          have hh := sidesHeight_mem u.2
          constructor <;> nlinarith [hh.1, hh.2, e.2.1, e.2.2, o.2.1, o.2.2]⟩),
      (ManifoldSanity.interval.mem_boundarySet_cylinder h _).2 <| by
        rcases sides_cases u.2 with ⟨-, hp, -⟩ | ⟨-, -, -, hh⟩ | ⟨-, hp, -⟩
        · exact Or.inl ((mem_rim_interval ⟨_, sidesPosition_mem _⟩).2 (Or.inl hp))
        · exact Or.inr (by
            show (o + (e - o) * sidesHeight u : ℝ) = s ∨ (o + (e - o) * sidesHeight u : ℝ) = t
            simpa [hh] using ho)
        · exact Or.inl ((mem_rim_interval ⟨_, sidesPosition_mem _⟩).2 (Or.inr hp))⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Continuous.subtype_mk (by unfold sidesPosition; fun_prop) _
    · exact Continuous.subtype_mk (by unfold sidesHeight; fun_prop) _⟩

theorem coords_sidesIncl (h : s < t) (e o : Icc s t) (ho : (o : ℝ) = s ∨ (o : ℝ) = t)
    (u : unitInterval) :
    coords h (sidesIncl h e o ho u) = (sidesPosition u, o + (e - o) * sidesHeight u) :=
  rfl

theorem coords_endIncl (h : s < t) (e : Icc s t) (he : (e : ℝ) = s ∨ (e : ℝ) = t)
    (v : unitInterval) :
    coords h (ManifoldSanity.interval.endIncl h e he v) = ((v : ℝ), (e : ℝ)) :=
  rfl

theorem sidesIncl_injective (h : s < t) (e o : Icc s t) (ho : (o : ℝ) = s ∨ (o : ℝ) = t)
    (hne : (e : ℝ) ≠ o) : Function.Injective (sidesIncl h e o ho) := by
  intro (u : unitInterval) (v : unitInterval) huv
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((coords_sidesIncl h e o ho u).symm.trans
    ((congrArg (coords h) huv).trans (coords_sidesIncl h e o ho v)))
  have h₃ : sidesHeight u = sidesHeight v :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (add_left_cancel h₂)
  simp only at h₁
  apply Subtype.ext
  rcases sides_cases u.2 with ⟨_, hp, hh⟩ | ⟨_, _, hp, hh⟩ | ⟨_, hp, hh⟩ <;>
    rcases sides_cases v.2 with ⟨_, hp', hh'⟩ | ⟨_, _, hp', hh'⟩ | ⟨_, hp', hh'⟩ <;>
    linarith

theorem mem_range_or_square (h : s < t) (e o : Icc s t) (he : (e : ℝ) = s ∨ (e : ℝ) = t)
    (ho : (o : ℝ) = s ∨ (o : ℝ) = t) (hne : (e : ℝ) ≠ o)
    (x : (ManifoldSanity.interval.cylinder h).boundary) :
    x ∈ range (ManifoldSanity.interval.endIncl h e he) ∨ x ∈ range (sidesIncl h e o ho) := by
  obtain ⟨hx, hb⟩ := coords_mem h x
  by_cases hxe : (coords h x).2 = e
  · exact Or.inl ⟨x.1.1, coords_injective h (Prod.ext rfl hxe.symm)⟩
  refine Or.inr ?_
  obtain ⟨w, hw0, hw1, hxw⟩ := exists_height h e o x.1.2 he ho hne
  change (coords h x).2 = _ at hxw
  have hv0 := hx.1
  have hv1 := hx.2
  suffices H : ∃ u : unitInterval, sidesPosition u = (coords h x).1 ∧ sidesHeight u = w by
    obtain ⟨u, hu, hu'⟩ := H
    exact ⟨u, coords_injective h ((coords_sidesIncl h e o ho u).trans
      (Prod.ext hu (by show (o + (e - o) * sidesHeight u : ℝ) = _; rw [hu', hxw])))⟩
  rcases hb with hy | hy | hx'
  · refine ⟨⟨(1 - w) / 3, by linarith, by linarith⟩, ?_⟩
    rcases sides_cases (u := (1 - w) / 3) ⟨by linarith, by linarith⟩ with
      ⟨_, hp, hh⟩ | ⟨h₁, _, _, _⟩ | ⟨h₁, _, _⟩
    · exact ⟨hp.trans hy.symm, hh.trans (by ring)⟩
    · linarith
    · linarith
  · refine ⟨⟨(2 + w) / 3, by linarith, by linarith⟩, ?_⟩
    rcases sides_cases (u := (2 + w) / 3) ⟨by linarith, by linarith⟩ with
      ⟨h₁, _, _⟩ | ⟨_, h₁, _, _⟩ | ⟨_, hp, hh⟩
    · linarith
    · linarith
    · exact ⟨hp.trans hy.symm, hh.trans (by ring)⟩
  · have hxo : (coords h x).2 = o := eq_other e o x.1.2 he ho hne hx' hxe
    have hw : w = 0 := mul_left_cancel₀ (sub_ne_zero.2 hne) (by rw [mul_zero]; linarith)
    subst hw
    refine ⟨⟨(1 + (coords h x).1) / 3, by linarith, by linarith⟩, ?_⟩
    rcases sides_cases (u := (1 + (coords h x).1) / 3) ⟨by linarith, by linarith⟩ with
      ⟨h₁, hp, hh⟩ | ⟨_, _, hp, hh⟩ | ⟨h₁, hp, hh⟩
    · exact ⟨hp.trans (by linarith), hh.trans (by linarith)⟩
    · exact ⟨hp.trans (by ring), hh⟩
    · exact ⟨hp.trans (by linarith), hh.trans (by linarith)⟩

theorem sidesIncl_eq_endIncl_iff (h : s < t) (e o : Icc s t) (he : (e : ℝ) = s ∨ (e : ℝ) = t)
    (ho : (o : ℝ) = s ∨ (o : ℝ) = t) (hne : (e : ℝ) ≠ o) (u v : unitInterval) :
    sidesIncl h e o ho u = ManifoldSanity.interval.endIncl h e he v ↔
      u = v ∧ ((v : ℝ) = 0 ∨ (v : ℝ) = 1) := by
  rw [← (coords_injective h).eq_iff, coords_sidesIncl, coords_endIncl, Prod.ext_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    simp only at h₁ h₂
    have h₃ : sidesHeight u = 1 :=
      mul_left_cancel₀ (sub_ne_zero.2 hne) (by rw [mul_one]; linarith)
    rcases sides_cases u.2 with ⟨_, hp, hh⟩ | ⟨_, _, _, hh⟩ | ⟨_, hp, hh⟩
    · exact ⟨Subtype.ext (by linarith), Or.inl (by linarith)⟩
    · linarith
    · exact ⟨Subtype.ext (by linarith), Or.inr (by linarith)⟩
  · rintro ⟨rfl, hv⟩
    obtain ⟨h₁, h₂⟩ := sides_ends hv
    exact ⟨h₁, by show (o + (e - o) * sidesHeight u : ℝ) = e; rw [h₂]; ring⟩

end BlobComplex.PrismModel

end
