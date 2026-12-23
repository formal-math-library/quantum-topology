/-
The basic intervals of [-1, 1] as boxes with a colour.
-/
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.Lemmas.FurtherNotions.LineAlgebras.NestedBoxes

/-!
# Basic intervals of `[-1, 1]` and boxes

A basic interval of `[-1, 1]` is given by its colour and its two ends, a box: the interval contains
the left end of the box if it is coloured `L` and the right end if it is coloured `R`.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.endInterval`
* `ComparisonTheorems.IntervalAlgebra.exists_endInterval_eq`
-/

open CategoryTheory Set
open FactorizationHomology FactorizationHomology.IntervalOp FurtherNotions.LineAlgebras

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL (Colour)

/-- There are three colours. -/
theorem colour_cases (c : Colour) : c = .M ∨ c = .L ∨ c = .R := by
  decide +revert

/-- The box lies in `[-1, 1]` and keeps the end points that its colour asks for. -/
structure Fits (c : Colour) (b : RnBox 1) : Prop where
  neg_one_le : -1 ≤ b.lo 0
  le_one : b.hi 0 ≤ 1
  lo_eq : c = .L → b.lo 0 = -1
  hi_eq : c = .R → b.hi 0 = 1

/-- The interval with the ends of a box that contains the left end if it is coloured `L` and the
right end if it is coloured `R`. -/
def endInterval (c : Colour) (b : RnBox 1) : Set ℝ :=
  {x | x ∈ interval b ∨ c = .L ∧ x = b.lo 0 ∨ c = .R ∧ x = b.hi 0}

/-- Adding an end point to the open interval of a box makes it larger. -/
theorem interval_subset_endInterval (c : Colour) (b : RnBox 1) : interval b ⊆ endInterval c b :=
  fun _ => Or.inl

/-- The interval lies between the two ends of its box. -/
theorem endInterval_subset_Icc (c : Colour) (b : RnBox 1) :
    endInterval c b ⊆ Icc (b.lo 0) (b.hi 0) := by
  rintro x (hx | ⟨-, rfl⟩ | ⟨-, rfl⟩)
  exacts [Ioo_subset_Icc_self hx, left_mem_Icc.2 (b.lo_lt_hi 0).le,
    right_mem_Icc.2 (b.lo_lt_hi 0).le]

/-- The colour `M` adds no end point. -/
theorem endInterval_M (b : RnBox 1) : endInterval .M b = interval b :=
  subset_antisymm (fun _ h => h.resolve_right (by simp)) (interval_subset_endInterval _ b)

/-- The colour `L` adds the left end point. -/
theorem endInterval_L (b : RnBox 1) : endInterval .L b = Ico (b.lo 0) (b.hi 0) := by
  rw [← Ioo_insert_left (b.lo_lt_hi 0)]
  ext x
  simp [endInterval, or_comm]

/-- The colour `R` adds the right end point. -/
theorem endInterval_R (b : RnBox 1) : endInterval .R b = Ioc (b.lo 0) (b.hi 0) := by
  rw [← Ioo_insert_right (b.lo_lt_hi 0)]
  ext x
  simp [endInterval, or_comm]

namespace Fits

variable {c c' : Colour} {b b' : RnBox 1}

/-- The interval of a box that fits its colour is a basic interval of `[-1, 1]`. -/
theorem isBasic (h : Fits c b) : IsBasic (Icc (-1) 1) (endInterval c b) := by
  have hb := b.lo_lt_hi 0
  refine isBasic_Icc_iff.2 ?_
  rcases colour_cases c with rfl | rfl | rfl
  · exact .inr (.inl ⟨_, _, h.neg_one_le, hb, h.le_one, endInterval_M b⟩)
  · have h' := h.lo_eq rfl
    exact .inl ⟨_, h' ▸ hb, h.le_one, (endInterval_L b).trans (by rw [h'])⟩
  · have h' := h.hi_eq rfl
    exact .inr (.inr ⟨_, h.neg_one_le, h' ▸ hb, (endInterval_R b).trans (by rw [h'])⟩)

/-- The interval of a box that fits a colour has this colour. -/
theorem colour_endInterval (h : Fits c b) :
    IntervalFam.colour (Icc (-1) 1) (endInterval c b) = c := by
  have hb := b.lo_lt_hi 0
  have hl : (∃ x ∈ endInterval c b, IsLeast (Icc (-1 : ℝ) 1) x) ↔ c = .L := by
    constructor
    · rintro ⟨x, hx, hx'⟩
      obtain rfl : x = -1 := hx'.unique (isLeast_Icc (by norm_num))
      rcases hx with hx | hx | ⟨-, hx⟩
      · exact absurd hx.1 h.neg_one_le.not_gt
      · exact hx.1
      · exact absurd (hx ▸ hb) h.neg_one_le.not_gt
    · exact fun hc => ⟨-1, .inr (.inl ⟨hc, (h.lo_eq hc).symm⟩), isLeast_Icc (by norm_num)⟩
  have hr : (∃ x ∈ endInterval c b, IsGreatest (Icc (-1 : ℝ) 1) x) ↔ c = .R := by
    constructor
    · rintro ⟨x, hx, hx'⟩
      obtain rfl : x = 1 := hx'.unique (isGreatest_Icc (by norm_num))
      rcases hx with hx | ⟨-, hx⟩ | hx
      · exact absurd hx.2 h.le_one.not_gt
      · exact absurd (hx ▸ hb) h.le_one.not_gt
      · exact hx.1
    · exact fun hc => ⟨1, .inr (.inr ⟨hc, (h.hi_eq hc).symm⟩), isGreatest_Icc (by norm_num)⟩
  rcases colour_cases c with rfl | rfl | rfl
  · exact (if_neg fun h => nomatch hl.1 h).trans (if_neg fun h => nomatch hr.1 h)
  · exact if_pos (hl.2 rfl)
  · exact (if_neg fun h => nomatch hl.1 h).trans (if_pos (hr.2 rfl))

/-- One such interval contains another exactly when their boxes are nested, if a colour `L` or `R`
of the smaller one is also the colour of the larger one. -/
theorem endInterval_subset_iff (h : Fits c b) (h' : Fits c' b') (hL : c = .L → c' = .L)
    (hR : c = .R → c' = .R) : endInterval c b ⊆ endInterval c' b' ↔ b ≤ b' := by
  constructor
  · intro H i
    obtain rfl := Subsingleton.elim i 0
    have key : interval b ⊆ interval b' := by
      have := interior_maximal ((interval_subset_endInterval c b).trans
        (H.trans (endInterval_subset_Icc c' b'))) isOpen_Ioo
      rwa [interior_Icc] at this
    exact (Ioo_subset_Ioo_iff (b.lo_lt_hi 0)).1 key
  · rintro H x (hx | ⟨hc, rfl⟩ | ⟨hc, rfl⟩)
    · exact .inl (interval_mono H hx)
    · exact .inr (.inl ⟨hL hc, (h.lo_eq hc).trans (h'.lo_eq (hL hc)).symm⟩)
    · exact .inr (.inr ⟨hR hc, (h.hi_eq hc).trans (h'.hi_eq (hR hc)).symm⟩)

/-- One such interval lies to the left of another exactly when its box does. -/
theorem precedes_endInterval_iff (h : Fits c b) (h' : Fits c' b') :
    (∀ x ∈ endInterval c b, ∀ x' ∈ endInterval c' b', x < x') ↔ b.hi 0 ≤ b'.lo 0 := by
  constructor
  · exact fun H => precedes_interval_iff.1 (Precedes.mono H (interval_subset_endInterval c b)
      (interval_subset_endInterval c' b'))
  · intro H x hx x' hx'
    refine lt_of_lt_of_le ?_ (H.trans (endInterval_subset_Icc c' b' hx').1)
    rcases hx with hx | ⟨-, rfl⟩ | ⟨hc, rfl⟩
    · exact hx.2
    · exact b.lo_lt_hi 0
    · exact absurd (b'.lo_lt_hi 0) ((h'.le_one.trans ((h.hi_eq hc).ge.trans H)).not_gt)

end Fits

/-- Every basic interval of `[-1, 1]` is given by its colour and a box. -/
theorem exists_endInterval_eq {I : Set ℝ} (hI : IsBasic (Icc (-1) 1) I) :
    ∃ b : RnBox 1, Fits (IntervalFam.colour (Icc (-1) 1) I) b ∧
      endInterval (IntervalFam.colour (Icc (-1) 1) I) b = I := by
  suffices h : ∃ c b, Fits c b ∧ endInterval c b = I by
    obtain ⟨c, b, h, rfl⟩ := h
    exact ⟨b, h.colour_endInterval.symm ▸ h, by rw [h.colour_endInterval]⟩
  have key : ∀ {x y : ℝ} (hxy : x < y), (RnBox.ofEnds (fun _ => x) (fun _ => y)
      fun _ : Fin 1 => hxy).lo 0 = x ∧ (RnBox.ofEnds (fun _ => x) (fun _ => y)
        fun _ : Fin 1 => hxy).hi 0 = y := fun hxy => by simp
  rcases isBasic_Icc_iff.1 hI with ⟨a, ha, ha', rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hb, hb', rfl⟩
  · obtain ⟨h₁, h₂⟩ := key ha
    refine ⟨.L, _, ⟨h₁.ge, h₂.trans_le ha', fun _ => h₁, nofun⟩, ?_⟩
    rw [endInterval_L, h₁, h₂]
  · obtain ⟨h₁, h₂⟩ := key hab
    refine ⟨.M, _, ⟨ha.trans_eq h₁.symm, h₂.trans_le hb, nofun, nofun⟩, ?_⟩
    rw [endInterval_M, interval, h₁, h₂]
  · obtain ⟨h₁, h₂⟩ := key hb'
    refine ⟨.R, _, ⟨hb.trans_eq h₁.symm, h₂.le, nofun, fun _ => h₂⟩, ?_⟩
    rw [endInterval_R, h₁, h₂]

end ComparisonTheorems.IntervalAlgebra

end
