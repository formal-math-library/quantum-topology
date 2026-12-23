/-
The collars straightened, so that the tubes are crossed at one place at all levels.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LevelPlace

/-!
# The straightened collars

Where the leaves of a level reach the tube moves with the level.  Moved back along the collars,
which keeps the closure of each face, the crossings of the tube become the same windows
`|p| < c / 4` at the inner ends of the collars at every level.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.sideSet`: the collars in a face.
* `SkeinStructure.StateSurface.BoxSystem.straighten`
* `SkeinStructure.StateSurface.BoxSystem.window`: the points of the frontier that go to the tubes.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsFace.levelMap_straighten_of_mem_window`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.levelMap_straighten_of_notMem_window`
-/

open Real Set Filter Topology

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

open SkeinStructure.StateSurface

variable {c s p p' t : ℝ}

/-- The coordinate `p` moved so that the inner end of the leaf of the level `s` meets the tube at
the same places for all levels. -/
def straightPos (c s p t : ℝ) : ℝ :=
  p - c / (4 * π) * leafOf s t * max 0 (4 - 2 * |t|) * min 1 (2 * (1 - |p|))

/-- The coordinate is moved by a small slope. -/
theorem straightFactor_le (hc : c ∈ Ioc (0 : ℝ) (1 / 4)) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : 3 / 2 ≤ |t|) : |c / (4 * π) * leafOf s t * max 0 (4 - 2 * |t|)| ≤ 1 / 10 := by
  have h1 : |leafOf s t| ≤ 3 := by rw [(leafOf_mem hs t).1]; linarith [hs.2]
  have h2 : |max 0 (4 - 2 * |t|)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith)
  have h3 : |c / (4 * π)| ≤ 1 / 30 := by
    rw [abs_of_pos (div_pos hc.1 (by positivity)), div_le_iff₀ (by positivity)]
    nlinarith [hc.2, pi_gt_three]
  rw [abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul h3 h1 (abs_nonneg _) (by norm_num)) h2 (abs_nonneg _)
    (by norm_num)).trans_eq ?_
  norm_num

/-- The move keeps the order. -/
theorem straightPos_lt (hc : c ∈ Ioc (0 : ℝ) (1 / 4)) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : 3 / 2 ≤ |t|) (h : p < p') : straightPos c s p t < straightPos c s p' t := by
  have h1 := straightFactor_le hc hs ht
  have h2 : |min 1 (2 * (1 - |p'|)) - min 1 (2 * (1 - |p|))| ≤ 2 * (p' - p) := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; linarith) ?_)
    rw [show 2 * (1 - |p'|) - 2 * (1 - |p|) = 2 * (|p| - |p'|) by ring, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (abs_abs_sub_abs_le_abs_sub p p').trans (by rw [abs_of_neg (by linarith)]; linarith)
  set k := c / (4 * π) * leafOf s t * max 0 (4 - 2 * |t|) with hk
  have h3 : |k * (min 1 (2 * (1 - |p'|)) - min 1 (2 * (1 - |p|)))| ≤ 1 / 10 * (2 * (p' - p)) := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  simp only [straightPos, ← hk]
  linarith [(abs_le.1 h3).2]

/-- At the state curves nothing moves. -/
theorem straightPos_of_abs_eq_one (hp : |p| = 1) : straightPos c s p t = p := by
  simp [straightPos, hp]

/-- From the feet of the leaves on nothing moves. -/
theorem straightPos_of_two_le (ht : 2 ≤ |t|) : straightPos c s p t = p := by
  simp [straightPos, max_eq_left (show 4 - 2 * |t| ≤ 0 by linarith)]

/-- The move keeps the open interval between the state curves. -/
theorem straightPos_mem_Ioo (hc : c ∈ Ioc (0 : ℝ) (1 / 4)) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : 3 / 2 ≤ |t|) (hp : p ∈ Ioo (-1 : ℝ) 1) : straightPos c s p t ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by simpa [straightPos_of_abs_eq_one (show |(-1 : ℝ)| = 1 by norm_num)] using
      straightPos_lt hc hs ht hp.1,
    by simpa [straightPos_of_abs_eq_one (show |(1 : ℝ)| = 1 by norm_num)] using
      straightPos_lt hc hs ht hp.2⟩

/-- The move is onto. -/
theorem exists_straightPos_eq (c s t : ℝ) (hp : p ∈ Icc (-1 : ℝ) 1) :
    ∃ p₀ ∈ Icc (-1 : ℝ) 1, straightPos c s p₀ t = p := by
  refine intermediate_value_Icc (f := fun q => straightPos c s q t) (by norm_num)
    (Continuous.continuousOn (by simp only [straightPos]; fun_prop)) ?_
  rwa [straightPos_of_abs_eq_one (show |(-1 : ℝ)| = 1 by norm_num),
    straightPos_of_abs_eq_one (show |(1 : ℝ)| = 1 by norm_num)]

/-- The moved inner end crosses the tube exactly in the window `|p| < c / 4`. -/
theorem innerParam_straightPos_mem_iff (hc : c ∈ Ioc (0 : ℝ) (1 / 4)) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : |t| = 3 / 2) (hp : p ∈ Icc (-1 : ℝ) 1) :
    innerParam c (straightPos c s p t) (leafOf s t) ∈ Ioo 0 (2 * π) ↔ |p| < c / 4 := by
  have hc0 := hc.1
  rcases le_or_gt |p| (1 / 2) with h | h
  · have hb : min 1 (2 * (1 - |p|)) = 1 := min_eq_left (by linarith)
    have e : innerParam c (straightPos c s p t) (leafOf s t) = π + 4 * π / c * p := by
      simp only [straightPos, innerParam, hb, ht, show max 0 (4 - 2 * (3 / 2 : ℝ)) = 1 by norm_num]
      field_simp
      ring
    rw [e, abs_lt]
    have e1 : 4 * π / c * p * c = 4 * π * p := by field_simp
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith [pi_pos, mul_lt_mul_of_pos_right h1 hc0,
        mul_lt_mul_of_pos_right h2 hc0]
    · rintro ⟨h1, h2⟩
      constructor <;> refine lt_of_mul_lt_mul_right ?_ hc0.le <;> nlinarith [pi_pos]
  · refine iff_of_false (fun hmem => ?_) (by linarith [hc.2])
    have h1 := straightFactor_le hc hs ht.ge
    have h2 : |min 1 (2 * (1 - |p|))| ≤ 1 := by
      rw [abs_le]
      refine ⟨?_, min_le_left _ _⟩
      linarith [le_min zero_le_one (show 0 ≤ 2 * (1 - |p|) by linarith [abs_le.2 hp])]
    have h3 : |straightPos c s p t - p| ≤ 1 / 10 := by
      rw [straightPos, sub_sub_cancel_left, abs_neg, abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have hw := leafOf_mem_width hs t
    rcases lt_abs.1 h with h' | h'
    · exact hmem.2.not_ge (le_innerParam hc0 (by linarith [hc.2]) hw)
    · exact hmem.1.not_ge (innerParam_nonpos hc0 (by linarith [hc.2]) hw)

/-- Where the tube is crossed the coordinate is in the crossing range. -/
theorem abs_lt_of_innerParam_mem (hc : 0 < c) (ht : t ∈ Icc (-width) width)
    (h : innerParam c p t ∈ Ioo 0 (2 * π)) : |p| < c := by
  rw [abs_lt]
  exact ⟨not_le.1 fun h' => h.1.not_ge (innerParam_nonpos hc h' ht),
    not_le.1 fun h' => h.2.not_ge (le_innerParam hc h' ht)⟩

/-- Outside the tube the inner end is on the band. -/
theorem sectionPoint_of_notMem {τ : ℝ} (η ρ : ℝ) (h : τ ∉ Ioo 0 (2 * π)) :
    sectionPoint η p ρ (innerAngle τ) = (p, (ρ - 1) * p, (ρ - 1) * η) := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [innerAngle_of_nonpos h]
    simp only [sectionPoint, cos_zero, sin_zero, mul_one, mul_zero, sub_zero, zero_add,
      Prod.mk.injEq, true_and]
    constructor <;> ring
  · rw [innerAngle_of_ge h]
    simp only [sectionPoint, cos_two_pi, sin_two_pi, mul_one, mul_zero, sub_zero, zero_add,
      Prod.mk.injEq, true_and]
    constructor <;> ring

/-- The range of the crossing is short. -/
theorem crossingWidth_mem : crossingWidth ∈ Ioc (0 : ℝ) (1 / 4) :=
  ⟨isHeight_bandProfile.pos, mul_le_of_le_one_right (by norm_num) (profile_le_one _)⟩

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The collars in a set, by crossing and side. -/
def sideSet (K : Set (EuclideanSpace ℝ (Fin 2))) : Set (D.crossings × Bool) :=
  {k | X.stripPlane k.1 '' StripFigure.region (true, k.2) ⊆ K}

/-- The points at the inner ends of the collars of a face that go to the tubes. -/
def window (K : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ k ∈ X.sideSet K, (fun p => X.stripPlane k.1 (p, StripFigure.sign k.2 * (3 / 2))) ''
    Ioo (-(crossingWidth / 4)) (crossingWidth / 4)

open Classical in
/-- The collars moved along for the level `s`. -/
def straighten (K : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if h : ∃ P, X.IsCollar K q P then
    X.stripPlane h.choose.1
      (straightPos crossingWidth s h.choose.2.1 h.choose.2.2, h.choose.2.2)
  else q

variable {X} {K : Set (EuclideanSpace ℝ (Fin 2))} {s : ℝ}

/-- The move in a collar. -/
theorem straighten_of_isCollar {q : EuclideanSpace ℝ (Fin 2)} {x : D.crossings} {p t : ℝ}
    (h : X.IsCollar K q (x, p, t)) :
    X.straighten K s q = X.stripPlane x (straightPos crossingWidth s p t, t) := by
  have he : ∃ P, X.IsCollar K q P := ⟨_, h⟩
  rw [straighten, dif_pos he, X.isCollar_unique he.choose_spec h]

/-- Off the collars nothing moves. -/
theorem straighten_of_forall_not {q : EuclideanSpace ℝ (Fin 2)} (h : ∀ P, ¬ X.IsCollar K q P) :
    X.straighten K s q = q :=
  dif_neg fun ⟨P, hP⟩ => h P hP

/-- The moved point of a collar is in the collar. -/
theorem isCollar_straighten (hs : s ∈ Ioo (-1 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 2)}
    {x : D.crossings} {p t : ℝ} (h : X.IsCollar K q (x, p, t)) :
    X.IsCollar K (X.straighten K s q) (x, straightPos crossingWidth s p t, t) := by
  obtain ⟨hx, hp, ht, -⟩ := id h
  refine ⟨hx, ?_, ht, (straighten_of_isCollar h).symm⟩
  rcases (abs_le.2 hp).eq_or_lt with h1 | h1
  · simpa only [straightPos_of_abs_eq_one h1] using hp
  · exact Ioo_subset_Icc_self (straightPos_mem_Ioo crossingWidth_mem hs ht.1 (abs_lt.1 h1))

/-- A point of the closure of a face at a collar has its collar in the face. -/
theorem IsFace.side_of_mem_closure (hK : X.IsFace K) {x : D.crossings} {p t : ℝ} (hp : |p| < 1)
    (ht : |t| ∈ Icc (3 / 2) BoxLeaf.reach) (h : X.stripPlane x (p, t) ∈ closure K) :
    ∃ e, (x, e) ∈ X.sideSet K ∧ 0 < StripFigure.sign e * t := by
  obtain ⟨e, he⟩ : ∃ e, 0 < StripFigure.sign e * t := by
    rcases lt_or_gt_of_ne (show t ≠ 0 by rintro rfl; norm_num at ht) with h0 | h0
    · exact ⟨false, by simp [StripFigure.sign, h0]⟩
    · exact ⟨true, by simp [StripFigure.sign, h0]⟩
  have hU : IsOpen ({a : ℝ | |a| < 1} ×ˢ {b : ℝ | 0 < StripFigure.sign e * b ∧ |b| < 7 / 2}) :=
    (isOpen_lt continuous_abs continuous_const).prod
      ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
        (isOpen_lt continuous_abs continuous_const))
  have hsub : {a : ℝ | |a| < 1} ×ˢ {b : ℝ | 0 < StripFigure.sign e * b ∧ |b| < 7 / 2} ⊆
      stripDomain := fun P hP => ⟨abs_lt.1 ((show |P.1| < 1 from hP.1).trans (by norm_num)),
        abs_lt.1 hP.2.2⟩
  obtain ⟨_, ⟨⟨a, b⟩, ⟨ha, hb, hb'⟩, rfl⟩, hK'⟩ := mem_closure_iff.1 h _
    (X.isOpen_image_stripPlane x hU hsub)
    (mem_image_of_mem _ ⟨hp, he, ht.2.trans_lt (by norm_num [BoxLeaf.reach])⟩)
  have hb1 : 3 / 2 < |b| := not_le.1 fun hb1 => hK.subset_compl hK'
    (Or.inr (mem_iUnion.2 ⟨x, (a, b), ⟨abs_le.1 (le_of_lt ha), abs_le.1 hb1⟩, rfl⟩))
  refine ⟨e, hK.region_subset (k := (true, e)) (P := (a, b)) ?_ hK', he⟩
  simp only [StripFigure.region, if_true]
  refine ⟨⟨abs_lt.1 ((show |a| < 1 from ha).trans (by norm_num)), abs_lt.1 hb'⟩, ha, ?_⟩
  show 3 / 2 < StripFigure.sign e * b
  rwa [← abs_of_pos (show 0 < StripFigure.sign e * b from hb), abs_mul,
    show |StripFigure.sign e| = 1 by cases e <;> simp [StripFigure.sign], one_mul]

/-- A collar in a face is in its closure up to the state curves and the strip. -/
theorem mem_closure_of_side {x : D.crossings} {e : Bool} (he : (x, e) ∈ X.sideSet K) {p t : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : StripFigure.sign e * t ∈ Icc (3 / 2) (7 / 2)) :
    X.stripPlane x (p, t) ∈ closure K := by
  set σ := StripFigure.sign e
  have hσ : σ * σ = 1 := StripFigure.sign_mul_sign e
  refine closure_mono he (image_closure_subset_closure_image (X.continuous_stripPlane x)
    (mem_image_of_mem _ (closure_mono (s := Ioo (-1 : ℝ) 1 ×ˢ ((σ * ·) '' Ioo (3 / 2) (7 / 2)))
      ?_ ?_)))
  · rintro ⟨a, _⟩ ⟨ha, b, hb, rfl⟩
    simp only [StripFigure.region, if_true]
    refine ⟨⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, abs_lt.1 ?_⟩, abs_lt.2 ha, ?_⟩
    · rw [abs_mul, show |σ| = 1 by cases e <;> simp [σ, StripFigure.sign], one_mul,
        abs_of_pos (by linarith [hb.1])]
      exact hb.2
    · show 3 / 2 < σ * (σ * b)
      rw [← mul_assoc, hσ, one_mul]
      exact hb.1
  · rw [closure_prod_eq, closure_Ioo (by norm_num)]
    refine ⟨hp, image_closure_subset_closure_image (by fun_prop) ⟨σ * t, ?_, ?_⟩⟩
    · rw [closure_Ioo (by norm_num)]
      exact ht
    · show σ * (σ * t) = t
      rw [← mul_assoc, hσ, one_mul]

/-- A face with a collar enters the box. -/
theorem enters_of_side {x : D.crossings} {e : Bool} (he : (x, e) ∈ X.sideSet K) :
    X.Enters K x :=
  ⟨0, by norm_num, StripFigure.sign e * 2,
    by cases e <;> norm_num [StripFigure.sign, BoxLeaf.reach],
    he (mem_image_of_mem _ (by cases e <;> norm_num [StripFigure.region, StripFigure.window,
      StripFigure.sign]))⟩

/-- The move keeps the closure of the face. -/
theorem IsFace.straighten_mem_closure (hK : X.IsFace K) (hs : s ∈ Ioo (-1 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ closure K) : X.straighten K s q ∈ closure K := by
  by_cases h : ∃ P, X.IsCollar K q P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨-, hp, ht, e⟩ := id hP
    simp only at hp ht e
    rw [straighten_of_isCollar hP]
    rcases (abs_le.2 hp).eq_or_lt with h1 | h1
    · rwa [straightPos_of_abs_eq_one h1, e]
    · obtain ⟨b, hb, hbt⟩ := hK.side_of_mem_closure h1 ht (e ▸ hq)
      refine mem_closure_of_side hb
        (Ioo_subset_Icc_self (straightPos_mem_Ioo crossingWidth_mem hs ht.1 (abs_lt.1 h1))) ?_
      have : StripFigure.sign b * t = |t| := by
        rw [← abs_of_pos hbt, abs_mul]
        cases b <;> simp [StripFigure.sign]
      rw [this]
      exact ⟨ht.1, ht.2.trans (by norm_num [BoxLeaf.reach])⟩
  · push Not at h
    rwa [straighten_of_forall_not h]

/-- The move keeps the face. -/
theorem IsFace.straighten_mem_iff (hK : X.IsFace K) (hs : s ∈ Ioo (-1 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ closure K) : X.straighten K s q ∈ K ↔ q ∈ K := by
  by_cases h : ∃ P, X.IsCollar K q P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨-, hp, ht, e⟩ := id hP
    simp only at hp ht e
    rw [straighten_of_isCollar hP]
    rcases (abs_le.2 hp).eq_or_lt with h1 | h1
    · rw [straightPos_of_abs_eq_one h1, e]
    · obtain ⟨b, hb, hbt⟩ := hK.side_of_mem_closure h1 ht (e ▸ hq)
      have hkey : ∀ a : ℝ, |a| < 1 → (X.stripPlane x (a, t) ∈ K ↔ 3 / 2 < |t|) := by
        intro a ha
        refine ⟨fun hm => ht.1.lt_of_ne fun h0 => hK.subset_compl hm (Or.inr (mem_iUnion.2
          ⟨x, (a, t), ⟨abs_le.1 ha.le, abs_le.1 h0.ge⟩, rfl⟩)), fun h0 => hb ?_⟩
        refine mem_image_of_mem _ ?_
        simp only [StripFigure.region, if_true]
        refine ⟨⟨abs_lt.1 (ha.trans (by norm_num)),
          abs_lt.1 (ht.2.trans_lt (by norm_num [BoxLeaf.reach]))⟩, ha, ?_⟩
        show 3 / 2 < StripFigure.sign b * t
        rw [← abs_of_pos hbt, abs_mul]
        cases b <;> simpa [StripFigure.sign] using h0
      rw [← e, hkey p h1,
        hkey _ (abs_lt.2 (straightPos_mem_Ioo crossingWidth_mem hs ht.1 (abs_lt.1 h1)))]
  · push Not at h
    rw [straighten_of_forall_not h]

/-- The move is injective. -/
theorem injOn_straighten (hs : s ∈ Ioo (-1 : ℝ) 1) : InjOn (X.straighten K s) univ := by
  intro q _ q' _ e
  by_cases h : ∃ P, X.IsCollar K q P <;> by_cases h' : ∃ P, X.IsCollar K q' P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨⟨x', p', t'⟩, hP'⟩ := h'
    have hu := X.isCollar_unique (isCollar_straighten hs hP) (e ▸ isCollar_straighten hs hP')
    simp only [Prod.mk.injEq] at hu
    obtain ⟨rfl, hpp, rfl⟩ := hu
    obtain rfl : p = p' := by
      rcases lt_trichotomy p p' with hlt | heq | hlt
      · exact absurd hpp (straightPos_lt crossingWidth_mem hs hP.2.2.1.1 hlt).ne
      · exact heq
      · exact absurd hpp (straightPos_lt crossingWidth_mem hs hP.2.2.1.1 hlt).ne'
    exact hP.2.2.2.symm.trans hP'.2.2.2
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    push Not at h'
    exact absurd (straighten_of_forall_not h' ▸ e ▸ isCollar_straighten hs hP) (h' _)
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h'
    push Not at h
    exact absurd (straighten_of_forall_not h ▸ e.symm ▸ isCollar_straighten hs hP) (h _)
  · push Not at h h'
    rwa [straighten_of_forall_not h, straighten_of_forall_not h'] at e

/-- The move is onto the closure of the face. -/
theorem IsFace.exists_straighten_eq (hK : X.IsFace K) (s : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ closure K) :
    ∃ q₀ ∈ closure K, X.straighten K s q₀ = q := by
  by_cases h : ∃ P, X.IsCollar K q P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨hx, hp, ht, e⟩ := id hP
    simp only at hx hp ht e
    rcases (abs_le.2 hp).eq_or_lt with h1 | h1
    · exact ⟨q, hq, by rw [straighten_of_isCollar hP, straightPos_of_abs_eq_one h1, e]⟩
    · obtain ⟨p₀, hp₀, rfl⟩ := exists_straightPos_eq crossingWidth s t hp
      obtain ⟨b, hb, hbt⟩ := hK.side_of_mem_closure h1 ht (e ▸ hq)
      refine ⟨X.stripPlane x (p₀, t), mem_closure_of_side hb hp₀ ?_,
        (straighten_of_isCollar (p := p₀) ⟨hx, hp₀, ht, rfl⟩).trans e⟩
      rw [← abs_of_pos hbt, abs_mul, show |StripFigure.sign b| = 1 by
        cases b <;> simp [StripFigure.sign], one_mul]
      exact ⟨ht.1, ht.2.trans (by norm_num [BoxLeaf.reach])⟩
  · push Not at h
    exact ⟨q, hq, straighten_of_forall_not h⟩

/-- A map of the levels over the closure of a face is continuous if it is so on the flat part and
read in each collar. -/
theorem IsFace.continuousOn_of_collars (S : X.StateDiscs) (hK : X.IsFace K) {Z : Type*}
    [TopologicalSpace Z] {f : ℝ × EuclideanSpace ℝ (Fin 2) → Z}
    {g : D.crossings → ℝ × ℝ × ℝ → Z} (hflat : ContinuousOn f (Ioo (-1) 1 ×ˢ X.flatPart K))
    (hg : ∀ x, ContinuousOn (g x)
      (Ioo (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ {t | |t| ∈ Icc (3 / 2) BoxLeaf.reach})))
    (heq : ∀ s q x p t, X.IsCollar K q (x, p, t) → f (s, q) = g x (s, p, t)) :
    ContinuousOn f (Ioo (-1) 1 ×ˢ closure K) := by
  set dom : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ {t | |t| ∈ Icc (3 / 2) BoxLeaf.reach}
  have hdom : IsCompact dom := isCompact_Icc.prod <|
    (isCompact_Icc (a := -BoxLeaf.reach) (b := BoxLeaf.reach)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_abs) fun t ht => abs_le.1 ht.2
  have : CompactSpace dom := isCompact_iff_compactSpace.1 hdom
  let C : Option D.crossings → Set (EuclideanSpace ℝ (Fin 2)) := fun i => i.elim (X.flatPart K)
    fun x => X.stripPlane x '' dom ∩ {_q | X.Enters K x}
  have hCc : ∀ i, IsClosed (C i) := by
    rintro (_ | x)
    · exact isClosed_flatPart
    · exact ((hdom.image (X.continuous_stripPlane x)).isClosed).inter isClosed_const
  have hcont : ∀ i, ContinuousOn f (Ioo (-1) 1 ×ˢ C i) := by
    rintro (_ | x)
    · exact hflat
    · let e : dom ≃ₜ X.stripPlane x '' dom :=
        Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn _ _
          ((X.injOn_stripPlane x).mono (prod_mono Subset.rfl fun t ht =>
            abs_le.1 (ht.2.trans (by norm_num [BoxLeaf.reach])))))
          (((X.continuous_stripPlane x).comp continuous_subtype_val).subtype_mk _)
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((hg x).comp_continuous (f := fun y : ↥(Ioo (-1 : ℝ) 1 ×ˢ C (some x)) =>
        (y.1.1, (e.symm ⟨y.1.2, y.2.2.1⟩ : ℝ × ℝ))) (by fun_prop)
        fun y => ⟨y.2.1, (e.symm ⟨y.1.2, y.2.2.1⟩).2⟩).congr fun y => ?_
      exact (heq y.1.1 y.1.2 x _ _ ⟨y.2.2.2, (e.symm ⟨y.1.2, y.2.2.1⟩).2.1,
        (e.symm ⟨y.1.2, y.2.2.1⟩).2.2,
        congrArg Subtype.val (e.apply_symm_apply ⟨y.1.2, y.2.2.1⟩)⟩).symm
  refine ContinuousOn.mono (s := ⋃ i, Ioo (-1 : ℝ) 1 ×ˢ C i) ?_ fun y hy => ?_
  · intro y hy
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro i
    by_cases hi : y.2 ∈ C i
    · obtain ⟨j, hj, -⟩ := mem_iUnion.1 hy
      exact hcont i y ⟨hj, hi⟩
    · have : y ∉ closure (Ioo (-1 : ℝ) 1 ×ˢ C i) := fun h => by
        rw [closure_prod_eq, (hCc i).closure_eq] at h
        exact hi h.2
      rw [notMem_closure_iff_nhdsWithin_eq_bot.1 this]
      exact tendsto_bot
  · rcases hK.mem_flatPart_or_collar S hy.2 with h | ⟨⟨x, p, t⟩, hx, hp, ht, e⟩
    · exact mem_iUnion.2 ⟨none, hy.1, h⟩
    · exact mem_iUnion.2 ⟨some x, hy.1, ⟨(p, t), ⟨hp, ht⟩, e⟩, hx⟩

/-- The move is continuous in the level and the point. -/
theorem IsFace.continuousOn_straighten (S : X.StateDiscs) (hK : X.IsFace K) :
    ContinuousOn (fun y : ℝ × EuclideanSpace ℝ (Fin 2) => X.straighten K y.1 y.2)
      (Ioo (-1) 1 ×ˢ closure K) := by
  refine hK.continuousOn_of_collars S
    (g := fun x y => X.stripPlane x (straightPos crossingWidth y.1 y.2.1 y.2.2, y.2.2))
    (continuous_snd.continuousOn.congr fun y hy => ?_) (fun x => ?_)
    fun s q x p t h => straighten_of_isCollar h
  · by_cases h : ∃ P, X.IsCollar K y.2 P
    · obtain ⟨⟨x, p, t⟩, hP⟩ := h
      obtain ⟨hx, hp, ht, e⟩ := id hP
      simp only at hx hp ht e
      have ht' : 2 ≤ |t| := by
        by_contra! hlt
        refine hy.2.2 (mem_biUnion (show x ∈ {x | X.Enters K x} from hx) ⟨(p, t), ⟨?_, ?_⟩, e⟩)
        · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
        · exact abs_lt.1 (hlt.trans (by norm_num [BoxLeaf.reach]))
      show X.straighten K y.1 y.2 = y.2
      rw [straighten_of_isCollar hP, straightPos_of_two_le ht', e]
    · push Not at h
      exact straighten_of_forall_not h
  · intro y hy
    refine ContinuousAt.continuousWithinAt ((X.continuous_stripPlane x).continuousAt.comp ?_)
    refine ContinuousAt.prodMk ?_ (by fun_prop)
    have hne : y.2.2 ≠ 0 := fun h0 => by
      have := hy.2.2.1
      rw [h0, abs_zero] at this
      norm_num at this
    obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 y, leafOf z.1 z.2.2 = a * (2 + z.1) := by
      have hcont : Continuous fun z : ℝ × ℝ × ℝ => z.2.2 := by fun_prop
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨-1, (hcont.continuousAt.eventually (eventually_lt_nhds h)).mono fun z hz => ?_⟩
        simp [leafOf, if_neg (not_le.2 hz)]
      · refine ⟨1, (hcont.continuousAt.eventually (eventually_gt_nhds h)).mono fun z hz => ?_⟩
        simp [leafOf, if_pos hz.le]
    refine ContinuousAt.congr (f := fun z : ℝ × ℝ × ℝ => z.2.1 - crossingWidth / (4 * π) *
      (a * (2 + z.1)) * max 0 (4 - 2 * |z.2.2|) * min 1 (2 * (1 - |z.2.1|))) (by fun_prop) ?_
    filter_upwards [ha] with z hz
    simp only [straightPos, hz]

/-- A point of the window is in a collar with its ends in the window. -/
theorem exists_isCollar_of_mem_window {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ X.window K) :
    ∃ x p t, X.IsCollar K q (x, p, t) ∧ |p| < crossingWidth / 4 ∧ |t| = 3 / 2 := by
  obtain ⟨⟨x, e⟩, he, p, hp, rfl⟩ := mem_iUnion₂.1 hq
  have hc := crossingWidth_mem
  have ht : |StripFigure.sign e * (3 / 2)| = 3 / 2 := by
    cases e <;> norm_num [StripFigure.sign]
  exact ⟨x, p, _, ⟨enters_of_side he, ⟨by linarith [hp.1, hc.2], by linarith [hp.2, hc.2]⟩,
    by show |StripFigure.sign e * (3 / 2)| ∈ Icc (3 / 2) BoxLeaf.reach
       rw [ht]; norm_num [BoxLeaf.reach], rfl⟩,
    abs_lt.2 hp, ht⟩

/-- **The window goes to the tubes.** -/
theorem levelMap_straighten_of_mem_window {r : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ X.window K) :
    ∃ x p α, |p| < crossingWidth ∧ α ∈ Ioo 0 (2 * π) ∧
      X.levelMap K r s (X.straighten K s q) =
        X.boxSpace x (BoxLeaf.sectionPoint (bandProfile p) p r α) := by
  obtain ⟨x, p, t, hP, hp, ht⟩ := exists_isCollar_of_mem_window hq
  have hτ := (innerParam_straightPos_mem_iff crossingWidth_mem hs ht hP.2.1).2 hp
  refine ⟨x, _, _, abs_lt_of_innerParam_mem crossingWidth_mem.1 (leafOf_mem_width hs t) hτ, hτ,
    ?_⟩
  rw [X.levelMap_of_isCollar (isCollar_straighten hs hP),
    levelPoint_of_le (by rw [ht]; norm_num), leafParam_of_le (by rw [ht]; norm_num), ht,
    show (4 : ℝ) * (3 / 2 - 3 / 2) = 0 by norm_num, point_zero,
    innerRadius_of_mem (Ioo_subset_Icc_self hτ), innerAngle_of_mem (Ioo_subset_Icc_self hτ)]

/-- **The rest of the frontier goes to the surface.** -/
theorem IsFace.levelMap_straighten_of_notMem_window (S : X.StateDiscs) (hK : X.IsFace K) {r : ℝ}
    (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ frontier K) (hw : q ∉ X.window K) :
    X.levelMap K r s (X.straighten K s q) ∈ S.canSurface (1 / 4) one_pos := by
  have hqc := frontier_subset_closure hq
  have hfr : X.straighten K s q ∈ frontier K := by
    rw [hK.isOpen.frontier_eq] at hq ⊢
    exact ⟨hK.straighten_mem_closure hs hqc, fun h => hq.2 ((hK.straighten_mem_iff hs hqc).1 h)⟩
  rcases hK.levelMap_of_mem_frontier S hr hs hfr with h | ⟨x, p', t, hp', ht, e', hx, h⟩
  · exact h
  have hC : X.IsCollar K (X.straighten K s q) (x, p', t) :=
    ⟨hx, abs_le.1 hp'.le,
      by show |t| ∈ Icc (3 / 2) BoxLeaf.reach; rw [ht]; norm_num [BoxLeaf.reach], e'.symm⟩
  obtain ⟨⟨y, p, t'⟩, hP⟩ : ∃ P, X.IsCollar K q P := by
    by_contra hno
    push Not at hno
    rw [straighten_of_forall_not hno] at hC
    exact hno _ hC
  have hu := X.isCollar_unique (isCollar_straighten hs hP) hC
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl, rfl⟩ := hu
  obtain ⟨-, hp, htI, e⟩ := id hP
  simp only at hp htI e
  have hτ : innerParam crossingWidth (straightPos crossingWidth s p t') (leafOf s t') ∉
      Ioo 0 (2 * π) := fun hmem => by
    have hpc := (innerParam_straightPos_mem_iff crossingWidth_mem hs ht hp).1 hmem
    obtain ⟨b, hb, hbt⟩ := hK.side_of_mem_closure
      (hpc.trans_le (by linarith [crossingWidth_mem.2])) htI (e ▸ hqc)
    refine hw (mem_iUnion₂.2 ⟨(y, b), hb, p, abs_lt.1 hpc, ?_⟩)
    rw [show StripFigure.sign b * (3 / 2) = t' by
      rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl <;> cases b <;>
        simp only [StripFigure.sign, if_true, Bool.false_eq_true, if_false] at hbt ⊢ <;>
          linarith]
    exact e
  obtain ⟨h1, h2⟩ := innerRadius_mem (r := r) hr.2
    (innerParam crossingWidth (straightPos crossingWidth s p t') (leafOf s t'))
  simp only [outer] at h2
  rw [h, sectionPoint_of_notMem _ _ hτ]
  exact (S.mem_canSurface_iff one_pos).2 (Or.inr (Or.inr ⟨y, X.boxSpace_mem_band y
    (abs_le.1 hp'.le) ⟨by linarith [hr.1], by linarith⟩⟩))

end SkeinStructure.StateSurface.BoxSystem

end
