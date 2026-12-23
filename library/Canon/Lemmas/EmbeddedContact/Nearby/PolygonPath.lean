/-
Polygons in vector spaces.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Polygons

## Main definition

* `EmbeddedContact.polygonPath l`: the path along the polygon with the corners in the list `l`.

## Main results

* `EmbeddedContact.polygonPath_natCast`: the corners.
* `EmbeddedContact.exists_polygonPath_eq`: each point lies on a side.
* `EmbeddedContact.norm_polygonPath_sub_le`: the speed is bounded by the lengths of the sides.
-/

open Set

noncomputable section

namespace EmbeddedContact

variable {W : Type*}

section Module

variable [AddCommGroup W] [Module ℝ W] {W' : Type*} [AddCommGroup W'] [Module ℝ W']

/-- The polygon with the corners in the list, each side in time one. -/
def polygonPath : List W → ℝ → W
  | [], _ => 0
  | [a], _ => a
  | a :: b :: l, t =>
    if t ≤ 1 then AffineMap.lineMap a b (max t 0) else polygonPath (b :: l) (t - 1)

/-- The path begins at the first corner. -/
theorem polygonPath_of_nonpos (a : W) (l : List W) {t : ℝ} (ht : t ≤ 0) :
    polygonPath (a :: l) t = a := by
  cases l with
  | nil => rfl
  | cons b l => rw [polygonPath, if_pos (ht.trans zero_le_one), max_eq_right ht,
      AffineMap.lineMap_apply_zero]

/-- The first side. -/
theorem polygonPath_of_mem (a b : W) (l : List W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    polygonPath (a :: b :: l) t = AffineMap.lineMap a b t := by
  rw [polygonPath, if_pos ht.2, max_eq_left ht.1]

/-- The path after the first side. -/
theorem polygonPath_of_one_le (a b : W) (l : List W) {t : ℝ} (ht : 1 ≤ t) :
    polygonPath (a :: b :: l) t = polygonPath (b :: l) (t - 1) := by
  obtain rfl | h := ht.eq_or_lt
  · rw [polygonPath_of_mem a b l (right_mem_Icc.2 zero_le_one), AffineMap.lineMap_apply_one,
      polygonPath_of_nonpos b l (sub_self _).le]
  · rw [polygonPath, if_neg h.not_ge]

/-- The corners. -/
theorem polygonPath_natCast {l : List W} {j : ℕ} (hj : j < l.length) :
    polygonPath l j = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => exact polygonPath_of_nonpos a l (by simp)
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons b l =>
        rw [polygonPath_of_one_le a b l (by simp)]
        simpa using ih (j := j) (by simpa using hj)

/-- Maps that are affine on segments carry polygons to polygons. -/
theorem apply_polygonPath {f : W → W'}
    (hf : ∀ a b t, f (AffineMap.lineMap a b t) = AffineMap.lineMap (f a) (f b) (t : ℝ)) {l : List W}
    (hl : l ≠ []) (t : ℝ) : f (polygonPath l t) = polygonPath (l.map f) t := by
  induction l generalizing t with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [polygonPath, List.map_cons, apply_ite f]
      congr 1
      · exact hf a b _
      · exact ih (by simp) _

/-- Linear images of polygons. -/
theorem map_polygonPath (f : W →ₗ[ℝ] W') (l : List W) (t : ℝ) :
    f (polygonPath l t) = polygonPath (l.map f) t := by
  cases l with
  | nil => exact map_zero f
  | cons a l => exact apply_polygonPath (by simp [AffineMap.lineMap_apply]) (by simp) t

/-- Each point lies on a side. -/
theorem exists_polygonPath_eq {l : List W} (hl : 2 ≤ l.length) (t : ℝ) :
    ∃ (j : ℕ) (hj : j + 1 < l.length), ∃ s ∈ Icc (0 : ℝ) 1,
      polygonPath l t = (1 - s) • l[j] + s • l[j + 1] := by
  induction l generalizing t with
  | nil => simp at hl
  | cons a l ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      obtain ht | ht := le_total t 1
      · refine ⟨0, by simp, max t 0, ⟨le_max_right _ _, max_le ht zero_le_one⟩, ?_⟩
        rw [polygonPath, if_pos ht, AffineMap.lineMap_apply_module]
        rfl
      · rw [polygonPath_of_one_le a b l ht]
        cases l with
        | nil => exact ⟨0, by simp, 1, right_mem_Icc.2 zero_le_one, by simp [polygonPath]⟩
        | cons c l =>
          obtain ⟨j, hj, s, hs, h⟩ := ih (by simp) (t - 1)
          exact ⟨j + 1, by simpa using hj, s, hs, h⟩

/-- The path stays at the last corner. -/
theorem polygonPath_of_le {l : List W} (hl : l ≠ []) {t : ℝ} (ht : l.length ≤ t + 1) :
    polygonPath l t = l.getLast hl := by
  induction l generalizing t with
  | nil => simp at hl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.length_cons] at ht ih
      push_cast at ht ih
      have h1 : (0 : ℝ) ≤ l.length := l.length.cast_nonneg
      rw [polygonPath_of_one_le a b l (by linarith), ih (by simp) (by linarith)]
      simp

/-- The first side and the rest of the path. -/
theorem polygonPath_cons_cons (a b : W) (l : List W) (t : ℝ) : polygonPath (a :: b :: l) t =
    (1 - max (min t 1) 0) • a + max (min t 1) 0 • b + (polygonPath (b :: l) (t - 1) - b) := by
  obtain ht | ht := le_total t 1
  · rw [polygonPath, if_pos ht, min_eq_left ht, polygonPath_of_nonpos b l (sub_nonpos.2 ht),
      sub_self, add_zero, AffineMap.lineMap_apply_module]
  · rw [polygonPath_of_one_le a b l ht, min_eq_right ht, max_eq_left zero_le_one]
    simp

end Module

/-- The speed is bounded by the lengths of the sides. -/
theorem norm_polygonPath_sub_le [NormedAddCommGroup W] [NormedSpace ℝ W] {l : List W} {L : ℝ}
    (hL : 0 ≤ L) (hl : ∀ (j : ℕ) (hj : j + 1 < l.length), ‖l[j] - l[j + 1]‖ ≤ L) (s t : ℝ) :
    ‖polygonPath l s - polygonPath l t‖ ≤ L * |s - t| := by
  induction l generalizing s t with
  | nil =>
    simp only [polygonPath, sub_self, norm_zero]
    positivity
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [polygonPath, sub_self, norm_zero]
      positivity
    | cons b l =>
      replace ih := ih fun j hj => hl (j + 1) (by simpa using hj)
      have h0 : ‖a - b‖ ≤ L := hl 0 (by simp)
      wlog hst : s ≤ t generalizing s t
      · rw [norm_sub_rev, abs_sub_comm]
        exact this t s (le_of_not_ge hst)
      have h1 {s t : ℝ} (hs : s ≤ 1) (ht : t ≤ 1) :
          ‖polygonPath (a :: b :: l) s - polygonPath (a :: b :: l) t‖ ≤ L * |s - t| := by
        rw [polygonPath, polygonPath, if_pos hs, if_pos ht, ← dist_eq_norm, dist_lineMap_lineMap,
          Real.dist_eq, dist_eq_norm, mul_comm]
        exact mul_le_mul h0 (by simpa using abs_max_sub_max_le_abs s t 0) (abs_nonneg _) hL
      obtain ht | ht := le_total t 1
      · exact h1 (hst.trans ht) ht
      obtain hs | hs := le_total 1 s
      · rw [polygonPath_of_one_le a b l hs, polygonPath_of_one_le a b l ht]
        simpa using ih (s - 1) (t - 1)
      · have h2 := h1 hs le_rfl
        have h3 := ih 0 (t - 1)
        rw [polygonPath_of_one_le a b l le_rfl, sub_self] at h2
        rw [polygonPath_of_one_le a b l ht]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (polygonPath (b :: l) 0) _).trans
          ((add_le_add h2 h3).trans ?_)
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith

section Function

variable [NormedAddCommGroup W] [NormedSpace ℝ W] {X : Type*} {l : List (X → W)}

/-- The points of a polygon of continuous functions. -/
theorem continuousOn_polygonPath [TopologicalSpace X] {s : Set X} (hl : ∀ f ∈ l, ContinuousOn f s) :
    ContinuousOn (fun x : ℝ × X => polygonPath l x.1 x.2) (univ ×ˢ s) := by
  have h1 {f : X → W} (hf : ContinuousOn f s) :
      ContinuousOn (fun x : ℝ × X => f x.2) (univ ×ˢ s) :=
    hf.comp continuousOn_snd fun x hx => hx.2
  induction l with
  | nil => exact continuousOn_const
  | cons a l ih =>
    have ha := h1 (hl a (by simp))
    cases l with
    | nil => exact ha
    | cons b l =>
      have hb := h1 (hl b (by simp))
      replace ih := (ih fun f hf => hl f (List.mem_cons_of_mem a hf)).comp
        (s := univ ×ˢ s) (f := fun x : ℝ × X => (x.1 - 1, x.2)) (by fun_prop)
          fun x hx => ⟨trivial, hx.2⟩
      have h2 : Continuous fun x : ℝ × X => max (min x.1 1) 0 := by fun_prop
      have h3 : Continuous fun x : ℝ × X => 1 - max (min x.1 1) 0 := by fun_prop
      refine (((h3.continuousOn.smul ha).add (h2.continuousOn.smul hb)).add (ih.sub hb)).congr
        fun x _ => ?_
      exact congrFun (polygonPath_cons_cons a b l x.1) x.2

/-- The points of a polygon of bounded functions. -/
theorem norm_polygonPath_le {x : X} {r : ℝ} (hr : 0 ≤ r) (hl : ∀ f ∈ l, ‖f x‖ ≤ r) (t : ℝ) :
    ‖polygonPath l t x‖ ≤ r := by
  match l, hl with
  | [], _ => simpa [polygonPath] using hr
  | [a], hl => exact hl a (by simp)
  | a :: b :: l, hl =>
    obtain ⟨j, hj, s, hs, h⟩ := exists_polygonPath_eq (l := a :: b :: l) (by simp) t
    rw [h]
    exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : W) r
      (mem_closedBall_zero_iff.2 (hl _ (List.getElem_mem _)))
      (mem_closedBall_zero_iff.2 (hl _ (List.getElem_mem _))) (sub_nonneg.2 hs.2) hs.1
      (sub_add_cancel 1 s))

end Function

end EmbeddedContact
