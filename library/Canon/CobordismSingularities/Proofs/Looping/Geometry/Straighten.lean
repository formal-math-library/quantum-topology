import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldCoordinates
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Standard
import Canon.CobordismSingularities.Reduction.Proofs.ShiftPath

/-!
# Straightening the gaps of the first direction

At the time `u` of the weights the intervals of the first direction are moved linearly to the
standard ones, a time in the gap `a` linearly to the centre of that gap, and the position along
the straight path to the insertion of the folded time at the place `p`.  At the time one this is
the fold followed by the return at the centres.

## Main definitions

* `CobordismSingularities.Looping.blendIntervals w I`: the moved intervals.
* `CobordismSingularities.Looping.centreAt I t s`: the centre of the gap of `t`.
* `CobordismSingularities.Looping.straighten p w I`: the map of graph spaces.

## Main results

* `CobordismSingularities.Looping.enumShift_add_eq_insertInf`: the end of the path.
* `CobordismSingularities.Looping.gap_blendIntervals`: moved times are in the moved gaps.
* `CobordismSingularities.Looping.straighten_injective_point`
* `CobordismSingularities.Looping.straighten_eq_liftGraph_foldGraph`: the end.
* `CobordismSingularities.Looping.preimage_map_straighten`: naturality.
-/

open HigherBord Bundle CobordismSingularities.Reduction Function
open CobordismProgram.Retract (weightTime contDiff_weightTime weightTime_mem_Icc
  weightTime_eq_stepTime)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Looping

variable {k d l l' : ℕ} {p : ℕ}

/-- The enumeration of the places from `p` on is increasing. -/
theorem strictMono_add_left (p : ℕ) : StrictMono fun i : ℕ => p + i :=
  strictMono_id.const_add p

/-- The shift along the places from `p` on puts the constant in at `p`. -/
theorem enumShift_add_eq_insertInf (p : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    enumShift (p + ·) c v = insertInf p c v := by
  funext j
  rcases lt_trichotomy j p with h | rfl | h
  · rw [enumShift_apply_of_notMem (fun i => by omega), insertInf_lt h]
  · rw [insertInf_self]
    exact enumShift_apply_zero (e := (j + ·)) (strictMono_add_left j).injective v
  · obtain ⟨i, rfl⟩ : ∃ i, j = p + (i + 1) := ⟨j - p - 1, by omega⟩
    rw [enumShift_apply_succ (e := (p + ·)) (strictMono_add_left p).injective]
    exact (insertInf_succ (Nat.le_add_right p i) c v).symm

/-! ### Intervals and times -/

/-- The point at the time of the weights of the straight path from intervals to the standard
ones. -/
def blendIntervals (w : Fin (l + 1) → ℝ) (I : IntSimplex k l) : IntSimplex k l where
  a j s := (1 - ExtSimplex.stepTime w s) * I.a j s +
    ExtSimplex.stepTime w s * (stdIntervals k l).a j s
  b j s := (1 - ExtSimplex.stepTime w s) * I.b j s +
    ExtSimplex.stepTime w s * (stdIntervals k l).b j s
  smooth_a j := by
    obtain ⟨G, hG, hGs⟩ := I.smooth_a j
    obtain ⟨G', hG', hGs'⟩ := (stdIntervals k l).smooth_a j
    refine ⟨fun s => (1 - weightTime w s) * G s + weightTime w s * G' s,
      ((contDiff_const.sub (contDiff_weightTime w)).mul hG).add
        ((contDiff_weightTime w).mul hG'), fun s => ?_⟩
    simp only [weightTime_eq_stepTime, hGs, hGs']
  smooth_b j := by
    obtain ⟨G, hG, hGs⟩ := I.smooth_b j
    obtain ⟨G', hG', hGs'⟩ := (stdIntervals k l).smooth_b j
    refine ⟨fun s => (1 - weightTime w s) * G s + weightTime w s * G' s,
      ((contDiff_const.sub (contDiff_weightTime w)).mul hG).add
        ((contDiff_weightTime w).mul hG'), fun s => ?_⟩
    simp only [weightTime_eq_stepTime, hGs, hGs']
  lt j s := by
    obtain ⟨h₀, h₁⟩ := weightTime_mem_Icc w s.1
    rw [weightTime_eq_stepTime] at h₀ h₁
    rcases h₁.eq_or_lt with h | h
    · simpa [h] using (stdIntervals k l).lt j s
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (I.lt j s) (sub_pos.2 h))
        (mul_le_mul_of_nonneg_left ((stdIntervals k l).lt j s).le h₀)
  a_mono i j hij s := by
    obtain ⟨h₀, h₁⟩ := weightTime_mem_Icc w s.1
    rw [weightTime_eq_stepTime] at h₀ h₁
    exact add_le_add (mul_le_mul_of_nonneg_left (I.a_mono i j hij s) (sub_nonneg.2 h₁))
      (mul_le_mul_of_nonneg_left ((stdIntervals k l).a_mono i j hij s) h₀)
  b_mono i j hij s := by
    obtain ⟨h₀, h₁⟩ := weightTime_mem_Icc w s.1
    rw [weightTime_eq_stepTime] at h₀ h₁
    exact add_le_add (mul_le_mul_of_nonneg_left (I.b_mono i j hij s) (sub_nonneg.2 h₁))
      (mul_le_mul_of_nonneg_left ((stdIntervals k l).b_mono i j hij s) h₀)

/-- The path of intervals starts at the given ones. -/
@[simp]
theorem blendIntervals_zero (I : IntSimplex k l) : blendIntervals (fun _ => 0) I = I := by
  ext <;> simp [blendIntervals, ExtSimplex.stepTime_zero]

/-- It ends at the standard ones. -/
@[simp]
theorem blendIntervals_one (I : IntSimplex k l) :
    blendIntervals (fun _ => 1) I = stdIntervals k l := by
  ext <;> simp [blendIntervals, ExtSimplex.stepTime_one]

/-- It commutes with pulling back. -/
theorem blendIntervals_spatial (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (I : IntSimplex k l) :
    (blendIntervals w I).spatial f = blendIntervals (w ∘ f) (I.spatial f) := by
  ext j s <;> simp [blendIntervals, IntSimplex.spatial, ExtSimplex.stepTime_map, stdIntervals]

/-- A time in a gap moves into the moved gap on the way to its centre. -/
theorem gap_blendIntervals (w : Fin (l + 1) → ℝ) {I : IntSimplex k l} {a : Fin k} {t : ℝ}
    {s : ExtSimplex l} (h : Gap I a t s) :
    Gap (blendIntervals w I) a
      ((1 - ExtSimplex.stepTime w s) * t + ExtSimplex.stepTime w s * gapCentre a) s := by
  obtain ⟨h₀, h₁⟩ := weightTime_mem_Icc w s.1
  rw [weightTime_eq_stepTime] at h₀ h₁
  obtain ⟨hl, hr⟩ := gap_stdIntervals a s
  rcases h₁.eq_or_lt with hu | hu
  · simpa [Gap, blendIntervals, hu] using And.intro hl hr
  · exact ⟨add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h.1 (sub_pos.2 hu))
      (mul_le_mul_of_nonneg_left hl.le h₀),
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h.2 (sub_pos.2 hu))
        (mul_le_mul_of_nonneg_left hr.le h₀)⟩

open scoped Classical in
/-- The centre of the gap in which `t` lies, and zero when there is none. -/
def centreAt (I : IntSimplex k l) (t : ℝ) (s : ExtSimplex l) : ℝ :=
  ∑ a, if Gap I a t s then gapCentre a else 0

/-- In a gap it is the centre of that gap. -/
theorem centreAt_eq {I : IntSimplex k l} {a : Fin k} {t : ℝ} {s : ExtSimplex l}
    (h : Gap I a t s) : centreAt I t s = gapCentre a := by
  classical
  rw [centreAt, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    fun b _ hb => if_neg fun hb' => hb (hb'.unique h), if_pos h]

/-! ### The map of graph spaces -/

variable {X : Type} {F : Type} {E : X → Type}

/-- At the time `u` the position moves along the path to the insertion of the folded time, and
the first time linearly towards `c`. -/
def straightPoint (p : ℕ) (u c : ℝ) (y : TotalInf (d + 1) l) : TotalInf (d + 1) l :=
  (enumPath (p + ·) u (squash (y.2.1 0)) y.1,
    Fin.cons ((1 - u) * y.2.1 0 + u * c) (Fin.tail y.2.1), y.2.2)

/-- The map of graph spaces with the derivative on vectors. -/
def straightStep (p : ℕ) (u c : ℝ) (z : GraphInf F E (d + 1) l) : GraphInf F E (d + 1) l :=
  ((straightPoint p u c z.1.1,
    (enumPath (p + ·) u (z.1.2.2 0 / (1 + (z.1.1.2.1 0 - 1 / 2) ^ 2)) z.1.2.1,
      Fin.cons ((1 - u) * z.1.2.2 0) (Fin.tail z.1.2.2))), z.2)

/-- Each time in its gap, at the time of the weights. -/
def straighten (p : ℕ) (w : Fin (l + 1) → ℝ) (I : IntSimplex k l)
    (z : GraphInf F E (d + 1) l) : GraphInf F E (d + 1) l :=
  straightStep p (ExtSimplex.stepTime w z.1.1.2.2) (centreAt I (z.1.1.2.1 0) z.1.1.2.2) z

/-- In a gap the centre is that of the gap. -/
theorem straighten_eq {w : Fin (l + 1) → ℝ} {I : IntSimplex k l} {a : Fin k}
    {z : GraphInf F E (d + 1) l} (h : Gap I a (z.1.1.2.1 0) z.1.1.2.2) :
    straighten p w I z = straightStep p (ExtSimplex.stepTime w z.1.1.2.2) (gapCentre a) z := by
  rw [straighten, centreAt_eq h]

/-- With one centre the moved point determines the point. -/
theorem straightPoint_injective (p : ℕ) (u c : ℝ) :
    Injective (straightPoint (d := d) (l := l) p u c) := by
  intro y y' h
  have h1 := (congrArg (fun z : TotalInf (d + 1) l => z.1) h :)
  have h2 : Fin.cons ((1 - u) * y.2.1 0 + u * c) (Fin.tail y.2.1) =
      (Fin.cons ((1 - u) * y'.2.1 0 + u * c) (Fin.tail y'.2.1) : Fin (d + 1) → ℝ) :=
    (congrArg (fun z : TotalInf (d + 1) l => z.2.1) h :)
  obtain ⟨ht, htail⟩ := Fin.cons_inj.1 h2
  have ht0 : y.2.1 0 = y'.2.1 0 := by
    by_cases hu : u = 1
    · subst hu
      have h0 : enumPath (p + ·) 1 (squash (y.2.1 0)) y.1 (p + 0) =
          enumPath (p + ·) 1 (squash (y'.2.1 0)) y'.1 (p + 0) := congrFun h1 (p + 0)
      rw [enumPath_apply_zero (strictMono_add_left p).injective,
        enumPath_apply_zero (strictMono_add_left p).injective] at h0
      exact squash_injective (by linarith)
    · exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hu)) (by linarith)
  simp only [straightPoint, ← ht0] at h1
  refine Prod.ext (enumPath_injective (strictMono_add_left p).injective _ _ h1)
    (Prod.ext ?_ (congrArg (fun z : TotalInf (d + 1) l => z.2.2) h :))
  rw [← Fin.cons_self_tail y.2.1, ← Fin.cons_self_tail y'.2.1, ht0, htail]

/-- Points in gaps are determined by their straightened points. -/
theorem straighten_injective_point {w : Fin (l + 1) → ℝ} {I : IntSimplex k l} {a a' : Fin k}
    {z z' : GraphInf F E (d + 1) l} (h : Gap I a (z.1.1.2.1 0) z.1.1.2.2)
    (h' : Gap I a' (z'.1.1.2.1 0) z'.1.1.2.2)
    (he : (straighten p w I z').1.1 = (straighten p w I z).1.1) : z'.1.1 = z.1.1 := by
  rw [straighten_eq h, straighten_eq h'] at he
  have hs : z'.1.1.2.2 = z.1.1.2.2 := (congrArg (fun y : TotalInf (d + 1) l => y.2.2) he :)
  have ht : (1 - ExtSimplex.stepTime w z'.1.1.2.2) * z'.1.1.2.1 0 +
      ExtSimplex.stepTime w z'.1.1.2.2 * gapCentre a' =
        (1 - ExtSimplex.stepTime w z.1.1.2.2) * z.1.1.2.1 0 +
          ExtSimplex.stepTime w z.1.1.2.2 * gapCentre a :=
    (congrArg (fun y : TotalInf (d + 1) l => y.2.1 0) he :)
  have ha : a' = a := by
    have h1 := gap_blendIntervals w h'
    rw [ht, hs] at h1
    exact h1.unique (gap_blendIntervals w h)
  subst ha
  simp only [straightStep, hs] at he
  exact straightPoint_injective _ _ _ he

/-- At the weights zero nothing moves. -/
theorem straighten_zero (p : ℕ) (I : IntSimplex k l) (z : GraphInf F E (d + 1) l) :
    straighten p (fun _ => 0) I z = z := by
  simp [straighten, straightStep, straightPoint, ExtSimplex.stepTime_zero]

/-- At the weights one it is the fold followed by the return at the centre. -/
theorem straighten_eq_liftGraph_foldGraph {I : IntSimplex k l} {a : Fin k}
    {z : GraphInf F E (d + 1) l} (h : Gap I a (z.1.1.2.1 0) z.1.1.2.2) :
    straighten p (fun _ => 1) I z = liftGraph (gapCentre a) (foldGraph p z) := by
  rw [straighten_eq h]
  simp [straightStep, straightPoint, liftGraph, foldGraph, foldInfPoint,
    ExtSimplex.stepTime_one, enumShift_add_eq_insertInf]

/-- It commutes with the maps of parameters. -/
theorem map_straighten (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (I : IntSimplex k l) (z : GraphInf F E (d + 1) l') :
    GraphInf.map f (straighten p (w ∘ f) (I.spatial f) z) =
      straighten p w I (GraphInf.map f z) := by
  simp only [straighten, straightStep, straightPoint, GraphInf.map, TotalInf.map,
    ExtSimplex.stepTime_map]
  rfl

/-- The preimage of a straightened graph is the straightened preimage. -/
theorem preimage_map_straighten (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (I : IntSimplex k l) (G : Set (GraphInf F E (d + 1) l)) :
    GraphInf.map f ⁻¹' (straighten p w I '' G) =
      straighten p (w ∘ f) (I.spatial f) '' (GraphInf.map f ⁻¹' G) := by
  ext z
  constructor
  · rintro ⟨y, hy, hyz⟩
    have hs : y.1.1.2.2 = ExtSimplex.map f z.1.1.2.2 := (congrArg (fun q => q.1.1.2.2) hyz :)
    let y' : GraphInf F E (d + 1) l' := (((y.1.1.1, y.1.1.2.1, z.1.1.2.2), y.1.2), y.2)
    have hy' : GraphInf.map f y' = y :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hs.symm)) rfl) rfl
    refine ⟨y', show GraphInf.map f y' ∈ G from hy'.symm ▸ hy, ?_⟩
    have h : GraphInf.map f (straighten p (w ∘ f) (I.spatial f) y') = GraphInf.map f z := by
      rw [map_straighten, hy', hyz]
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun q => q.1.1.1) h :)
      (Prod.ext (congrArg (fun q => q.1.1.2.1) h :) rfl)) (congrArg (fun q => q.1.2) h :))
        (congrArg Prod.snd h :)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨GraphInf.map f y, hy, (map_straighten f w I y).symm⟩

end CobordismSingularities.Looping
