/-
The corners of the smoothings of the standard crossing, drawn on the unit rectangle.
-/
import Canon.Bridge.Proofs.Skein.Marked.CrossingPieces
import Canon.Bridge.Proofs.Skein.Marked.Windows
import Canon.Lemmas.Skein.Kauffman.SmoothingStrip

/-!
# The corners of the smoothings

In the standard ball either smoothing consists of two corners.  Drawn on the unit rectangle a
corner is embedded in the plane, and near the faces of the ball its sections are the sections of
the straight ends of the two strands of the crossing.

## Main definitions and results

* `Skein.MarkedBridge.smoothingPicture`, `smoothingAxisCores`, `smoothingCorner`.
* `Skein.MarkedBridge.exists_smoothingCorner_eq_crossStrip`: the straight ends.
* `Skein.MarkedBridge.smoothingCorner_mem`, `exists_smoothingCorner_eq`,
  `exists_crossStrip_of_mem_cores`: the points.
-/

noncomputable section

open Set Function Canon.Skein
open scoped ContDiff

namespace Skein.MarkedBridge

open KauffmanSphere (axis smoothingStrip flatEnd)

/-- The two smoothings: `false` is the `0`-smoothing, `true` the `∞`-smoothing. -/
def smoothingPicture (η : Bool) : Set (EuclideanSpace ℝ (Fin 3)) := if η then inftySmoothing else
    zeroSmoothing

/-- The middle lines of the two smoothings. -/
def smoothingAxisCores (η : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  if η then KauffmanSphere.inftyArcs else KauffmanSphere.zeroArcs

/-- The two directions joined by a corner. -/
def cornerDir (η : Bool) (l : Fin 2) : Fin 4 × Fin 4 :=
  if η then ![(0, 1), (2, 3)] l else ![(0, 3), (2, 1)] l

theorem adjacent_swap {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) : d = d' + 1 ∨ d = d' + 3 := by
  revert h
  revert d d'
  decide

theorem cornerDir_adjacent (η : Bool) (l : Fin 2) :
    (cornerDir η l).2 = (cornerDir η l).1 + 1 ∨ (cornerDir η l).2 = (cornerDir η l).1 + 3 := by
  cases η <;> fin_cases l <;> simp [cornerDir]

/-- A corner of a smoothing on the unit rectangle, reaching to three at both ends. -/
def smoothingCorner (η : Bool) (l : Fin 2) (p : ℝ × ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  smoothingStrip (axis (cornerDir η l).1) (axis (cornerDir η l).2)
    (11 / 2 * p.1 - 11 / 4, p.2)

theorem contDiff_smoothingCorner (η : Bool) (l : Fin 2) : ContDiff ℝ ∞ (smoothingCorner η l) :=
  (KauffmanSphere.contDiff_smoothingStrip _ _).comp
    (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd)

theorem smoothingCorner_two (η : Bool) (l : Fin 2) (p : ℝ × ℝ) : smoothingCorner η l p 2 = 0 :=
  KauffmanSphere.smoothingStrip_apply_two _ _ _

theorem injective_fderiv_smoothingCorner (η : Bool) (l : Fin 2) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (fderiv ℝ (smoothingCorner η l) p) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun q => (11 / 2 * q.1 - 11 / 4, q.2)
  have hA : HasFDerivAt A
      (((11 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hasFDerivAt_fst.const_mul (11 / 2 : ℝ)).sub_const _).prodMk hasFDerivAt_snd
  have hS := ((KauffmanSphere.contDiff_smoothingStrip (axis (cornerDir η l).1)
    (axis (cornerDir η l).2)).differentiable (by simp) (A p)).hasFDerivAt
  rw [show fderiv ℝ (smoothingCorner η l) p = _ from (hS.comp p hA).fderiv]
  refine (KauffmanSphere.injective_fderiv_smoothingStrip (cornerDir_adjacent η l)
    (T := (A p).1) (abs_le.2 hp.2)).comp fun v w h => ?_
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (mul_left_cancel₀ (by norm_num) e1) e2

/-- The strands of the crossing beyond the hills. -/
theorem crossStrip_of_one_le (w : Fin 2) {X : ℝ} (hX : 1 ≤ |X|) (s : ℝ) :
    crossStrip w (X, s) = if w = 0 then !₂[X, s / 4, 0] else !₂[s / 4, X, 0] := by
  fin_cases w <;> simp [crossStrip, overStrip, underStrip, hill_of_one_le hX]

/-- **The straight ends**: a section of a strand near the faces is a section of a corner. -/
theorem exists_smoothingCorner_eq_crossStrip (η : Bool) (w : Fin 2) {X : ℝ}
    (hX : 7 / 4 ≤ |X|) (hX' : |X| ≤ 3) :
    ∃ l, ∃ x ∈ Icc (0 : ℝ) 1, ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, smoothingCorner η l (x, δ * s) = crossStrip w (X, s) := by
  -- the direction of the end and the sign across
  obtain ⟨d, τ, hτ, hflat⟩ : ∃ (d : Fin 4) (τ : ℝ), (τ = 1 ∨ τ = -1) ∧
      ∀ s, flatEnd (axis d) |X| (τ * s) = crossStrip w (X, s) := by
    have h1 : 1 ≤ |X| := by linarith
    rcases abs_choice X with h | h <;> fin_cases w
    · exact ⟨0, 1, .inl rfl, fun s => by simp [crossStrip_of_one_le _ h1, flatEnd, axis, h]⟩
    · exact ⟨1, -1, .inr rfl, fun s => by
        simp [crossStrip_of_one_le _ h1, flatEnd, axis, h, neg_div]⟩
    · exact ⟨2, -1, .inr rfl, fun s => by
        simp [crossStrip_of_one_le _ h1, flatEnd, axis, h, neg_div]⟩
    · exact ⟨3, 1, .inl rfl, fun s => by simp [crossStrip_of_one_le _ h1, flatEnd, axis, h]⟩
  -- the corner through it
  obtain ⟨l, hl⟩ : ∃ l, d = (cornerDir η l).1 ∨ d = (cornerDir η l).2 := by
    cases η <;> fin_cases d
    exacts [⟨0, .inl rfl⟩, ⟨1, .inr rfl⟩, ⟨1, .inl rfl⟩, ⟨0, .inr rfl⟩,
      ⟨0, .inl rfl⟩, ⟨0, .inr rfl⟩, ⟨1, .inl rfl⟩, ⟨1, .inr rfl⟩]
  have hadj := cornerDir_adjacent η l
  rcases hl with rfl | rfl
  · refine ⟨l, (3 - |X|) / (11 / 2), ⟨div_nonneg (by linarith) (by norm_num),
      (div_le_one (by norm_num)).2 (by linarith)⟩, -τ, by rcases hτ with rfl | rfl <;> simp,
      fun s hs => ?_⟩
    have ht : |(-τ * s)| ≤ 1 := by
      rcases hτ with rfl | rfl <;> simpa using abs_le.2 hs
    rw [smoothingCorner, show (11 / 2 * ((3 - |X|) / (11 / 2)) - 11 / 4 : ℝ) = 1 / 4 - |X| by ring,
      KauffmanSphere.smoothingStrip_of_le hadj (by linarith) ht, ← hflat s]
    congr 1 <;> ring
  · refine ⟨l, (|X| + 5 / 2) / (11 / 2), ⟨div_nonneg (by positivity) (by norm_num),
      (div_le_one (by norm_num)).2 (by linarith)⟩, τ, hτ, fun s hs => ?_⟩
    have ht : |τ * s| ≤ 1 := by
      rcases hτ with rfl | rfl <;> simpa using abs_le.2 hs
    rw [smoothingCorner, show (11 / 2 * ((|X| + 5 / 2) / (11 / 2)) - 11 / 4 : ℝ) = |X| - 1 / 4 by
      ring, KauffmanSphere.smoothingStrip_of_ge hadj (by linarith) ht, ← hflat s]
    congr 1
    ring

theorem smoothAbs_lt_of_lt {u : ℝ} (hu : |u| < 3 / 2) : smoothAbs u < 19 / 10 := by
  have h := smoothAbs_mul_self u
  have := Real.smoothTransition.le_one (2 - u * u)
  nlinarith [abs_mul_abs_self u, abs_nonneg u, one_le_smoothAbs u]

/-- Near the faces of the ball the middle lines of a smoothing are those of the strands. -/
theorem exists_crossStrip_of_mem_cores {η : Bool} {p : (EuclideanSpace ℝ (Fin 3))} (hp : p ∈
    smoothingAxisCores η)
    (hb : p ∈ standardBall) {i : Fin 3} (hi : 7 / 4 ≤ |p i|) :
    ∃ (w : Fin 2) (X : ℝ), 7 / 4 ≤ |X| ∧ |X| ≤ 3 ∧ p = crossStrip w (X, 0) := by
  obtain ⟨h2, hxy⟩ : p 2 = 0 ∧ (p 0 = 0 ∨ p 1 = 0) := by
    have key : ∀ u v : ℝ, |v| = smoothAbs u → (7 / 4 ≤ |u + v| / 2 ∨ 7 / 4 ≤ |u - v| / 2) →
        v = u ∨ v = -u := by
      intro u v huv hbig
      rcases lt_or_ge |u| (3 / 2) with h | h
      · have := smoothAbs_lt_of_lt h
        rcases hbig with h' | h' <;> exfalso <;>
          linarith [abs_add_le u v, abs_sub u v]
      · rw [smoothAbs_eq_abs_of_le h] at huv
        exact abs_eq_abs.1 huv
    cases η <;> simp only [smoothingAxisCores, Bool.false_eq_true, if_false, if_true] at hp <;>
      obtain ⟨h2, h⟩ := hp <;> refine ⟨h2, ?_⟩
    · have hb' : 7 / 4 ≤ |p 0 + p 1 + (p 1 - p 0)| / 2 ∨
          7 / 4 ≤ |p 0 + p 1 - (p 1 - p 0)| / 2 := by
        rw [show p 0 + p 1 + (p 1 - p 0) = 2 * p 1 by ring,
          show p 0 + p 1 - (p 1 - p 0) = 2 * p 0 by ring, abs_mul, abs_mul, abs_two]
        fin_cases i
        · exact .inr (by simpa using hi)
        · exact .inl (by simpa using hi)
        · simp [h2] at hi; norm_num at hi
      rcases key _ _ h hb' with e | e
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · have hb' : 7 / 4 ≤ |p 1 - p 0 + (p 0 + p 1)| / 2 ∨
          7 / 4 ≤ |p 1 - p 0 - (p 0 + p 1)| / 2 := by
        rw [show p 1 - p 0 + (p 0 + p 1) = 2 * p 1 by ring,
          show p 1 - p 0 - (p 0 + p 1) = -(2 * p 0) by ring, abs_neg, abs_mul, abs_mul, abs_two]
        fin_cases i
        · exact .inr (by simpa using hi)
        · exact .inl (by simpa using hi)
        · simp [h2] at hi; norm_num at hi
      rcases key _ _ h hb' with e | e
      · exact .inl (by linarith)
      · exact .inr (by linarith)
  rcases hxy with h0 | h1
  · have hX : 7 / 4 ≤ |p 1| := by
      fin_cases i <;> first | simpa using hi | (simp [h0, h2] at hi; norm_num at hi)
    refine ⟨1, p 1, hX, hb 1, ?_⟩
    ext j
    rw [crossStrip_of_one_le _ (by linarith)]
    fin_cases j <;> simp [h0, h2]
  · have hX : 7 / 4 ≤ |p 0| := by
      fin_cases i <;> first | simpa using hi | (simp [h1, h2] at hi; norm_num at hi)
    refine ⟨0, p 0, hX, hb 0, ?_⟩
    ext j
    rw [crossStrip_of_one_le _ (by linarith)]
    fin_cases j <;> simp [h1, h2]

/-- A section of a strand near the faces is in both smoothings, its middle in both middle
lines. -/
theorem crossStrip_mem_picture (η : Bool) (w : Fin 2) {X s : ℝ} (hX : 7 / 4 ≤ |X|)
    (hX' : |X| ≤ 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossStrip w (X, s) ∈ standardBall ∧ crossStrip w (X, s) ∈ smoothingPicture η ∧
      crossStrip w (X, 0) ∈ smoothingAxisCores η := by
  have h1 : 1 ≤ |X| := by linarith
  have hs' := abs_le.2 hs
  have hA : smoothAbs X = |X| := smoothAbs_eq_abs_of_le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [crossStrip_of_one_le _ h1]
    have : |s / 4| ≤ 3 := by rw [abs_div]; norm_num; linarith
    fin_cases w <;> fin_cases i <;> simp <;> linarith
  · rw [crossStrip_of_one_le _ h1]
    cases η <;> fin_cases w <;>
      simp [smoothingPicture, zeroSmoothing, inftySmoothing] <;> rw [inv_eq_one_div] <;>
      refine abs_abs_sub_smoothAbs_le ?_ ?_
    all_goals first
      | (have := abs_sub_abs_le_abs_sub X (-(s / 4))
         have := abs_sub_abs_le_abs_sub X (s / 4)
         rw [abs_neg, sub_neg_eq_add, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at *
         first | linarith | (rw [add_comm]; linarith) | (rw [abs_sub_comm]; linarith))
      | (left; rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
      | (right; rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
  · rw [crossStrip_of_one_le _ h1]
    cases η <;> fin_cases w <;>
      simp [smoothingAxisCores, KauffmanSphere.zeroArcs, KauffmanSphere.inftyArcs, hA,
        smoothAbs_neg]

/-- A point of a smoothing in the ball outside the box of the strips is near a tip. -/
theorem isTip_of_mem_picture {η : Bool} {p : (EuclideanSpace ℝ (Fin 3))} (hp : p ∈ smoothingPicture
    η)
    (hb : p ∈ standardBall) (hout : p ∉ KauffmanSphere.crossBox) : IsTip p := by
  have key : ∀ u v : ℝ, |(|v|) - smoothAbs u| ≤ 1 / 2 →
      (5 / 2 < |u + v| / 2 ∨ 5 / 2 < |u - v| / 2) → |v - u| ≤ 1 / 2 ∨ |v + u| ≤ 1 / 2 := by
    intro u v huv hbig
    rcases lt_or_ge |u| (3 / 2) with h | h
    · have := smoothAbs_lt_of_lt h
      have := (abs_le.1 huv).2
      rcases hbig with h' | h' <;> exfalso <;> linarith [abs_add_le u v, abs_sub u v]
    · rw [smoothAbs_eq_abs_of_le h] at huv
      rcases abs_choice v with hv | hv <;> rcases abs_choice u with hu | hu <;> rw [hv, hu] at huv
      · exact .inl huv
      · exact .inr (by rwa [sub_neg_eq_add] at huv)
      · exact .inr (by rw [← abs_neg]; ring_nf; ring_nf at huv; exact huv)
      · exact .inl (by rw [← abs_neg]; ring_nf; ring_nf at huv; exact huv)
  simp only [KauffmanSphere.crossBox, mem_ofPred_eq, not_forall, not_le] at hout
  obtain ⟨i, hi⟩ := hout
  cases η <;> simp only [smoothingPicture, Bool.false_eq_true, if_false, if_true] at hp <;>
    obtain ⟨h2, h⟩ := hp <;> refine ⟨h2, ?_⟩
  · have hbig : 5 / 2 < |p 0 + p 1 + (p 1 - p 0)| / 2 ∨
        5 / 2 < |p 0 + p 1 - (p 1 - p 0)| / 2 := by
      rw [show p 0 + p 1 + (p 1 - p 0) = 2 * p 1 by ring,
        show p 0 + p 1 - (p 1 - p 0) = 2 * p 0 by ring, abs_mul, abs_mul, abs_two]
      fin_cases i
      · exact .inr (by simpa using hi)
      · exact .inl (by simpa using hi)
      · simp [h2] at hi; norm_num at hi
    rcases key _ _ h hbig with e | e
    · rw [show p 1 - p 0 - (p 0 + p 1) = -(2 * p 0) by ring, abs_neg, abs_mul, abs_two] at e
      refine .inr ⟨?_, hb 1, by linarith⟩
      rcases hbig with hb' | hb' <;>
        simp [show p 0 + p 1 + (p 1 - p 0) = 2 * p 1 by ring,
          show p 0 + p 1 - (p 1 - p 0) = 2 * p 0 by ring, abs_mul] at hb' <;> linarith
    · rw [show p 1 - p 0 + (p 0 + p 1) = 2 * p 1 by ring, abs_mul, abs_two] at e
      refine .inl ⟨?_, hb 0, by linarith⟩
      rcases hbig with hb' | hb' <;>
        simp [show p 0 + p 1 + (p 1 - p 0) = 2 * p 1 by ring,
          show p 0 + p 1 - (p 1 - p 0) = 2 * p 0 by ring, abs_mul] at hb' <;> linarith
  · have hbig : 5 / 2 < |p 1 - p 0 + (p 0 + p 1)| / 2 ∨
        5 / 2 < |p 1 - p 0 - (p 0 + p 1)| / 2 := by
      rw [show p 1 - p 0 + (p 0 + p 1) = 2 * p 1 by ring,
        show p 1 - p 0 - (p 0 + p 1) = -(2 * p 0) by ring, abs_neg, abs_mul, abs_mul, abs_two]
      fin_cases i
      · exact .inr (by simpa using hi)
      · exact .inl (by simpa using hi)
      · simp [h2] at hi; norm_num at hi
    rcases key _ _ h hbig with e | e
    · rw [show p 0 + p 1 - (p 1 - p 0) = 2 * p 0 by ring, abs_mul, abs_two] at e
      refine .inr ⟨?_, hb 1, by linarith⟩
      rcases hbig with hb' | hb' <;>
        simp [show p 1 - p 0 + (p 0 + p 1) = 2 * p 1 by ring,
          show p 1 - p 0 - (p 0 + p 1) = -(2 * p 0) by ring, abs_mul] at hb' <;> linarith
    · rw [show p 0 + p 1 + (p 1 - p 0) = 2 * p 1 by ring, abs_mul, abs_two] at e
      refine .inl ⟨?_, hb 0, by linarith⟩
      rcases hbig with hb' | hb' <;>
        simp [show p 1 - p 0 + (p 0 + p 1) = 2 * p 1 by ring,
          show p 1 - p 0 - (p 0 + p 1) = -(2 * p 0) by ring, abs_mul] at hb' <;> linarith

open KauffmanSphere (smoothingRegion smoothingCore crossBox)

theorem smoothingPicture_eq (η : Bool) : smoothingPicture η =
    ⋃ l, smoothingRegion (axis (cornerDir η l).1) (axis (cornerDir η l).2) := by
  ext p
  cases η <;> simp [smoothingPicture, cornerDir, KauffmanSphere.zeroSmoothing_eq_union,
    KauffmanSphere.inftySmoothing_eq_union, Fin.exists_fin_two]

theorem smoothingAxisCores_eq (η : Bool) : smoothingAxisCores η =
    ⋃ l, smoothingCore (axis (cornerDir η l).1) (axis (cornerDir η l).2) := by
  ext p
  cases η <;> simp [smoothingAxisCores, cornerDir, KauffmanSphere.zeroArcs_eq_union,
    KauffmanSphere.inftyArcs_eq_union, Fin.exists_fin_two]

/-- A straight end is in the band of a corner at it. -/
theorem flatEnd_mem_region {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {r t : ℝ}
    (hr : 5 / 2 ≤ r) (ht : |t| ≤ 1) :
    flatEnd (axis d) r t ∈ smoothingRegion (axis d) (axis d') := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨u, hu, hA, hB⟩ : ∃ u : ℝ, (u = t / 4 ∨ u = -(t / 4)) ∧
      r * (axis d).1 * (axis d).1 - t / 4 * (axis d).2 * (axis d).1 +
        (r * (axis d).2 * (axis d).2 + t / 4 * (axis d).1 * (axis d).2) = r ∧
      r * (axis d).1 * (axis d').1 - t / 4 * (axis d).2 * (axis d').1 +
        (r * (axis d).2 * (axis d').2 + t / 4 * (axis d).1 * (axis d').2) = u := by
    fin_cases d <;> rcases h with rfl | rfl <;> simp [axis]
  refine ⟨by simp [flatEnd], ?_⟩
  have hu' : |u - r| = r - u := by
    rcases hu with rfl | rfl <;> rw [abs_of_neg (by linarith)] <;> ring
  simp only [flatEnd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sub_mul, add_mul, sub_mul, add_mul, hA, hB,
    smoothAbs_eq_abs_of_le (by rcases hu with rfl | rfl <;> linarith), hu', abs_le]
  rcases hu with rfl | rfl <;> constructor <;> linarith

/-- Beyond the box of the strips a corner is a straight end. -/
theorem exists_crossStrip_of_corner (η : Bool) (l : Fin 2) {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hT : 9 / 4 < |11 / 2 * x - 11 / 4|) :
    ∃ (w : Fin 2) (X τ : ℝ), 5 / 2 ≤ |X| ∧ |X| ≤ 3 ∧ (τ = 1 ∨ τ = -1) ∧
      smoothingCorner η l (x, s) = crossStrip w (X, τ * s) ∧
      smoothingCorner η l (x, 0) = crossStrip w (X, 0) := by
  set T := 11 / 2 * x - 11 / 4 with hTdef
  have hTb : |T| ≤ 11 / 4 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hr : 5 / 2 ≤ |T| + 1 / 4 := by linarith
  have hr' : |(|T| + 1 / 4)| = |T| + 1 / 4 := abs_of_nonneg (by positivity)
  have hs' : |s| ≤ 1 := abs_le.2 hs
  obtain ⟨d, τ, hτ, hflat⟩ : ∃ (d : Fin 4) (τ : ℝ), (τ = 1 ∨ τ = -1) ∧
      ∀ t : ℝ, |t| ≤ 1 →
        smoothingCorner η l (x, t) = flatEnd (axis d) (|T| + 1 / 4) (τ * t) := by
    rcases lt_abs.1 hT with h | h
    · refine ⟨(cornerDir η l).2, 1, .inl rfl, fun t ht => ?_⟩
      rw [smoothingCorner, ← hTdef, KauffmanSphere.smoothingStrip_of_ge (cornerDir_adjacent η l)
        (by linarith) ht, abs_of_pos (by linarith), one_mul]
    · refine ⟨(cornerDir η l).1, -1, .inr rfl, fun t ht => ?_⟩
      rw [smoothingCorner, ← hTdef, KauffmanSphere.smoothingStrip_of_le (cornerDir_adjacent η l)
        (by linarith) ht, abs_of_neg (by linarith), neg_one_mul]
      congr 1
      ring
  have hr3 : |T| + 1 / 4 ≤ 3 := by linarith
  set r := |T| + 1 / 4
  have h1 : 1 ≤ |r| ∧ 1 ≤ |-r| := by rw [abs_neg, hr']; exact ⟨by linarith, by linarith⟩
  have e0 := hflat 0 (by simp)
  rw [mul_zero] at e0
  fin_cases d
  · exact ⟨0, r, τ, by rw [hr']; linarith, by rw [hr']; linarith, hτ, by
      simp [hflat s hs', crossStrip_of_one_le _ h1.1, flatEnd, axis], by
      simp [e0, crossStrip_of_one_le _ h1.1, flatEnd, axis]⟩
  · exact ⟨1, r, -τ, by rw [hr']; linarith, by rw [hr']; linarith, by rcases hτ with rfl | rfl <;>
      simp, by
      simp [hflat s hs', crossStrip_of_one_le _ h1.1, flatEnd, axis, neg_div], by
      simp [e0, crossStrip_of_one_le _ h1.1, flatEnd, axis]⟩
  · exact ⟨0, -r, -τ, by rw [abs_neg, hr']; linarith, by rw [abs_neg, hr']; linarith,
      by rcases hτ with rfl | rfl <;> simp, by
      simp [hflat s hs', crossStrip_of_one_le _ h1.2, flatEnd, axis, neg_div], by
      simp [e0, crossStrip_of_one_le _ h1.2, flatEnd, axis]⟩
  · exact ⟨1, -r, τ, by rw [abs_neg, hr']; linarith, by rw [abs_neg, hr']; linarith, hτ, by
      simp [hflat s hs', crossStrip_of_one_le _ h1.2, flatEnd, axis], by
      simp [e0, crossStrip_of_one_le _ h1.2, flatEnd, axis]⟩

/-- **A corner is in its smoothing**, and its middle line in the middle lines. -/
theorem smoothingCorner_mem (η : Bool) (l : Fin 2) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    smoothingCorner η l p ∈ standardBall ∧ smoothingCorner η l p ∈ smoothingPicture η ∧
      smoothingCorner η l (p.1, 0) ∈ smoothingAxisCores η := by
  rcases le_or_gt |11 / 2 * p.1 - 11 / 4| (9 / 4) with h | h
  · have hI : ∀ t ∈ Icc (-1 : ℝ) 1, smoothingCorner η l (p.1, t) ∈
        smoothingRegion (axis (cornerDir η l).1) (axis (cornerDir η l).2) ∩ crossBox :=
      fun t ht => by
        rw [← KauffmanSphere.image_smoothingStrip (cornerDir_adjacent η l)]
        exact ⟨_, ⟨abs_le.1 h, ht⟩, rfl⟩
    have hc : smoothingCorner η l (p.1, 0) ∈
        smoothingCore (axis (cornerDir η l).1) (axis (cornerDir η l).2) ∩ crossBox := by
      rw [← KauffmanSphere.image_smoothingStrip_core (cornerDir_adjacent η l)]
      exact ⟨_, abs_le.1 h, rfl⟩
    exact ⟨fun i => ((hI p.2 hp.2).2 i).trans (by norm_num),
      smoothingPicture_eq η ▸ mem_iUnion.2 ⟨l, (hI p.2 hp.2).1⟩,
      smoothingAxisCores_eq η ▸ mem_iUnion.2 ⟨l, hc.1⟩⟩
  · obtain ⟨w, X, τ, hX, hX', hτ, e, e0⟩ := exists_crossStrip_of_corner η l hp.1 hp.2 h
    obtain ⟨hb, hP, hc⟩ := crossStrip_mem_picture η w (s := τ * p.2) (by linarith) hX'
      (by rcases hτ with rfl | rfl <;> constructor <;> linarith [hp.2.1, hp.2.2])
    rw [show p = (p.1, p.2) from rfl, e, e0]
    exact ⟨hb, hP, hc⟩

/-- **Every point of a smoothing in the ball is on a corner.** -/
theorem exists_smoothingCorner_eq {η : Bool} {q : (EuclideanSpace ℝ (Fin 3))} (hq : q ∈
    smoothingPicture η)
    (hb : q ∈ standardBall) : ∃ l, ∃ p ∈ bandRect, smoothingCorner η l p = q := by
  by_cases hbox : q ∈ crossBox
  · rw [smoothingPicture_eq, mem_iUnion] at hq
    obtain ⟨l, hl⟩ := hq
    obtain ⟨⟨T, t⟩, ⟨hT, ht⟩, rfl⟩ :=
      (KauffmanSphere.image_smoothingStrip (cornerDir_adjacent η l)).ge ⟨hl, hbox⟩
    refine ⟨l, ((T + 11 / 4) / (11 / 2), t), ⟨⟨div_nonneg (by linarith [hT.1]) (by norm_num),
      (div_le_one (by norm_num)).2 (by linarith [hT.2])⟩, ht⟩, ?_⟩
    rw [smoothingCorner, show (11 / 2 * ((T + 11 / 4) / (11 / 2)) - 11 / 4 : ℝ) = T by ring]
  · obtain ⟨h2, hh⟩ := isTip_of_mem_picture hq hb hbox
    rcases hh with ⟨hX, hX', hs⟩ | ⟨hX, hX', hs⟩
    · obtain ⟨l, x, hx, δ, hδ, e⟩ :=
        exists_smoothingCorner_eq_crossStrip η 0 (by linarith : 7 / 4 ≤ |q 0|) hX'
      have hm : 4 * q 1 ∈ Icc (-1 : ℝ) 1 := by
        constructor <;> linarith [(abs_le.1 hs).1, (abs_le.1 hs).2]
      refine ⟨l, (x, δ * (4 * q 1)), ⟨hx, by
        rcases hδ with rfl | rfl <;> constructor <;> linarith [hm.1, hm.2]⟩, ?_⟩
      rw [e _ hm, crossStrip_of_one_le _ (by linarith)]
      ext j
      fin_cases j <;> simp [h2]
    · obtain ⟨l, x, hx, δ, hδ, e⟩ :=
        exists_smoothingCorner_eq_crossStrip η 1 (by linarith : 7 / 4 ≤ |q 1|) hX'
      have hm : 4 * q 0 ∈ Icc (-1 : ℝ) 1 := by
        constructor <;> linarith [(abs_le.1 hs).1, (abs_le.1 hs).2]
      refine ⟨l, (x, δ * (4 * q 0)), ⟨hx, by
        rcases hδ with rfl | rfl <;> constructor <;> linarith [hm.1, hm.2]⟩, ?_⟩
      rw [e _ hm, crossStrip_of_one_le _ (by linarith)]
      ext j
      fin_cases j <;> simp [h2]

/-- **The corners are embedded and disjoint.** -/
theorem smoothingCorner_inj {η : Bool} {l l' : Fin 2} {p p' : ℝ × ℝ} (hp : p ∈ bandRect)
    (hp' : p' ∈ bandRect) (e : smoothingCorner η l p = smoothingCorner η l' p') :
    l = l' ∧ p = p' := by
  obtain rfl : l = l' := by
    by_contra hne
    have hd := KauffmanSphere.disjoint_smoothingRegion (cornerDir_adjacent η 0)
    have h2 : (cornerDir η 0).1 + 2 = (cornerDir η 1).1 ∧
        (cornerDir η 0).2 + 2 = (cornerDir η 1).2 := by cases η <;> simp [cornerDir]
    rw [h2.1, h2.2] at hd
    have key : ∀ k : Fin 2, ∀ r ∈ bandRect, smoothingCorner η k r ∈
        smoothingRegion (axis (cornerDir η k).1) (axis (cornerDir η k).2) := fun k r hr => by
      have hadj := cornerDir_adjacent η k
      rcases le_or_gt |11 / 2 * r.1 - 11 / 4| (9 / 4) with h | h
      · exact ((KauffmanSphere.image_smoothingStrip hadj).le
          ⟨(11 / 2 * r.1 - 11 / 4, r.2), ⟨abs_le.1 h, hr.2⟩, rfl⟩).1
      · rcases lt_abs.1 h with h | h
        · rw [smoothingCorner, KauffmanSphere.smoothingStrip_of_ge hadj (by linarith)
            (abs_le.2 hr.2), ← KauffmanSphere.smoothingRegion_comm]
          exact flatEnd_mem_region (adjacent_swap hadj) (by linarith) (abs_le.2 hr.2)
        · rw [smoothingCorner, KauffmanSphere.smoothingStrip_of_le hadj (by linarith)
            (abs_le.2 hr.2)]
          exact flatEnd_mem_region hadj (by linarith) (by rw [abs_neg]; exact abs_le.2 hr.2)
    rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨l', rfl⟩ with rfl | rfl
    · exact hne rfl
    · exact disjoint_left.1 hd (key 0 p hp) (e ▸ key 1 p' hp')
    · exact disjoint_left.1 hd (key 0 p' hp') (e ▸ key 1 p hp)
    · exact hne rfl
  obtain ⟨h1, h2⟩ := KauffmanSphere.smoothingStrip_inj (cornerDir_adjacent η l) (abs_le.2 hp.2)
    (abs_le.2 hp'.2) e
  exact ⟨rfl, Prod.ext (by linarith) h2⟩

end Skein.MarkedBridge
