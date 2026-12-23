/-
The shell between a cube and a concentric smaller cube.
-/
import Canon.Lemmas.DefectTQFT.Gray.CubeBoundary
import Canon.Lemmas.DefectTQFT.Gray.CubeExtension
import Canon.Lemmas.DefectTQFT.Gray.FibreInverse
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# The shell of the cube as a product

Pushing every coordinate away from the two ends of the unit interval by `c`, with half speed near
the ends, is piecewise affine in the coordinate and in `c` and increasing in the coordinate. It
parametrises the shell of width `δ ≤ 1/4` inside the unit cube by the boundary of the cube and a
height, growing outwards.

## Main definitions and results

* `DefectTQFT.shellCoord`, `DefectTQFT.shellMap`, `DefectTQFT.shellPoint`,
  `DefectTQFT.shellHeight`.
* `DefectTQFT.image_shellMap`: the image of boundary times interval is the shell.
-/

open Set

noncomputable section

namespace DefectTQFT

/-- The coordinate `x` pushed away from both ends of the unit interval by `c`. -/
def shellCoord (c x : ℝ) : ℝ := max (c + x / 2) (min x ((1 + x) / 2 - c))

theorem strictMono_shellCoord (c : ℝ) : StrictMono (shellCoord c) := fun x y h => by
  simp only [shellCoord]
  exact max_lt_max (by linarith) (min_lt_min h (by linarith))

theorem shellCoord_zero {c : ℝ} (h0 : 0 ≤ c) : shellCoord c 0 = c := by
  rw [shellCoord, max_eq_left]
  · simp
  · exact (min_le_left _ _).trans (by linarith)

theorem shellCoord_one {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1 / 4) : shellCoord c 1 = 1 - c := by
  rw [shellCoord, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- Without a push the unit interval stays. -/
theorem shellCoord_of_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : shellCoord 0 x = x := by
  rw [shellCoord, min_eq_left (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]

/-- The middle is not moved. -/
theorem shellCoord_of_mem {c x : ℝ} (h : x ∈ Icc (2 * c) (1 - 2 * c)) : shellCoord c x = x := by
  rw [shellCoord, min_eq_left (by linarith [h.2]), max_eq_right (by linarith [h.1])]

theorem shellCoord_mem {c x : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1 / 4) (hx : x ∈ Icc (0 : ℝ) 1) :
    shellCoord c x ∈ Icc c (1 - c) := by
  have h := (strictMono_shellCoord c).monotone
  exact ⟨(shellCoord_zero h0).ge.trans (h hx.1), (h hx.2).trans (shellCoord_one h0 h1).le⟩

theorem surjective_shellCoord (c : ℝ) : Function.Surjective (shellCoord c) := by
  intro y
  have hc : Continuous (shellCoord c) := by unfold shellCoord; fun_prop
  set a := min (y - |c| - 1) (-2 * |y - c| - 2 * |c| - 1)
  set b := max (y + |c| + 1) (2 * |y| + 2 * |c| + 1)
  have ha : shellCoord c a ≤ y := by
    refine max_le ?_ ((min_le_left _ _).trans ?_) <;>
      linarith [min_le_left (y - |c| - 1) (-2 * |y - c| - 2 * |c| - 1),
        min_le_right (y - |c| - 1) (-2 * |y - c| - 2 * |c| - 1), neg_abs_le (y - c),
        abs_nonneg c]
  have hb : y ≤ shellCoord c b :=
    (le_min (by linarith [le_max_left (y + |c| + 1) (2 * |y| + 2 * |c| + 1), abs_nonneg c])
      (by linarith [le_max_right (y + |c| + 1) (2 * |y| + 2 * |c| + 1), le_abs_self y,
        le_abs_self c])).trans (le_max_right _ _)
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hc.continuousOn (Icc_subset_uIcc ⟨ha, hb⟩)
  exact ⟨x, hx⟩

theorem isPiecewiseAffine_shellCoord :
    IsPiecewiseAffine fun z : ℝ × ℝ => shellCoord z.2 z.1 := by
  simp only [shellCoord, div_eq_mul_inv]
  exact (IsPiecewiseAffine.snd.add (IsPiecewiseAffine.fst.mul_const (2⁻¹ : ℝ))).max
    (IsPiecewiseAffine.fst.min
      ((((IsPiecewiseAffine.const (1 : ℝ)).add IsPiecewiseAffine.fst).mul_const (2⁻¹ : ℝ)).sub
        IsPiecewiseAffine.snd))

/-- The push at height `s`: nothing at the top. -/
def shellPush (δ s : ℝ) : ℝ := δ * (1 - max 0 (min 1 s))

theorem shellPush_mem {δ : ℝ} (h0 : 0 ≤ δ) (s : ℝ) : shellPush δ s ∈ Icc 0 δ := by
  have h1 : max 0 (min 1 s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h2 : 0 ≤ max 0 (min 1 s) := le_max_left _ _
  constructor <;> simp only [shellPush] <;> nlinarith

theorem shellPush_of_mem {δ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : shellPush δ s = δ * (1 - s) := by
  rw [shellPush, min_eq_right hs.2, max_eq_right hs.1]

/-- The point of the shell over a point of the boundary at a height. -/
def shellMap (δ : ℝ) (z : (Fin 3 → ℝ) × ℝ) : Fin 3 → ℝ :=
  fun i => shellCoord (shellPush δ z.2) (z.1 i)

/-- The distance of a coordinate from the nearer end of the unit interval. -/
def endDist (v : ℝ) : ℝ := min v (1 - v)

/-- The distance to the boundary of the unit cube. -/
def cubeDepth (q : Fin 3 → ℝ) : ℝ := min (min (endDist (q 0)) (endDist (q 1))) (endDist (q 2))

/-- The height of a point of the shell. -/
def shellHeight (δ : ℝ) (q : Fin 3 → ℝ) : ℝ := 1 - δ⁻¹ * cubeDepth q

/-- The point of the boundary under a point of the shell. -/
def shellPoint (δ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fibreInverse (fun z : ℝ × ℝ => shellCoord z.2 z.1) (q i, shellPush δ (shellHeight δ q))

theorem isPiecewiseAffine_shellPush (δ : ℝ) : IsPiecewiseAffine (shellPush δ) :=
  ((IsPiecewiseAffine.const (1 : ℝ)).sub
    ((IsPiecewiseAffine.const (0 : ℝ)).max
      ((IsPiecewiseAffine.const (1 : ℝ)).min IsPiecewiseAffine.id))).const_mul δ

theorem isPiecewiseAffine_shellMap (δ : ℝ) : IsPiecewiseAffine (shellMap δ) :=
  IsPiecewiseAffine.pi fun i => isPiecewiseAffine_shellCoord.comp
    ((IsPiecewiseAffine.fst.apply i).prodMk
      ((isPiecewiseAffine_shellPush δ).comp IsPiecewiseAffine.snd))

theorem isPiecewiseAffine_cubeDepth : IsPiecewiseAffine cubeDepth := by
  have h : ∀ i : Fin 3, IsPiecewiseAffine fun q : Fin 3 → ℝ => endDist (q i) := fun i =>
    (IsPiecewiseAffine.id.apply i).min
      ((IsPiecewiseAffine.const (1 : ℝ)).sub (IsPiecewiseAffine.id.apply i))
  exact ((h 0).min (h 1)).min (h 2)

theorem isPiecewiseAffine_shellHeight (δ : ℝ) : IsPiecewiseAffine (shellHeight δ) :=
  (IsPiecewiseAffine.const (1 : ℝ)).sub (isPiecewiseAffine_cubeDepth.const_mul δ⁻¹)

theorem isPiecewiseAffine_shellPoint (δ : ℝ) : IsPiecewiseAffine (shellPoint δ) :=
  IsPiecewiseAffine.pi fun i =>
    (isPiecewiseAffine_fibreInverse isPiecewiseAffine_shellCoord
      (fun c => strictMono_shellCoord c) fun c => surjective_shellCoord c).comp
      ((IsPiecewiseAffine.id.apply i).prodMk
        ((isPiecewiseAffine_shellPush δ).comp (isPiecewiseAffine_shellHeight δ)))

theorem cubeDepth_le (q : Fin 3 → ℝ) (i : Fin 3) : cubeDepth q ≤ endDist (q i) := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

theorem le_cubeDepth {q : Fin 3 → ℝ} {r : ℝ} (h : ∀ i, r ≤ endDist (q i)) : r ≤ cubeDepth q :=
  le_min (le_min (h 0) (h 1)) (h 2)

theorem mem_cubeBoundary_iff {q : Fin 3 → ℝ} :
    q ∈ Icc (0 : Fin 3 → ℝ) 1 ∧ (∃ i, q i = 0 ∨ q i = 1) ↔
      (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q = 0 := by
  constructor
  · rintro ⟨hq, i, hi⟩
    refine ⟨fun j => ⟨hq.1 j, hq.2 j⟩, le_antisymm ((cubeDepth_le q i).trans ?_)
      (le_cubeDepth fun j => le_min (hq.1 j) (sub_nonneg.2 (hq.2 j)))⟩
    rcases hi with hi | hi <;> simp [endDist, hi]
  · rintro ⟨hq, hd⟩
    refine ⟨⟨fun i => (hq i).1, fun i => (hq i).2⟩, ?_⟩
    have key : ∀ i, endDist (q i) = 0 → q i = 0 ∨ q i = 1 := fun i h => by
      rcases min_choice (q i) (1 - q i) with e | e <;> rw [endDist, e] at h
      · exact .inl h
      · exact .inr (by linarith)
    rcases min_choice (min (endDist (q 0)) (endDist (q 1))) (endDist (q 2)) with e | e <;>
      rw [cubeDepth, e] at hd
    · rcases min_choice (endDist (q 0)) (endDist (q 1)) with e' | e' <;> rw [e'] at hd
      exacts [⟨0, key 0 hd⟩, ⟨1, key 1 hd⟩]
    · exact ⟨2, key 2 hd⟩

variable {δ : ℝ}

/-- The depth of a pushed point of the boundary is the push. -/
theorem cubeDepth_shellMap (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4) {p : Fin 3 → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hd : cubeDepth p = 0) (s : ℝ) :
    cubeDepth (shellMap δ (p, s)) = shellPush δ s := by
  have hc := shellPush_mem h0 s
  obtain ⟨-, i, hi⟩ := mem_cubeBoundary_iff.2 ⟨hp, hd⟩
  refine le_antisymm ((cubeDepth_le _ i).trans ?_) (le_cubeDepth fun j => ?_)
  · rcases hi with hi | hi <;> simp only [shellMap, endDist, hi]
    · rw [shellCoord_zero hc.1]; exact min_le_left _ _
    · rw [shellCoord_one hc.1 (hc.2.trans h1)]
      exact (min_le_right _ _).trans (by linarith)
  · have h := shellCoord_mem hc.1 (hc.2.trans h1) (hp j)
    have e : shellMap δ (p, s) j = shellCoord (shellPush δ s) (p j) := rfl
    exact le_min (e ▸ h.1) (by linarith [h.2])

theorem shellHeight_shellMap (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) {p : Fin 3 → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hd : cubeDepth p = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    shellHeight δ (shellMap δ (p, s)) = s := by
  rw [shellHeight, cubeDepth_shellMap h0.le h1 hp hd, shellPush_of_mem hs]
  field_simp
  ring

theorem shellPoint_shellMap (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) {p : Fin 3 → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hd : cubeDepth p = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    shellPoint δ (shellMap δ (p, s)) = p := by
  funext i
  rw [shellPoint, shellHeight_shellMap h0 h1 hp hd hs]
  exact fibreInverse_apply (f := fun z : ℝ × ℝ => shellCoord z.2 z.1)
    (fun c => strictMono_shellCoord c) (p i) (shellPush δ s)

theorem shellMap_shellPoint (δ : ℝ) (q : Fin 3 → ℝ) :
    shellMap δ (shellPoint δ q, shellHeight δ q) = q :=
  funext fun i => apply_fibreInverse (f := fun z : ℝ × ℝ => shellCoord z.2 z.1)
    (fun c => surjective_shellCoord c) (q i) (shellPush δ (shellHeight δ q))

/-- A point of the shell lies over the boundary, at a height between zero and one. -/
theorem shellPoint_mem (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) {q : Fin 3 → ℝ}
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hd : cubeDepth q ≤ δ) :
    ((∀ i, shellPoint δ q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth (shellPoint δ q) = 0) ∧
      shellHeight δ q ∈ Icc (0 : ℝ) 1 := by
  have hd0 : 0 ≤ cubeDepth q := le_cubeDepth fun i => le_min (hq i).1 (sub_nonneg.2 (hq i).2)
  have hs : shellHeight δ q ∈ Icc (0 : ℝ) 1 := by
    have h2 : δ⁻¹ * cubeDepth q ≤ 1 := by
      rw [inv_mul_le_iff₀ h0]; linarith
    constructor <;> simp only [shellHeight]
    · linarith
    · linarith [mul_nonneg (inv_nonneg.2 h0.le) hd0]
  have hc : shellPush δ (shellHeight δ q) = cubeDepth q := by
    rw [shellPush_of_mem hs, shellHeight]
    field_simp
    ring
  set c := cubeDepth q
  have hinv : ∀ i, shellCoord c (shellPoint δ q i) = q i := fun i => by
    have h := congrFun (shellMap_shellPoint δ q) i
    rw [shellMap] at h
    simpa [hc] using h
  have hbd : ∀ i, c ≤ q i ∧ q i ≤ 1 - c := fun i => by
    have h := cubeDepth_le q i
    constructor <;> linarith [min_le_left (q i) (1 - q i), min_le_right (q i) (1 - q i),
      show endDist (q i) = min (q i) (1 - q i) from rfl]
  have hm : ∀ {x y : ℝ}, shellCoord c x ≤ shellCoord c y ↔ x ≤ y :=
    (strictMono_shellCoord c).le_iff_le
  have hp : ∀ i, shellPoint δ q i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hm.1 (by rw [shellCoord_zero hd0, hinv]; exact (hbd i).1),
      hm.1 (by rw [shellCoord_one hd0 (hd.trans h1), hinv]; exact (hbd i).2)⟩
  refine ⟨⟨hp, ?_⟩, hs⟩
  have hx : ∃ i, q i = c ∨ q i = 1 - c := by
    have key : ∀ i, endDist (q i) = c → q i = c ∨ q i = 1 - c := fun i h => by
      rcases min_choice (q i) (1 - q i) with e | e <;> rw [endDist, e] at h
      · exact .inl h
      · exact .inr (by linarith)
    rcases min_choice (min (endDist (q 0)) (endDist (q 1))) (endDist (q 2)) with e | e
    · rcases min_choice (endDist (q 0)) (endDist (q 1)) with e' | e'
      exacts [⟨0, key 0 (by show _ = cubeDepth q; rw [cubeDepth, e, e'])⟩,
        ⟨1, key 1 (by show _ = cubeDepth q; rw [cubeDepth, e, e'])⟩]
    · exact ⟨2, key 2 (by show _ = cubeDepth q; rw [cubeDepth, e])⟩
  obtain ⟨i, hi⟩ := hx
  refine le_antisymm ((cubeDepth_le _ i).trans ?_)
    (le_cubeDepth fun j => le_min (hp j).1 (sub_nonneg.2 (hp j).2))
  rcases hi with hi | hi
  · have : shellPoint δ q i = 0 := (strictMono_shellCoord c).injective
      (by rw [hinv, shellCoord_zero hd0, hi])
    simp [endDist, this]
  · have : shellPoint δ q i = 1 := (strictMono_shellCoord c).injective
      (by rw [hinv, shellCoord_one hd0 (hd.trans h1), hi])
    simp [endDist, this]

/-- At the top the shell map does nothing. -/
theorem shellMap_one {p : Fin 3 → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) : shellMap δ (p, 1) = p := by
  funext i
  simp [shellMap, shellPush, shellCoord_of_zero (hp i)]

/-- The boundary times the interval goes onto the shell. -/
theorem image_shellMap (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) :
    shellMap δ '' ({p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth p = 0} ×ˢ Icc 0 1) =
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} := by
  refine subset_antisymm ?_ fun q hq => ?_
  · rintro _ ⟨⟨p, s⟩, ⟨⟨hp, hd⟩, hs⟩, rfl⟩
    have hc := shellPush_mem h0.le s
    refine ⟨fun i => ?_, (cubeDepth_shellMap h0.le h1 hp hd s).trans_le hc.2⟩
    have h := shellCoord_mem hc.1 (hc.2.trans h1) (hp i)
    exact ⟨hc.1.trans h.1, h.2.trans (by linarith [hc.1])⟩
  · obtain ⟨hp, hs⟩ := shellPoint_mem h0 h1 hq.1 hq.2
    exact ⟨(_, _), ⟨hp, hs⟩, shellMap_shellPoint δ q⟩

end DefectTQFT

end
