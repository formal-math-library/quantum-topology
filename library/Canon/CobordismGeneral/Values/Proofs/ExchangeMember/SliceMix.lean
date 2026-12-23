import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarData
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Squeeze

/-!
# Slices slide to constant ones

At a cut of the first direction of the plane the values of a planar model avoid the window of the
last intervals.  Such a slice slides to a constant one: in the first half of the time its function
moves linearly to a value on the same side of the window, and in the second half, while that is
constant, its intervals move linearly to the target ones.  All the way it is a planar model whose
values avoid the window.

## Main definitions

* `CobordismGeneral.Exchange.slideGrid`, `slideFunction`: the slide.
* `CobordismGeneral.Exchange.IsSlidable`: the conditions.

## Main results

* `CobordismGeneral.Exchange.slideGrid_zero`, `slideGrid_one`, `slideFunction_zero`,
  `slideFunction_one`: the ends.
* `CobordismGeneral.Exchange.IsSlidable.isPlanarModel`: the slide is planar.
* `CobordismGeneral.Exchange.IsSlidable.notMem_lastSpan`: its values avoid the last span.
-/

open Set Canon Canon.Bordism CobordismLow
open CobordismGeneral.Generation
open CobordismLow.Sites (squeezeTime squeezeTime_ends squeezeTime_eq_zero_or)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 3) → ℕ}

/-- The intervals of a slide: still in the first half, then moving linearly. -/
def slideGrid (D D₀ : MovingGrid P k) : MovingGrid (P × I) k :=
  (D.mix D₀).comap ((ContinuousMap.id P).prodMap (squeezeTime 0))

/-- The function of a slide: moving linearly to a constant, then still. -/
def slideFunction (q : Coord 2 × P → ℝ) (v : ℝ) (z : Coord 2 × (P × I)) : ℝ :=
  (1 - (squeezeTime 1 z.2.2 : ℝ)) * q (z.1, z.2.1) + (squeezeTime 1 z.2.2 : ℝ) * v

/-- At the start the intervals are those of the slice. -/
theorem slideGrid_zero (D D₀ : MovingGrid P k) (r : Fin (j + 3)) (y : Fin (k r + 1)) (p : P) :
    (slideGrid D D₀).lo r y (p, 0) = D.lo r y p ∧
      (slideGrid D D₀).hi r y (p, 0) = D.hi r y p := by
  simp [slideGrid, MovingGrid.comap, MovingGrid.mix, (squeezeTime_ends 0).1]

/-- At the end they are the target ones. -/
theorem slideGrid_one (D D₀ : MovingGrid P k) (r : Fin (j + 3)) (y : Fin (k r + 1)) (p : P) :
    (slideGrid D D₀).lo r y (p, 1) = D₀.lo r y p ∧
      (slideGrid D D₀).hi r y (p, 1) = D₀.hi r y p := by
  simp [slideGrid, MovingGrid.comap, MovingGrid.mix, (squeezeTime_ends 0).2]

omit [TopologicalSpace P] in
/-- At the start the function is that of the slice. -/
theorem slideFunction_zero (q : Coord 2 × P → ℝ) (v : ℝ) (z : Coord 2) (p : P) :
    slideFunction q v (z, p, 0) = q (z, p) := by
  simp [slideFunction, (squeezeTime_ends 1).1]

omit [TopologicalSpace P] in
/-- At the end it is constant. -/
theorem slideFunction_one (q : Coord 2 × P → ℝ) (v : ℝ) (z : Coord 2) (p : P) :
    slideFunction q v (z, p, 1) = v := by
  simp [slideFunction, (squeezeTime_ends 1).2]

/-- A slice which may slide to the intervals `D₀` and the value `v`: its last intervals and the
target ones lie in the window `[m, M]`, its values over the rectangle lie strictly on one side of
the window together with `v`, and in the lower directions the intervals are the target ones, off
zero and far out. -/
structure IsSlidable (D D₀ : MovingGrid P k) (q : Coord 2 × P → ℝ) (c : ℕ) (v m M : ℝ) :
    Prop where
  /-- The function is smooth along fibres. -/
  smooth : IsSmoothAlongFibres q univ
  /-- The vectors fit into the coordinates. -/
  le : c ≤ j + 1
  /-- The last intervals lie in the window. -/
  window : ∀ p y, (m ≤ D.lo (Fin.last (j + 2)) y p ∧ D.hi (Fin.last (j + 2)) y p ≤ M) ∧
    m ≤ D₀.lo (Fin.last (j + 2)) y p ∧ D₀.hi (Fin.last (j + 2)) y p ≤ M
  /-- The values lie on one side of the window. -/
  side : ∀ p, ∀ z ∈ planeSpan D p, M < q (z, p) ∧ M < v ∨ q (z, p) < m ∧ v < m
  /-- The target value is off the window. -/
  value : M < v ∨ v < m
  /-- The lower intervals are the target ones. -/
  lower : ∀ p (r : Fin (j + 2)), (r : ℕ) < j → ∀ y,
    D₀.lo r.castSucc y p = D.lo r.castSucc y p ∧ D₀.hi r.castSucc y p = D.hi r.castSucc y p
  /-- The untimed ones avoid zero. -/
  untimed : ∀ r : Fin (j + 2), (r : ℕ) + c < j → ∀ y p,
    (0 : ℝ) ∉ Icc (D.lo r.castSucc y p) (D.hi r.castSucc y p)
  /-- The timed ones lie far out. -/
  timed : ∀ r : Fin (j + 2), (r : ℕ) < j → j ≤ (r : ℕ) + c → ∀ y p,
    ∀ x ∈ Icc (D.lo r.castSucc y p) (D.hi r.castSucc y p),
      (∀ z ∈ planeSpan D p, q (z, p) - x ^ 2 ≤ m) ∧ v - x ^ 2 ≤ m

namespace IsSlidable

variable {D D₀ : MovingGrid P k} {q : Coord 2 × P → ℝ} {v m M : ℝ}
  (h : IsSlidable D D₀ q c v m M)

include h

/-- The lower intervals do not move. -/
theorem slideGrid_lower (x : P × I) (r : Fin (j + 2)) (hr : (r : ℕ) < j)
    (y : Fin (k r.castSucc + 1)) :
    (slideGrid D D₀).lo r.castSucc y x = D.lo r.castSucc y x.1 ∧
      (slideGrid D D₀).hi r.castSucc y x = D.hi r.castSucc y x.1 := by
  obtain ⟨e₁, e₂⟩ := h.lower x.1 r hr y
  simp only [slideGrid, MovingGrid.comap, MovingGrid.mix, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map_fst,
    Prod.map_snd, e₁, e₂]
  constructor <;> ring

/-- The last intervals stay in the window. -/
theorem slideGrid_last (x : P × I) (y : Fin (k (Fin.last (j + 2)) + 1)) :
    m ≤ (slideGrid D D₀).lo (Fin.last (j + 2)) y x ∧
      (slideGrid D D₀).hi (Fin.last (j + 2)) y x ≤ M := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h.window x.1 y
  have ht : (squeezeTime 0 x.2 : ℝ) ∈ Icc (0 : ℝ) 1 := (squeezeTime 0 x.2).2
  simp only [slideGrid, MovingGrid.comap, MovingGrid.mix, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map_fst,
    Prod.map_snd]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left h₃ ht.1]
  · nlinarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left h₄ ht.1]

omit h in
/-- Over the rectangle the function is constant or mixes it with a value on its side. -/
theorem slide_cases (x : P × I) {z : Coord 2} (hz : z ∈ planeSpan (slideGrid D D₀) x) :
    z ∈ planeSpan D x.1 ∨ slideFunction q v (z, x) = v := by
  rcases squeezeTime_eq_zero_or x.2 with e | e
  · refine Or.inl fun s ↦ ?_
    simpa [slideGrid, MovingGrid.comap, MovingGrid.mix, e] using hz s
  · exact Or.inr (by simp [slideFunction, e])

/-- The values avoid the window. -/
theorem slideFunction_notMem (x : P × I) {z : Coord 2}
    (hz : z ∈ planeSpan (slideGrid D D₀) x) : slideFunction q v (z, x) ∉ Icc m M := by
  rintro ⟨hm, hM⟩
  rcases slide_cases (q := q) (v := v) x hz with h' | h'
  · have ht : (squeezeTime 1 x.2 : ℝ) ∈ Icc (0 : ℝ) 1 := (squeezeTime 1 x.2).2
    rw [slideFunction] at hm hM
    rcases h.side x.1 z h' with ⟨hq, hv⟩ | ⟨hq, hv⟩
    · rcases ht.1.lt_or_eq with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_left hq.le (sub_nonneg.2 ht.2),
          mul_lt_mul_of_pos_left hv h0]
      · simp only [← h0, sub_zero, one_mul, zero_mul, add_zero] at hM
        linarith
    · rcases ht.1.lt_or_eq with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_left hq.le (sub_nonneg.2 ht.2),
          mul_lt_mul_of_pos_left hv h0]
      · simp only [← h0, sub_zero, one_mul, zero_mul, add_zero] at hm
        linarith
  · rw [h'] at hm hM
    rcases h.value with hv | hv <;> linarith

/-- The values avoid the span of the last intervals. -/
theorem notMem_lastSpan (x : P × I) {z : Coord 2} (hz : z ∈ planeSpan (slideGrid D D₀) x) :
    slideFunction q v (z, x) ∉ lastSpan (slideGrid D D₀) x :=
  fun hl ↦ h.slideFunction_notMem x hz
    ⟨(h.slideGrid_last x 0).1.trans hl.1.le, hl.2.le.trans (h.slideGrid_last x (Fin.last _)).2⟩

/-- The slide is smooth along fibres. -/
theorem isSmoothAlongFibres_slideFunction : IsSmoothAlongFibres (slideFunction q v) univ :=
  (IsSmoothAlongFibres.of_contDiff_param
    (g := fun e : ℝ × ℝ ↦ (1 - e.2) * e.1 + e.2 * v) (by fun_prop)
    (φ := fun x : P × I ↦ (squeezeTime 1 x.2 : ℝ))
    (by fun_prop) univ).comp ((h.smooth.pullback continuous_fst).mono fun _ _ ↦ trivial)
      isOpen_univ isOpen_univ (mapsTo_univ _ _)

/-- **A slide is a planar model.** -/
theorem isPlanarModel (B : C(P × I, FramingSpace (c + 2) (j + 3))) :
    IsPlanarModel (slideGrid D D₀) (slideFunction q v) B where
  smooth := h.isSmoothAlongFibres_slideFunction
  le := h.le
  untimed r hr y x h0 := by
    obtain ⟨e₁, e₂⟩ := h.slideGrid_lower x r (by omega) y
    rw [e₁, e₂] at h0
    exact h.untimed r hr y x.1 h0
  timed r hr hr' y x z hz t ht := by
    refine le_trans ?_ (h.slideGrid_last x 0).1
    obtain ⟨e₁, e₂⟩ := h.slideGrid_lower x r hr y
    rw [e₁, e₂] at ht
    obtain ⟨hq, hv⟩ := h.timed r hr hr' y x.1 t ht
    rcases slide_cases (q := q) (v := v) x hz with h' | h'
    · have hs : (squeezeTime 1 x.2 : ℝ) ∈ Icc (0 : ℝ) 1 := (squeezeTime 1 x.2).2
      rw [slideFunction]
      nlinarith [mul_le_mul_of_nonneg_left (hq z h') (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_left hv hs.1]
    · rw [h']
      exact hv
  first_plane _ x _ hz _ := h.notMem_lastSpan x hz
  second_plane _ x _ hz _ _ := h.notMem_lastSpan x hz
  critical y x z hz _ hl := h.slideFunction_notMem x hz
    ⟨(h.slideGrid_last x y).1.trans hl.1, hl.2.trans (h.slideGrid_last x y).2⟩

end IsSlidable

end CobordismGeneral.Exchange
