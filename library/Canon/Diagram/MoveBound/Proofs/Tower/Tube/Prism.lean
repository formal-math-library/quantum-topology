/-
One prism of a polygonal tube.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.FinCases

/-!
# A prism over a segment

A point of a prism has a height between zero and one and weights on the three outer corners of a
triangle, one of which is zero, the rest being the weight of the centre.  The staircase sends the
upper share of the height to the last corners first.  The prism from the segment and the offsets of
its two triangles is injective when, seen along and across the segment, both triangles are nearly
the reference triangle and nearly flat, and it lies between the planes of its triangles when the
offsets are small.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.PrismParam`: the height and the weights.
* `LowDimensionalTopology.Tower.Tube.upperShare`, `LowDimensionalTopology.Tower.Tube.prismPoint`.

## Main results

* `LowDimensionalTopology.Tower.Tube.prismPoint_injOn`.
* `LowDimensionalTopology.Tower.Tube.le_map_prismPoint`, `LowDimensionalTopology.Tower.Tube.map_prismPoint_le`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

/-- The weights of the centre and the three corners with one corner absent, as the weights of the
corners alone. -/
def weightSet : Set (Fin 3 → ℝ) :=
  {w | (∀ a, 0 ≤ w a) ∧ w 0 + w 1 + w 2 ≤ 1 ∧ ∃ a, w a = 0}

/-- The parameters of a prism: a height and weights. -/
def PrismParam : Set (ℝ × (Fin 3 → ℝ)) :=
  Icc (0 : ℝ) 1 ×ˢ weightSet

/-- The height left for a corner when the later corners are served. -/
def shareRest (p : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  ![p.1 - p.2 1 - p.2 2, p.1 - p.2 2, p.1]

/-- The upper share of a corner in the staircase. -/
def upperShare (p : ℝ × (Fin 3 → ℝ)) (a : Fin 3) : ℝ :=
  min (p.2 a) (max 0 (shareRest p a))

/-- The upper share is between nothing and the weight. -/
theorem upperShare_mem {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam) (a : Fin 3) :
    upperShare p a ∈ Icc 0 (p.2 a) :=
  ⟨le_min (hp.2.1 a) (le_max_left _ _), min_le_left _ _⟩

/-- The upper shares add up to the lesser of the height and the weight. -/
theorem sum_upperShare {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam) :
    upperShare p 0 + upperShare p 1 + upperShare p 2 = min (p.2 0 + p.2 1 + p.2 2) p.1 := by
  obtain ⟨⟨hs, -⟩, hw, -⟩ := hp
  have := hw 0
  have := hw 1
  have := hw 2
  simp only [upperShare, shareRest, Matrix.cons_val]
  grind

/-- The upper shares vary slowly. -/
theorem abs_upperShare_sub_le (p p' : ℝ × (Fin 3 → ℝ)) (a : Fin 3) :
    |upperShare p a - upperShare p' a| ≤ |p.1 - p'.1| +
      (|p.2 0 - p'.2 0| + |p.2 1 - p'.2 1| + |p.2 2 - p'.2 2|) := by
  have hrest : |shareRest p a - shareRest p' a| ≤ |p.1 - p'.1| +
      (|p.2 0 - p'.2 0| + |p.2 1 - p'.2 1| + |p.2 2 - p'.2 2|) := by
    rw [abs_le]
    have := abs_le.1 (le_refl |p.1 - p'.1|)
    have := abs_le.1 (le_refl |p.2 0 - p'.2 0|)
    have := abs_le.1 (le_refl |p.2 1 - p'.2 1|)
    have := abs_le.1 (le_refl |p.2 2 - p'.2 2|)
    fin_cases a <;> simp [shareRest] <;> constructor <;> linarith
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have := abs_nonneg (p.1 - p'.1)
    have := abs_nonneg (p.2 0 - p'.2 0)
    have := abs_nonneg (p.2 1 - p'.2 1)
    have := abs_nonneg (p.2 2 - p'.2 2)
    fin_cases a <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> linarith
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ hrest)
    rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans hrest

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The point of a prism with the given parameters. -/
def prismPoint (q d : E) (o o' : Fin 3 → E) (p : ℝ × (Fin 3 → ℝ)) : E :=
  q + p.1 • d + ∑ a, ((p.2 a - upperShare p a) • o a + upperShare p a • o' a)

/-- A functional at a point of a prism. -/
theorem map_prismPoint (ν : E →ₗ[ℝ] ℝ) (q d : E) (o o' : Fin 3 → E) (p : ℝ × (Fin 3 → ℝ)) :
    ν (prismPoint q d o o' p) - ν q = p.1 * ν d +
      ∑ a, ((p.2 a - upperShare p a) * ν (o a) + upperShare p a * ν (o' a)) := by
  simp [prismPoint, map_add, map_sum, Finset.sum_add_distrib]
  ring

/-- **A prism lies above the plane of its lower triangle.** -/
theorem le_map_prismPoint {ν : E →ₗ[ℝ] ℝ} {q d : E} {o o' : Fin 3 → E} {K : ℝ}
    (ho : ∀ a, ν (o a) = 0) (ho' : ∀ a, |ν (o' a)| ≤ K) {p : ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ PrismParam) :
    p.1 * (ν d - K) ≤ ν (prismPoint q d o o' p) - ν q := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (ho' 0)
  have h : ∀ a, -(upperShare p a * K) ≤ upperShare p a * ν (o' a) := fun a => by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.1 (ho' a)).1 (upperShare_mem hp a).1
  have := h 0
  have := h 1
  have := h 2
  have := mul_le_mul_of_nonneg_right ((sum_upperShare hp).trans_le (min_le_right _ _)) hK
  rw [map_prismPoint, Fin.sum_univ_three]
  simp only [ho, mul_zero, zero_add]
  linarith

/-- **A prism lies below the plane of its upper triangle.** -/
theorem map_prismPoint_le {ν : E →ₗ[ℝ] ℝ} {q d : E} {o o' : Fin 3 → E} {K : ℝ}
    (ho : ∀ a, |ν (o a)| ≤ K) (ho' : ∀ a, ν (o' a) = 0) {p : ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ PrismParam) :
    ν (prismPoint q d o o' p) - ν (q + d) ≤ -((1 - p.1) * (ν d - K)) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (ho 0)
  have h : ∀ a, (p.2 a - upperShare p a) * ν (o a) ≤ (p.2 a - upperShare p a) * K := fun a =>
    mul_le_mul_of_nonneg_left (abs_le.1 (ho a)).2 (by linarith [(upperShare_mem hp a).2])
  have := h 0
  have := h 1
  have := h 2
  have hsum := sum_upperShare hp
  have hle : p.2 0 + p.2 1 + p.2 2 - (upperShare p 0 + upperShare p 1 + upperShare p 2) ≤
      1 - p.1 := by
    rcases min_cases (p.2 0 + p.2 1 + p.2 2) p.1 with ⟨e, h'⟩ | ⟨e, h'⟩ <;> rw [e] at hsum <;>
      linarith [hp.1.2, hp.2.2.1]
  have := mul_le_mul_of_nonneg_right hle hK
  have hd := map_prismPoint ν q d o o' p
  rw [Fin.sum_univ_three] at hd
  simp only [ho', mul_zero, add_zero] at hd
  rw [map_add]
  linarith

/-- The reference triangle across a prism. -/
def refTriangle : Fin 3 → ℝ × ℝ :=
  ![(1, 0), (-1, 1), (-1, -1)]

/-- Weights with one of them zero are read off their point in the reference triangle. -/
theorem abs_weight_sub_le {w w' : Fin 3 → ℝ} (hw : w ∈ weightSet) (hw' : w' ∈ weightSet) {e : ℝ}
    (hx : |(w 0 - w' 0) - (w 1 - w' 1) - (w 2 - w' 2)| ≤ e)
    (hy : |(w 1 - w' 1) - (w 2 - w' 2)| ≤ e) (a : Fin 3) : |w a - w' a| ≤ 3 * e := by
  obtain ⟨h, -, i, hi⟩ := hw
  obtain ⟨h', -, j, hj⟩ := hw'
  have := h 0
  have := h 1
  have := h 2
  have := h' 0
  have := h' 1
  have := h' 2
  rw [abs_le] at hx hy ⊢
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hi hj ⊢ <;> constructor <;> linarith

/-- **A prism is injective** when, along and across its segment, both triangles are nearly the
reference triangle and nearly flat. -/
theorem prismPoint_injOn {α : E →ₗ[ℝ] ℝ} {π : E →ₗ[ℝ] ℝ × ℝ} {q d : E} {o o' : Fin 3 → E} {η : ℝ}
    (hαd : α d = 1) (hπd : π d = 0) (hη : η ≤ 1 / 500)
    (hαo : ∀ a, |α (o a)| ≤ η) (hαo' : ∀ a, |α (o' a)| ≤ η)
    (hπo : ∀ a, π (o a) = refTriangle a)
    (hπo' : ∀ a, ‖π (o' a) - refTriangle a‖ ≤ η) :
    InjOn (prismPoint q d o o') PrismParam := by
  intro p hp p' hp' heq
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hαo 0)
  set W := |p.2 0 - p'.2 0| + |p.2 1 - p'.2 1| + |p.2 2 - p'.2 2| with hW
  set S := |p.1 - p'.1| with hS
  have hS0 : 0 ≤ S := abs_nonneg _
  have hW0 : 0 ≤ W := by positivity
  set D : Fin 3 → ℝ := fun a => upperShare p a - upperShare p' a with hDdef
  have hD : ∀ a, |D a| ≤ S + W := fun a => abs_upperShare_sub_le p p' a
  have hwa : ∀ a, |p.2 a - p'.2 a| ≤ W := fun a => by
    fin_cases a <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, hW] <;>
      linarith [abs_nonneg (p.2 0 - p'.2 0), abs_nonneg (p.2 1 - p'.2 1),
        abs_nonneg (p.2 2 - p'.2 2)]
  have key : ∀ ν : E →ₗ[ℝ] ℝ, (p.1 - p'.1) * ν d +
      ∑ a, ((p.2 a - p'.2 a - D a) * ν (o a) + D a * ν (o' a)) = 0 := fun ν => by
    have h₁ := map_prismPoint ν q d o o' p
    have h₂ := map_prismPoint ν q d o o' p'
    rw [heq, Fin.sum_univ_three] at h₁
    rw [Fin.sum_univ_three] at h₂ ⊢
    simp only [hDdef]
    linarith
  -- along the segment
  have hax : S ≤ η * (9 * S + 12 * W) := by
    have h := key α
    rw [hαd, mul_one, Fin.sum_univ_three] at h
    have hb : ∀ a, |(p.2 a - p'.2 a - D a) * α (o a) + D a * α (o' a)| ≤ η * (2 * S + 3 * W) :=
      fun a => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h₁ : |p.2 a - p'.2 a - D a| ≤ W + (S + W) :=
        (abs_sub _ _).trans (add_le_add (hwa a) (hD a))
      have := mul_le_mul h₁ (hαo a) (abs_nonneg _) (by linarith)
      have := mul_le_mul (hD a) (hαo' a) (abs_nonneg _) (by linarith)
      nlinarith
    have := abs_le.1 (hb 0)
    have := abs_le.1 (hb 1)
    have := abs_le.1 (hb 2)
    rw [hS, abs_le]
    constructor <;> nlinarith [hS0, hW0]
  -- across the segment
  have hcross : ∀ ν : ℝ × ℝ →ₗ[ℝ] ℝ, (∀ v, |ν v| ≤ ‖v‖) →
      |∑ a, (p.2 a - p'.2 a) * ν (refTriangle a)| ≤ η * (3 * (S + W)) := fun ν hν => by
    have h := key (ν ∘ₗ π)
    simp only [LinearMap.comp_apply, hπd, map_zero, mul_zero, zero_add, hπo, Fin.sum_univ_three]
      at h
    rw [Fin.sum_univ_three]
    have hb : ∀ a, |D a * (ν (refTriangle a) - ν (π (o' a)))| ≤ (S + W) * η := fun a => by
      rw [abs_mul, ← map_sub]
      refine mul_le_mul (hD a) ((hν _).trans ?_) (abs_nonneg _) (by linarith)
      rw [norm_sub_rev]
      exact hπo' a
    have := abs_le.1 (hb 0)
    have := abs_le.1 (hb 1)
    have := abs_le.1 (hb 2)
    rw [abs_le]
    constructor <;> linarith
  have hx := hcross (LinearMap.fst ℝ ℝ ℝ) fun v => norm_fst_le v
  have hy := hcross (LinearMap.snd ℝ ℝ ℝ) fun v => norm_snd_le v
  simp only [Fin.sum_univ_three, refTriangle, LinearMap.fst_apply, LinearMap.snd_apply,
    Matrix.cons_val, mul_one, mul_zero, mul_neg, zero_add] at hx hy
  have hw := abs_weight_sub_le hp.2 hp'.2 (e := η * (3 * (S + W)))
    (by rwa [sub_eq_add_neg, sub_eq_add_neg (p.2 0 - p'.2 0)])
    (by rwa [sub_eq_add_neg])
  have hWle : W ≤ η * (27 * (S + W)) := by
    linarith [hw 0, hw 1, hw 2, hW]
  have hsum : S + W ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right hη (by positivity : (0 : ℝ) ≤ S + W)]
  refine Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 ?_)) (funext fun a =>
    sub_eq_zero.1 (abs_nonpos_iff.1 ?_))
  · linarith
  · linarith [hwa a]

end LowDimensionalTopology.Tower.Tube
