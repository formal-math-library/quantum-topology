/-
A facet of a thin tube and the rays out of it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Sections
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.TubeSet

/-!
# Rays out of a facet of a thin tube

Over an edge the first piece of the staircase is affine in the height and the weights of the first
two corners, and it has a facet on the side of the tube.  A direction out of this facet whose ray
from the edge misses all the other edges gives, for thin tubes and all directions near it, rays
from the middle of the facet that never come back to the tube.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.facetFrame`: the linear part of the affine piece.
* `LowDimensionalTopology.Tower.Tube.facetPoint`: the point in the middle of the facet.

## Main results

* `LowDimensionalTopology.Tower.Tube.tubePoint_facet`, `LowDimensionalTopology.Tower.Tube.eventually_ray_notMem`.
-/

open Set Filter Reidemeister
open Knot (cross)
open scoped Topology RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {ι : Type*} {next : ι → ι} {v : ι → EuclideanSpace ℝ (Fin 3)}
  {o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {a : ι}

/-- The linear part of the first piece over an edge: height and scaled weights of two corners. -/
def facetFrame (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3))
    (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (a : ι) :
    ℝ × ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.toSpanSingleton ℝ _ (v (next a) - v a + ε • (o (next a) 1 - o a 1))).coprod
    ((LinearMap.toSpanSingleton ℝ _ (o a 0)).coprod (LinearMap.toSpanSingleton ℝ _ (o a 1)))

/-- The middle of the facet. -/
def facetPoint (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3))
    (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (a : ι) : EuclideanSpace ℝ (Fin 3) :=
  v a + facetFrame next v o ε a (1 / 4, ε / 2, ε / 2)

/-- The value of the frame. -/
theorem facetFrame_apply (c : ℝ × ℝ × ℝ) : facetFrame next v o ε a c =
    c.1 • (v (next a) - v a + ε • (o (next a) 1 - o a 1)) + (c.2.1 • o a 0 + c.2.2 • o a 1) := by
  simp [facetFrame, LinearMap.toSpanSingleton_apply]

/-- The frame depends continuously on thickness and coordinates. -/
theorem continuous_facetFrame (next : ι → ι) (v : ι → EuclideanSpace ℝ (Fin 3))
    (o : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) (a : ι) :
    Continuous fun z : ℝ × ℝ × ℝ × ℝ => facetFrame next v o z.1 a z.2 := by
  simp only [facetFrame_apply]
  fun_prop

/-- **The first piece is affine.** -/
theorem tubePoint_facet {s x y : ℝ} (hs : 0 ≤ s) (hsy : s ≤ y) (hx : 0 ≤ x) :
    tubePoint next v o ε a (s, ![x, y, 0]) = v a + facetFrame next v o ε a (s, ε * x, ε * y) := by
  have h0 : upperShare (s, ![x, y, 0]) 0 = 0 := by
    simp [upperShare, shareRest, max_eq_left (sub_nonpos.2 hsy), hx]
  have h1 : upperShare (s, ![x, y, 0]) 1 = s := by
    simp [upperShare, shareRest, max_eq_right hs, min_eq_right hsy]
  have h2 : upperShare (s, ![x, y, 0]) 2 = 0 := by
    simp [upperShare, shareRest, hs]
  simp only [tubePoint, prismPoint, Fin.sum_univ_three, h0, h1, h2, facetFrame_apply,
    Matrix.cons_val]
  module

/-- The frame of a positively oriented tube is injective. -/
theorem facetFrame_injective {π : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ}
    (hπ : ∀ i, π (o a i) = refTriangle i)
    (hdet : 0 < ⟪v (next a) - v a + ε • (o (next a) 1 - o a 1), cross (o a 0) (o a 1)⟫) :
    Function.Injective (facetFrame next v o ε a) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h := congrArg (fun z => ⟪z, cross (o a 0) (o a 1)⟫) hc
  simp only [facetFrame_apply, inner_add_left, real_inner_smul_left, inner_cross_left,
    inner_cross_right, mul_zero, add_zero, inner_zero_left] at h
  have h1 : c.1 = 0 := (mul_eq_zero.1 (by simpa [inner_add_left, real_inner_smul_left] using h)
    ).resolve_right (by
      have := hdet.ne'
      simpa [inner_add_left, real_inner_smul_left] using this)
  have h2 := congrArg π hc
  simp [facetFrame_apply, h1, hπ, refTriangle] at h2
  exact Prod.ext h1 (Prod.ext (by linarith [h2.1, h2.2] : c.2.1 = 0) h2.2)

/-- Over its own edge, a point of the ray out of the facet has weights near the middle. -/
theorem ray_weights {π : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ} {b : ι}
    (hπ : π (v (next b) - v b) = 0) (hπo : ∀ i, π (o b i) = refTriangle i)
    (hπo' : ∀ i, ‖π (o (next b) i) - refTriangle i‖ ≤ 1 / 500) (hε : 0 < ε)
    {c' : ℝ × ℝ × ℝ} (hc1 : |c'.1| * ε < 1)
    (hc₂ : c'.2.1 ∈ Ioo (1 / 4 : ℝ) 1) (hc₃ : c'.2.2 ∈ Ioo (1 / 4 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam)
    (hbp : tubePoint next v o ε b p =
      facetPoint next v o ε b + t • facetFrame next v o ε b c') :
    t ≤ ε / 50 ∧ 46 / 100 ≤ p.2 1 ∧ 0 < p.2 0 ∧ p.2 2 = 0 := by
  obtain ⟨hc2, hc2'⟩ := hc₂
  obtain ⟨hc3, hc3'⟩ := hc₃
  set D := facetFrame next v o ε b c' with hD
  set δ := π (o (next b) 1) - refTriangle 1 with hδdef
  have hδ : |δ.1| ≤ 1 / 500 ∧ |δ.2| ≤ 1 / 500 :=
    ⟨(norm_fst_le _).trans (hπo' 1), (norm_snd_le _).trans (hπo' 1)⟩
  -- on the edge itself: seen across and along the edge
  obtain ⟨⟨hs0, hs1⟩, hw, hwsum, i, hi⟩ := hp
  obtain ⟨hu0, hu0'⟩ := upperShare_mem (a := 0) (⟨⟨hs0, hs1⟩, hw, hwsum, i, hi⟩ : p ∈ PrismParam)
  obtain ⟨hu1, hu1'⟩ := upperShare_mem (a := 1) (⟨⟨hs0, hs1⟩, hw, hwsum, i, hi⟩ : p ∈ PrismParam)
  obtain ⟨hu2, hu2'⟩ := upperShare_mem (a := 2) (⟨⟨hs0, hs1⟩, hw, hwsum, i, hi⟩ : p ∈ PrismParam)
  set u := upperShare p
  have hx : tubePoint next v o ε b p = facetPoint next v o ε b + t • D := hbp
  have hπD : π D = c'.1 • (ε • δ) + (c'.2.1 • refTriangle 0 + c'.2.2 • refTriangle 1) := by
    simp [hD, facetFrame_apply, hπ, hπo 0, hπo 1, hδdef]
  have hπy : π (facetPoint next v o ε b) = π (v b) + ((1 / 4 : ℝ) • (ε • δ) +
      ((ε / 2) • refTriangle 0 + (ε / 2) • refTriangle 1)) := by
    simp [facetPoint, facetFrame_apply, hπ, hπo 0, hπo 1, hδdef]
  have hπx := congrArg π hx
  rw [map_add, map_smul, hπD, hπy, tubePoint, prismPoint, map_add, map_add, map_smul, hπ,
    smul_zero, add_zero, add_assoc, add_left_cancel_iff, Fin.sum_univ_three, map_add, map_add]
    at hπx
  simp only [map_add, map_smul, hπo 0, hπo 1, hπo 2] at hπx
  have hrw : ∀ j, π (o (next b) j) = refTriangle j + (π (o (next b) j) - refTriangle j) :=
    fun j => (add_sub_cancel _ _).symm
  rw [hrw 0, hrw 1, hrw 2, Prod.ext_iff] at hπx
  obtain ⟨h0, h0'⟩ : |(π (o (next b) 0) - refTriangle 0).1| ≤ 1 / 500 ∧
      |(π (o (next b) 0) - refTriangle 0).2| ≤ 1 / 500 :=
    ⟨(norm_fst_le _).trans (hπo' 0), (norm_snd_le _).trans (hπo' 0)⟩
  obtain ⟨h2, h2'⟩ : |(π (o (next b) 2) - refTriangle 2).1| ≤ 1 / 500 ∧
      |(π (o (next b) 2) - refTriangle 2).2| ≤ 1 / 500 :=
    ⟨(norm_fst_le _).trans (hπo' 2), (norm_snd_le _).trans (hπo' 2)⟩
  obtain ⟨h1, h1'⟩ := hδ
  rw [← hδdef] at hπx
  set δ₀ := π (o (next b) 0) - refTriangle 0
  set δ₂ := π (o (next b) 2) - refTriangle 2
  simp [refTriangle] at hπx
  simp only [show upperShare p = u from rfl] at hπx
  obtain ⟨hX, hY⟩ := hπx
  set τ := t / ε with hτ
  have hτ0 : 0 < τ := div_pos ht hε
  have htτ : t = ε * τ := by rw [hτ]; field_simp
  rw [htτ] at hX hY
  have hX' : p.2 0 - p.2 1 - p.2 2 + (u 0 * δ₀.1 + u 1 * δ.1 + u 2 * δ₂.1) - δ.1 / 4 =
      τ * (c'.1 * ε * δ.1 + c'.2.1 - c'.2.2) := by
    apply mul_left_cancel₀ hε.ne'
    linear_combination hX
  have hY' : p.2 1 - p.2 2 + (u 0 * δ₀.2 + u 1 * δ.2 + u 2 * δ₂.2) - 1 / 2 - δ.2 / 4 =
      τ * (c'.1 * ε * δ.2 + c'.2.2) := by
    apply mul_left_cancel₀ hε.ne'
    linear_combination hY
  have husum : u 0 + u 1 + u 2 ≤ 1 := by linarith
  have herr : ∀ x y z : ℝ, |x| ≤ 1 / 500 → |y| ≤ 1 / 500 → |z| ≤ 1 / 500 →
      |u 0 * x + u 1 * y + u 2 * z - y / 4| ≤ 3 / 1000 := fun x y z hx hy hz => by
    rw [abs_le] at hx hy hz ⊢
    have a1 := mul_le_mul_of_nonneg_left hx.1 hu0
    have a2 := mul_le_mul_of_nonneg_left hx.2 hu0
    have a3 := mul_le_mul_of_nonneg_left hy.1 hu1
    have a4 := mul_le_mul_of_nonneg_left hy.2 hu1
    have a5 := mul_le_mul_of_nonneg_left hz.1 hu2
    have a6 := mul_le_mul_of_nonneg_left hz.2 hu2
    constructor <;> linarith
  have eX := abs_le.1 (herr δ₀.1 δ.1 δ₂.1 h0 h1 h2)
  have eY := abs_le.1 (herr δ₀.2 δ.2 δ₂.2 h0' h1' h2')
  have hcδ : ∀ x : ℝ, |x| ≤ 1 / 500 → |c'.1 * ε * x| ≤ 1 / 500 := fun x hx => by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg x) hc1.le) hx
  have g1 := abs_le.1 (hcδ δ.1 h1)
  have g2 := abs_le.1 (hcδ δ.2 h1')
  set P := c'.1 * ε * δ.1 + c'.2.1 - c'.2.2
  set Q := c'.1 * ε * δ.2 + c'.2.2
  have hPQ : 49 / 100 ≤ P + 2 * Q := by simp only [P, Q]; linarith
  have hP : |P| ≤ 76 / 100 := abs_le.2 ⟨by simp only [P]; linarith, by simp only [P]; linarith⟩
  have hQ : |Q| ≤ 101 / 100 := abs_le.2 ⟨by simp only [Q]; linarith, by simp only [Q]; linarith⟩
  have hw2 := hw 2
  have hsum' : τ * P + 2 * (τ * Q) ≤ 9 / 1000 - 4 * p.2 2 := by linarith
  have hlow := mul_le_mul_of_nonneg_left hPQ hτ0.le
  rw [mul_add, mul_left_comm] at hlow
  have hτle : τ ≤ 1 / 50 := by linarith
  have hw2' : p.2 2 ≤ 3 / 1000 := by linarith
  have hτP : |τ * P| ≤ 2 / 100 := by
    rw [abs_mul, abs_of_pos hτ0]
    exact (mul_le_mul hτle hP (abs_nonneg P) (by norm_num)).trans (by norm_num)
  have hτQ : |τ * Q| ≤ 3 / 100 := by
    rw [abs_mul, abs_of_pos hτ0]
    exact (mul_le_mul hτle hQ (abs_nonneg Q) (by norm_num)).trans (by norm_num)
  rw [abs_le] at hτP hτQ
  have hw1 : 46 / 100 ≤ p.2 1 := by linarith [hτQ.1]
  have hw0 : 0 < p.2 0 := by linarith [hτP.1, hτQ.1]
  have hw20 : p.2 2 = 0 := by
    fin_cases i
    · exact absurd hi hw0.ne'
    · exact absurd hi (by simp only [Fin.mk_one]; linarith)
    · exact hi
  refine ⟨?_, hw1, hw0, hw20⟩
  have := mul_le_mul_of_nonneg_left hτle hε.le
  linarith

/-- Over its own edge, a point of the ray out of the facet is low. -/
theorem ray_height {α : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {b : ι}
    (hα : α (v (next b) - v b) = 1) (hε : 0 < ε)
    (hA1 : ε * (|α (o b 0)| + |α (o b 1)| + |α (o b 2)| + |α (o (next b) 0)| +
      |α (o (next b) 1)| + |α (o (next b) 2)|) < 1 / 100)
    {D : EuclideanSpace ℝ (Fin 3)} (hαD : ε * |α D| < 1) {t : ℝ} (ht : 0 < t) (htε : t ≤ ε / 50)
    {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam)
    (hx : tubePoint next v o ε b p = facetPoint next v o ε b + t • D) : p.1 ≤ 46 / 100 := by
  obtain ⟨hu0, hu0'⟩ := upperShare_mem (a := 0) hp
  obtain ⟨hu1, hu1'⟩ := upperShare_mem (a := 1) hp
  obtain ⟨hu2, hu2'⟩ := upperShare_mem (a := 2) hp
  obtain ⟨-, hw, hwsum, -⟩ := hp
  have := hw 0
  have := hw 1
  have := hw 2
  set u := upperShare p
  have hαx := congrArg α hx
  rw [map_add, map_smul, tubePoint, prismPoint, facetPoint, facetFrame_apply,
    Fin.sum_univ_three] at hαx
  simp [hα] at hαx
  simp only [show upperShare p = u from rfl] at hαx
  have hb : ∀ y z : ℝ, 0 ≤ y → y ≤ 1 → -|z| ≤ y * z ∧ y * z ≤ |z| := fun y z hy hy' =>
    abs_le.1 (by rw [abs_mul, abs_of_nonneg hy]; exact mul_le_of_le_one_left (abs_nonneg z) hy')
  have b1 := hb _ (α (o b 0)) (sub_nonneg.2 hu0') (by linarith [hw 1])
  have b2 := hb _ (α (o b 1)) (sub_nonneg.2 hu1') (by linarith)
  have b3 := hb _ (α (o b 2)) (sub_nonneg.2 hu2') (by linarith)
  have b4 := hb _ (α (o (next b) 0)) hu0 (by linarith)
  have b5 := hb _ (α (o (next b) 1)) hu1 (by linarith)
  have b6 := hb _ (α (o (next b) 2)) hu2 (by linarith)
  have b7 := hb (1 / 4) (α (o (next b) 1) - α (o b 1)) (by norm_num) (by norm_num)
  have b8 := hb (1 / 2) (α (o b 0)) (by norm_num) (by norm_num)
  have b9 := hb (1 / 2) (α (o b 1)) (by norm_num) (by norm_num)
  have b10 := abs_sub (α (o (next b) 1)) (α (o b 1))
  have hD' : t * α D ≤ 1 / 50 := by
    have h₁ : t * α D ≤ t * |α D| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
    have h₂ : t * |α D| ≤ ε / 50 * |α D| := mul_le_mul_of_nonneg_right htε (abs_nonneg _)
    linarith
  linarith [mul_le_mul_of_nonneg_left b1.1 hε.le, mul_le_mul_of_nonneg_left b2.1 hε.le,
    mul_le_mul_of_nonneg_left b3.1 hε.le, mul_le_mul_of_nonneg_left b4.1 hε.le,
    mul_le_mul_of_nonneg_left b5.1 hε.le, mul_le_mul_of_nonneg_left b6.1 hε.le,
    mul_le_mul_of_nonneg_left b7.2 hε.le, mul_le_mul_of_nonneg_left b8.2 hε.le,
    mul_le_mul_of_nonneg_left b9.2 hε.le, mul_le_mul_of_nonneg_left b10 hε.le,
    mul_nonneg hε.le (abs_nonneg (α (o b 0))), mul_nonneg hε.le (abs_nonneg (α (o b 1))),
    mul_nonneg hε.le (abs_nonneg (α (o b 2))), mul_nonneg hε.le (abs_nonneg (α (o (next b) 0))),
    mul_nonneg hε.le (abs_nonneg (α (o (next b) 1))),
    mul_nonneg hε.le (abs_nonneg (α (o (next b) 2)))]

/-- **Over its own edge the ray out of the facet does not return.** -/
theorem ray_notMem_self {α : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {π : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ} {b : ι} (hα : α (v (next b) - v b) = 1)
    (hπ : π (v (next b) - v b) = 0) (hπo : ∀ i, π (o b i) = refTriangle i)
    (hπo' : ∀ i, ‖π (o (next b) i) - refTriangle i‖ ≤ 1 / 500) (hε : 0 < ε)
    (hinjε : Function.Injective (facetFrame next v o ε b))
    (hA1 : ε * (|α (o b 0)| + |α (o b 1)| + |α (o b 2)| + |α (o (next b) 0)| +
      |α (o (next b) 1)| + |α (o (next b) 2)|) < 1 / 100)
    {c' : ℝ × ℝ × ℝ} (hc1 : |c'.1| * ε < 1)
    (hαD : ε * |α (facetFrame next v o ε b c')| < 1)
    (hc₂ : c'.2.1 ∈ Ioo (1 / 4 : ℝ) 1) (hc₃ : c'.2.2 ∈ Ioo (1 / 4 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam)
    (hx : tubePoint next v o ε b p =
      facetPoint next v o ε b + t • facetFrame next v o ε b c') : False := by
  obtain ⟨htε, hw1, hw0, hw20⟩ := ray_weights hπ hπo hπo' hε hc1 hc₂ hc₃ ht hp hx
  have hs : p.1 ≤ p.2 1 := (ray_height hα hε hA1 hαD ht htε hp hx).trans hw1
  obtain ⟨⟨hs0, -⟩, hw, hwsum, -⟩ := hp
  have hp' : p = (p.1, ![p.2 0, p.2 1, 0]) := Prod.ext rfl (funext fun j => by
    fin_cases j <;> simp [hw20])
  rw [hp', tubePoint_facet hs0 hs hw0.le, facetPoint, add_assoc, add_left_cancel_iff,
    ← map_smul, ← map_add] at hx
  have := hinjε hx
  simp [Prod.ext_iff] at this
  obtain ⟨-, e0, e1⟩ := this
  have : ε * (p.2 0 + p.2 1) ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  nlinarith [mul_pos ht (show 0 < c'.2.1 + c'.2.2 by linarith [hc₂.1, hc₃.1])]

variable [Finite ι]

/-- **Rays out of the facet.**  If the ray from the edge in a direction out of the facet misses the
other edges, then for thin tubes the rays from the middle of the facet in all nearby directions
never return to the tube. -/
theorem eventually_ray_notMem {n : ι → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    (hfr : IsTubeFrame next v n o)
    (hpos : 0 < ⟪v (next a) - v a, cross (o a 0) (o a 1)⟫) {c : ℝ × ℝ × ℝ}
    (hc₂ : c.2.1 ∈ Ioo (1 / 4 : ℝ) 1) (hc₃ : c.2.2 ∈ Ioo (1 / 4 : ℝ) 1)
    (hmiss : ∀ b ≠ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
      edgePoint next v a (1 / 4) + t • facetFrame next v o 0 a c ≠ edgePoint next v b s) :
    ∃ ρ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Function.Injective (facetFrame next v o ε a) ∧
      ∀ c', ‖c' - c‖ ≤ ρ → ∀ t : ℝ, 0 < t →
        facetPoint next v o ε a + t • facetFrame next v o ε a c' ∉ tubeSet next v o ε := by
  obtain ⟨α, π, hα, hπ, hπo⟩ := hfr.across a
  set δ := π (o (next a) 1) - refTriangle 1 with hδdef
  have hδ : |δ.1| ≤ 1 / 500 ∧ |δ.2| ≤ 1 / 500 :=
    ⟨(norm_fst_le _).trans (hπo 1).2, (norm_snd_le _).trans (hπo 1).2⟩
  have hinj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Function.Injective (facetFrame next v o ε a) := by
    have hcont : Continuous fun ε : ℝ =>
        ⟪v (next a) - v a + ε • (o (next a) 1 - o a 1), cross (o a 0) (o a 1)⟫ := by fun_prop
    filter_upwards [nhdsWithin_le_nhds ((hcont.tendsto 0).eventually_const_lt
      (show (0 : ℝ) < ⟪v (next a) - v a + (0 : ℝ) • (o (next a) 1 - o a 1),
        cross (o a 0) (o a 1)⟫ by simpa using hpos))] with ε hε
    exact facetFrame_injective (fun i => (hπo i).1) hε
  -- far from the start no edge is near the ray
  have hne : facetFrame next v o 0 a c ≠ 0 := fun h => by
    have h2 := congrArg π h
    simp [facetFrame_apply, hπ, (hπo 0).1, (hπo 1).1, refTriangle] at h2
    linarith [h2.2, hc₃.1]
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ b, ∀ p ∈ PrismParam,
      ‖tubePoint next v o ε b p‖ < K ∧ ‖facetPoint next v o ε a‖ < K := by
    have : Fintype ι := Fintype.ofFinite ι
    refine ⟨(∑ b, ((‖v b‖ + ‖v (next b)‖) + (∑ i, (‖o b i‖ + ‖o (next b) i‖)))) + 1 +
      (‖v a‖ + ‖v (next a)‖ + ∑ i, (‖o a i‖ + ‖o (next a) i‖)), ?_⟩
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with ε hε b p hp
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hε
    have hall : ∀ b, ∀ p ∈ PrismParam, ‖tubePoint next v o ε b p‖ ≤
        ‖v b‖ + ‖v (next b)‖ + ∑ i, (‖o b i‖ + ‖o (next b) i‖) := fun b p hp => by
      have h1 := norm_tubePoint_sub_le next v o ε b hp
      have h2 : |ε| * ∑ i, (‖o b i‖ + ‖o (next b) i‖) ≤ ∑ i, (‖o b i‖ + ‖o (next b) i‖) :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg
          _)) hε.le
      have h3 : ‖edgePoint next v b p.1‖ ≤ ‖v b‖ + ‖v (next b)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_eq_abs] <;>
          exact mul_le_of_le_one_left (norm_nonneg _)
            (abs_le.2 ⟨by linarith [hp.1.1, hp.1.2], by linarith [hp.1.1, hp.1.2]⟩)
      linarith [norm_le_norm_add_norm_sub' (tubePoint next v o ε b p)
        (edgePoint next v b p.1)]
    have hsum := Finset.single_le_sum (f := fun b => (‖v b‖ + ‖v (next b)‖) +
      ∑ i, (‖o b i‖ + ‖o (next b) i‖)) (fun b _ => add_nonneg (add_nonneg (norm_nonneg _)
        (norm_nonneg _))
        (Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (Finset.mem_univ b)
    have hpa : ((1 / 4 : ℝ), ![(1 / 2 : ℝ), 1 / 2, 0]) ∈ PrismParam :=
      ⟨⟨by norm_num, by norm_num⟩, fun i => by fin_cases i <;> norm_num,
        by simp only [Matrix.cons_val]; norm_num, 2, rfl⟩
    have hfp : facetPoint next v o ε a = tubePoint next v o ε a (1 / 4, ![1 / 2, 1 / 2, 0]) := by
      rw [tubePoint_facet (by norm_num) (by norm_num) (by norm_num), facetPoint, mul_one_div]
    have ha := hall a _ hpa
    rw [← hfp] at ha
    have := hall b p hp
    have hnonneg : 0 ≤ ‖v a‖ + ‖v (next a)‖ + ∑ i, (‖o a i‖ + ‖o (next a) i‖) :=
      add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hnn : (0 : ℝ) ≤ ∑ b, ((‖v b‖ + ‖v (next b)‖) + ∑ i, (‖o b i‖ + ‖o (next b) i‖)) :=
      Finset.sum_nonneg fun b _ => add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    constructor <;> linarith
  set ℓ := ‖facetFrame next v o 0 a c‖ / 2
  have hℓ : 0 < ℓ := by positivity
  have hlong : ∀ᶠ z in 𝓝 ((0 : ℝ), c), ℓ < ‖facetFrame next v o z.1 a z.2‖ :=
    ((continuous_facetFrame next v o a).norm.tendsto _).eventually_const_lt
      (half_lt_self (norm_pos_iff.2 hne))
  have hother : ∀ b, ∀ᶠ z in 𝓝 ((0 : ℝ), c), b ≠ a → ∀ k ∈ Icc 0 (2 * K / ℓ) ×ˢ PrismParam,
      facetPoint next v o z.1 a + k.1 • facetFrame next v o z.1 a z.2 ≠
        tubePoint next v o z.1 b k.2 := fun b => by
    by_cases hb : b = a
    · exact Eventually.of_forall fun _ h => absurd hb h
    refine (IsCompact.eventually_forall_of_forall_eventually
      (isCompact_Icc.prod isCompact_prismParam) fun k hk => ?_).mono fun z hz _ => hz
    have hcont : Continuous fun u : (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × (Fin 3 → ℝ) =>
        facetPoint next v o u.1.1 a + u.2.1 • facetFrame next v o u.1.1 a u.1.2 -
          tubePoint next v o u.1.1 b u.2.2 := by
      have hr : ∀ i, Continuous fun p : ℝ × (Fin 3 → ℝ) => shareRest p i := fun i => by
        fin_cases i <;> simp [shareRest] <;> fun_prop
      simp only [facetPoint, facetFrame_apply, tubePoint, prismPoint, upperShare]
      fun_prop
    refine ((hcont.tendsto (((0 : ℝ), c), k)).eventually_ne (b₂ := 0) ?_).mono
      fun u hu he => hu (sub_eq_zero.2 he)
    rw [sub_ne_zero]
    have hp : facetPoint next v o 0 a = edgePoint next v a (1 / 4) := by
      simp [facetPoint, facetFrame_apply, edgePoint_eq_add]
    have ht : tubePoint next v o 0 b k.2 = edgePoint next v b k.2.1 := by
      simp [tubePoint, prismPoint, edgePoint_eq_add]
    exact hp ▸ ht ▸ hmiss b hb _ hk.2.1 _ hk.1.1
  -- the constants of the first piece
  set A := |α (o a 0)| + |α (o a 1)| + |α (o a 2)| + |α (o (next a) 0)| + |α (o (next a) 1)| +
    |α (o (next a) 2)| with hA
  have hA0 : 0 ≤ A := by positivity
  have hsmall : ∀ᶠ z in 𝓝 ((0 : ℝ), c), |z.1| * A < 1 / 100 ∧ |z.2.1| * |z.1| < 1 ∧
      |z.1| * |α (facetFrame next v o z.1 a z.2)| < 1 ∧
      1 / 4 < z.2.2.1 ∧ z.2.2.1 < 1 ∧ 1 / 4 < z.2.2.2 ∧ z.2.2.2 < 1 := by
    have hc := continuous_facetFrame next v o a
    have hαc : Continuous α := α.continuous_of_finiteDimensional
    have e1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => |z.1| * A := by fun_prop
    have e2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => |z.2.1| * |z.1| := by fun_prop
    have e3 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => |z.1| * |α (facetFrame next v o z.1 a z.2)| :=
      (continuous_abs.comp continuous_fst).mul (continuous_abs.comp (hαc.comp hc))
    have e4 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1 := by fun_prop
    have e5 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 := by fun_prop
    filter_upwards [(e1.tendsto _).eventually_lt_const (show |(0 : ℝ)| * A < 1 / 100 by norm_num)
      |>.and ((e2.tendsto _).eventually_lt_const (show |c.1| * |(0 : ℝ)| < 1 by simp)),
      (e3.tendsto _).eventually_lt_const (show |(0 : ℝ)| * _ < 1 by simp),
      ((e4.tendsto _).eventually_const_lt hc₂.1).and ((e4.tendsto _).eventually_lt_const hc₂.2),
      ((e5.tendsto _).eventually_const_lt hc₃.1).and ((e5.tendsto _).eventually_lt_const hc₃.2)]
      with z h1 h3 h4 h5
    exact ⟨h1.1, h1.2, h3, h4.1, h4.2, h5.1, h5.2⟩
  have hall := (((eventually_all.2 hother).and hlong).and hsmall).and
    ((continuous_fst.tendsto ((0 : ℝ), c)).eventually hK)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hinj, Ioo_mem_nhdsGT hr] with ε hinjε hε
  refine ⟨hinjε, fun c' hc' t ht hmem => ?_⟩
  obtain ⟨⟨⟨hoth, hlg⟩, hA1, hc1, hαD, hc2, hc2', hc3, hc3'⟩, hKε⟩ :=
    hball (y := (ε, c')) (by
      rw [dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, max_lt_iff, sub_zero, Real.norm_eq_abs,
        abs_of_pos hε.1]
      exact ⟨hε.2, by linarith⟩)
  simp only at hoth hlg hA1 hc1 hαD hc2 hc2' hc3 hc3' hKε
  rw [abs_of_pos hε.1] at hA1 hc1 hαD
  set D := facetFrame next v o ε a c' with hD
  obtain ⟨b, p, hp, hbp⟩ := mem_iUnion.1 hmem
  -- the ray stays in bounds
  have htK : t ≤ 2 * K / ℓ := by
    obtain ⟨h1, h2⟩ := hKε b p hp
    rw [le_div_iff₀ hℓ]
    have := norm_le_norm_add_norm_sub' (facetPoint next v o ε a + t • D) (facetPoint next v o ε a)
    have hn : ‖t • D‖ ≤ ‖facetPoint next v o ε a + t • D‖ + ‖facetPoint next v o ε a‖ := by
      simpa using norm_sub_le (facetPoint next v o ε a + t • D) (facetPoint next v o ε a)
    rw [← hbp, norm_smul, Real.norm_of_nonneg ht.le] at hn
    nlinarith
  by_cases hba : b = a
  swap
  · exact hoth b hba (t, p) ⟨⟨ht.le, htK⟩, hp⟩ hbp.symm
  subst hba
  exact ray_notMem_self hα hπ (fun j => (hπo j).1) (fun j => (hπo j).2) hε.1 hinjε hA1 hc1 hαD
    ⟨hc2, hc2'⟩ ⟨hc3, hc3'⟩ ht hp hbp

end LowDimensionalTopology.Tower.Tube
