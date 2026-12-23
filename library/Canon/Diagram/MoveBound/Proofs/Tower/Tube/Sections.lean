/-
Sections of tubes at the vertices of polygons in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Model
import Canon.Lemmas.Knot.FramedTwist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Sections of tubes in space

A section across a direction is a plane crossed forwards by the direction with two vectors in it
that are seen along the direction as a unit vector `u` and its quarter turn about the direction.
The bisecting plane at a vertex of an embedded polygon is a section across both edges, and along a
straight edge the sections may turn at any rate.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.turn`: a vector turned about a direction, by `Knot.cross`.
* `LowDimensionalTopology.Tower.Tube.IsSection`: a section across a direction.
* `LowDimensionalTopology.Tower.Tube.sectionOffset`, `LowDimensionalTopology.Tower.Tube.sideView`.

## Main results

* `LowDimensionalTopology.Tower.Tube.exists_isSection`: a section across two directions.
* `LowDimensionalTopology.Tower.Tube.norm_sideView_sub_le`: slightly turned sections look nearly alike.
-/

open Set
open Knot (cross cross_eq_crossProduct)
open scoped Matrix RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {d b c u z : EuclideanSpace ℝ (Fin 3)} {n : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}

/-- The cross product is orthogonal to its first factor. -/
theorem inner_cross_left (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, cross x y⟫ = 0 := by
  rw [real_inner_comm, Knot.inner_cross_left]

/-- The cross product is orthogonal to its second factor. -/
theorem inner_cross_right (x y : EuclideanSpace ℝ (Fin 3)) : ⟪y, cross x y⟫ = 0 := by
  rw [real_inner_comm, Knot.inner_cross_right]

/-- The inner product of two cross products. -/
theorem inner_cross_cross (x y x' y' : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross x y, cross x' y'⟫ = ⟪x, x'⟫ * ⟪y, y'⟫ - ⟪x, y'⟫ * ⟪y, x'⟫ := by
  simp only [cross_eq_crossProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [cross_dot_cross, dotProduct_comm x'.ofLp, dotProduct_comm y'.ofLp, dotProduct_comm y'.ofLp,
    dotProduct_comm x'.ofLp]
  ring

/-- The cross product with a sum. -/
theorem cross_add (x y z : EuclideanSpace ℝ (Fin 3)) : cross x (y + z) = cross x y + cross x z := by
  simp [cross_eq_crossProduct, map_add]

/-- The cross product with a multiple. -/
theorem cross_smul (x y : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    cross x (r • y) = r • cross x y := by
  simp [cross_eq_crossProduct]

/-- A direction normalised is a unit vector. -/
theorem norm_inv_smul (hd : d ≠ 0) : ‖‖d‖⁻¹ • d‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]

/-- The quarter turn about a unit vector, done twice, is minus one across it. -/
theorem cross_cross (hd : ‖d‖ = 1) (hb : ⟪d, b⟫ = 0) : cross d (cross d b) = -b := by
  have h1 : d.ofLp ⬝ᵥ d.ofLp = 1 := by
    have := real_inner_self_eq_norm_sq d
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hd, one_pow] at this
  have h2 : d.ofLp ⬝ᵥ b.ofLp = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hb
  simp only [cross_eq_crossProduct]
  rw [cross_cross_eq_smul_sub_smul', h1, h2]
  simp

/-- An orthonormal pair and its cross product form a basis. -/
theorem eq_of_orthogonal (hd : ‖d‖ = 1) (hb : ‖b‖ = 1) (hdb : ⟪d, b⟫ = 0) (h1 : ⟪z, d⟫ = 0)
    (h2 : ⟪z, b⟫ = 0) (h3 : ⟪z, cross d b⟫ = 0) : z = 0 := by
  have he : ⟪cross d b, cross d b⟫ = 1 := by
    rw [inner_cross_cross, hdb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hd, hb]
    ring
  have hz : cross (cross d b) z = 0 := by
    have h1' : d.ofLp ⬝ᵥ z.ofLp = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h1
    have h2' : b.ofLp ⬝ᵥ z.ofLp = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h2
    simp only [cross_eq_crossProduct]
    rw [cross_cross_eq_smul_sub_smul, h1', h2']
    simp
  have h := inner_cross_cross (cross d b) z (cross d b) z
  rw [hz, inner_zero_left, he, one_mul, real_inner_comm z (cross d b), h3, zero_mul, sub_zero] at h
  exact inner_self_eq_zero.1 h.symm

/-- A unit vector across a direction, turned about it by an angle. -/
def turn (d b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos θ • b + Real.sin θ • cross d b

/-- Turning by nothing. -/
theorem turn_zero (d b : EuclideanSpace ℝ (Fin 3)) : turn d b 0 = b := by
  simp [turn]

/-- The quarter turn of a turned vector. -/
theorem cross_turn (hd : ‖d‖ = 1) (hb : ⟪d, b⟫ = 0) (θ : ℝ) :
    cross d (turn d b θ) = Real.cos θ • cross d b - Real.sin θ • b := by
  rw [turn, cross_add, cross_smul, cross_smul, cross_cross hd hb, smul_neg, sub_eq_add_neg]

/-- Turning twice. -/
theorem turn_turn (hd : ‖d‖ = 1) (hb : ⟪d, b⟫ = 0) (θ δ : ℝ) :
    turn d (turn d b θ) δ = turn d b (θ + δ) := by
  show Real.cos δ • turn d b θ + Real.sin δ • cross d (turn d b θ) = _
  rw [cross_turn hd hb, turn, turn, Real.cos_add, Real.sin_add]
  module

/-- A turned vector stays a unit vector across the direction. -/
theorem turn_orthonormal (hd : ‖d‖ = 1) (hb : ‖b‖ = 1) (hdb : ⟪d, b⟫ = 0) (θ : ℝ) :
    ‖turn d b θ‖ = 1 ∧ ⟪d, turn d b θ⟫ = 0 := by
  refine ⟨?_, by simp [turn, inner_add_right, real_inner_smul_right, hdb, inner_cross_left]⟩
  have h : ‖turn d b θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, turn]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [inner_cross_cross, real_inner_comm b (cross d b), inner_cross_right, hdb,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hd, hb]
    linear_combination Real.sin_sq_add_cos_sq θ
  exact (sq_eq_one_iff.1 h).resolve_right fun h => by linarith [norm_nonneg (turn d b θ)]

/-- A unit vector across the direction is a turn of any other. -/
theorem eq_turn_arg (hd : ‖d‖ = 1) (hb : ‖b‖ = 1) (hdb : ⟪d, b⟫ = 0) (hu : ‖u‖ = 1)
    (hdu : ⟪d, u⟫ = 0) : turn d b (Complex.arg ⟨⟪b, u⟫, ⟪cross d b, u⟫⟩) = u := by
  set X := ⟪b, u⟫ with hX
  set Y := ⟪cross d b, u⟫ with hY
  have he : ⟪cross d b, cross d b⟫ = 1 := by
    rw [inner_cross_cross, hdb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hd, hb]
    ring
  have hu' : u = X • b + Y • cross d b := by
    rw [← sub_eq_zero]
    refine eq_of_orthogonal hd hb hdb ?_ ?_ ?_ <;>
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    · rw [real_inner_comm d u, real_inner_comm d b, real_inner_comm d (cross d b), hdu, hdb,
        inner_cross_left]
      ring
    · rw [real_inner_comm b u, real_inner_comm b (cross d b), inner_cross_right,
        real_inner_self_eq_norm_sq, hb, hX]
      ring
    · rw [inner_cross_right, he, real_inner_comm (cross d b) u, hY]
      ring
  have hXY : X ^ 2 + Y ^ 2 = 1 := by
    have h : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    nth_rw 1 2 [hu'] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h
    rw [real_inner_comm b (cross d b), inner_cross_right, he, real_inner_self_eq_norm_sq, hb] at h
    linear_combination h
  have hn : ‖(⟨X, Y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hXY, Real.sqrt_one]
  rw [turn, Complex.sin_arg, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)),
    hn, div_one, div_one, ← hu']

/-- A section across the direction `d`: the plane is crossed forwards and seen along `d` the
vectors `b`, `c` are a unit vector and its quarter turn. -/
structure IsSection (d : EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (b c : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The direction crosses the plane forwards. -/
  pos : 0 < n d
  /-- The first vector is a unit vector. -/
  norm_eq : ‖b‖ = 1
  /-- It is across the direction. -/
  inner_eq : ⟪d, b⟫ = 0
  /-- It lies in the plane. -/
  map_fst : n b = 0
  /-- The second vector lies in the plane. -/
  map_snd : n c = 0
  /-- Seen along the direction it is the quarter turn of the first. -/
  snd_eq : ∃ l : ℝ, c = cross (‖d‖⁻¹ • d) b + l • d

/-- The normalised direction of a section. -/
theorem IsSection.norm_dir (h : IsSection d n b c) :
    ‖‖d‖⁻¹ • d‖ = 1 ∧ ⟪‖d‖⁻¹ • d, b⟫ = 0 := by
  have hd : d ≠ 0 := fun h0 => by simpa [h0] using h.pos
  exact ⟨norm_inv_smul hd, by rw [real_inner_smul_left, h.inner_eq, mul_zero]⟩

/-- The offsets of the triangle of a section. -/
def sectionOffset (b c : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  (refTriangle i).1 • b + (refTriangle i).2 • c

/-- The offsets lie in the plane of the section. -/
theorem IsSection.map_sectionOffset (h : IsSection d n b c) (i : Fin 3) :
    n (sectionOffset b c i) = 0 := by
  simp [sectionOffset, h.map_fst, h.map_snd]

/-- The sections across a straight stretch turned about it. -/
theorem isSection_turn (hd : d ≠ 0) (hb : ‖b‖ = 1) (hdb : ⟪d, b⟫ = 0) (θ : ℝ) :
    IsSection d (innerₛₗ ℝ d) (turn (‖d‖⁻¹ • d) b θ)
      (cross (‖d‖⁻¹ • d) (turn (‖d‖⁻¹ • d) b θ)) := by
  obtain ⟨h1, h2⟩ := turn_orthonormal (norm_inv_smul hd) hb
    (by rw [real_inner_smul_left, hdb, mul_zero]) θ
  rw [real_inner_smul_left, mul_eq_zero, inv_eq_zero, norm_eq_zero] at h2
  have h3 := inner_cross_left (‖d‖⁻¹ • d) (turn (‖d‖⁻¹ • d) b θ)
  rw [real_inner_smul_left, mul_eq_zero, inv_eq_zero, norm_eq_zero] at h3
  refine ⟨?_, h1, h2.resolve_left hd, h2.resolve_left hd, h3.resolve_left hd, 0, by simp⟩
  rw [innerₛₗ_apply_apply, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 hd) 2

/-- The coordinates across a direction with first axis `u`. -/
def sideView (d u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ :=
  (innerₛₗ ℝ u).prod (innerₛₗ ℝ (cross (‖d‖⁻¹ • d) u))

/-- The direction is seen as a point. -/
theorem sideView_self (hdu : ⟪d, u⟫ = 0) : sideView d u d = 0 := by
  have h := inner_cross_left (‖d‖⁻¹ • d) u
  rw [real_inner_smul_left, mul_eq_zero, inv_eq_zero, norm_eq_zero] at h
  refine Prod.ext (by simpa [sideView, real_inner_comm u d] using hdu) ?_
  rcases h with h | h
  · simp [sideView, h]
  · simpa [sideView, real_inner_comm d] using h

/-- **A turned section looks like the turned reference triangle.** -/
theorem IsSection.sideView_sectionOffset (h : IsSection d n b c) (hu : ‖u‖ = 1)
    (hdu : ⟪d, u⟫ = 0) {δ : ℝ} (hb : b = turn (‖d‖⁻¹ • d) u δ) (i : Fin 3) :
    sideView d u (sectionOffset b c i) =
      ((refTriangle i).1 * Real.cos δ - (refTriangle i).2 * Real.sin δ,
        (refTriangle i).1 * Real.sin δ + (refTriangle i).2 * Real.cos δ) := by
  obtain ⟨l, hc⟩ := h.snd_eq
  obtain ⟨hn, -⟩ := h.norm_dir
  set e := ‖d‖⁻¹ • d
  have heu : ⟪e, u⟫ = 0 := by simp [e, real_inner_smul_left, hdu]
  have hee : ⟪cross e u, cross e u⟫ = 1 := by
    rw [inner_cross_cross, heu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hu]
    ring
  have hv : ∀ x y : ℝ, sideView d u (x • u + y • cross e u) = (x, y) := fun x y => by
    simp only [sideView, LinearMap.prod_apply, Function.prod, innerₛₗ_apply_apply, inner_add_right,
      real_inner_smul_right]
    rw [real_inner_comm u (cross e u), inner_cross_right, hee, real_inner_self_eq_norm_sq, hu]
    simp
  have hbv : sideView d u b = (Real.cos δ, Real.sin δ) := by rw [hb, turn, hv]
  have hcv : sideView d u c = (-Real.sin δ, Real.cos δ) := by
    rw [hc, map_add, map_smul, sideView_self hdu, smul_zero, add_zero, hb, cross_turn hn heu,
      sub_eq_add_neg, ← neg_smul, add_comm, hv]
  rw [sectionOffset, map_add, map_smul, map_smul, hbv, hcv]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  exact Prod.ext (by ring) (by ring)

/-- The reference triangle turned by a small angle is near itself. -/
theorem norm_turn_refTriangle_sub_le (δ : ℝ) (hδ : |δ| ≤ 1 / 1000) (i : Fin 3) :
    ‖((refTriangle i).1 * Real.cos δ - (refTriangle i).2 * Real.sin δ,
      (refTriangle i).1 * Real.sin δ + (refTriangle i).2 * Real.cos δ) - refTriangle i‖ ≤
        1 / 500 := by
  have hs := abs_le.1 ((Real.abs_sin_le_abs (x := δ)).trans hδ)
  have hc1 := Real.cos_le_one δ
  have hc2 : 1 - 1 / 1000 ≤ Real.cos δ := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ)
    have := abs_le.1 hδ
    nlinarith
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  fin_cases i <;> simp [refTriangle] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **Slightly turned sections look nearly alike.** -/
theorem IsSection.norm_sideView_sub_le (h : IsSection d n b c) (hu : ‖u‖ = 1) (hdu : ⟪d, u⟫ = 0)
    {δ : ℝ} (hb : b = turn (‖d‖⁻¹ • d) u δ) (hδ : |δ| ≤ 1 / 1000) (i : Fin 3) :
    ‖sideView d u (sectionOffset b c i) - refTriangle i‖ ≤ 1 / 500 := by
  rw [h.sideView_sectionOffset hu hdu hb]
  exact norm_turn_refTriangle_sub_le δ hδ i

/-- **The bisecting plane is a section across both directions.** -/
theorem exists_isSection {d₁ d₂ : EuclideanSpace ℝ (Fin 3)} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (hop : ‖d₂‖ • d₁ + ‖d₁‖ • d₂ ≠ 0) : ∃ n b c, IsSection d₁ n b c ∧ IsSection d₂ n b c := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (innerₛₗ ℝ d₁).prod (innerₛₗ ℝ d₂)) (by simp))
  simp only [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, innerₛₗ_apply_apply,
    Prod.mk_eq_zero] at hz
  set e₁ := ‖d₁‖⁻¹ • d₁ with he₁
  set e₂ := ‖d₂‖⁻¹ • d₂ with he₂
  set b := ‖z‖⁻¹ • z with hb
  have hbn : ‖b‖ = 1 := norm_inv_smul hz0
  have hb₁ : ⟪d₁, b⟫ = 0 := by rw [hb, real_inner_smul_right, hz.1, mul_zero]
  have hb₂ : ⟪d₂, b⟫ = 0 := by rw [hb, real_inner_smul_right, hz.2, mul_zero]
  have n₁ : ‖e₁‖ = 1 := norm_inv_smul h₁
  have n₂ : ‖e₂‖ = 1 := norm_inv_smul h₂
  have o₁ : ⟪e₁, b⟫ = 0 := by rw [he₁, real_inner_smul_left, hb₁, mul_zero]
  have o₂ : ⟪e₂, b⟫ = 0 := by rw [he₂, real_inner_smul_left, hb₂, mul_zero]
  have hpos : 0 < 1 + ⟪e₁, e₂⟫ := by
    have hne : e₁ + e₂ ≠ 0 := fun h0 => hop <| by
      have := congrArg (fun x => (‖d₁‖ * ‖d₂‖) • x) h0
      simp only [smul_zero, smul_add, he₁, he₂, smul_smul] at this
      rwa [mul_comm ‖d₁‖, mul_inv_cancel_right₀ (norm_ne_zero_iff.2 h₁), mul_comm ‖d₂‖ ‖d₁‖,
        mul_inv_cancel_right₀ (norm_ne_zero_iff.2 h₂)] at this
    have h := norm_add_sq_real e₁ e₂
    rw [n₁, n₂] at h
    nlinarith [pow_pos (norm_pos_iff.2 hne) 2]
  set n := innerₛₗ ℝ (e₁ + e₂) with hn
  have hnb : n b = 0 := by simp [hn, o₁, o₂]
  set c := (1 + ⟪e₁, e₂⟫)⁻¹ • cross (e₁ + e₂) b with hc
  have hnc : n c = 0 := by
    rw [hn, hc, map_smul, innerₛₗ_apply_apply, inner_cross_left, smul_zero]
  have key : ∀ d e e' : EuclideanSpace ℝ (Fin 3), d ≠ 0 → e = ‖d‖⁻¹ • d → ⟪e, b⟫ = 0 →
      ⟪d, b⟫ = 0 → e + e' = e₁ + e₂ → ⟪e, e'⟫ = ⟪e₁, e₂⟫ →
      IsSection d n b c := fun d e e' hd he oe hdb hsum hinner => by
    have ne : ‖e‖ = 1 := by rw [he]; exact norm_inv_smul hd
    refine ⟨?_, hbn, hdb, hnb, hnc, ⟪e, c⟫ * ‖d‖⁻¹, ?_⟩
    · have hde : d = ‖d‖ • e := by rw [he, smul_inv_smul₀ (norm_ne_zero_iff.2 hd)]
      rw [hn, hde, map_smul, innerₛₗ_apply_apply, ← hsum, inner_add_left,
        real_inner_self_eq_norm_sq, ne, real_inner_comm e e', hinner, one_pow, smul_eq_mul]
      exact mul_pos (norm_pos_iff.2 hd) hpos
    · rw [mul_smul, ← he, ← sub_eq_zero]
      refine eq_of_orthogonal ne hbn oe ?_ ?_ ?_ <;>
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      · rw [real_inner_comm e c, real_inner_self_eq_norm_sq, ne, real_inner_comm e (cross e b),
          inner_cross_left]
        ring
      · rw [hc, real_inner_smul_left, real_inner_comm b (cross (e₁ + e₂) b), inner_cross_right,
          real_inner_comm b (cross e b), inner_cross_right, oe]
        ring
      · rw [hc, real_inner_smul_left, inner_cross_cross, inner_cross_cross, inner_cross_left,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hbn, ne, ← hsum,
          inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, ne, oe,
          real_inner_comm e e', hinner, real_inner_comm e b, oe]
        field_simp [hpos.ne']
        ring
  exact ⟨n, b, c, key d₁ e₁ e₂ h₁ rfl o₁ hb₁ rfl rfl,
    key d₂ e₂ e₁ h₂ rfl o₂ hb₂ (add_comm _ _) (real_inner_comm _ _)⟩

end LowDimensionalTopology.Tower.Tube
