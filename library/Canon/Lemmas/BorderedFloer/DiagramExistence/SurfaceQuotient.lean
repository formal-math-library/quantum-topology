/-
The quotient map onto the surface of a pointed matched circle.
-/
import Canon.BorderedFloer.BorderedManifold
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

/-!
# The quotient of the polygon

Two points of the polygon have one image in the surface of a pointed matched circle exactly when
they are equal or glued, and the quotient map is closed.

## Main results

* `BorderedFloer.PointedMatchedCircle.sidePoint_eq_iff`: equal points of two sides.
* `BorderedFloer.PointedMatchedCircle.Surface.mk_eq_mk_iff`: the fibres of the quotient map.
* `BorderedFloer.PointedMatchedCircle.Surface.isClosedMap_mk`: it is closed.
-/

noncomputable section

open scoped Real
open Set Complex

namespace BorderedFloer.PointedMatchedCircle

variable {n : ℕ}

theorem norm_sidePoint_eq (p : Fin n) (u : ℝ) : ‖sidePoint p u‖ = 1 := by
  rw [sidePoint, norm_exp_ofReal_mul_I]

/-- Two points of sides agree exactly when their turns differ by a whole number of turns. -/
theorem sidePoint_eq_sidePoint_iff (p q : Fin n) (u v : ℝ) :
    sidePoint p u = sidePoint q v ↔ ∃ m : ℤ, (p : ℝ) + u = (q : ℝ) + v + m * n := by
  have hn : (n : ℝ) ≠ 0 := by
    have := p.2
    exact_mod_cast show n ≠ 0 by omega
  have hc : ∀ (a b : ℝ) (m : ℤ), ((a : ℂ) * I = (b : ℂ) * I + m * (2 * π * I)) ↔
      a = b + m * (2 * π) := fun a b m => by
    rw [show ((b : ℂ) * I + m * (2 * π * I)) = ((b + m * (2 * π) : ℝ) : ℂ) * I by push_cast; ring]
    rw [mul_left_inj' I_ne_zero, ofReal_inj]
  simp only [sidePoint, exp_eq_exp_iff_exists_int, hc]
  refine exists_congr fun m => ?_
  field_simp

/-- Proportions less than one apart give one point only on one side and at one proportion. -/
theorem sidePoint_eq_iff {p q : Fin n} {u v : ℝ} (h : |u - v| < 1) :
    sidePoint p u = sidePoint q v ↔ p = q ∧ u = v := by
  refine ⟨fun he => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨m, hm⟩ := (sidePoint_eq_sidePoint_iff p q u v).1 he
  have hd : ((q : ℕ) + m * n - (p : ℕ) : ℤ) = u - v := by push_cast; linarith
  have hz : ((q : ℕ) : ℤ) + m * n - (p : ℕ) = 0 := by
    rw [← hd] at h
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  refine ⟨?_, by rw [hz, Int.cast_zero] at hd; linarith⟩
  have hp := p.2
  have hq := q.2
  rcases lt_trichotomy m 0 with hm' | rfl | hm'
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith

/-- The side after the side `p` starts where `p` ends. -/
theorem sidePoint_finRotate (p : Fin n) (u : ℝ) :
    sidePoint (finRotate n p) u = sidePoint p (u + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.2; omega⟩
  rw [sidePoint_eq_sidePoint_iff, coe_finRotate]
  split_ifs with h
  · refine ⟨-1, ?_⟩
    simp [h]
    ring
  · refine ⟨0, ?_⟩
    push_cast
    ring

/-- The vertices are the ends of the sides. -/
theorem sidePoint_pow_eq_one_iff (p : Fin n) (u : ℝ) :
    sidePoint p u ^ n = 1 ↔ ∃ m : ℤ, u = m := by
  have hn : (n : ℝ) ≠ 0 := by
    have := p.2
    exact_mod_cast show n ≠ 0 by omega
  rw [sidePoint, ← exp_nat_mul, exp_eq_one_iff]
  have hc : ∀ m : ℤ, ((n : ℂ) * (((2 * π * ((p : ℝ) + u) / n : ℝ) : ℂ) * I) = m * (2 * π * I)) ↔
      (p : ℝ) + u = m := fun m => by
    rw [show (n : ℂ) * (((2 * π * ((p : ℝ) + u) / n : ℝ) : ℂ) * I) =
      ((n * (2 * π * ((p : ℝ) + u) / n) : ℝ) : ℂ) * I by push_cast; ring,
      show (m : ℂ) * (2 * π * I) = ((m * (2 * π) : ℝ) : ℂ) * I by push_cast; ring]
    rw [mul_left_inj' I_ne_zero, ofReal_inj, mul_div_cancel₀ _ hn]
    constructor <;> intro h <;> nlinarith [Real.pi_pos]
  simp only [hc]
  exact ⟨fun ⟨m, hm⟩ => ⟨m - (p : ℕ), by push_cast; linarith⟩,
    fun ⟨m, hm⟩ => ⟨(p : ℕ) + m, by push_cast; linarith⟩⟩

variable {k : ℕ} {Z : PointedMatchedCircle k}

theorem IsGlued.symm {x y : Metric.closedBall (0 : ℂ) 1} (h : Z.IsGlued x y) : Z.IsGlued y x := by
  rcases h with ⟨p, u, hu, hx, hy⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨Z.partner p, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, hy,
      by rw [Z.partner_partner, sub_sub_cancel, hx]⟩
  · exact Or.inr ⟨c, d, a, b⟩

/-- Away from the vertices a point of the boundary is glued to one point only. -/
theorem IsGlued.trans {x y z : Metric.closedBall (0 : ℂ) 1} (h : Z.IsGlued x y)
    (h' : Z.IsGlued y z) : x = z ∨ Z.IsGlued x z := by
  have vertex : ∀ {p : Fin (4 * k)} {u : ℝ} {w : ℂ}, w = sidePoint p u → (∃ m : ℤ, u = m) →
      ‖w‖ = 1 ∧ w ^ (4 * k) = 1 := fun hw hm =>
    ⟨hw ▸ norm_sidePoint_eq _ _, hw ▸ (sidePoint_pow_eq_one_iff _ _).2 hm⟩
  have int_one_sub : ∀ {u : ℝ}, (∃ m : ℤ, u = m) → ∃ m : ℤ, 1 - u = m := fun ⟨m, hm⟩ =>
    ⟨1 - m, by simp [hm]⟩
  rcases h with ⟨p, u, hu, hx, hy⟩ | ⟨hx, hx', hy, hy'⟩ <;>
    rcases h' with ⟨q, v, hv, hy₂, hz⟩ | ⟨hy₂, hy₂', hz, hz'⟩
  · by_cases hvx : ∃ m : ℤ, u = m
    · have hy₃ := (vertex hy (int_one_sub hvx))
      have hv' : ∃ m : ℤ, v = m := (sidePoint_pow_eq_one_iff q v).1 (hy₂ ▸ hy₃.2)
      exact Or.inr (Or.inr ⟨(vertex hx hvx).1, (vertex hx hvx).2, vertex hz (int_one_sub hv')⟩)
    · have hu0 : 0 < u ∧ u < 1 :=
        ⟨lt_of_le_of_ne hu.1 fun h => hvx ⟨0, by simp [← h]⟩,
          lt_of_le_of_ne hu.2 fun h => hvx ⟨1, by simp [h]⟩⟩
      obtain ⟨rfl, rfl⟩ := (sidePoint_eq_iff (abs_sub_lt_iff.2
        ⟨by linarith [hv.1], by linarith [hv.2]⟩)).1 (hy.symm.trans hy₂)
      rw [Z.partner_partner, sub_sub_cancel] at hz
      exact Or.inl (Subtype.ext (hx.trans hz.symm))
  · have hu' : ∃ m : ℤ, 1 - u = m :=
      (sidePoint_pow_eq_one_iff _ _).1 (hy ▸ hy₂')
    have hu'' : ∃ m : ℤ, u = m := by simpa using int_one_sub hu'
    exact Or.inr (Or.inr ⟨(vertex hx hu'').1, (vertex hx hu'').2, hz, hz'⟩)
  · have hv' : ∃ m : ℤ, v = m := (sidePoint_pow_eq_one_iff q v).1 (hy₂ ▸ hy')
    exact Or.inr (Or.inr ⟨hx, hx', vertex hz (int_one_sub hv')⟩)
  · exact Or.inr (Or.inr ⟨hx, hx', hz, hz'⟩)

namespace Surface

/-- Two points of the polygon have one image exactly when they are equal or glued. -/
theorem mk_eq_mk_iff {x y : Metric.closedBall (0 : ℂ) 1} :
    (mk x : Z.Surface) = mk y ↔ x = y ∨ Z.IsGlued x y := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h ▸ rfl) Quot.sound⟩
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b h => exact Or.inr h
  | refl a => exact Or.inl rfl
  | symm a b _ ih => exact ih.imp Eq.symm IsGlued.symm
  | trans a b c _ _ ih ih' =>
    rcases ih with rfl | ih
    · exact ih'
    rcases ih' with rfl | ih'
    · exact Or.inr ih
    exact ih.trans ih'

theorem continuous_mk : Continuous (mk : Metric.closedBall (0 : ℂ) 1 → Z.Surface) :=
  continuous_quot_mk

theorem continuous_sidePoint (p : Fin n) : Continuous (sidePoint p) := by
  unfold sidePoint
  fun_prop

/-- The pairs of glued points form a closed set. -/
theorem isClosed_setOf_isGlued :
    IsClosed {w : Metric.closedBall (0 : ℂ) 1 × Metric.closedBall (0 : ℂ) 1 |
      Z.IsGlued w.1 w.2} := by
  have e : {w : Metric.closedBall (0 : ℂ) 1 × Metric.closedBall (0 : ℂ) 1 | Z.IsGlued w.1 w.2} =
      Prod.map Subtype.val Subtype.val ⁻¹'
        ((⋃ p : Fin (4 * k), (fun u => (sidePoint p u, sidePoint (Z.partner p) (1 - u))) ''
          Icc (0 : ℝ) 1) ∪
        ({z : ℂ | ‖z‖ = 1 ∧ z ^ (4 * k) = 1} ×ˢ {z : ℂ | ‖z‖ = 1 ∧ z ^ (4 * k) = 1})) := by
    ext ⟨x, y⟩
    simp only [IsGlued, mem_preimage, mem_union, mem_iUnion, mem_image, mem_prod, Prod.map,
      Prod.ext_iff, mem_ofPred_eq]
    exact ⟨fun h => h.imp (fun ⟨p, u, hu, h1, h2⟩ => ⟨p, u, hu, h1.symm, h2.symm⟩)
        (fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩),
      fun h => h.imp (fun ⟨p, u, hu, h1, h2⟩ => ⟨p, u, hu, h1.symm, h2.symm⟩)
        (fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩)⟩
  rw [e]
  refine IsClosed.preimage (by fun_prop) (IsClosed.union (isClosed_iUnion_of_finite fun p => ?_) ?_)
  · exact (isCompact_Icc.image ((continuous_sidePoint p).prodMk
      ((continuous_sidePoint (Z.partner p)).comp (continuous_const.sub continuous_id)))).isClosed
  · have h : IsClosed {z : ℂ | ‖z‖ = 1 ∧ z ^ (4 * k) = 1} :=
      (isClosed_eq continuous_norm continuous_const).inter
        (isClosed_eq (continuous_pow _) continuous_const)
    exact h.prod h

/-- The quotient map onto the surface is closed. -/
theorem isClosedMap_mk : IsClosedMap (mk : Metric.closedBall (0 : ℂ) 1 → Z.Surface) := by
  intro K hK
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
  have e : (mk : _ → Z.Surface) ⁻¹' (mk '' K) = K ∪ Prod.snd ''
      ({w | Z.IsGlued w.1 w.2} ∩ Prod.fst ⁻¹' K) := by
    ext y
    simp only [mem_preimage, mem_image, mk_eq_mk_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      Prod.exists, exists_eq_right]
    exact ⟨fun ⟨x, hx, h⟩ => h.imp (fun (e : x = y) => e ▸ hx) (fun h => ⟨x, h, hx⟩), fun h =>
      h.elim (fun hy => ⟨y, hy, Or.inl rfl⟩) fun ⟨x, h, hx⟩ => ⟨x, hx, Or.inr h⟩⟩
  exact e ▸ hK.union
    ((isClosed_setOf_isGlued.inter (hK.preimage continuous_fst)).isCompact.image
      continuous_snd).isClosed

end Surface

end BorderedFloer.PointedMatchedCircle
