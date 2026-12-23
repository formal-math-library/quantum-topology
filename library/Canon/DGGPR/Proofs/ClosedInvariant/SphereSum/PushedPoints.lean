/-
Where the points of a pushed cut lie.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PushedFigure
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The points of a pushed cut

A point of the pushed graph of a cut is seen in the column of the first ball at the heights below
the middle, in that of the second ball above, or lies away from both columns on a point of the
graph of the glued manifold.

## Main results

* `DGGPR.SphereSum.IsSelfFigureCut.mem_push_cases`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB DGGPR.Spanning
open Canon.CircleSurgery (boxShell_windowColumn_mid)
open Canon.Skein (flatCoupon Encircled.lane)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M Y : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier}
  {e : Y.carrier → M.carrier} {TX : InManifold C M.orientation} {T : InManifold C Y.orientation}
  {row : List (C × Bool)} {hrow : row ≠ []} {f k : ℝ → ℝ}
  {a : rowObj row ⟶ 𝟙_ C} {b : 𝟙_ C ⟶ rowObj row}
  {D : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- In the middle plane of the column the lanes are on the rays of the legs. -/
private theorem mem_columnPart_of_lane (hp : IsColumnProfile row.length f k)
    (j : Fin row.length) {h u v : ℝ} (hh : h ∈ Ioo u v) :
    (heightRadius h / √(1 + (legPlace row.length j - 1 / 2) ^ 2)) •
      (!₂[legPlace row.length j - 1 / 2, -1, 0] : E3) ∈ columnPart f u v := by
  refine ⟨!₂[Encircled.lane row.length j, h, 0], ⟨?_, by simp, by simpa using hh⟩, ?_⟩
  · have := Canon.Skein.abs_lanePlace_lt row.length j
    have hlt := abs_lt.1 this
    rw [abs_lt]
    constructor <;> simp [Encircled.lane] <;> linarith [hlt.1, hlt.2]
  · show Canon.CircleSurgery.boxShell _ = _
    rw [boxShell_windowColumn_mid, hp.lane]
    rfl

/-- **Where a point of a pushed cut lies.** -/
theorem IsSelfFigureCut.mem_push_cases
    (h : IsSelfFigureCut M Y φ₁ φ₂ e TX T (capFigure row hrow a) (cupFigure row hrow b))
    (hp : IsColumnProfile row.length f k) (hD : IsColumnPush φ₁ φ₂ k D)
    (hDo : Y.orientation.Preserves Y.orientation D) {y : Y.carrier}
    (hy : y ∈ (T.mapDiffeomorph D hDo).carrier) :
    y ∈ φ₁ '' columnPart f 2 (14 / 5) ∨
      y ∈ φ₂ '' (Canon.sphereTurn '' columnPart f (16 / 5) (15 / 4)) ∨
      (y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧ e y ∈ TX.carrier ∧
        y ∉ φ₁ '' closedBall 0 (heightRadius (203 / 100)) ∧
        y ∉ φ₂ '' closedBall 0 (4 / heightRadius (37 / 10))) := by
  obtain ⟨hout, -⟩ := h.injOn_push hp hD hDo
  have hy1 : y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := disjoint_left.1 hout hy
  obtain ⟨hr, hr'⟩ := heightRadius_mem (203 / 100)
  obtain ⟨hs, hs'⟩ := heightRadius_mem (37 / 10)
  have h4 : 4 / heightRadius (37 / 10) < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure] at hy
  rcases hy with ⟨z, hz, rfl⟩ | hy
  · -- a point of a strand
    obtain ⟨hz, hzb⟩ := (h.strands_push hD hDo).subset hz
    by_cases h1 : z.1 ∈ φ₁ '' closedBall 0 (heightRadius (203 / 100))
    · obtain ⟨v, hv, hvz⟩ := h1
      obtain ⟨z₀, hz₀, he⟩ := (congrArg Prod.fst h.ball₁).subset
        (show z ∈ {z ∈ T.strands | z.1 ∈ φ₁ '' closedBall 0 4} from
          ⟨hz, v, closedBall_subset_closedBall (by linarith) hv, hvz⟩)
      obtain ⟨j, s, ρ, c, l, -, -, hs₀, rfl⟩ := (mem_capFigure_fst_iff a z₀).1 hz₀
      set x := legPlace row.length j - 1 / 2 with hx
      have hN : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
      have hs0 : 0 < s := pos_of_mul_pos_left
        ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs₀.1) hN.le
      have hvs : v = s • (!₂[x, -1, 0] : E3) := h.cut.injective.1 <| hvz.trans <| by
        rw [← he]
        show φ₁ (Skein.ofCoords3 (s • legRay row.length j)) = φ₁ _
        congr 1
        rw [map_smul, Skein.ofCoords3_apply]
        congr 1
      have hn : ‖v‖ = s * √(1 + x ^ 2) := by
        rw [hvs, norm_smul, Real.norm_of_nonneg hs0.le, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, add_comm]
      have hlo : heightRadius (11 / 5) ≤ ‖v‖ := not_lt.1 fun hlt => hzb <| .inl
        ⟨v, mem_ball_zero_iff.2 (hp.lowCoupon.1.symm ▸ hlt), hvz⟩
      obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' (show (203 / 100 : ℝ) ≤ 11 / 5 by norm_num)
        continuous_heightRadius.continuousOn ⟨hlo, mem_closedBall_zero_iff.1 hv⟩
      refine .inl ⟨v, ?_, hvz⟩
      have := mem_columnPart_of_lane hp j (u := 2) (v := 14 / 5)
        (show t ∈ Ioo (2 : ℝ) (14 / 5) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rwa [htv, hn, mul_div_cancel_right₀ _ hN.ne', ← hx, ← hvs] at this
    by_cases h2 : z.1 ∈ φ₂ '' closedBall 0 (4 / heightRadius (37 / 10))
    · obtain ⟨v, hv, hvz⟩ := h2
      obtain ⟨z₀, hz₀, he⟩ := (congrArg Prod.fst h.ball₂).subset
        (show z ∈ {z ∈ T.strands | z.1 ∈ φ₂ '' closedBall 0 4} from
          ⟨hz, v, closedBall_subset_closedBall (by linarith) hv, hvz⟩)
      obtain ⟨j, s, ρ, c, l, -, -, hs₀, rfl⟩ := (mem_cupFigure_fst_iff b z₀).1 hz₀
      set x := legPlace row.length j - 1 / 2 with hx
      have hN : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
      have hs0 : 0 < s := pos_of_mul_pos_left
        ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs₀.1) hN.le
      have hvs : v = s • (!₂[x, 1, 0] : E3) := h.cut.injective.2 <| hvz.trans <| by
        rw [← he]
        show φ₂ (turnedPoint (s • legRay row.length j)) = φ₂ _
        congr 1
        ext i
        fin_cases i <;> simp [turnedPoint, legRay, Skein.ofCoords3_apply, hx]
      have hn : ‖v‖ = s * √(1 + x ^ 2) := by
        rw [hvs, norm_smul, Real.norm_of_nonneg hs0.le, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, add_comm]
      have hlo : 4 / heightRadius (37 / 10) ≤ ‖v‖ := not_lt.1 fun hlt => hzb <| .inr
        ⟨v, mem_ball_zero_iff.2 (hp.highCoupon.2.symm ▸ hlt), hvz⟩
      have hv' := le_antisymm (mem_closedBall_zero_iff.1 hv) hlo
      refine .inr (.inl ⟨v, ⟨_, mem_columnPart_of_lane hp j
        (show (37 / 10 : ℝ) ∈ Ioo (16 / 5) (15 / 4) by constructor <;> norm_num), ?_⟩, hvz⟩)
      have hsv : s = 4 / heightRadius (37 / 10) / √(1 + x ^ 2) := by
        rw [← hv', hn, mul_div_cancel_right₀ _ hN.ne']
      have hnR : ‖(heightRadius (37 / 10) / √(1 + x ^ 2)) • (!₂[x, -1, 0] : E3)‖ =
          heightRadius (37 / 10) := by
        have : ‖(!₂[x, -1, 0] : E3)‖ = √(1 + x ^ 2) := by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, add_comm]
        rw [norm_smul, this, Real.norm_of_nonneg (div_nonneg (by linarith) hN.le),
          div_mul_cancel₀ _ hN.ne']
      rw [← hx, hvs, hsv, Canon.sphereTurn, hnR]
      have hR : heightRadius (37 / 10) ≠ 0 := by linarith
      ext i
      fin_cases i <;> simp [Canon.ModifiedStrand.mirror_apply_o] <;> field_simp
    exact .inr (.inr ⟨hy1, by
      rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure]
      exact .inl ⟨_, h.strands.superset (mem_image_of_mem _ ⟨hz, hy1⟩), rfl⟩, h1, h2⟩)
  · -- a point of a coupon
    obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hy
    have hflat : ∀ (c : ℝ) (q : unitSquare) (u v : ℝ), k c ∈ Ioo u v → k (c + 1 / 5) ∈ Ioo u v →
        columnPlace f k (flatCoupon !₂[-(3 / 8), c, 0] (3 / 4) (1 / 5) q) ∈
          columnPart f u v := fun c q u v hc hc' => by
      obtain ⟨⟨q1, q1'⟩, q2, q2'⟩ := q.2
      refine ⟨!₂[-(3 / 8) + 3 / 4 * q.1.1, k (c + 1 / 5 * q.1.2), 0], ⟨?_, by simp, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero]
        rw [abs_lt]
        constructor <;> nlinarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ⟨hc.1.trans_le (hp.strictMono_height.monotone (by nlinarith)),
          (hp.strictMono_height.monotone (by nlinarith)).trans_lt hc'.2⟩
      · show Canon.CircleSurgery.boxShell _ = _
        rw [columnPlace]
        congr 3
        ext i
        fin_cases i <;> simp [flatCoupon]
    rcases (h.coupons_push hp hD hDo).subset hw with (⟨hwT, hwo⟩ | ⟨-, hw'⟩) | ⟨-, hw'⟩
    · refine .inr (.inr ⟨hy1, ?_, fun hm => ?_, fun hm => ?_⟩)
      · rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure]
        exact .inr (mem_iUnion₂.2 ⟨(e ∘ w.1, w.2), h.coupons.superset
          ⟨w, hwT, hwo, rfl, IsSameCoupon.refl _⟩, q, rfl⟩)
      · obtain ⟨v, hv, hvq⟩ := hm
        exact h.collars w hwT q (.inl ⟨v, ⟨closedBall_subset_closedBall (by linarith) hv,
          fun hlt => hwo q (.inl ⟨v, ball_subset_closedBall hlt, hvq⟩)⟩, hvq⟩)
      · obtain ⟨v, hv, hvq⟩ := hm
        exact h.collars w hwT q (.inr ⟨v, ⟨closedBall_subset_closedBall (by linarith) hv,
          fun hlt => hwo q (.inr ⟨v, ball_subset_closedBall hlt, hvq⟩)⟩, hvq⟩)
    · obtain ⟨q', hq'⟩ := hw'.range_eq.subset ⟨q, rfl⟩
      exact .inl ⟨_, hflat (1 / 5) q' 2 (14 / 5)
        (by rw [hp.lowCoupon.1]; constructor <;> norm_num)
        (by rw [show (1 / 5 + 1 / 5 : ℝ) = 2 / 5 by norm_num, hp.lowCoupon.2]
            constructor <;> norm_num), hq'⟩
    · obtain ⟨q', hq'⟩ := hw'.range_eq.subset ⟨q, rfl⟩
      exact .inr (.inl ⟨_, mem_image_of_mem _ (hflat (3 / 5) q' (16 / 5) (15 / 4)
        (by rw [hp.highCoupon.1]; constructor <;> norm_num)
        (by rw [show (3 / 5 + 1 / 5 : ℝ) = 4 / 5 by norm_num, hp.highCoupon.2]
            constructor <;> norm_num)), hq'⟩)

end DGGPR.SphereSum

end
