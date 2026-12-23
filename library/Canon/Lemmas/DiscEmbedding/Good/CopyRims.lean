/-
The circles along which the copies are attached.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyPaths

/-!
# The circles along which copies are attached

A copy of a cap keeps its circle at the depth of its offset; that circle is the line at the corner
of the torus of the move which made it, or a line of the copy of the child which carries it.  The
circle of a copy of a child is the line at the corner of the lower torus of its move.

## Main results

* `DiscEmbedding.CopyRoutes.collarPoint_mem_sheetDomain`: the circle is kept.
* `DiscEmbedding.CopyRoutes.torusLine_eq_dualRim`, `lowerLine_eq_stageRim`,
  `stageLine_eq_capRim`: the circles are the lines of what carries the copies.
-/

open Set Complex

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

/-- An angle may be changed by an integer. -/
theorem collarPoint_add_int (s ρ : ℝ) (n : ℤ) : collarPoint (s + n) ρ = collarPoint s ρ := by
  simp only [collarPoint]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {P : PlumbingList A}

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The circle at the depth of its offset is kept by a copy of a cap. -/
theorem collarPoint_mem_sheetDomain (i : (R.layout k).CapCopy) (s : ℝ) :
    collarPoint s ((R.layout k).capVal i) ∈ (R.layout k).sheetDomain i := by
  have hL := R.isValid_layout k
  have ha := hL.capVal_mem i
  have hn : ‖collarPoint s ((R.layout k).capVal i)‖ = 1 - (R.layout k).capVal i :=
    norm_collarPoint _ (by linarith [ha.2, A.δ_pos.2])
  have hfar : ∀ x : ℂ, ‖x‖ + 2 * A.δ < 1 - A.δ →
      A.δ ≤ squareNorm (collarPoint s ((R.layout k).capVal i) - x) := fun x hx => by
    have h1 := norm_le_two_mul_squareNorm (collarPoint s ((R.layout k).capVal i) - x)
    have h2 := norm_sub_norm_le (collarPoint s ((R.layout k).capVal i)) x
    linarith [ha.2]
  refine ⟨by linarith, fun m _ => ?_, fun s' j hs' => ?_⟩
  · obtain ⟨hr, hrp, hpq, hq, -⟩ := hL.move_mem m
    refine le_trans ?_ (hfar _ (A.pairs_norm _ _ _ _ _ _ (hL.site_mem m).1))
    linarith
  · obtain ⟨-, e, rfl, -⟩ := hs'
    have haj := hL.capVal_mem j
    have hc : ‖sheetFlip (P.site e).2.2.2.2.2 (diagPoint ((R.layout k).capVal j))‖ ≤
        2 * (R.layout k).capVal j := by
      refine (norm_le_two_mul_squareNorm _).trans_eq ?_
      rw [squareNorm_sheetFlip, squareNorm_diagPoint haj.1.le]
    set x := (P.site e).2.1 + sheetFlip (P.site e).2.2.2.2.2 (diagPoint ((R.layout k).capVal j))
      with hx
    have hx' : ‖x‖ ≤ ‖(P.site e).2.1‖ + 2 * (R.layout k).capVal j :=
      (norm_add_le _ _).trans (by linarith)
    have h1 := norm_le_two_mul_squareNorm (collarPoint s ((R.layout k).capVal i) - x)
    have h2 := norm_sub_norm_le (collarPoint s ((R.layout k).capVal i)) x
    have h3 : ‖(P.site e).2.1‖ + 2 * A.δ < 1 - A.δ := A.pairs_norm _ _ _ _ _ _ (P.site_mem e)
    rw [sub_sub, ← hx]
    have hu : (R.layout k).capVal j + 4 * (R.layout k).ε ≤ A.δ := by
      obtain ⟨n, f, hv⟩ := exists_capOffset_eq k j
      show capOffset k j.1 + 4 * (unit P k / 4) ≤ A.δ
      rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), hv, copyValue]
      refine unit_mul_add_le k ?_
      have h := haj.2
      change capOffset k j.1 < A.δ at h
      rwa [hv, copyValue] at h
    linarith [ha.2, hL.ε_pos]

/-- **The line at the corner of a torus** on the side of the dual curve is the circle of the dual
copy of its move. -/
theorem torusLine_eq_dualRim (m : (R.layout k).Move) {y : ℝ}
    (hy : y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    ∃ i : (R.layout k).CapCopy, i.1 = CapLabel.dual m.1.1 m.1.2 ∧
      (R.layout k).movePos m • A.φ₁ _ (A.τ ((R.layout k).target m).1 ((R.layout k).target m).2.1
          (torusPoint ((R.layout k).target m).2.2 ((R.layout k).p m) y),
          sideFlip (!((R.layout k).target m).2.2) (diagPoint ((R.layout k).p m))) =
        (R.layout k).capPos i • A.φ₂ ((R.layout k).cap i)
          (collarPoint y ((R.layout k).capVal i), diagPoint ((R.layout k).capVal i)) := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  refine ⟨⟨CapLabel.dual m.1.1 m.1.2, ⟨m.2.1, m.2.2.2.1, m.2.2.2.2⟩, m.2.2.1⟩, rfl, ?_⟩
  set h := ((R.layout k).target m).2.2 with hh
  set p := (R.layout k).p m with hp
  have hne : ∀ z, acrossCoord (!h) z = alongCoord h z ∧ alongCoord (!h) z = acrossCoord h z :=
    fun z => ⟨acrossCoord_of_ne (by simp) z, alongCoord_of_ne (by simp) z⟩
  have hg := A.glue_cap ⟨((R.layout k).target m).1, ((R.layout k).target m).2.1, !h⟩
    (torusPoint h p y) p p (torusPoint_mem ⟨by linarith, by linarith [A.δ_pos.2]⟩ hy)
    (by rw [(hne _).1, alongCoord_torusPoint, abs_of_pos (hr.trans hrp)]; linarith)
    ⟨by linarith, by linarith⟩ (by rw [abs_of_pos (hr.trans hrp)]; linarith)
  rw [(hne _).2, (hne _).1, acrossCoord_torusPoint, alongCoord_torusPoint] at hg
  exact congrArg _ hg.symm

/-- **The line at the corner of a lower torus** on the side of the dual curve is the circle of the
copy of the dual child. -/
theorem lowerLine_eq_stageRim (m : (R.layout k).Move) {y : ℝ}
    (hy : y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    (R.layout k).movePos m • A.φ₀ (A.σ ((R.layout k).target m).1.1
        (torusPoint ((R.layout k).target m).1.2 ((R.layout k).q m) y),
        sideFlip (!((R.layout k).target m).1.2) (diagPoint ((R.layout k).q m))) =
      (R.layout k).stagePos (.inr m) • A.φ₁ ((R.layout k).stage (.inr m))
        (A.rim ((R.layout k).stage (.inr m)) y ((R.layout k).stageVal (.inr m)),
          diagPoint ((R.layout k).stageVal (.inr m))) := by
  obtain ⟨hr, hrp, hpq, hq, -⟩ := (R.isValid_layout k).move_mem m
  set c := ((R.layout k).target m).1 with hc
  set q := (R.layout k).q m with hq'
  have hq0 : 0 < q := hr.trans (hrp.trans hpq)
  have hne : ∀ z, acrossCoord (!c.2) z = alongCoord c.2 z ∧
      alongCoord (!c.2) z = acrossCoord c.2 z :=
    fun z => ⟨acrossCoord_of_ne (by simp) z, alongCoord_of_ne (by simp) z⟩
  have hg := A.glue_child (c.1, !c.2) (torusPoint c.2 q y) q q
    (torusPoint_mem ⟨by linarith, by linarith [A.δ_pos.2]⟩ hy)
    (by rw [(hne _).1, alongCoord_torusPoint, abs_of_pos hq0]; linarith)
    ⟨by linarith, hq⟩ (by rw [abs_of_pos hq0]; linarith)
  rw [(hne _).2, (hne _).1, acrossCoord_torusPoint, alongCoord_torusPoint] at hg
  exact congrArg _ hg.symm

/-- **A line of a copy of a child** on a first curve, at the offset of the copy, is the circle of
the copy of the cap on it. -/
theorem stageLine_eq_capRim (i : (R.layout k).StageCopy) (j : A.J ((R.layout k).stage i)) {y : ℝ}
    (hy : y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    A.φ₁ ((R.layout k).stage i) (A.τ ((R.layout k).stage i) j
        (torusPoint false y ((R.layout k).stageVal i)), diagPoint ((R.layout k).stageVal i)) =
      A.φ₂ ⟨(R.layout k).stage i, j, false⟩ (collarPoint y ((R.layout k).stageVal i),
        diagPoint ((R.layout k).stageVal i)) := by
  have ha := (R.isValid_layout k).stageVal_mem i
  have hg := A.glue_cap ⟨(R.layout k).stage i, j, false⟩
    (torusPoint false y ((R.layout k).stageVal i)) ((R.layout k).stageVal i)
    ((R.layout k).stageVal i)
    (torusPoint_mem hy ⟨by linarith [ha.1], by linarith [ha.2, A.δ_pos.2]⟩)
    (by rw [acrossCoord_torusPoint, abs_of_pos ha.1]; exact ha.2) ⟨ha.1.le, ha.2⟩
    (by rw [abs_of_pos ha.1]; exact ha.2)
  rw [alongCoord_torusPoint, acrossCoord_torusPoint] at hg
  exact hg.symm

end CopyRoutes

end DiscEmbedding
