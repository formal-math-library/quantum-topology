/-
Short legs framed across the outward directions, and paths of spread squares.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Descent

/-!
# Short legs framed across the outward directions

At a port the outward direction never points straight back, so the vector across it can serve
as the horizontal framing of short legs along every path of spread squares.  A piece is moved to
these short legs of its square.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.outTurn`: the vector across the outward direction at a port.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.eventually_isMovedTo_outTurn`: a piece is moved to these short legs.
* `FieldTheoryResults.Orbifold.Rigidity.eventually_isMovedTo_squares`: they follow paths of spread squares.
-/

open Set Filter Function RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

variable {β : ℝ × ℝ → ℝ × ℝ × ℝ} {γ f : Fin 4 → ℝ → ℝ × ℝ × ℝ}

/-- The horizontal vector across the outward direction at a port. -/
def outTurn (β : ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) : ℝ × ℝ :=
  ((horizontal (deriv (portPath j β) 0)).2, -(horizontal (deriv (portPath j β) 0)).1)

/-- The velocity of a leg at its port. -/
theorem deriv_portPath_zero (hβ : ContDiff ℝ ∞ β) (j : Fin 4) : deriv (portPath j β) 0 =
    (legVector j).symm (fderiv ℝ β (portPoint j) (0, outward (isUpper j) * (17 / 6))) := by
  have hl : HasDerivAt
      (fun t : ℝ => (port j, level (isUpper j) + outward (isUpper j) * (17 / 6 * t)))
      ((0 : ℝ), outward (isUpper j) * (17 / 6)) 0 :=
    (hasDerivAt_const (0 : ℝ) (port j)).prodMk
      ((((hasDerivAt_id (0 : ℝ)).const_mul (17 / 6 : ℝ)).const_mul
        (outward (isUpper j))).const_add (level (isUpper j)) |>.congr_deriv (by simp))
  have hb : HasDerivAt (fun t => prism β (portLine j t))
      (fderiv ℝ β (portPoint j) (0, outward (isUpper j) * (17 / 6))) 0 := by
    have h := ((hβ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
    simpa [prism, portLine, portPoint, Function.comp_def] using h
  exact ((hasFDerivAt_legCoord j _).comp_hasDerivAt (0 : ℝ) hb).deriv

/-- At a port the outward direction does not point straight back. -/
theorem IsSpread.horizontal_out (hβ : IsSpread β) (j : Fin 4) :
    (horizontal (deriv (portPath j β) 0)).1 ≠ 0 ∨ 0 < (horizontal (deriv (portPath j β) 0)).2 := by
  have h : horizontal (deriv (portPath j β) 0) = (17 / 6 : ℝ) •
      (side j * (frontView (fderiv ℝ β (portPoint j) (0, outward (isUpper j)))).1,
        outward (isUpper j) *
          (frontView (fderiv ℝ β (portPoint j) (0, outward (isUpper j)))).2) := by
    rw [deriv_portPath_zero hβ.contDiff, show ((0 : ℝ), outward (isUpper j) * (17 / 6)) =
      (17 / 6 : ℝ) • ((0 : ℝ), outward (isUpper j)) by simp [mul_comm], map_smul]
    generalize fderiv ℝ β (portPoint j) ((0 : ℝ), outward (isUpper j)) = v
    refine Prod.ext ?_ ?_ <;> simp [horizontal_apply, legVector, frontView_apply]
  rw [h]
  rcases hβ.port_out j with h1 | h1
  · exact Or.inl (by simpa using h1)
  · exact Or.inr (by simpa using h1)

/-- The vector across turns away from the outward direction. -/
theorem IsSpread.turnFrom_outTurn (hβ : IsSpread β) (j : Fin 4) :
    turnFrom (horizontal (deriv (portPath j β) 0)) (outTurn β j) < 0 := by
  rw [turnFrom, outTurn]
  have h := hβ.horizontal_out j
  generalize horizontal (deriv (portPath j β) 0) = d at h ⊢
  rcases h with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg d.2]
  · nlinarith [mul_pos h h, mul_self_nonneg d.1]

/-- **A piece is moved to short legs framed across the outward directions.** -/
theorem eventually_isMovedTo_outTurn (hβ : IsSpread β) (hγ : ∀ j, IsPieceLeg β j (γ j) (f j)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), IsMovedTo β γ f β (fun j => shortLeg e j β)
      fun j => shortFraming e j (outTurn β j) := by
  have hturn : ∀ j, turnFrom (horizontal (deriv (portPath j β) 0)) (portTurn β j) < 0 := fun j => by
    rw [portTurn, (turnFrom_add_sheetDir j _).1, neg_lt_zero]
    exact (frontSide_portTurn hβ (hγ j)).1
  have hrot := eventually_isMovedTo_shortLegs (B := fun z : ℝ × (ℝ × ℝ) => β z.2)
    (hβ.contDiff.comp contDiff_snd) (fun _ _ => hβ)
    (G := fun s j => (1 - s) • portTurn β j + s • outTurn β j)
    (fun j => ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const))
    (fun s hs j => ?_) (fun s hs j r hr => ?_)
  · simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at hrot
    filter_upwards [eventually_isMovedTo_short hβ hγ, hrot] with e h1 h2
    exact h1.trans h2
  · have h : turnFrom (horizontal (deriv (portPath j β) 0))
        ((1 - s) • portTurn β j + s • outTurn β j) =
        (1 - s) * turnFrom (horizontal (deriv (portPath j β) 0)) (portTurn β j) +
          s * turnFrom (horizontal (deriv (portPath j β) 0)) (outTurn β j) := by
      simp [turnFrom]
      ring
    rw [h]
    exact (convex_Iio (0 : ℝ) (mem_Iio.2 (hturn j)) (mem_Iio.2 (hβ.turnFrom_outTurn j))
      (sub_nonneg.2 hs.2) hs.1 (by ring) :).ne
  · -- the three vectors lie on one side, or only the last is level
    intro h0
    obtain ⟨hd, -⟩ := frontSide_portTurn hβ (hγ j)
    have hd' := hturn j
    have ho := hβ.turnFrom_outTurn j
    simp only [portTurn, outTurn] at h0 hd' ho
    simp only [turnFrom] at hd' ho
    generalize horizontal (deriv (portPath j β) 0) = d at hd hd' ho h0
    obtain ⟨e1, e2⟩ : ((1 - r) * ((1 - s) * (d.1 + (sheetDir j).1) + s * d.2) + r = 0) ∧
        (1 - r) * ((1 - s) * (d.2 + (sheetDir j).2) + s * (-d.1)) = 0 := by
      obtain ⟨a, b⟩ := Prod.ext_iff.1 h0
      simp at a b
      constructor <;> linarith
    rcases mul_eq_zero.1 e2 with hr1 | e2
    · rw [hr1, zero_mul] at e1
      linarith
    rcases lt_or_ge 0 d.2 with hd2 | hd2
    · have hneg := convex_Iio (0 : ℝ) (mem_Iio.2 hd') (mem_Iio.2 ho) (sub_nonneg.2 hs.2) hs.1
        (by ring)
      simp only [mem_Iio, smul_eq_mul, Prod.fst_add, Prod.snd_add] at hneg
      have h1 : 0 < d.2 * ((1 - s) * (d.1 + (sheetDir j).1) + s * d.2) := by
        linear_combination hneg - d.1 * e2
      have h2 := mul_nonneg (sub_nonneg.2 hr.2) ((pos_iff_pos_of_mul_pos h1).1 hd2).le
      have h3 : r = 0 := by linarith [hr.1]
      rw [h3, sub_zero, one_mul, add_zero] at e1
      rw [e1, mul_zero] at h1
      exact lt_irrefl _ h1
    · have hsd : (sheetDir j).2 < 0 := by fin_cases j <;> norm_num [sheetDir, side]
      have hd1 : 0 < d.1 := by
        unfold frontSide at hd
        split_ifs at hd <;> linarith
      have h2 := convex_Iio (0 : ℝ) (mem_Iio.2 (show d.2 + (sheetDir j).2 < 0 by linarith))
        (mem_Iio.2 (show -d.1 < 0 by linarith)) (sub_nonneg.2 hs.2) hs.1 (by ring)
      simp only [mem_Iio, smul_eq_mul] at h2
      linarith

/-- **Short legs framed across the outward directions follow paths of spread squares.** -/
theorem eventually_isMovedTo_squares {B : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ} (hB : ContDiff ℝ ∞ B)
    (hspread : ∀ s ∈ Icc (0 : ℝ) 1, IsSpread fun q => B (s, q)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), IsMovedTo (fun q => B (0, q))
      (fun j => shortLeg e j fun q => B (0, q))
      (fun j => shortFraming e j (outTurn (fun q => B (0, q)) j))
      (fun q => B (1, q)) (fun j => shortLeg e j fun q => B (1, q))
      fun j => shortFraming e j (outTurn (fun q => B (1, q)) j) := by
  refine eventually_isMovedTo_shortLegs hB hspread (G := fun s j => outTurn (fun q => B (s, q)) j)
    (fun j => ?_) (fun s hs j => ((hspread s hs).turnFrom_outTurn j).ne) (fun s hs j r hr => ?_)
  · have hd : ∀ s, deriv (portPath j fun q => B (s, q)) 0 = (legVector j).symm
        (fderiv ℝ B (s, portPoint j) (0, ((0 : ℝ), outward (isUpper j) * (17 / 6)))) := fun s => by
      rw [deriv_portPath_zero (show ContDiff ℝ ∞ fun q => B (s, q) from
        hB.comp (contDiff_prodMk_right s))]
      congr 1
      exact DFunLike.congr_fun (((hB.differentiable (by simp) (s, portPoint j)).hasFDerivAt.comp
        (portPoint j) (hasFDerivAt_prodMk_right s (portPoint j))).fderiv) _
    have hc : ContDiff ℝ ∞ fun s => horizontal (deriv (portPath j fun q => B (s, q)) 0) := by
      simp only [hd]
      exact horizontal.contDiff.comp ((legVector j).symm.contDiff.comp
        (((hB.fderiv_right (by simp)).comp (contDiff_prodMk_left _)).clm_apply contDiff_const))
    exact hc.snd.prodMk hc.fst.neg
  · intro h0
    have h := (hspread s hs).horizontal_out j
    simp only [outTurn] at h0
    generalize horizontal (deriv (portPath j fun q => B (s, q)) 0) = d at h h0
    obtain ⟨a, b⟩ := Prod.ext_iff.1 h0
    simp at a b
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · linarith
    · have h1 : d.1 = 0 := by nlinarith
      rcases h with h | h
      · exact h h1
      · nlinarith [mul_pos (sub_pos.2 hr1) h, hr.1]

end FieldTheoryResults.Orbifold.Rigidity

end
