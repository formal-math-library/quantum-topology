import Canon.HigherFusion.Ribbon.Proofs.EndsStack
import Canon.HigherFusion.Ribbon.Proofs.PartReadings

/-!
# Readings stacked over an interval

If the middle of the rectangle of a path lies in an interval of the second direction at all times,
the lower and the upper half of the path read the restrictions to the intervals up to and from that
interval.  The configurations in the rectangle are then stacks of those in the halves, and the
class read along the path between stacked straightenings is the tensor product of the classes read
along the halves.

## Main definitions

* `HigherFusion.Ribbon.PathChart.half`: the path in a half of the second direction.
* `HigherFusion.Ribbon.IsStackSplit`: two selections for the halves.

## Main results

* `HigherFusion.Ribbon.IsStackSplit.blocks`: the family consists of the blocks of the halves.
* `HigherFusion.Ribbon.IsStackSplit.isEndOf`: configurations are stacks.
* `HigherFusion.Ribbon.IsStackSplit.heq_tensor`: classes are tensor products.
-/

open Set Filter Topology Function
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k k' k₁ k₂ : Fin 3 → ℕ} {l : ℕ}

/-- The path in the half over `[a, a + 1 / 2]` of the rectangle in the second direction. -/
def PathChart.half (D : PathChart l) (a : ℝ) : PathChart l where
  level := D.level
  speed := D.speed
  point := D.point
  left j z := if j = 1 then D.left 1 z + a * D.width 1 z else D.left j z
  width j z := if j = 1 then D.width 1 z / 2 else D.width j z

/-- The point squeezed into a half. -/
def inHalf (a : ℝ) (x : EuclideanThree) : EuclideanThree :=
  scaleCoords ![1, 1 / 2, 1] x + toBox.symm (0, 2 * a - 1 / 2, 0)

/-- The coordinates of a point squeezed into a half. -/
theorem toBox_inHalf (a : ℝ) (x : EuclideanThree) :
    toBox (inHalf a x) = ((toBox x).1, 2 * a - 1 / 2 + (toBox x).2.1 / 2, height x) := by
  obtain ⟨e0, e1, e2⟩ : inHalf a x 0 = x 0 ∧ inHalf a x 1 = 2 * a - 1 / 2 + x 1 / 2 ∧
      inHalf a x 2 = x 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [inHalf, scaleCoords_apply, toBox]
    ring
  exact Prod.ext e0 (Prod.ext e1 e2)

/-- The coordinates and factors in a half. -/
theorem half_coords (D : PathChart l) (a : ℝ) (x : EuclideanThree) (u : ℝ) :
    height (inHalf a x) = height x ∧
      (toBox (inHalf a x)).2.1 = 2 * a - 1 / 2 + (toBox x).2.1 / 2 ∧
      boxTotal (D.half a) (x, u) = boxTotal D (inHalf a x, u) ∧
      ∀ i, pathFactor (D.half a) (x, u) i =
        ![1, 1 / 2, 1] i * pathFactor D (inHalf a x, u) i := by
  have e := toBox_inHalf a x
  obtain ⟨e0, e1, e2⟩ : inHalf a x 0 = x 0 ∧ inHalf a x 1 = 2 * a - 1 / 2 + x 1 / 2 ∧
      inHalf a x 2 = x 2 :=
    ⟨congrArg Prod.fst e, congrArg (·.2.1) e, congrArg (·.2.2) e⟩
  have hp : paramHeight (inHalf a x, u) = paramHeight (x, u) := by
    simp [paramHeight_apply, e2]
  refine ⟨e2, e1, Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_), fun i => ?_⟩
  · obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
      simp [boxTotal, boxCoord, PathChart.half, hp, e0, e1]
    ring
  · simp [boxTotal, PathChart.half, hp]
  · obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
      simp [pathFactor, PathChart.half, hp]
    ring

/-- The selections `g₁` and `g₂` fit the halves of the path, whose middle plane lies in the
interval `j` of the second direction. -/
structure IsStackSplit (σ : OrientedTangSimplex k l)
    (g₁ : ∀ i : Fin 3, Fin (k₁ i + 1) →o Fin (k i + 1))
    (g₂ : ∀ i : Fin 3, Fin (k₂ i + 1) →o Fin (k i + 1)) (D : PathChart l) (j : Fin (k 1 + 1)) :
    Prop where
  lower : g₁ 1 0 = 0 ∧ g₁ 1 (Fin.last _) = j
  upper : g₂ 1 0 = j ∧ g₂ 1 (Fin.last _) = Fin.last _
  keeps₁ : ∀ i : Fin 3, i ≠ 1 → g₁ i 0 = 0 ∧ g₁ i (Fin.last _) = Fin.last _
  keeps₂ : ∀ i : Fin 3, i ≠ 1 → g₂ i 0 = 0 ∧ g₂ i (Fin.last _) = Fin.last _
  onto₁ : Surjective (g₁ 2)
  onto₂ : Surjective (g₂ 2)
  cut : ∀ z, D.left 1 z + D.width 1 z / 2 ∈
    Icc ((σ.I 1).a j (D.point z)) ((σ.I 1).b j (D.point z))

namespace IsStackSplit

variable {σ : OrientedTangSimplex k l} {g₁ : ∀ i : Fin 3, Fin (k₁ i + 1) →o Fin (k i + 1)}
  {g₂ : ∀ i : Fin 3, Fin (k₂ i + 1) →o Fin (k i + 1)} {D : PathChart l} {j : Fin (k 1 + 1)}

/-- The conditions pass to a path that rests at a place. -/
theorem rest (h : IsStackSplit σ g₁ g₂ D j) (q : ℝ × ℝ) : IsStackSplit σ g₁ g₂ (D.rest q) j :=
  { h with cut := fun _ => h.cut q }

variable (h : IsStackSplit σ g₁ g₂ D j)
include h

/-- A half of a path in the boxes, and the path, are paths in the boxes of the selection. -/
theorem isPathChart_half {k' : Fin 3 → ℕ} {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    {a : ℝ} (hg : a = 0 ∧ g 1 0 = 0 ∧ g 1 (Fin.last _) = j ∨
      a = 1 / 2 ∧ g 1 0 = j ∧ g 1 (Fin.last _) = Fin.last _)
    (hkeeps : ∀ i : Fin 3, i ≠ 1 → g i 0 = 0 ∧ g i (Fin.last _) = Fin.last _)
    (honto : Surjective (g 2)) (hD : IsPathChart σ.I D) :
    IsPathChart (σ.reindex g).I (D.half a) ∧ IsPathChart (σ.reindex g).I D := by
  have exists_interval : ∀ {z : ℝ × ℝ},
      (∃ m, D.level z ∈ Icc ((σ.I 2).a m (D.point z)) ((σ.I 2).b m (D.point z))) →
      ∃ m, D.level z ∈ Icc (((σ.reindex g).I 2).a m (D.point z))
        (((σ.reindex g).I 2).b m (D.point z)) := fun ⟨m, hm⟩ => by
    obtain ⟨m', rfl⟩ := honto m
    exact ⟨m', hm⟩
  have keep : ∀ i : Fin 2, i ≠ 1 → ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2,
      D.left i (u, t) ≤ ((σ.reindex g).I i.castSucc).b 0 (D.point (u, t)) ∧
        ((σ.reindex g).I i.castSucc).a (Fin.last _) (D.point (u, t)) ≤
          D.left i (u, t) + D.width i (u, t) := fun i hi u t ht => by
    show _ ≤ (σ.I i.castSucc).b (g _ 0) _ ∧ (σ.I i.castSucc).a (g _ _) _ ≤ _
    obtain ⟨e0, e1⟩ := hkeeps i.castSucc fun e => hi (Fin.ext (by simpa using congrArg Fin.val e))
    rw [e0, e1]
    exact hD.contains u t ht i
  have between : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2, D.level (u, t) ∈
      Ioo (((σ.reindex g).I 2).a 0 (D.point (u, t)))
        (((σ.reindex g).I 2).b (Fin.last _) (D.point (u, t))) := fun u t ht => by
    show _ ∈ Ioo ((σ.I 2).a (g 2 0) _) ((σ.I 2).b (g 2 _) _)
    rw [(hkeeps 2 (by decide)).1, (hkeeps 2 (by decide)).2]
    exact hD.between u t ht
  have waits : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2, t ∉ Ioo (0 : ℝ) 1 →
      ∃ m, D.level (u, t) ∈ Icc (((σ.reindex g).I 2).a m (D.point (u, t)))
        (((σ.reindex g).I 2).b m (D.point (u, t))) := fun u t ht ht' =>
    exists_interval (hD.waits u t ht ht')
  have second : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2,
      D.left 1 (u, t) + a * D.width 1 (u, t) ≤ ((σ.reindex g).I 1).b 0 (D.point (u, t)) ∧
        ((σ.reindex g).I 1).a (Fin.last _) (D.point (u, t)) ≤
          D.left 1 (u, t) + a * D.width 1 (u, t) + D.width 1 (u, t) / 2 := fun u t ht => by
    obtain ⟨c0, c1⟩ := h.cut (u, t)
    obtain ⟨d0, d1⟩ := hD.contains u t ht 1
    show _ ≤ (σ.I 1).b (g 1 0) _ ∧ (σ.I 1).a (g 1 _) _ ≤ _
    rcases hg with ⟨rfl, e0, e1⟩ | ⟨rfl, e0, e1⟩ <;> rw [e0, e1]
    · exact ⟨by simpa using d0, by linarith⟩
    · exact ⟨by linarith, le_trans d1 (by linarith)⟩
  constructor
  · exact
      { smooth := hD.smooth
        smooth_point := hD.smooth_point
        smooth_left := fun i => by
          simp only [PathChart.half]
          split_ifs
          exacts [(hD.smooth_left 1).add (contDiff_const.mul (hD.smooth_width 1)),
            hD.smooth_left i]
        smooth_width := fun i => by
          simp only [PathChart.half]
          split_ifs
          exacts [(hD.smooth_width 1).div_const _, hD.smooth_width i]
        continuous_speed := hD.continuous_speed
        width_pos := fun i z => by
          simp only [PathChart.half]
          split_ifs
          exacts [half_pos (hD.width_pos 1 z), hD.width_pos i z]
        contains := fun u t ht i => by
          simp only [PathChart.half]
          split_ifs with hi
          · subst hi
            exact second u t ht
          · exact keep i hi u t ht
        climb_or_wait := fun u t ht => by
          rcases hD.climb_or_wait u t ht with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1⟩
          · refine .inl ⟨h0, h1, h2, fun i => ?_⟩
            simp only [PathChart.half]
            split_ifs
            · have dl := ((hD.smooth_left 1).differentiable (by simp) (u, t)).hasFDerivAt
              have dw := ((hD.smooth_width 1).differentiable (by simp) (u, t)).hasFDerivAt
              have dw' : HasFDerivAt (fun z => D.width 1 z / 2)
                  ((2 : ℝ)⁻¹ • fderiv ℝ (D.width 1) (u, t)) (u, t) := by
                simpa only [div_eq_inv_mul] using dw.const_mul (2 : ℝ)⁻¹
              refine ⟨(congrArg (fun L => L (0, 1)) (dl.add (dw.const_mul a)).fderiv).trans ?_,
                (congrArg (fun L => L (0, 1)) dw'.fderiv).trans ?_⟩
              all_goals simp [(h3 1).1, (h3 1).2]
            · exact h3 i
          · exact .inr ⟨h0, exists_interval h1⟩
        between := between
        waits := waits }
  · exact
      { hD with
        contains := fun u t ht i => by
          by_cases hi : i = 1
          · subst hi
            obtain ⟨c1, c2⟩ := second u t ht
            have hw := hD.width_pos 1 (u, t)
            refine ⟨le_trans ?_ c1, c2.trans ?_⟩ <;> rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
              linarith
          · exact keep i hi u t ht
        climb_or_wait := fun u t ht =>
          (hD.climb_or_wait u t ht).imp_right fun ⟨h0, h1⟩ => ⟨h0, exists_interval h1⟩
        between := between
        waits := waits }

/-- **The fields in a half**: the tangents agree up to positive factors, one half at vertical
tangents, and the framings up to tangents. -/
theorem fields_half {k' : Fin 3 → ℕ} {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    {a : ℝ} (hg : a = 0 ∧ g 1 0 = 0 ∧ g 1 (Fin.last _) = j ∨
      a = 1 / 2 ∧ g 1 0 = j ∧ g 1 (Fin.last _) = Fin.last _)
    (hkeeps : ∀ i : Fin 3, i ≠ 1 → g i 0 = 0 ∧ g i (Fin.last _) = Fin.last _)
    (honto : Surjective (g 2)) (hD : IsPathChart σ.I D) {x : EuclideanThree} {u : ℝ}
    (hbox : (toBox x).2.1 ∈ Ioo (-1 : ℝ) 1) :
    ((x, u) ∈ chartFamily (D.half a) (σ.reindex g).M ↔ (inHalf a x, u) ∈ chartFamily D σ.M) ∧
    ((x, u) ∈ chartFamily (D.half a) (σ.reindex g).M →
      (∃ c : ℝ, 0 < c ∧ readTangent σ D (inHalf a x, u) =
          c • scaleCoords ![1, 1 / 2, 1] (readTangent (σ.reindex g) (D.half a) (x, u))) ∧
        (∃ s : ℝ, readFraming σ D (inHalf a x, u) =
          scaleCoords ![1, 1 / 2, 1] (readFraming (σ.reindex g) (D.half a) (x, u)) +
            s • scaleCoords ![1, 1 / 2, 1] (readTangent (σ.reindex g) (D.half a) (x, u))) ∧
        ∀ t : ℝ, readTangent (σ.reindex g) (D.half a) (x, u) = t • toBox.symm (0, 0, 1) →
          readTangent σ D (inHalf a x, u) = (1 / 2 : ℝ) • t • toBox.symm (0, 0, 1)) := by
  obtain ⟨hhalf, hchart⟩ := h.isPathChart_half hg hkeeps honto hD
  set U := {w : EuclideanThree × ℝ | (toBox w.1).2.1 ∈ Ioo (2 * a - 1) (2 * a)}
  have hopen : IsOpen U :=
    isOpen_Ioo.preimage ((continuous_fst.comp continuous_snd).comp
      (toBox.continuous.comp continuous_fst))
  have hmem : ∀ w : EuclideanThree × ℝ, w ∈ U → w ∈ chartFamily D σ.M →
      boxTotal D w ∈ (σ.reindex g).M := by
    intro w hw hm
    refine ⟨hm.1, fun i => ?_⟩
    show (σ.I i).a (g i 0) _ < _ ∧ _ < (σ.I i).b (g i (Fin.last _)) _
    have hb := σ.subset_box _ hm.1 i
    by_cases hi : i = 1
    · subst hi
      obtain ⟨c0, c1⟩ := h.cut (paramHeight w)
      have hW := hD.width_pos 1 (paramHeight w)
      have e : (toBox w.1).2.1 = w.1 1 := rfl
      simp only [U, mem_ofPred_eq, e] at hw
      have he : (boxTotal D w).2.1 1 =
          D.left 1 (paramHeight w) + D.width 1 (paramHeight w) * ((w.1 1 + 1) / 2) := rfl
      rcases hg with ⟨rfl, e0, e1⟩ | ⟨rfl, e0, e1⟩ <;> rw [e0, e1] <;>
        refine ⟨?_, ?_⟩
      · exact hb.1
      · rw [he]
        have := mul_lt_mul_of_pos_left (show (w.1 1 + 1) / 2 < 1 / 2 by linarith [hw.2]) hW
        exact lt_of_lt_of_le (show _ < D.left 1 (paramHeight w) + D.width 1 (paramHeight w) / 2
          by linarith) c1
      · rw [he]
        have := mul_lt_mul_of_pos_left (show 1 / 2 < (w.1 1 + 1) / 2 by linarith [hw.1]) hW
        exact lt_of_le_of_lt c0
          (show D.left 1 (paramHeight w) + D.width 1 (paramHeight w) / 2 < _ by linarith)
      · exact hb.2
    · obtain ⟨e0, e1⟩ := hkeeps i hi
      rw [e0, e1]
      exact hb
  obtain ⟨hh, hy, hbt, -⟩ := half_coords D a x u
  set z : EuclideanThree × ℝ := (inHalf a x, u)
  have hU : z ∈ U := by
    show (toBox (inHalf a x)).2.1 ∈ Ioo (2 * a - 1) (2 * a)
    rw [hy]
    constructor <;> linarith [hbox.1, hbox.2]
  have hτiff : (x, u) ∈ chartFamily (D.half a) (σ.reindex g).M ↔
      z ∈ chartFamily D (σ.reindex g).M := by
    simp only [chartFamily, mem_ofPred_eq, hbt, z, hh]
  have hiff : (x, u) ∈ chartFamily (D.half a) (σ.reindex g).M ↔ z ∈ chartFamily D σ.M :=
    hτiff.trans ⟨fun hw => ⟨hw.1.1, hw.2⟩, fun hw => ⟨hmem z hU hw, hw.2⟩⟩
  refine ⟨hiff, fun hx => ?_⟩
  have hz := hiff.1 hx
  have hzτ := hτiff.1 hx
  have hr := isNormalRows_tangleRows σ
  have hr' := isNormalRows_tangleRows (σ.reindex g)
  have hrow : chartRow D (tangleRows (σ.reindex g)) z = chartRow D (tangleRows σ) z :=
    funext fun b => funext fun i => by
      simp only [chartRow, tangleRows_reindex g σ (hmem z hU hz)]
  have hcov : rowCovector D (tangleRows (σ.reindex g)) z = rowCovector D (tangleRows σ) z := by
    simp only [rowCovector, hrow]
  obtain ⟨ht, h1⟩ := (hchart.isCurveFamily rfl).unitTangent_spec
    (hr'.orientsFibres hchart rfl) hzτ
  have ev : readTangent (σ.reindex g) D z = readTangent σ D z :=
    (hD.isCurveFamily rfl).eq_unitTangent (hr.orientsFibres hD rfl) hz
      (fun c F hF => ht c F (hF.congr_inter hopen hU (Set.ext fun w => and_congr_left fun hw =>
        ⟨fun hw' => ⟨hmem w hw hw', hw'.2⟩, fun hw' => ⟨hw'.1.1, hw'.2⟩⟩)))
      (hcov ▸ h1)
  have eν : readFraming (σ.reindex g) D z = readFraming σ D z := by
    simp only [readFraming, rowFraming, hrow]
  have ha : ∀ i, 0 < (![1, 1 / 2, 1] : Fin 3 → ℝ) i := fun i => by
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;> simp
  obtain ⟨⟨c, hc, hv⟩, s, hs⟩ := hr'.exists_change hchart hhalf rfl ha
    (toBox.symm (0, 2 * a - 1 / 2, 0)) (g := id) isOpen_univ
    (fun y w _ => (half_coords D a y w).2.2.1) (fun y w _ => (half_coords D a y w).2.2.2)
    (mem_univ (height x)) hx hzτ
  change _ = c • readTangent (σ.reindex g) D z at hv
  change _ = readFraming (σ.reindex g) D z + s • readTangent (σ.reindex g) D z at hs
  rw [ev] at hv hs
  rw [eν] at hs
  set v' := scaleCoords ![1, 1 / 2, 1] (readTangent (σ.reindex g) (D.half a) (x, u))
  have hv' : v' = c • readTangent σ D z := hv
  have hvz : readTangent σ D z = c⁻¹ • v' := by
    rw [hv', smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨⟨c⁻¹, inv_pos.2 hc, hvz⟩, ⟨-(s * c⁻¹), ?_⟩, fun t e => ?_⟩
  · rw [show scaleCoords ![1, 1 / 2, 1] (readFraming (σ.reindex g) (D.half a) (x, u)) = _ from hs,
      hv', smul_smul, neg_mul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    module
  · set ez : EuclideanThree := toBox.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ))
    have hscale : v' = t • ez := by
      show scaleCoords _ _ = _
      rw [e]
      refine PiLp.ext fun i => ?_
      obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
        simp [scaleCoords_apply, ez, toBox]
    have hpos' := ((hhalf.isCurveFamily rfl).unitTangent_spec
      (hr'.orientsFibres hhalf rfl) hx).2
    have hσ := ((hD.isCurveFamily rfl).unitTangent_spec (hr.orientsFibres hD rfl) hz).2
    change rowCovector (D.half a) (tangleRows (σ.reindex g)) (x, u)
      (readTangent (σ.reindex g) (D.half a) (x, u)) = 1 at hpos'
    change rowCovector D (tangleRows σ) z (readTangent σ D z) = 1 at hσ
    rw [hscale] at hvz
    rw [hvz, map_smul, map_smul] at hσ
    rw [e, map_smul] at hpos'
    have hC : rowCovector (D.half a) (tangleRows (σ.reindex g)) (x, u) ez =
        1 / 2 * rowCovector D (tangleRows σ) z ez := by
      rw [← hcov]
      have hrow' : ∀ b i, chartRow (D.half a) (tangleRows (σ.reindex g)) (x, u) b i =
          (![1, 1 / 2, 1] : Fin 3 → ℝ) i * chartRow D (tangleRows (σ.reindex g)) z b i :=
        fun b i => by
          simp only [chartRow, (half_coords D a x u).2.2.1, (half_coords D a x u).2.2.2 i]
          ring
      simp only [rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three, cross_apply, hrow']
      simp [ez, toBox]
      ring
    simp only [smul_eq_mul] at hσ hpos'
    change t * rowCovector (D.half a) (tangleRows (σ.reindex g)) (x, u) ez = 1 at hpos'
    rw [hC] at hpos'
    have hne : t * rowCovector D (tangleRows σ) z ez ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hσ
      exact zero_ne_one hσ
    have hcr : c⁻¹ = 1 / 2 := mul_right_cancel₀ hne (by linear_combination hσ - hpos')
    rw [hvz, hcr]

/-- **The family consists of the blocks of its halves**, with the tangents equal at rests. -/
theorem blocks (hD : IsPathChart σ.I D) (x : EuclideanThree) (u : ℝ) :
    let e : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ) := contDiff_const
    let M₁ := chartFamily (D.half 0) (σ.reindex g₁).M
    let M₂ := chartFamily (D.half (1 / 2)) (σ.reindex g₂).M
    let bv := blockField e (fun _ => (stackScale 0).2) (readTangent (σ.reindex g₁) (D.half 0))
      (readTangent (σ.reindex g₂) (D.half (1 / 2))) u u (x, u)
    let bν := blockField e (fun _ => 1) (readFraming (σ.reindex g₁) (D.half 0))
      (readFraming (σ.reindex g₂) (D.half (1 / 2))) u u (x, u)
    ((x, u) ∈ chartFamily D σ.M ↔ (x, u) ∈ blockFamily e M₁ M₂ u u) ∧
      ((x, u) ∈ chartFamily D σ.M → (∃ c : ℝ, 0 < c ∧ readTangent σ D (x, u) = c • bv) ∧
        (∃ s : ℝ, readFraming σ D (x, u) = bν + s • bv) ∧
        ∀ t : ℝ, bv = t • toBox.symm (0, 0, 1) → readTangent σ D (x, u) = bv) := by
  intro e M₁ M₂ bv bν
  set A := lowerBlock (fun _ : ℝ => (0 : ℝ)) e
  set B := upperBlock (fun _ : ℝ => (0 : ℝ)) e
  have h0 : slideAmount 0 = 0 ∧ stretchAmount 0 = 0 :=
    ⟨Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)⟩
  have hscale : stackScale 0 = (1, 1 / 2) := by simp [stackScale, h0]
  have hstretch : ∀ w, A.stretch u w = scaleCoords ![1, 1 / 2, 1] w ∧
      B.stretch u w = scaleCoords ![1, 1 / 2, 1] w := fun w => by
    constructor <;> refine PiLp.ext fun i => ?_ <;>
      obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
      simp [A, B, BlockMove.stretch, lowerBlock, upperBlock, hscale, scaleCoords_apply, toBox] <;>
      rfl
  have hpre : inHalf 0 (A.pre (fun _ => u) (x, u)).1 = x ∧
      inHalf (1 / 2) (B.pre (fun _ => u) (x, u)).1 = x ∧
      (toBox (A.pre (fun _ => u) (x, u)).1).2.1 = 2 * (toBox x).2.1 + 1 ∧
      (toBox (B.pre (fun _ => u) (x, u)).1).2.1 = 2 * (toBox x).2.1 - 1 := by
    refine ⟨toBox.injective ?_, toBox.injective ?_, ?_, ?_⟩
    · rw [toBox_inHalf, A.height_pre]
      simp only [A, BlockMove.pre, BlockMove.back, lowerBlock, hscale, h0, toBox.apply_symm_apply]
      refine Prod.ext ?_ (Prod.ext ?_ (toBox_snd_snd x).symm) <;> simp
    · rw [toBox_inHalf, B.height_pre]
      simp only [B, BlockMove.pre, BlockMove.back, upperBlock, hscale, h0, toBox.apply_symm_apply]
      refine Prod.ext ?_ (Prod.ext ?_ (toBox_snd_snd x).symm) <;> simp
      ring
    · simp only [A, BlockMove.pre, BlockMove.back, lowerBlock, hscale, h0, toBox.apply_symm_apply]
      ring
    · simp only [B, BlockMove.pre, BlockMove.back, upperBlock, hscale, h0, toBox.apply_symm_apply]
      ring
  obtain ⟨hA, hB, hya, hyb⟩ := hpre
  set xa := (A.pre (fun _ => u) (x, u)).1
  set xb := (B.pre (fun _ => u) (x, u)).1
  have hcut : (x, u) ∈ chartFamily D σ.M → (toBox x).2.1 ≠ 0 := fun hx h1 => by
    refine not_mem_slab_of_ne_two σ.toPBordSimplex (i := 1) (by decide) hx.1 j ?_
    have hc : (boxTotal D (x, u)).2.1 1 =
        D.left 1 (paramHeight (x, u)) + D.width 1 (paramHeight (x, u)) / 2 := by
      have h1' : x 1 = 0 := h1
      simp [boxTotal, boxCoord, h1']
      ring
    rw [hc]
    exact h.cut (paramHeight (x, u))
  have hD₁ := (h.isPathChart_half (.inl ⟨rfl, h.lower⟩) h.keeps₁ h.onto₁ hD).1
  have hD₂ := (h.isPathChart_half (.inr ⟨rfl, h.upper⟩) h.keeps₂ h.onto₂ hD).1
  have mem₁ : (x, u) ∈ A.family (fun _ => u) M₁ → (toBox x).2.1 < 0 := fun hm => by
    have := (hD₁.inside rfl hm).2
    change (toBox xa).2.1 ∈ _ at this
    rw [hya] at this
    linarith [this.2]
  have mem₂ : (x, u) ∈ B.family (fun _ => u) M₂ → 0 < (toBox x).2.1 := fun hm => by
    have := (hD₂.inside rfl hm).2
    change (toBox xb).2.1 ∈ _ at this
    rw [hyb] at this
    linarith [this.1]
  have lower : (toBox x).2.1 ∈ Ioo (-1 : ℝ) 0 → _ := fun hy =>
    h.fields_half (a := 0) (x := xa) (u := u) (.inl ⟨rfl, h.lower⟩) h.keeps₁ h.onto₁ hD
      (by rw [hya]; constructor <;> linarith [hy.1, hy.2])
  have upper : (toBox x).2.1 ∈ Ioo (0 : ℝ) 1 → _ := fun hy =>
    h.fields_half (a := 1 / 2) (x := xb) (u := u) (.inr ⟨rfl, h.upper⟩) h.keeps₂ h.onto₂ hD
      (by rw [hyb]; constructor <;> linarith [hy.1, hy.2])
  have hiff : (x, u) ∈ chartFamily D σ.M ↔ (x, u) ∈ blockFamily e M₁ M₂ u u := by
    constructor
    · intro hx
      have hb := (hD.inside rfl hx).2
      rcases lt_or_gt_of_ne (hcut hx) with hlt | hgt
      · exact .inl ((lower ⟨hb.1, hlt⟩).1.2 (by rwa [hA]))
      · exact .inr ((upper ⟨hgt, hb.2⟩).1.2 (by rwa [hB]))
    · rintro (hm | hm)
      · have hb := (hD₁.inside rfl hm).2
        change (toBox xa).2.1 ∈ _ at hb
        rw [hya] at hb
        have := (lower ⟨by linarith [hb.1], mem₁ hm⟩).1.1 hm
        rwa [hA] at this
      · have hb := (hD₂.inside rfl hm).2
        change (toBox xb).2.1 ∈ _ at hb
        rw [hyb] at hb
        have := (upper ⟨mem₂ hm, by linarith [hb.2]⟩).1.1 hm
        rwa [hB] at this
  refine ⟨hiff, fun hx => ?_⟩
  have key : ∀ {w w' ν ν' : EuclideanThree} (S : EuclideanThree → EuclideanThree),
      (∃ c : ℝ, 0 < c ∧ w = c • scaleCoords ![1, 1 / 2, 1] w') →
      (∃ s : ℝ, ν = scaleCoords ![1, 1 / 2, 1] ν' + s • scaleCoords ![1, 1 / 2, 1] w') →
      (∀ t : ℝ, w' = t • toBox.symm (0, 0, 1) → w = (1 / 2 : ℝ) • t • toBox.symm (0, 0, 1)) →
      (∀ z, S z = scaleCoords ![1, 1 / 2, 1] z) →
      (∃ c : ℝ, 0 < c ∧ w = c • ((1 / 2 : ℝ) • S w')) ∧
        (∃ s : ℝ, ν = S ν' + s • ((1 / 2 : ℝ) • S w')) ∧
        ∀ t : ℝ, (1 / 2 : ℝ) • S w' = t • toBox.symm (0, 0, 1) → w = (1 / 2 : ℝ) • S w' := by
    rintro w w' ν ν' S ⟨c, hc, e1⟩ ⟨s, e2⟩ hz hS
    simp only [hS, smul_smul]
    refine ⟨⟨c * 2, by positivity, ?_⟩, ⟨s * 2, ?_⟩, fun t ht => ?_⟩
    · rw [e1]; norm_num [mul_assoc]
    · rw [e2]; norm_num [mul_assoc]
    · have hw : w' = (2 * t) • toBox.symm (0, 0, 1) := by
        refine PiLp.ext fun i => ?_
        have hi := congrArg (fun z : EuclideanThree => z i) ht
        obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
          simp [scaleCoords_apply, toBox] at hi ⊢ <;> linarith
      rw [hz _ hw, ht, smul_smul]
      ring_nf
  have hb := (hD.inside rfl hx).2
  rcases lt_or_gt_of_ne (hcut hx) with hlt | hgt
  · obtain ⟨hm, hf⟩ := lower ⟨hb.1, hlt⟩
    have hm' : (xa, u) ∈ M₁ := hm.2 (by rwa [hA])
    obtain ⟨f1, f2, f3⟩ := hf hm'
    rw [hA] at f1 f2 f3
    have hsq : (x, u) ∈ A.pre (fun _ => u) ⁻¹' squareSet := hD₁.inside rfl hm'
    have eb : ∀ (c : ℝ → ℝ) f₁ f₂, blockField e c f₁ f₂ u u (x, u) =
        c u • A.stretch u (f₁ (xa, u)) := fun c f₁ f₂ => if_pos hsq
    simp only [bv, bν, eb, hscale, one_smul]
    exact key (A.stretch u) f1 f2 f3 fun z => (hstretch z).1
  · obtain ⟨hm, hf⟩ := upper ⟨hgt, hb.2⟩
    have hm' : (xb, u) ∈ M₂ := hm.2 (by rwa [hB])
    obtain ⟨f1, f2, f3⟩ := hf hm'
    rw [hB] at f1 f2 f3
    have hsq : (x, u) ∉ A.pre (fun _ => u) ⁻¹' squareSet := fun h' => by
      have := h'.2
      change (toBox xa).2.1 ∈ _ at this
      rw [hya] at this
      linarith [this.2]
    have eb : ∀ (c : ℝ → ℝ) f₁ f₂, blockField e c f₁ f₂ u u (x, u) =
        c u • B.stretch u (f₂ (xb, u)) := fun c f₁ f₂ => if_neg hsq
    simp only [bv, bν, eb, hscale, one_smul]
    exact key (B.stretch u) f1 f2 f3 fun z => (hstretch z).2

/-- **Configurations are stacks.** -/
theorem isEndOf (hD : IsReading σ.I D) {q : ℝ × ℝ}
    (hq : ∃ m, D.level q ∈ Icc ((σ.I 2).a m (D.point q)) ((σ.I 2).b m (D.point q)))
    {m n : ℕ} {P : PointConfig m} {Q : PointConfig n}
    (hP : IsEndOf (σ.reindex g₁) (D.half 0) q P)
    (hQ : IsEndOf (σ.reindex g₂) (D.half (1 / 2)) q Q) : IsEndOf σ D q (P.stack Q) := by
  set E := D.rest q
  have hE : IsPathChart σ.I E := (hD.rest hq).toIsPathChart
  have hb := fun (x : EuclideanThree) (u : ℝ) => (h.rest q).blocks hE x u
  have hP' : P.IsAlong (Ioo (-1) 2) (chartFamily (E.half 0) (σ.reindex g₁).M)
      (readTangent (σ.reindex g₁) (E.half 0)) (readFraming (σ.reindex g₁) (E.half 0)) := hP
  have hQ' : Q.IsAlong (Ioo (-1) 2) (chartFamily (E.half (1 / 2)) (σ.reindex g₂).M)
      (readTangent (σ.reindex g₂) (E.half (1 / 2)))
      (readFraming (σ.reindex g₂) (E.half (1 / 2))) := hQ
  have hal := fun u : ℝ => isAlong_blockFamily (c := 0) (u₁ := u) (u₂ := u) hP' hQ'
    (R := P.stack Q) fun i => ⟨rfl, rfl, rfl⟩
  refine ⟨fun y hy => ?_, fun y hm hy i hi => ?_⟩
  · obtain ⟨x, u⟩ := y
    exact (hb x u).1.trans ((hal u).1 (x, u) hy)
  · obtain ⟨x, u⟩ := y
    obtain ⟨e1, e2⟩ := (hal u).2 (x, u) ((hb x u).1.1 hm) hy i hi
    obtain ⟨-, ⟨s, hs⟩, hv⟩ := (hb x u).2 hm
    have hv' := hv _ e1
    refine ⟨hv'.trans e1, ?_⟩
    rw [e1, e2] at hs
    have hwait := height_readFraming (σ := σ) (D := E) (y := (x, u)) rfl
    have := congrArg height hs
    rw [hwait, map_add, map_smul, map_smul, ← toBox_snd_snd, ← toBox_snd_snd,
      toBox.apply_symm_apply, toBox.apply_symm_apply] at this
    have hs0 : s = 0 := by
      have h' : s * (P.stack Q).speed i = 0 := by simpa using this.symm
      exact (mul_eq_zero.1 h').resolve_right ((P.stack Q).speed_ne i)
    rw [hs0, zero_smul, add_zero] at hs
    exact hs

variable {m n m' n' : ℕ} {P : PointConfig m} {Q : PointConfig n} {P' : PointConfig m'}
  {Q' : PointConfig n'} {S : Straightening P} {T : Straightening Q} {S' : Straightening P'}
  {T' : Straightening Q'}

/-- **Classes are tensor products** of the classes read along the halves. -/
theorem heq_tensor {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {f : FramedHom (S.stack T).word (S'.stack T').word}
    (hf : ReadsAs σ D (S.stack T) (S'.stack T') u f) {f₁ : FramedHom S.word S'.word}
    (h₁ : ReadsAs (σ.reindex g₁) (D.half 0) S S' u f₁) {f₂ : FramedHom T.word T'.word}
    (h₂ : ReadsAs (σ.reindex g₂) (D.half (1 / 2)) T T' u f₂) :
    HEq f (FramedHom.tensor f₁ f₂) := by
  have hb := fun x : EuclideanThree => h.blocks hf.1.toIsPathChart x u
  refine hf.2.eq_stack hu h₁.2 h₂.2 (fun x _ => (hb x).1) fun x hx _ => ?_
  obtain ⟨h1, h2, -⟩ := (hb x).2 ((hb x).1.2 hx)
  exact ⟨h1, h2⟩

end IsStackSplit

end HigherFusion.Ribbon
