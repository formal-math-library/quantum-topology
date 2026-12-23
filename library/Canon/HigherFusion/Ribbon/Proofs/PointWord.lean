import Canon.HigherFusion.Ribbon.Proofs.EndedVertices
import Canon.HigherFusion.Ribbon.Proofs.TwistClause

/-!
# The word of the framed point

The configuration of the positively oriented framed point is one upward point in the middle, so
the word of the vertex that reads it is one upward strand.

## Main results

* `HigherFusion.Ribbon.pointConfig_of_hasConfig`: the configuration.
* `HigherFusion.nonempty_iso_endWord_point`: the word.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat HigherTangle
open scoped Matrix

noncomputable section

namespace HigherFusion.Ribbon

variable {k : Fin 3 → ℕ} {g : ∀ a : Fin 3, Fin (k a + 1) →o Fin (pointCell.len a + 1)} {m : ℕ}
  {P : PointConfig m}

/-- **The configuration of the framed point** is one upward point. -/
theorem pointConfig_of_hasConfig (hg : KeepsFrame g) {i : Fin (k 2 + 1)}
    (hP : HasConfig ((OrientedTangSimplex.point 0).reindex g) (ExtSimplex.vertex 0) i P) :
    m = 1 ∧ ∀ j, 0 < P.speed j := by
  set σ : OrientedTangSimplex k 0 := (OrientedTangSimplex.point 0).reindex g
  set p : ExtSimplex 0 := ExtSimplex.vertex 0
  set D := restAt σ.I p i
  have h2 : ∀ a, g 2 a = 0 := fun a => Subsingleton.elim (α := Fin 1) _ _
  have hI : ∀ a, σ.I a = (standardIntervals (pointCell.len a) 0).reindex (g a) := fun _ => rfl
  have hw : ∀ b : Fin 2, 0 < frameWidth (σ.I b.castSucc) p := fun b => frameWidth_pos _ _
  have hc : ∀ b : Fin 2, frameLeft (σ.I b.castSucc) p + frameWidth (σ.I b.castSucc) p / 2 = 0 := by
    intro b
    have hb : pointCell.len b.castSucc = 1 := by fin_cases b <;> rfl
    simp only [frameLeft, frameWidth, hI, IntSimplex.reindex, standardIntervals, (hg b).1, (hg b).2,
      Fin.val_zero, Fin.val_last, hb]
    norm_num
    ring
  have hlevel : middle (σ.I 2) i p = -2 := by
    simp only [middle, hI, IntSimplex.reindex, standardIntervals, h2, Fin.val_zero]
    norm_num
  have hcoord : ∀ y : EuclideanThree × ℝ, boxTotal D y = (0,
      ![frameLeft (σ.I 0) p + frameWidth (σ.I 0) p * y.1 0,
        frameLeft (σ.I 1) p + frameWidth (σ.I 1) p * ((y.1 1 + 1) / 2), -2], p) := fun y => by
    refine Prod.ext rfl (Prod.ext (funext fun a => ?_) rfl)
    fin_cases a <;> simp [boxTotal, boxCoord, D, restAt, hlevel]
  -- the family is the vertical line over the centre
  have hmem : ∀ y : EuclideanThree × ℝ, height y.1 ∈ Ioo (-1 : ℝ) 2 →
      (y ∈ chartFamily D σ.M ↔ y.1 0 = 1 / 2 ∧ y.1 1 = 0) := fun y hy => by
    refine (and_iff_left hy).trans ?_
    rw [hcoord]
    have w0 := hw 0
    have w1 := hw 1
    have c0 := hc 0
    have c1 := hc 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at w0 w1 c0 c1
    constructor
    · rintro ⟨⟨-, hz, -⟩, -⟩
      have z0 := hz 0
      have z1 := hz 1
      simp at z0 z1
      constructor <;> nlinarith
    · rintro ⟨e0, e1⟩
      have z0 : frameLeft (σ.I 0) p + frameWidth (σ.I 0) p * y.1 0 = 0 := by rw [e0]; linarith
      have z1 : frameLeft (σ.I 1) p + frameWidth (σ.I 1) p * ((y.1 1 + 1) / 2) = 0 := by
        rw [e1]; linarith
      have hbox : ∀ a : Fin 3, (standardIntervals (pointCell.len a) 0).a 0 p <
            ![0, 0, (-2 : ℝ)] a ∧
          ![0, 0, (-2 : ℝ)] a < (standardIntervals (pointCell.len a) 0).b (Fin.last _) p := by
        intro a
        fin_cases a <;> simp [standardIntervals, show pointCell.len = ![1, 1, 0] from rfl]
        all_goals norm_num
      rw [z0, z1]
      refine ⟨⟨rfl, fun b => ?_, hbox⟩, fun a => ?_⟩
      · fin_cases b <;> rfl
      · show (σ.I a).a 0 p < _ ∧ _ < (σ.I a).b (Fin.last (k a)) p
        have key : ∀ a, g a 0 = 0 ∧ g a (Fin.last _) = Fin.last _ := fun a => by
          fin_cases a
          · exact hg 0
          · exact hg 1
          · exact ⟨Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _⟩
        simpa [hI, IntSimplex.reindex, (key a).1, (key a).2] using hbox a
  have hheight : ∀ a b c : ℝ, height (toBox.symm (a, b, c)) = c := fun _ _ _ => rfl
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hpt : ∀ j, P.point j = (1 / 2, 0) := fun j => by
    have hy : height (P.above j 0) ∈ Ioo (-1 : ℝ) 2 := by rwa [PointConfig.above, hheight]
    have h := (hmem (P.above j 0, 0) hy).1
      ((hP.1 _ hy).2 ⟨j, by simp [PointConfig.above, hheight]⟩)
    exact Prod.ext h.1 h.2
  have : Subsingleton (Fin m) := ⟨fun j j' => P.point_injective ((hpt j).trans (hpt j').symm)⟩
  let y : EuclideanThree × ℝ := (toBox.symm (1 / 2, 0, 0), 0)
  have hyh : height y.1 ∈ Ioo (-1 : ℝ) 2 := by rwa [hheight]
  have hy : y ∈ chartFamily D σ.M := (hmem y hyh).2 ⟨rfl, rfl⟩
  obtain ⟨j, hj⟩ := (hP.1 y hyh).1 hy
  refine ⟨?_, fun j' => ?_⟩
  · exact le_antisymm (by simpa using Fintype.card_le_one_iff_subsingleton.2 this) j.pos
  rw [Subsingleton.elim j' j]
  obtain ⟨hv, -⟩ := hP.2 y hy hyh j hj
  have hrD := isReading_restAt σ.I p i
  obtain ⟨-, hone⟩ := (hrD.toIsPathChart.isCurveFamily rfl).unitTangent_spec
    ((isNormalRows_tangleRows σ).orientsFibres hrD.toIsPathChart rfl) hy
  change rowCovector D (tangleRows σ) y (readTangent σ D y) = 1 at hone
  have hrow : chartRow D (tangleRows σ) y =
      ![![frameWidth (σ.I 0) p, 0, 0], ![0, frameWidth (σ.I 1) p / 2, 0]] := by
    funext a b
    have hx : boxTotal D y ∈ σ.M := hy.1
    simp only [chartRow, tangleRows, σ, OrientedTangSimplex.reindex_normal g _ hx]
    let proj : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun b : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b.castSucc
    rw [show (OrientedTangSimplex.point 0).normal (boxTotal D y) = proj from
      Set.indicator_of_mem (s := (TangSimplex.point 0 2 1 pointCell.len 0).M) hx.1 fun _ => proj]
    fin_cases a <;> fin_cases b <;> simp [proj, pathFactor, D, restAt, σ]
  rw [show readTangent σ D y = _ from hv, rowCovector, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, hrow] at hone
  simp [dotProduct, Fin.sum_univ_three, cross_apply, toBox] at hone
  have := mul_pos (hw 0) (hw 1)
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at this
  nlinarith

/-- A straightening of one upward point has the word of one upward strand. -/
theorem word_of_single {Q : PointConfig 1} (hQ : 0 < Q.speed 0) (S : Straightening Q) :
    S.word = [false] := by
  simp [Straightening.word, Finset.univ_unique, Finset.sort_singleton, not_lt.2 hQ.le]

end HigherFusion.Ribbon

namespace HigherFusion

/-- **The word of the framed point** is one upward strand. -/
theorem nonempty_iso_endWord_point :
    Nonempty (Ribbon.endWord (squareColumn.app (op ⦋0⦌)
      ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) OrientedTang.onCells.point)) ≅
        TangleB.FT.of [false]) := by
  set x : OrientedTangSimplex (Ribbon.columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0 := squareColumn.app (op ⦋0⦌)
    ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) OrientedTang.onCells.point)
  have key : ∀ {m : ℕ} {P : Ribbon.PointConfig m}, m = 1 → (∀ j, 0 < P.speed j) →
      ∀ S : Ribbon.Straightening P, S.word = [false] := by
    rintro _ P rfl hs S
    exact Ribbon.word_of_single (hs 0) S
  obtain ⟨h₁, h₂⟩ := Ribbon.pointConfig_of_hasConfig (g := squareSelect)
    keepsFrame_squareSelect (Ribbon.endData x).hasConfig
  exact ⟨eqToIso (congrArg TangleB.FT.of (key h₁ h₂ _))⟩

end HigherFusion

end
