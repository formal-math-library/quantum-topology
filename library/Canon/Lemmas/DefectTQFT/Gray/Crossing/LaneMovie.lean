import Canon.Lemmas.DefectTQFT.Gray.Drawing.BulkIntervals
import Canon.Lemmas.DefectTQFT.Gray.Drawing.StepShare
import Canon.Lemmas.DefectTQFT.Gray.Frame.Movie

/-!
# Movies of two lanes in the time of the steps

A movie of two lanes shows a front sequence and a back one, each at a time of its own that
decreases along the middle axis; it only sees the share of the steps that is done. Two such movies
with the same shares at the two ends differ by a homeomorphism of the cube that keeps faces, lines
and marks, whatever their heights and times in between, and two heights that show the same marks
can be blended.

## Main definitions and results

* `DefectTQFT.laneMovie`, `DefectTQFT.IsLaneFrame`.
* `DefectTQFT.IsLaneFrame.exists_map`.
* `DefectTQFT.laneMovie_eq_of_between`.
-/

noncomputable section

open Set Function

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  (X : StepSequence G f f') (Y : StepSequence G g g')

/-- The numbers of steps of the two lanes: the back one is lane `0`. -/
def laneLength (l : ℕ) : ℕ := if l = 0 then Y.gens.length else X.gens.length

/-- A sequence as a cell read at a share of its steps. -/
def shareCell {p q : D.Label 3} {k k' : SurfaceWord A.data p q} (Z : StepSequence G k k')
    (r : Fin 3 → ℝ) : Mark D.Label :=
  Z.drawingAt glyph (invFun (stepShare Z.gens.length) (r 1)) (r 0)

/-- The two lanes read at shares of their steps. -/
def shareCells (l : ℕ) : (Fin 3 → ℝ) → Mark D.Label :=
  if l = 0 then shareCell glyph Y else shareCell glyph X

/-- The movie of two lanes with height `h` and times `σ`. -/
def laneMovie (h : ℝ × ℝ × ℝ → ℝ) (σ : ℕ → ℝ × ℝ → ℝ) : (Fin 3 → ℝ) → Mark D.Label :=
  movieMark 1 (shareCells glyph X Y) (fun l => stepShare (laneLength X Y l)) h σ

/-- A height and times of a movie of two lanes: the times decrease along the middle axis from
before the first step to after the last, and all is steady near the two ends. -/
structure IsLaneFrame (h : ℝ × ℝ × ℝ → ℝ) (σ : ℕ → ℝ × ℝ → ℝ) : Prop
    extends IsMovieHeight 1 h where
  time : ∀ l ≤ 1, IsPiecewiseAffine (σ l)
  time_anti : ∀ l ≤ 1, ∀ z, StrictAnti fun y => σ l (y, z)
  time_zero : ∀ l ≤ 1, ∀ z, (laneLength X Y l : ℝ) + 1 / 8 ≤ σ l (0, z)
  time_one : ∀ l ≤ 1, ∀ z, σ l (1, z) ≤ -(1 / 8)
  steady : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ y z, (∀ x, h (x, y, z) =
    h (x, y, max ε (min (1 - ε) z))) ∧ ∀ l ≤ 1, σ l (y, z) = σ l (y, max ε (min (1 - ε) z))

variable {X Y} {h h' : ℝ × ℝ × ℝ → ℝ} {σ σ' : ℕ → ℝ × ℝ → ℝ}

/-- A cell read at the share done by a time shows the diagram at this time. -/
theorem shareCell_stepShare {p q : D.Label 3} {k k' : SurfaceWord A.data p q}
    (Z : StepSequence G k k') (x t w : ℝ) :
    shareCell glyph Z ![x, stepShare Z.gens.length t, w] = Z.drawingAt glyph t x :=
  Z.drawingAt_congr_share glyph (invFun_eq (f := stepShare Z.gens.length) ⟨t, rfl⟩) x

/-- A movie of two lanes shows the front diagram above `3 / 2` and the back one below. -/
theorem laneMovie_apply (q : Fin 3 → ℝ) : laneMovie glyph X Y h σ q =
    if 3 / 2 ≤ h (q 0, q 1, q 2) then X.drawingAt glyph (σ 1 (q 1, q 2)) (h (q 0, q 1, q 2) - 2)
    else Y.drawingAt glyph (σ 0 (q 1, q 2)) (h (q 0, q 1, q 2)) := by
  simp only [laneMovie, movieMark, laneMark_succ, laneMark_zero, shareCells, laneLength,
    Nat.cast_zero, mul_zero, zero_add, one_ne_zero, if_true, if_false, shareCell_stepShare]

/-- Only the shares matter. -/
theorem laneMovie_congr {q q' : Fin 3 → ℝ}
    (eh : h' (q' 0, q' 1, q' 2) = h (q 0, q 1, q 2))
    (eσ : ∀ l ≤ 1, stepShare (laneLength X Y l) (σ' l (q' 1, q' 2)) =
      stepShare (laneLength X Y l) (σ l (q 1, q 2))) :
    laneMovie glyph X Y h' σ' q' = laneMovie glyph X Y h σ q := by
  simp only [laneMovie_apply, eh]
  split_ifs
  exacts [X.drawingAt_congr_share glyph (eσ 1 le_rfl) _,
    Y.drawingAt_congr_share glyph (eσ 0 zero_le_one) _]

/-- Cells of shares show bulks beside the unit interval, whatever the share. -/
theorem shareCells_outside (l : ℕ) {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) (v v' w : ℝ) :
    shareCells glyph X Y l ![x, v, w] = shareCells glyph X Y l ![x, v', w] ∧
      (shareCells glyph X Y l ![x, v, w]).stratum.1 = 3 := by
  have key : ∀ {p q : D.Label 3} {k k' : SurfaceWord A.data p q} (Z : StepSequence G k k'),
      shareCell glyph Z ![x, v, w] = shareCell glyph Z ![x, v', w] ∧
        (shareCell glyph Z ![x, v, w]).stratum.1 = 3 := fun {_ _ _ _} Z => by
    simp only [shareCell, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hx with hx | hx
    · rw [(Z.drawingAt_outside glyph _ x).2 hx, (Z.drawingAt_outside glyph _ x).2 hx]
      exact ⟨rfl, rfl⟩
    · rw [(Z.drawingAt_outside glyph _ x).1 hx, (Z.drawingAt_outside glyph _ x).1 hx]
      exact ⟨rfl, rfl⟩
  unfold shareCells
  split_ifs <;> exact key _

variable {glyph} (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- Between two heights that show the same marks along the first axis all show the same. -/
theorem laneMovie_eq_of_between {y z y' z' : ℝ} (hm : StrictMono fun x => h (x, y, z))
    (hs : Surjective fun x => h (x, y, z)) (hm' : StrictMono fun x => h' (x, y', z'))
    (eσ : ∀ l ≤ 1, stepShare (laneLength X Y l) (σ' l (y', z')) =
      stepShare (laneLength X Y l) (σ l (y, z)))
    (e : ∀ x, laneMovie glyph X Y h σ ![x, y, z] = laneMovie glyph X Y h' σ' ![x, y', z'])
    {h'' : ℝ × ℝ × ℝ → ℝ} {σ'' : ℕ → ℝ × ℝ → ℝ} {q : Fin 3 → ℝ}
    (hq : h'' (q 0, q 1, q 2) ∈ uIcc (h (q 0, y, z)) (h' (q 0, y', z')))
    (eσ'' : ∀ l ≤ 1, stepShare (laneLength X Y l) (σ'' l (q 1, q 2)) =
      stepShare (laneLength X Y l) (σ l (y, z))) :
    laneMovie glyph X Y h'' σ'' q = laneMovie glyph X Y h σ ![q 0, y, z] := by
  have hout : ∀ {p r : D.Label 3} {k k' : SurfaceWord A.data p r} (Z : StepSequence G k k') (t : ℝ),
      (∀ x, 3 / 2 ≤ x → Z.drawingAt glyph t x = .bulk p) ∧
        ∀ x ≤ (3 : ℝ) / 2 - 2, Z.drawingAt glyph t x = .bulk r := fun {_ _ _ _} Z t =>
    ⟨fun x hx => (Z.drawingAt_outside glyph t x).1 (by linarith),
      fun x hx => (Z.drawingAt_outside glyph t x).2 (by linarith)⟩
  set S : ℝ → Mark D.Label := fun u => if 3 / 2 ≤ u then X.drawingAt glyph (σ 1 (y, z)) (u - 2)
    else Y.drawingAt glyph (σ 0 (y, z)) u with hS
  have hsteady : IsBulkSteady S :=
    (X.isBulkSteady_drawingAt glyph hglyph _).ite (Y.isBulkSteady_drawingAt glyph hglyph _)
      (3 / 2) 2 (hout Y _).1 (hout X _).2
  have key : ∀ (k : ℝ × ℝ × ℝ → ℝ) (τ : ℕ → ℝ × ℝ → ℝ) (r : Fin 3 → ℝ),
      (∀ l ≤ 1, stepShare (laneLength X Y l) (τ l (r 1, r 2)) =
        stepShare (laneLength X Y l) (σ l (y, z))) →
      laneMovie glyph X Y k τ r = S (k (r 0, r 1, r 2)) := fun k τ r er => by
    rw [laneMovie_apply, hS]
    simp only
    split_ifs
    exacts [X.drawingAt_congr_share glyph (er 1 le_rfl) _,
      Y.drawingAt_congr_share glyph (er 0 zero_le_one) _]
  rw [key h'' σ'' q eσ'', key h σ ![q 0, y, z] fun _ _ => rfl]
  refine hsteady.eq_of_between hm hs hm' (fun x => ?_) hq
  have := e x
  rwa [key h σ ![x, y, z] fun _ _ => rfl, key h' σ' ![x, y', z'] eσ] at this

variable (glyph)

/-- Times may be made to be translations outside the unit interval without changing a share. -/
theorem exists_softTime {τ : ℝ × ℝ → ℝ} {m : ℕ} (hτ : IsPiecewiseAffine τ)
    (ha : ∀ z, StrictAnti fun y => τ (y, z)) (h0 : ∀ z, (m : ℝ) + 1 / 8 ≤ τ (0, z))
    (h1 : ∀ z, τ (1, z) ≤ -(1 / 8)) :
    ∃ Φ : ℝ → ℝ → ℝ, IsPiecewiseAffine (fun p : ℝ × ℝ => Φ p.1 (τ p)) ∧
      (∀ z, StrictAnti fun y => Φ y (τ (y, z))) ∧
      (∀ z, ∀ y ≤ 0, Φ y (τ (y, z)) = m + 1 / 8 - y) ∧
      (∀ z y, 1 ≤ y → Φ y (τ (y, z)) = 7 / 8 - y) ∧
      ∀ y z, stepShare m (Φ y (τ (y, z))) = stepShare m (τ (y, z)) := by
  let E : ℝ → ℝ → ℝ := fun y t => t + 9 * max 0 (-y) - 9 * max 0 (y - 1)
  let H : ℝ → ℝ := fun y => max ((m : ℝ) + 1 / 8 - y) ((m : ℝ) + 1 / 8 - y / 8)
  let L : ℝ → ℝ := fun y => min (7 / 8 - y) (-(1 / 8) + (1 - y) / 8)
  refine ⟨fun y t => max (min (E y t) (H y)) (L y), ?_, fun z y y' hy => ?_, fun z y hy => ?_,
    fun z y hy => ?_, fun y z => ?_⟩
  · have hy : IsPiecewiseAffine fun p : ℝ × ℝ => p.1 := IsPiecewiseAffine.fst
    have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ × ℝ => r := fun r => IsPiecewiseAffine.const r
    simp only [E, H, L, div_eq_mul_inv]
    exact ((((hτ.add (((c 0).max hy.neg).const_mul 9)).sub
      (((c 0).max (hy.sub (c 1))).const_mul 9))).min
      (((c _).sub hy).max ((c _).sub (hy.mul_const _)))).max
      (((c _).sub hy).min ((c _).add (((c 1).sub hy).mul_const _)))
  · have := ha z hy
    simp only [E, H, L]
    grind
  · have := (h0 z).trans ((ha z).antitone hy)
    simp only [E, H, L]
    grind
  · have := ((ha z).antitone hy).trans (h1 z)
    simp only [E, H, L]
    grind
  · simp only [(monotone_stepShare m).map_max, (monotone_stepShare m).map_min]
    have hlo := stepShare_nonneg m (τ (y, z))
    have hhi := stepShare_le m (τ (y, z))
    rcases le_total y 0 with hy | hy
    · have h₂ := (h0 z).trans ((ha z).antitone hy)
      rw [stepShare_of_ge (s := E y (τ (y, z))) (by simp only [E]; grind),
        stepShare_of_ge (s := H y) (by simp only [H]; grind),
        stepShare_of_ge (s := τ (y, z)) (by linarith), min_self, max_eq_left (stepShare_le m _)]
    rcases le_total 1 y with hy' | hy'
    · have h₂ := ((ha z).antitone hy').trans (h1 z)
      rw [stepShare_of_le m (s := E y (τ (y, z))) (by simp only [E]; grind),
        stepShare_of_le m (s := L y) (by simp only [L]; grind),
        stepShare_of_le m (s := τ (y, z)) (by linarith), min_eq_left (stepShare_nonneg m _),
        max_self]
    · rw [show E y (τ (y, z)) = τ (y, z) by simp only [E]; grind,
        stepShare_of_ge (s := H y) (by simp only [H]; grind),
        stepShare_of_le m (s := L y) (by simp only [L]; grind), min_eq_left hhi, max_eq_left hlo]

/-- A reparametrisation of a lane between two times with the same shares at both ends. -/
theorem exists_laneReparam {τ τ' : ℝ × ℝ → ℝ} {m : ℕ} (hτ : IsPiecewiseAffine τ)
    (ha : ∀ z, StrictAnti fun y => τ (y, z)) (h0 : ∀ z, (m : ℝ) + 1 / 8 ≤ τ (0, z))
    (h1 : ∀ z, τ (1, z) ≤ -(1 / 8)) (hτ' : IsPiecewiseAffine τ')
    (ha' : ∀ z, StrictAnti fun y => τ' (y, z)) (h0' : ∀ z, (m : ℝ) + 1 / 8 ≤ τ' (0, z))
    (h1' : ∀ z, τ' (1, z) ≤ -(1 / 8)) {ε : ℝ} (hε : 0 < ε)
    (heq : ∀ y z, z ≤ ε ∨ 1 - ε ≤ z → stepShare m (τ (y, z)) = stepShare m (τ' (y, z))) :
    ∃ β : ℝ × ℝ → ℝ, IsPiecewiseAffine β ∧ (∀ z, StrictMono fun y => β (y, z)) ∧
      (∀ z, ∀ y ≤ 0, β (y, z) = y) ∧ (∀ z y, 1 ≤ y → β (y, z) = y) ∧
      (∀ z, z = 0 ∨ z = 1 → ∀ y, β (y, z) = y) ∧
      ∀ y z, stepShare m (τ' (β (y, z), z)) = stepShare m (τ (y, z)) := by
  obtain ⟨Φ, p1, p2, p3, p4, p5⟩ := exists_softTime hτ ha h0 h1
  obtain ⟨Ψ, q1, q2, q3, q4, q5⟩ := exists_softTime hτ' ha' h0' h1'
  set u : ℝ × ℝ → ℝ := fun p => -Φ p.1 (τ p)
  set v : ℝ × ℝ → ℝ := fun p => -Ψ p.1 (τ' p)
  have hvm : ∀ z, StrictMono fun y => v (y, z) := fun z y y' hy => neg_lt_neg (q2 z hy)
  have hum : ∀ z, StrictMono fun y => u (y, z) := fun z y y' hy => neg_lt_neg (p2 z hy)
  have hvs : ∀ z, Surjective fun y => v (y, z) := fun z w =>
    mem_range_of_exists_le_of_exists_ge (q1.neg.continuous.comp (by fun_prop))
      ⟨min 0 w, by
        have := q3 z _ (min_le_left 0 w)
        simp only [v, this]
        linarith [min_le_right 0 w, m.cast_nonneg (α := ℝ)]⟩
      ⟨max 1 (w + 1), by
        have := q4 z _ (le_max_left 1 (w + 1))
        simp only [v, this]
        linarith [le_max_right 1 (w + 1)]⟩
  set raw : ℝ × ℝ → ℝ := fun p => fibreInverse v (u p, p.2)
  have hraw : ∀ y z, v (raw (y, z), z) = u (y, z) := fun y z =>
    apply_fibreInverse (f := v) hvs _ _
  have hrm : ∀ z, StrictMono fun y => raw (y, z) := fun z y y' hy => by
    refine (hvm z).lt_iff_lt.1 ?_
    show v (raw (y, z), z) < v (raw (y', z), z)
    rw [hraw, hraw]
    exact hum z hy
  have r0 : ∀ z, ∀ y ≤ 0, raw (y, z) = y := fun z y hy => by
    refine (hvm z).injective ?_
    show v (raw (y, z), z) = v (y, z)
    rw [hraw]
    simp only [u, v, p3 z y hy, q3 z y hy]
  have r1 : ∀ z y, 1 ≤ y → raw (y, z) = y := fun z y hy => by
    refine (hvm z).injective ?_
    show v (raw (y, z), z) = v (y, z)
    rw [hraw]
    simp only [u, v, p4 z y hy, q4 z y hy]
  set t : ℝ → ℝ := fun z => max (1 - z * ε⁻¹) (1 - (1 - z) * ε⁻¹)
  have hval : ∀ y z, stepShare m (τ' (raw (y, z), z)) = stepShare m (τ (y, z)) := fun y z => by
    have := hraw y z
    simp only [u, v, neg_inj] at this
    rw [← q5, this, p5]
  refine ⟨fun p => blend 1 (t p.2) (raw p) p.1, ?_, fun z => blend_strictMono (f := fun y =>
    raw (y, z)) (g := id) 1 (t z) (hrm z) strictMono_id, fun z y hy => by
      simp [r0 z y hy, blend_self],
    fun z y hy => by simp [r1 z y hy, blend_self], fun z hz y => ?_, fun y z => ?_⟩
  · exact IsPiecewiseAffine.blend 1
      (((IsPiecewiseAffine.const 1).sub (IsPiecewiseAffine.snd.mul_const _)).max
        ((IsPiecewiseAffine.const 1).sub
          (((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.snd).mul_const _)))
      ((isPiecewiseAffine_fibreInverse q1.neg hvm hvs).comp
        (p1.neg.prodMk IsPiecewiseAffine.snd)) IsPiecewiseAffine.fst
  · have ht : (1 : ℝ) ≤ t z := by
      rcases hz with rfl | rfl <;> simp [t]
    show blend 1 (t z) (raw (y, z)) y = y
    rw [blend, max_eq_right (show 1 * (1 - t z) ≤ 0 by linarith)]
    simp
  · show stepShare m (τ' (blend 1 (t z) (raw (y, z)) y, z)) = _
    by_cases ht : t z ≤ 0
    · have hgap : |raw (y, z) - y| ≤ 1 := by
        have := abs_sub_le_of_eq_outside (f := fun y => raw (y, z)) (g := id) zero_le_one
          (hrm z).monotone monotone_id (r0 z) (r1 z) y
        simpa [r0 z 0 le_rfl, r1 z 1 le_rfl] using this
      rw [blend_eq_left (hgap.trans (by linarith))]
      exact hval y z
    · have hz : z ≤ ε ∨ 1 - ε ≤ z := by
        have h' := not_le.1 ht
        simp only [t, lt_max_iff, sub_pos] at h'
        rcases h' with h' | h'
        · exact .inl (by rw [← div_eq_mul_inv, div_lt_one hε] at h'; exact h'.le)
        · exact .inr (by rw [← div_eq_mul_inv, div_lt_one hε] at h'; linarith)
      rw [← hval y z]
      refine stepShare_eq_of_mem ((hval y z).trans (heq y z hz)) ?_
      exact (ha' z).antitone.image_uIcc_subset
        ⟨_, blend_mem_uIcc 1 (t z) (raw (y, z)) y, rfl⟩

/-- Two movies of two lanes with the same shares at both ends differ by a homeomorphism of the
cube that keeps marks, faces and lines. -/
theorem IsLaneFrame.exists_map (hh : IsLaneFrame X Y h σ) (hh' : IsLaneFrame X Y h' σ')
    (e : ∀ z, z = 0 ∨ z = 1 → ∀ l ≤ 1, ∀ y,
      stepShare (laneLength X Y l) (σ l (y, z)) = stepShare (laneLength X Y l) (σ' l (y, z))) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      KeepsMarks T (Icc 0 1) (laneMovie glyph X Y h σ) (laneMovie glyph X Y h' σ') ∧
      T '' Icc 0 1 = Icc 0 1 ∧ IsCubeMap T ∧ IsCubeMap T.symm ∧
      ∀ k : Fin 2 × Bool, ∀ q ∈ cubeFacet (k.1.succ, k.2), ∀ q' ∈ cubeFacet (k.1.succ, k.2),
        (∀ j, j ≠ 0 → q' j = q j) → ∀ j, j ≠ 0 → T q' j = T q j := by
  obtain ⟨ε, hε, hε2, hs⟩ := hh.steady
  obtain ⟨η, hη, hη2, hs'⟩ := hh'.steady
  have clampLo : ∀ {r z : ℝ}, r ≤ 1 / 2 → z ≤ r → max r (min (1 - r) z) = r := fun hr hz => by
    rw [max_eq_left ((min_le_right _ _).trans hz)]
  have clampHi : ∀ {r z : ℝ}, r ≤ 1 / 2 → 1 - r ≤ z → max r (min (1 - r) z) = 1 - r :=
    fun hr hz => by rw [min_eq_left hz, max_eq_right (by linarith)]
  have heq : ∀ l ≤ 1, ∀ y z, z ≤ min ε η ∨ 1 - min ε η ≤ z →
      stepShare (laneLength X Y l) (σ l (y, z)) = stepShare (laneLength X Y l) (σ' l (y, z)) := by
    intro l hl y z hz
    rw [(hs y z).2 l hl, (hs' y z).2 l hl]
    rcases hz with hz | hz
    · rw [clampLo hε2 (hz.trans (min_le_left _ _)), clampLo hη2 (hz.trans (min_le_right _ _)),
        ← clampLo hε2 hε.le, ← (hs y 0).2 l hl, ← clampLo hη2 hη.le, ← (hs' y 0).2 l hl]
      exact e 0 (.inl rfl) l hl y
    · rw [clampHi hε2 (by linarith [min_le_left ε η]), clampHi hη2 (by linarith [min_le_right ε η]),
        ← clampHi hε2 (show 1 - ε ≤ 1 by linarith), ← (hs y 1).2 l hl,
        ← clampHi hη2 (show 1 - η ≤ 1 by linarith), ← (hs' y 1).2 l hl]
      exact e 1 (.inr rfl) l hl y
  have key : ∀ l, ∃ β : ℝ × ℝ → ℝ, l ≤ 1 → IsPiecewiseAffine β ∧
      (∀ z, StrictMono fun y => β (y, z)) ∧ (∀ z, ∀ y ≤ 0, β (y, z) = y) ∧
      (∀ z y, 1 ≤ y → β (y, z) = y) ∧ (∀ z, z = 0 ∨ z = 1 → ∀ y, β (y, z) = y) ∧
      ∀ y z, stepShare (laneLength X Y l) (σ' l (β (y, z), z)) =
        stepShare (laneLength X Y l) (σ l (y, z)) := fun l => by
    by_cases hl : l ≤ 1
    · obtain ⟨β, hβ⟩ := exists_laneReparam (hh.time l hl) (hh.time_anti l hl) (hh.time_zero l hl)
        (hh.time_one l hl) (hh'.time l hl) (hh'.time_anti l hl) (hh'.time_zero l hl)
        (hh'.time_one l hl) (lt_min hε hη) (heq l hl)
      exact ⟨β, fun _ => hβ⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose β hβ using key
  exact exists_movieMap hh.toIsMovieHeight hh'.toIsMovieHeight
    (fun l _ x v w hx => ((shareCells_outside glyph l hx v v w).2))
    (fun l _ x v v' w hx => (shareCells_outside glyph l hx v v' w).1)
    (fun l hl => (hβ l hl).1) (fun l hl => (hβ l hl).2.1)
    (fun l hl z y hy => by rw [(hβ l hl).2.2.1 z y hy, add_zero])
    (fun l hl z y hy => by rw [(hβ l hl).2.2.2.1 z y hy, add_zero])
    (fun z hz l hl y => (hβ l hl).2.2.2.2.1 z hz y) fun l hl y z => (hβ l hl).2.2.2.2.2 y z

end DefectTQFT

end
