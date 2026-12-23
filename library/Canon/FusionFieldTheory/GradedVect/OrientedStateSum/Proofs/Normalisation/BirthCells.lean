/-
The cells of a pair of steps with one step cut beside a cylinder.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutCellZero
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Chain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Steps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.BandPath

/-!
# A pair of steps with one step cut along an empty slice

A height with bounded bands, cut at three regular levels, is a composable pair.  If the points of
one of the steps avoid the slice `x = 1/4`, this step is also a cell cut there, with unit sides:
its long face is the step, and its short face beyond the slice is the graph of the height over
the intervals there.  All these are graphs with the coordinates of space as frames in a
continuous family of frames of the bundle.

## Main definitions

* `FusionFieldTheory.Normalisation.birthIntervals`: the intervals of the pair and of its bands.
* `FusionFieldTheory.Normalisation.upperIntervals`: those of the part beyond the slice.

## Main results

* `FusionFieldTheory.Normalisation.exists_cutPair`: the pair and its cut step.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace MonoidalCategory
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory.Normalisation

open Handles (HasUnitSides slabCutFace cutMap)
open Handles.Tower (levelIntervals chainFace)

/-- The radius of the intervals. -/
abbrev birthRadius : ℝ := 1 / 100

/-- The radius is positive. -/
theorem birthRadius_pos : (0 : ℝ) < birthRadius := by norm_num

/-- The two outer values. -/
def birthOuter : Fin 2 → ℝ := ![-7, 7]

/-- The three slices of the second direction. -/
def birthSlices : Fin 3 → ℝ := ![-7, 1 / 4, 7]

/-- The outer values increase. -/
theorem monotone_birthOuter : Monotone birthOuter :=
  Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; norm_num [birthOuter]

/-- The slices increase. -/
theorem monotone_birthSlices : Monotone birthSlices :=
  Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp [birthSlices] <;> norm_num

/-- The values beyond the slice increase. -/
theorem monotone_upperSlices : Monotone ![(1 / 4 : ℝ), 7] :=
  Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; norm_num

/-- The intervals in the first two directions and at given levels in the last. -/
def birthIntervals {m : ℕ} (ts : Fin (m + 1) → ℝ) (hts : Monotone ts) :
    ∀ i : Fin 3,
      IntSimplex ((loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))) i).len 0 := fun i =>
  match i with
  | 0 => levelIntervals birthOuter monotone_birthOuter birthRadius_pos
  | 1 => levelIntervals birthOuter monotone_birthOuter birthRadius_pos
  | 2 => levelIntervals ts hts birthRadius_pos

/-- The intervals beyond the slice at given levels. -/
def upperIntervals (ts : Fin 2 → ℝ) (hts : Monotone ts) :
    ∀ i : Fin 3, IntSimplex (oneStepIndex i).len 0 := fun i =>
  match i with
  | 0 => levelIntervals birthOuter monotone_birthOuter birthRadius_pos
  | 1 => levelIntervals ![1 / 4, 7] monotone_upperSlices birthRadius_pos
  | 2 => levelIntervals ts hts birthRadius_pos

/-- The multi-index of a cut step. -/
abbrev cutIndex : Fin 3 → SimplexCategory :=
  loopIndex 1 ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))

/-- The intervals of a cut step. -/
def cutIntervals (ts : Fin 2 → ℝ) (hts : Monotone ts) : ∀ i : Fin 3, IntSimplex (cutIndex i).len
    0 :=
  fun i =>
  match i with
  | 0 => levelIntervals birthOuter monotone_birthOuter birthRadius_pos
  | 1 => levelIntervals birthSlices monotone_birthSlices birthRadius_pos
  | 2 => levelIntervals ts hts birthRadius_pos

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)) {H : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The coordinates of a point of norm at most five avoid the outer intervals. -/
theorem outer_avoid {q : EuclideanSpace ℝ (Fin 3)} (h : ‖q‖ ≤ 5) (i : Fin 3) :
    (-7 - birthRadius < q i ∧ q i < 7 + birthRadius) ∧
      ∀ j, q i < birthOuter j - birthRadius ∨ birthOuter j + birthRadius < q i := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((PiLp.norm_apply_le q i).trans h)
  refine ⟨⟨by norm_num; linarith, by norm_num; linarith⟩, fun j => ?_⟩
  fin_cases j
  · exact Or.inr (show -7 + 1 / 100 < q i by linarith)
  · exact Or.inl (show q i < 7 - 1 / 100 by linarith)

/-- **The pair and its cut step.** See the module's doc. -/
theorem exists_cutPair (hH : ContDiff ℝ ∞ H) {ts : Fin 3 → ℝ} (hts : Monotone ts) (j₀ : Fin 2)
    (hbound : ∀ q, ts 0 - birthRadius ≤ H q → H q ≤ ts 2 + birthRadius → ‖q‖ ≤ 5)
    (hreg : ∀ q j, ts j - birthRadius ≤ H q → H q ≤ ts j + birthRadius → fderiv ℝ H q ≠ 0)
    (hslice : ∀ q, ts j₀.castSucc - birthRadius ≤ H q → H q ≤ ts j₀.succ + birthRadius →
      q 0 < 1 / 4 - birthRadius ∨ 1 / 4 + birthRadius < q 0) :
    ∃ (t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌)
      (s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op cutIndex)) _⦋0⦌),
      t.1.1 = birthIntervals ts hts ∧
      closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t ∧
      t.1.2 0 = heightGraphIn H t.1.1 e ∧
      HasUnitSides s ∧
      (∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace s i)) ∧
      slabCutFace s 1 = chainFace (SimplexCategory.mkOfLe j₀.castSucc j₀.succ
        (Fin.castSucc_le_succ j₀)) t ∧
      (slabCutFace s 0).1.1 = upperIntervals ![ts j₀.castSucc, ts j₀.succ]
        (Fin.monotone_iff_le_succ.2 fun j => by
          fin_cases j; exact hts (Fin.castSucc_le_succ j₀)) ∧
      (slabCutFace s 0).1.2 0 = heightGraphIn H (slabCutFace s 0).1.1 e := by
  have hK : ∀ a b, ts 0 - birthRadius ≤ a → b ≤ ts 2 + birthRadius →
      IsCompact {q | H q ∈ Icc a b} := fun a b ha hb =>
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 5).of_isClosed_subset
      (isClosed_Icc.preimage hH.continuous) fun q hq =>
        mem_closedBall_zero_iff.2 (hbound q (ha.trans hq.1) (hq.2.trans hb))
  let I := birthIntervals ts hts
  have hIbox : ∀ q, ‖q‖ ≤ 5 → ∀ i : Fin 3, i ≠ 2 →
      ((I i).a 0 (ExtSimplex.vertex 0) < ![q 1, q 0, H q] i ∧
        ![q 1, q 0, H q] i < (I i).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
      ∀ j, ![q 1, q 0, H q] i < (I i).a j (ExtSimplex.vertex 0) ∨
        (I i).b j (ExtSimplex.vertex 0) < ![q 1, q 0, H q] i := by
    intro q hq i hi
    fin_cases i
    · exact outer_avoid hq 1
    · exact outer_avoid hq 0
    · exact absurd rfl hi
  obtain ⟨t, htI, htu, -, htG⟩ := exists_loopedHeightCell hH ⦋2⦌ I
    (hK _ _ le_rfl le_rfl)
    (fun q ha hb => hIbox q (hbound q ha.le hb.le))
    (fun q j ha hb => hreg q j ha hb)
    (e.comp ⟨Subtype.val, continuous_subtype_val⟩)
  let ts₂ : Fin 2 → ℝ := ![ts j₀.castSucc, ts j₀.succ]
  have hts₂ : Monotone ts₂ := Fin.monotone_iff_le_succ.2 fun j => by
    fin_cases j; exact hts (Fin.castSucc_le_succ j₀)
  let J := cutIntervals ts₂ hts₂
  have hlo : ts 0 - birthRadius ≤ ts j₀.castSucc - birthRadius :=
    sub_le_sub_right (hts (Fin.zero_le _)) _
  have hhi : ts j₀.succ + birthRadius ≤ ts 2 + birthRadius :=
    add_le_add (hts (Fin.le_last _)) le_rfl
  have hJbox : ∀ q, ts j₀.castSucc - birthRadius ≤ H q → H q ≤ ts j₀.succ + birthRadius →
      ∀ i : Fin 3, i ≠ 2 →
      ((J i).a 0 (ExtSimplex.vertex 0) < ![q 1, q 0, H q] i ∧
        ![q 1, q 0, H q] i < (J i).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
      ∀ j, ![q 1, q 0, H q] i < (J i).a j (ExtSimplex.vertex 0) ∨
        (J i).b j (ExtSimplex.vertex 0) < ![q 1, q 0, H q] i := by
    intro q ha hb i hi
    have h := hbound q (hlo.trans ha) (hb.trans hhi)
    fin_cases i
    · exact outer_avoid h 1
    · refine ⟨(outer_avoid h 0).1, fun j => ?_⟩
      fin_cases j
      · exact (outer_avoid h 0).2 0
      · exact hslice q ha hb
      · exact (outer_avoid h 0).2 1
    · exact absurd rfl hi
  obtain ⟨s, hsI, hsS, hsG⟩ := exists_heightVertex hH J
    (hK _ _ hlo hhi)
    (fun q ha hb i hi => (hJbox q ha.le hb.le i hi).1)
    (fun q ha hb i j h1 h2 v => by
      by_cases hi : i = 2
      · subst hi
        obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ H q w ≠ 0 := by
          by_contra h
          push Not at h
          have h' : fderiv ℝ H q = 0 := ContinuousLinearMap.ext h
          fin_cases j
          · exact hreg q j₀.castSucc h1 h2 h'
          · exact hreg q j₀.succ h1 h2 h'
        refine ⟨(v 2 / fderiv ℝ H q w) • w, fun i' hi' => ?_⟩
        obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
        show fderiv ℝ H q ((v 2 / fderiv ℝ H q w) • w) = v 2
        rw [map_smul]
        exact div_mul_cancel₀ _ hw
      · rcases (hJbox q ha.le hb.le i hi).2 j with h | h
        · exact absurd h1 (not_le.2 h)
        · exact absurd h2 (not_le.2 h))
    (e.comp ⟨Subtype.val, continuous_subtype_val⟩)
  have htG' : t.1.2 0 = heightGraphIn H t.1.1 e := by
    rw [htG, htI]
    exact heightGraph_eq_heightGraphIn I
      (fun q ha hb i hi => (hIbox q (hbound q ha.le hb.le) i hi).1) e
  have hsG' : s.1.2 0 = heightGraphIn H s.1.1 e := by
    rw [hsG, hsI]
    exact heightGraph_eq_heightGraphIn J (fun q ha hb i hi => (hJbox q ha.le hb.le i hi).1) e
  have hempty : ∀ (L : Fin 3 → SimplexCategory) (g : L ⟶ cutIndex) (i : Fin 3), (i : ℕ) < 2 →
      (∀ a b, (g i).toOrderHom a = (g i).toOrderHom b) →
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
        (op ⦋0⦌) s).1.2 0 = ∅ := by
    intro L g i hi hg
    refine image_eq_empty.1 ((hsS g).trans (image_eq_empty.2 (eq_empty_iff_forall_notMem.2 ?_)))
    rintro q ⟨hq, hqb⟩
    have hi2 : i ≠ 2 := fun h => absurd hi (by simp [h])
    have h := hqb i
    change (J i).a ((g i).toOrderHom 0) _ < _ ∧ _ < (J i).b ((g i).toOrderHom (Fin.last _)) _ at h
    rw [← hg 0 (Fin.last _)] at h
    rcases (hJbox q hq.1.le hq.2.le i hi2).2 ((g i).toOrderHom 0) with h' | h'
    · exact absurd h.1 (not_lt.2 h'.le)
    · exact absurd h.2 (not_lt.2 h'.le)
  refine ⟨t, s, htI, htu, htG', fun L g i hi hg => map_eq_map_unit_of_empty g s (hempty L g i hi
      hg),
    fun c => ?_, ?_, ?_, map_heightGraphIn _ hsG'⟩
  · refine closedCells.hasUnitFaces_of_haveSameFaces 2 (n := 1) _ _ _ _
      (PBordStrGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 3)) E 3 2 (m := 1) _ (slabCutFace
          s c)
        fun L g i hi hg => ?_)
    refine (congrArg (fun w => w.1.2 0) (congrArg (fun f => f.app (op ⦋0⦌) s)
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map_comp
        (loopIndexMap 1 (cutMap (n := 1) (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
          (SimplexCategory.δ c))).op g.op)).symm).trans ?_
    exact hempty L _ i hi fun a b => congrArg (fun z => (loopIndexMap 1 (cutMap (n := 1)
      (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (SimplexCategory.δ c)) i).toOrderHom z) (hg a b)
  · refine eq_of_heightGraphIn (map_heightGraphIn _ hsG') (map_heightGraphIn _ htG') ?_
    show (fun i => (s.1.1 i).reindex _) = fun i => (t.1.1 i).reindex _
    rw [hsI, htI]
    funext i
    fin_cases i <;>
      exact IntSimplex.ext (funext₂ fun j _ => by fin_cases j <;> rfl)
        (funext₂ fun j _ => by fin_cases j <;> rfl)
  · show (fun i => (s.1.1 i).reindex _) = _
    rw [hsI]
    funext i
    fin_cases i <;>
      exact IntSimplex.ext (funext₂ fun j _ => by fin_cases j <;> rfl)
        (funext₂ fun j _ => by fin_cases j <;> rfl)

end FusionFieldTheory.Normalisation
