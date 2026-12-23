/-
The vertices of the reversed tower and of its steps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Steps

/-!
# The cells of the reversed tower

The reversed handlebody is the graph of minus the height: the height is even in `z`, so with the
frames of space this is the tower read through the reflection of `z`. Cut at minus the levels in
the opposite order it is a chain of bordisms from the standard surface to the empty one, and
between two consecutive values the same graph cut at the ends of one slab is a vertex whose long
face is that step of the chain.

## Main results

* `FusionFieldTheory.Handles.Tower.height_reflect`: the height is even in `z`.
* `FusionFieldTheory.Handles.Tower.exists_reversedChainCell`: the reversed chain.
* `FusionFieldTheory.Handles.Tower.exists_reversedStepVertex`: a reversed step.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped ContDiff Topology

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The height is even in `z`. -/
theorem height_reflect (g : ℕ) (lam : Fin g → ℝ) (x y z : ℝ) :
    height g lam !₂[x, y, -z] = height g lam !₂[x, y, z] := by
  simp [height]

/-- Minus increasing values, in the opposite order, increase. -/
theorem monotone_neg_rev {m : ℕ} {ts : Fin m → ℝ} (hts : Monotone ts) :
    Monotone fun j : Fin m => -ts j.rev := fun _ _ h => neg_le_neg (hts (Fin.rev_le_rev.2 h))

/-- The band of minus a height round the reversed values is that of the height. -/
theorem neg_band_iff {m : ℕ} (ts : Fin (m + 1) → ℝ) (r t : ℝ) :
    (-ts (Fin.rev 0) - r < -t ∧ -t < -ts (Fin.rev (Fin.last m)) + r) ↔
      (ts 0 - r < t ∧ t < ts (Fin.last m) + r) := by
  rw [Fin.rev_zero, Fin.rev_last]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The derivative of minus a function vanishes where that of the function does. -/
theorem fderiv_neg_apply_ne_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {q v : EuclideanSpace ℝ (Fin 3)} (h : fderiv ℝ f q v ≠ 0) :
    fderiv ℝ (fun x => -f x) q v ≠ 0 := by
  simpa using h

variable {g : ℕ} {lam : Fin g → ℝ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {c : Fin (g + 1) → ℝ} {η r : ℝ} {ts : Fin (g + 2) → ℝ}

/-- **The reversed chain**: the graph of minus the height cut at minus the values of the chain, in
the opposite order. -/
theorem exists_reversedChainCell (hlam : ∀ i, 0 ≤ lam i) (hlast : c (Fin.last g) = 0)
    (hreg : ∀ k q, height g lam q ≤ η → |height g lam q - c k| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    (hts : Monotone ts) (hr : 0 < r) (hrη : r ≤ η) (hr1 : r ≤ 1) (hsucc : ∀ k, ts k.succ = c k)
    (hlow : ∀ q, height g lam q ≤ c (Fin.last g) + η → ts 0 + r < height g lam q)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // -ts (Fin.rev 0) - r < -height g lam q ∧
      -height g lam q < -ts (Fin.rev (Fin.last (g + 1))) + r}, OrthonormalFrameB 3 E)) :
    ∃ t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌,
      t.1.1 = chainIntervals (fun j => -ts j.rev) (monotone_neg_rev hts) hr ∧
      closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t ∧
      t.1.2 0 = heightGraph (fun q => -height g lam q) e := by
  have hlast' : ts (Fin.last (g + 1)) = 0 :=
    (congrArg ts (Fin.succ_last g)).symm.trans ((hsucc _).trans hlast)
  have hband : ∀ q, -height g lam q ∈
      Icc (-ts (Fin.rev 0) - r) (-ts (Fin.rev (Fin.last (g + 1))) + r) →
      height g lam q ≤ ts (Fin.last (g + 1)) + r := fun q hq => by
    rw [Fin.rev_zero] at hq
    linarith [hq.1]
  refine exists_bandCell (T := fun q => -height g lam q) (contDiff_height hlam).neg
    (monotone_neg_rev hts) hr hr1
    ((isCompact_height_le hlam (ts (Fin.last (g + 1)) + r)).of_isClosed_subset
      (isClosed_Icc.preimage (contDiff_height hlam).continuous.neg) fun q hq => hband q hq)
    (fun q hq => hregion q (by linarith [hband q hq])) (fun q j hq h => ?_) e
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  have hle : height g lam q ≤ η := by linarith [hts (Fin.le_last j.rev)]
  generalize j.rev = l at h1 h2 hle hq
  cases l using Fin.cases with
  | zero => exact absurd (hlow q (by linarith)) (not_lt.2 (by linarith))
  | succ k =>
    rw [hsucc] at h1 h2
    rw [fderiv_fun_neg, neg_eq_zero] at h
    exact hreg k q hle (abs_le.2 ⟨by linarith, by linarith⟩) h

/-- **A step of the reversed tower**: between minus the levels `k + 1` and `k` the graph of minus
the height cut also at the ends of the slab `i` is a vertex, and its long face is the step of the
reversed chain. -/
theorem exists_reversedStepVertex (hlam : ∀ i, 0 ≤ lam i) (hlast : c (Fin.last g) = 0)
    (hreg : ∀ k q, height g lam q ≤ η → |height g lam q - c k| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hslice : ∀ (i : Fin g) q, |(|q 0 - centre g i|) - halfWidth g| ≤ η →
      height g lam q ∈ Icc (c 0 - η) η →
      fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    (hts : Monotone ts) (hr : 0 < r) (hrη : r ≤ η) (hr1 : r ≤ 1) (hsucc : ∀ k, ts k.succ = c k)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // -ts (Fin.rev 0) - r < -height g lam q ∧
      -height g lam q < -ts (Fin.rev (Fin.last (g + 1))) + r}, OrthonormalFrameB 3 E))
    {t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals (fun j => -ts j.rev) (monotone_neg_rev hts) hr)
    (htG : t.1.2 0 = heightGraph (fun q => -height g lam q) e) (k i : Fin g)
    (hxs : Monotone ![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4])
    (hks : Monotone ![-ts k.succ.succ, -ts k.castSucc.succ]) :
    ∃ (e' : C({q : EuclideanSpace ℝ (Fin 3) //
        -ts k.succ.succ - r < -height g lam q ∧
        -height g lam q < -ts k.castSucc.succ + r}, OrthonormalFrameB 3 E))
      (s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op stepIndex)) _⦋0⦌),
      s.1.1 = stepIntervals _ hxs _ hks hr ∧
      s.1.2 0 = heightGraph (fun q => -height g lam q) e' ∧
      (∀ q h h', e ⟨q, h⟩ = e' ⟨q, h'⟩) ∧
      (∀ {L' : Fin 3 → SimplexCategory} (f : L' ⟶ stepIndex),
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map f.op).app
            (op ⦋0⦌) s).1.2 0) =
          (fun q => Total.toInf (heightPoint (fun q => -height g lam q) q)) ''
            {q | (-ts k.succ.succ - r < -height g lam q ∧
              -height g lam q < -ts k.castSucc.succ + r) ∧
              (heightPoint (fun q => -height g lam q) q).2 ∈ boxFamily fun j =>
                (stepIntervals _ hxs _ hks hr j).reindex (f j).toOrderHom}) ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map stepFace.op).app
          (op ⦋0⦌) s =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (loopedMap (SimplexCategory.mkOfLe k.succ.succ.rev k.castSucc.succ.rev
            (Fin.rev_le_rev.2 (Fin.succ_le_succ_iff.2 k.castSucc_le_succ)))).op).app (op ⦋0⦌)
          t := by
  have hlast' : ts (Fin.last (g + 1)) = 0 :=
    (congrArg ts (Fin.succ_last g)).symm.trans ((hsucc _).trans hlast)
  have hk0 : c 0 ≤ ts k.castSucc.succ := (hsucc 0).symm.le.trans
    (hts (Fin.succ_le_succ_iff.2 (Fin.zero_le _)))
  have hk : ts k.castSucc.succ ≤ ts k.succ.succ :=
    hts (Fin.succ_le_succ_iff.2 k.castSucc_le_succ)
  have hle : ts k.succ.succ + r ≤ η := by linarith [hts (Fin.le_last k.succ.succ)]
  have ha : -ts k.succ.succ = (fun j : Fin (g + 2) => -ts j.rev) k.succ.succ.rev := by simp
  have hb : -ts k.castSucc.succ = (fun j : Fin (g + 2) => -ts j.rev) k.castSucc.succ.rev := by simp
  revert hks
  rw [ha, hb]
  intro hks
  exact exists_bandStep (T := fun q => -height g lam q) (contDiff_height hlam).neg
    (monotone_neg_rev hts) hr hr1
    (Fin.rev_le_rev.2 (Fin.succ_le_succ_iff.2 k.castSucc_le_succ))
    ((isCompact_height_le hlam (ts k.succ.succ + r)).of_isClosed_subset
      (isClosed_Icc.preimage (contDiff_height hlam).continuous.neg) fun q hq => by
        have h := hq.1
        simp only [Fin.rev_rev] at h
        show height g lam q ≤ _
        linarith)
    (fun q hq => hregion q (by
      have h := hq.1
      simp only [Fin.rev_rev] at h
      linarith))
    (fun q hq h => by
      simp only [Fin.rev_rev, mem_Icc] at hq
      exact (hslice i q (h.trans hrη) ⟨by linarith [hq.2], by linarith [hq.1]⟩).imp
        fderiv_neg_apply_ne_zero fderiv_neg_apply_ne_zero)
    (fun q h => by
      simp only [Fin.rev_rev] at h
      rw [fderiv_fun_neg, Ne, neg_eq_zero]
      rcases h with h | h <;> obtain ⟨h1, h2⟩ := abs_le.1 h <;> rw [hsucc] at h1 h2 <;>
        refine hreg _ q (by linarith [hsucc k.succ, hsucc k.castSucc])
          (abs_le.2 ⟨by linarith, by linarith⟩))
    e htI htG hxs hks

end FusionFieldTheory.Handles.Tower
