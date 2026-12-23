import Canon.CobordismProgram.Noncompact
import Canon.HigherCat.Truncation
import Canon.Lemmas.CobordismProgram.CalabiYau.DiscTuple

/-!
# Cuts of the standard circle beside the equator

The boundary circle of the standard disc is cut over a middle interval `(a, 3/4)` of the times,
with `0 ≤ a < 3/4`: all of the middle is at positive times.

## Main definitions

* `CobordismProgram.sideIntervals a ha ha'`: the intervals.
* `CobordismProgram.sideCutTuple ha ha' p e`: the cut circle as a tuple.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

namespace CobordismProgram

variable {a : ℝ}

/-- Three intervals in the first direction, the middle one `[a, 3/4]`, and the interval
`[-4, -2]` in the second. -/
def sideIntervals (ha : 0 ≤ a) (ha' : a < 3 / 4) :
    ∀ i, IntSimplex ((appendZeroFunctor 1 1).obj (fun _ => ⦋2⦌) i).len 0
  | 0 =>
    { a := fun j _ => ![-4, a, 2] j
      b := fun j _ => ![-2, 3 / 4, 4] j
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun j _ => (show ∀ j : Fin 3, (![-4, a, 2] : Fin 3 → ℝ) j <
        ![-2, 3 / 4, 4] j by simp [Fin.forall_fin_succ]; norm_num; linarith) j
      a_mono := fun i j hij _ => by
        refine Monotone.imp ?_ hij
        exact Fin.monotone_iff_le_succ.2
          (Fin.forall_fin_two.2 ⟨by simp; linarith, by simp; linarith⟩)
      b_mono := fun i j hij _ => by
        refine Monotone.imp ?_ hij
        exact Fin.monotone_iff_le_succ.2
          (Fin.forall_fin_two.2 ⟨by norm_num, by simp; norm_num⟩) }
  | 1 => IntSimplex.const 0 0 (-4) (-2) (by norm_num)

/-- The circle cut beside the equator is a bordism. -/
theorem isCutGraph_side (ha : 0 ≤ a) (ha' : a < 3 / 4) :
    IsCutGraph (sideIntervals ha ha') tiltTimes := by
  refine ⟨contDiff_tiltTimes.of_le le_top, fun x hx => ?_, fun i j x hx ha hb W => ?_⟩
  · have h := (hx.2 1).1
    rw [hx.1] at h
    exact (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i =>
      (Real.norm_eq_abs _).trans_le (abs_le_two_of_tiltTimes h i).le
  have h1 : -4 < x.2.1 1 := (hx.2 1).1
  have h2 : x.2.1 1 < -2 := (hx.2 1).2
  rw [hx.1] at ha hb h1 h2
  have hw : x.1 0 ^ 2 + x.1 1 ^ 2 < 4 := by simp [tiltTimes] at h1; linarith
  have hw' : 2 < x.1 0 ^ 2 + x.1 1 ^ 2 := by simp [tiltTimes] at h2; linarith
  obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · have ha' : (![-4, a, 2] : Fin 3 → ℝ) j ≤ x.1 0 := ha
    have hb' : x.1 0 ≤ (![-2, 3 / 4, 4] : Fin 3 → ℝ) j := hb
    have hy : x.1 1 ≠ 0 := fun hy => absurd ⟨ha', hb'⟩ ((show ∀ j : Fin 3,
      ¬((![-4, a, 2] : Fin 3 → ℝ) j ≤ x.1 0 ∧ x.1 0 ≤ (![-2, 3 / 4, 4] : Fin 3 → ℝ) j) by
        rw [hy] at hw hw'
        simp [Fin.forall_fin_succ]
        refine ⟨?_, ?_, ?_⟩ <;> intros <;> nlinarith) j)
    refine ⟨![W 0, -(W 1 + 2 * x.1 0 * W 0) / (2 * x.1 1)], fun m _ => ?_⟩
    rw [fderiv_tiltTimes]
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨m, rfl⟩
    · rfl
    · simp
      field_simp
      ring
  · refine ⟨(-W 1 / (2 * (x.1 0 ^ 2 + x.1 1 ^ 2))) • x.1, fun m hm => ?_⟩
    obtain rfl : m = 1 := le_antisymm (Fin.le_last m) hm
    rw [fderiv_tiltTimes]
    simp
    field_simp
    ring

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (ha : 0 ≤ a) (ha' : a < 3 / 4) (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))

/-- The cut circle as a tuple. -/
def sideCutTuple : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
    (fun i => ((appendZeroFunctor 1 1).obj (fun _ => ⦋2⦌) i).len) 0 :=
  ⟨(sideIntervals ha ha', fun _ : Fin 1 =>
      (StrSimplex.graphSurface (sideIntervals ha ha') tiltTimes
        (isCutGraph_side ha ha') p e).graphInf),
    ⟨2, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

end CobordismProgram
