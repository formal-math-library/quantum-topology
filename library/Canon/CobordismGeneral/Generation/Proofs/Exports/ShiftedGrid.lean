import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairGrid
import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedBirth

/-!
# The intervals of a birth in the shifted placement

Intervals in two directions give intervals in `j + 3`: those over the cube of the first `j + 1`,
doubled in the first `j`.  On them the square of the time `j` plus a profile of the time after it,
neither very large nor very negative, is a planar model of every index as soon as the profile
meets the conditions of a birth in the last two directions.  So it is on the configuration of a
pair and on its long box along the path through the birth.

## Main definitions

* `CobordismGeneral.Generation.shiftedGrid D j`: the intervals.

## Main results

* `CobordismGeneral.Generation.isPlanarModel_shiftedGrid`: the criterion.
* `CobordismGeneral.Generation.isPlanarModel_shiftedPair`, `isPlanarModel_shiftedLong`.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Local (Index vertexMap longVertices)

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {p : Fin 2 → SimplexCategory}
  (D : MovingGrid P fun r ↦ (p r).len)

/-- The intervals over the cube of `j + 1` directions, doubled in the first `j`. -/
def shiftedGrid (j : ℕ) : MovingGrid P fun r ↦ (prefixIndex (j + 1) p r).len where
  lo r x := (if (r : ℕ) < j then (2 : ℝ) else 1) • (prefixGrid D (j + 1)).lo r x
  hi r x := (if (r : ℕ) < j then (2 : ℝ) else 1) • (prefixGrid D (j + 1)).hi r x
  lo_lt_hi r x s := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left ((prefixGrid D (j + 1)).lo_lt_hi r x s)
      (by split_ifs <;> norm_num)
  monotone_lo r s _ _ h := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((prefixGrid D (j + 1)).monotone_lo r s h)
      (by split_ifs <;> norm_num)
  monotone_hi r s _ _ h := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((prefixGrid D (j + 1)).monotone_hi r s h)
      (by split_ifs <;> norm_num)

/-- In the directions from `j` on the intervals are those over the cube. -/
theorem shiftedGrid_of_le {r : Fin (j + 3)} (hr : j ≤ (r : ℕ)) :
    (shiftedGrid D j).lo r = (prefixGrid D (j + 1)).lo r ∧
      (shiftedGrid D j).hi r = (prefixGrid D (j + 1)).hi r := by
  constructor <;> funext x <;> simp [shiftedGrid, not_lt.2 hr]

/-- An interval of a direction before `j` is left of `-16` or right of `16`. -/
theorem shiftedGrid_outside {r : Fin (j + 3)} (hr : (r : ℕ) < j)
    (x : Fin ((prefixIndex (j + 1) p r).len + 1)) (s : P) :
    (shiftedGrid D j).hi r x s ≤ -16 ∨ 16 ≤ (shiftedGrid D j).lo r x s := by
  simp only [shiftedGrid, ContinuousMap.smul_apply, smul_eq_mul, if_pos hr]
  rcases prefixGrid_outside D (j + 1) r (by omega) x s with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The intervals of the directions of the cube lie within nine of zero. -/
theorem prefixGrid_inside : ∀ (j : ℕ) (i : Fin (j + 2)), (i : ℕ) < j → ∀ x s,
    -9 ≤ (prefixGrid D j).lo i x s ∧ (prefixGrid D j).hi i x s ≤ 9
  | 0, i, h, _, _ => absurd h (Nat.not_lt_zero _)
  | j + 1, i, h, x, s => by
    induction i using Fin.cases with
    | zero =>
      change Fin 2 at x
      change (-9 : ℝ) ≤ (![-9, 8] : Fin 2 → ℝ) x ∧ (![-8, 9] : Fin 2 → ℝ) x ≤ (9 : ℝ)
      fin_cases x <;> norm_num
    | succ i => exact prefixGrid_inside j i (by simp at h; omega) x s

/-- **Shifted births on the intervals of two directions are planar models**, for a profile
between `-61` and `100` which meets the conditions of a birth. -/
theorem isPlanarModel_shiftedGrid {k : Fin (j + 3) → ℕ}
    (θ : ∀ r, Fin (k r + 1) →o Fin ((prefixIndex (j + 1) p r).len + 1))
    {μ : ℝ × P → ℝ} {B : C(P, FramingSpace (c + 2) (j + 3))}
    (hμ : IsSmoothAlongFibres μ univ) (hc : c ≤ j + 1)
    (window : ∀ s, -3 ≤ ((prefixGrid D (j + 1)).reindex θ).lo (Fin.last (j + 2)) 0 s ∧
      ((prefixGrid D (j + 1)).reindex θ).hi (Fin.last (j + 2)) (Fin.last _) s ≤ 3)
    (bound : ∀ s X, X ∈ Ioo (((prefixGrid D (j + 1)).reindex θ).lo (planeDir j 1).castSucc 0 s)
      (((prefixGrid D (j + 1)).reindex θ).hi (planeDir j 1).castSucc (Fin.last _) s) →
        μ (X, s) ∈ Icc (-61 : ℝ) 100)
    (first : ∀ s X, X ∈ Ioo (((prefixGrid D (j + 1)).reindex θ).lo (planeDir j 1).castSucc 0 s)
      (((prefixGrid D (j + 1)).reindex θ).hi (planeDir j 1).castSucc (Fin.last _) s) →
        μ (X, s) ∈ Ioo (((prefixGrid D (j + 1)).reindex θ).lo (Fin.last (j + 2)) 0 s)
          (((prefixGrid D (j + 1)).reindex θ).hi (Fin.last (j + 2)) (Fin.last _) s) →
      ∀ y, X ∉ Icc (((prefixGrid D (j + 1)).reindex θ).lo (planeDir j 1).castSucc y s)
        (((prefixGrid D (j + 1)).reindex θ).hi (planeDir j 1).castSucc y s))
    (last : ∀ s X, X ∈ Ioo (((prefixGrid D (j + 1)).reindex θ).lo (planeDir j 1).castSucc 0 s)
      (((prefixGrid D (j + 1)).reindex θ).hi (planeDir j 1).castSucc (Fin.last _) s) →
        deriv (fun t ↦ μ (t, s)) X = 0 →
      ∀ y, μ (X, s) ∉ Icc (((prefixGrid D (j + 1)).reindex θ).lo (Fin.last (j + 2)) y s)
        (((prefixGrid D (j + 1)).reindex θ).hi (Fin.last (j + 2)) y s)) :
    IsPlanarModel ((shiftedGrid D j).reindex θ) (shiftedProfile μ) B := by
  have eb : ∀ {r : Fin (j + 3)}, j ≤ (r : ℕ) → ∀ x s,
      ((shiftedGrid D j).reindex θ).lo r x s = ((prefixGrid D (j + 1)).reindex θ).lo r x s ∧
        ((shiftedGrid D j).reindex θ).hi r x s = ((prefixGrid D (j + 1)).reindex θ).hi r x s :=
    fun hr x s ↦ ⟨by simp [MovingGrid.reindex, (shiftedGrid_of_le D hr).1],
      by simp [MovingGrid.reindex, (shiftedGrid_of_le D hr).2]⟩
  have hlast : j ≤ ((Fin.last (j + 2) : Fin (j + 3)) : ℕ) := by simp
  have outside : ∀ i : Fin (j + 2), (i : ℕ) < j → ∀ y s x,
      x ∈ Icc (((shiftedGrid D j).reindex θ).lo i.castSucc y s)
        (((shiftedGrid D j).reindex θ).hi i.castSucc y s) → x ≤ -16 ∨ 16 ≤ x := by
    intro i hi y s x hx
    rcases shiftedGrid_outside D (r := i.castSucc) (by simpa using hi) (θ _ y) s with e | e
    · exact Or.inl (hx.2.trans e)
    · exact Or.inr (le_trans e hx.1)
  refine isPlanarModel_shiftedProfile hμ hc (fun i hi y s h ↦ ?_) (fun i hi _ y s w hw x hx ↦ ?_)
    (fun y s w hw hy hI ↦ ?_) (fun s X hX hI y ↦ ?_) fun s X hX hd y ↦ ?_
  · rcases outside i (by omega) y s 0 h with e | e <;> norm_num at e
  · have hA : w 0 ∈ Icc (-9 : ℝ) 9 := by
      have h := hw 0
      rw [(eb (by simp) _ _).1, (eb (by simp) _ _).2] at h
      exact ⟨(prefixGrid_inside D (j + 1) _ (by simp) _ s).1.trans h.1.le,
        h.2.le.trans (prefixGrid_inside D (j + 1) _ (by simp) _ s).2⟩
    have hX := hw 1
    rw [(eb (by simp) _ _).1, (eb (by simp) _ _).2] at hX
    rw [(eb hlast _ _).1]
    change w 0 ^ 2 + μ (w 1, s) - x ^ 2 ≤ _
    rcases outside i hi y s x hx with e | e <;>
      nlinarith [hA.1, hA.2, (bound s _ hX).2, (window s).1]
  · rw [(eb (by simp) _ _).1, (eb (by simp) _ _).2] at hy
    have hA : w 0 ≤ -8 ∨ 8 ≤ w 0 := by
      rcases prefixGrid_outside D (j + 1) (planeDir j 0).castSucc (by simp) (θ _ y) s with e | e
      · exact Or.inl (hy.2.trans e)
      · exact Or.inr (le_trans e hy.1)
    have hX := hw 1
    rw [(eb (by simp) _ _).1, (eb (by simp) _ _).2] at hX
    have hhi := hI.2
    rw [(eb hlast _ _).2] at hhi
    change w 0 ^ 2 + μ (w 1, s) < _ at hhi
    rcases hA with e | e <;> nlinarith [(bound s _ hX).1, (window s).2]
  · rw [(eb (by simp) _ _).1, (eb (by simp) _ _).2] at hX
    simp only [lastSpan, (eb hlast _ _).1, (eb hlast _ _).2] at hI
    rw [(eb (by simp) _ _).1, (eb (by simp) _ _).2]
    exact first s X hX hI y
  · rw [(eb (by simp) _ _).1, (eb (by simp) _ _).2] at hX
    rw [(eb hlast _ _).1, (eb hlast _ _).2]
    exact last s X hX hd y

/-- The standard cubics are odd, so not very negative over the intervals of the axis. -/
theorem pairProfile_mem_bounds {t X : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hX : X ∈ Icc (-4 : ℝ) 4) :
    pairProfile t X ∈ Icc (-61 : ℝ) 100 := by
  have h := pairProfile_le h0 h1 (X := -X) ⟨by linarith [hX.2], by linarith [hX.1]⟩
  rw [show pairProfile t (-X) = -pairProfile t X by simp only [pairProfile]; ring] at h
  exact ⟨by linarith, (pairProfile_le h0 h1 hX).trans (by norm_num)⟩

/-- A critical value of the standard cubic is in none of the intervals of the last time. -/
theorem pairProfile_notMem_of_critical {X : ℝ} (hd : deriv (pairProfile 0) X = 0) (y : Fin 3)
    (s : P) : pairProfile 0 X ∉ Icc ((pairGrid P).lo 1 y s) ((pairGrid P).hi 1 y s) := by
  change ¬((![-3, 1 / 16, 2] : Fin 3 → ℝ) y ≤ pairProfile 0 X ∧
    pairProfile 0 X ≤ (![-2, 1 / 8, 3] : Fin 3 → ℝ) y)
  rcases pairProfile_zero_critical hd with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
    fin_cases y <;> norm_num

variable {d : Index (j + 3)}

/-- **The configuration of a pair is a planar model.** -/
theorem isPlanarModel_shiftedPair {B : C(P, FramingSpace (c + 2) (j + 3))} (hc : c ≤ j + 1)
    (z : Index.mk 1 (cubePairIndex (j + 1)) ⟶ d) (hz : Local.face z ∈ cubeRegion (j + 1))
    (ho : (colour z).isSome) :
    IsPlanarModel (faceGrid (shiftedGrid (pairGrid P) j) z)
      (shiftedProfile fun q ↦ pairProfile 0 q.1) B := by
  obtain ⟨φ₀, h₀, -⟩ := exists_lastVertices (l := 1) (pairGrid P) (j + 1)
    (planeDir j 1).castSucc 0 rfl
  obtain ⟨φ₁, h₁, -⟩ := exists_lastVertices (l := 1) (pairGrid P) (j + 1) (Fin.last (j + 2)) 1 rfl
  refine isPlanarModel_shiftedGrid (pairGrid P) _ (IsSmoothAlongFibres.of_contDiff (by
    unfold pairProfile; fun_prop)) hc (fun s ↦ ?_) (fun s X hX ↦ ?_)
    ((isBirthModel_pairCubeGrid 1 z hz).first ho) fun s X _ hd y ↦ ?_
  · simp only [MovingGrid.reindex, (h₁ _).1, (h₁ _).2]
    exact ⟨(pairGrid_bounds 0 _ s).2.1, (pairGrid_bounds 0 _ s).2.2⟩
  · simp only [MovingGrid.reindex, (h₀ _).1, (h₀ _).2] at hX
    exact pairProfile_mem_bounds le_rfl zero_le_one
      ⟨(pairGrid_bounds _ 0 s).1.1.trans hX.1.le, hX.2.le.trans (pairGrid_bounds _ 0 s).1.2⟩
  · simp only [MovingGrid.reindex, (h₁ _).1, (h₁ _).2]
    exact pairProfile_notMem_of_critical hd _ s

/-- **Its long box along the path is a planar model.** -/
theorem isPlanarModel_shiftedLong {B : C(P × unitInterval, FramingSpace (c + 2) (j + 3))}
    (hc : c ≤ j + 1) (z : Index.mk 1 (cubeIndex (j + 3)) ⟶ d) (ho : (colour z).isSome) :
    IsPlanarModel
      (faceGrid ((shiftedGrid (pairGrid (P × unitInterval)) j).reindex
        fun r ↦ (cubeBox (j + 1) longVertices r).toOrderHom) z)
      (shiftedProfile fun q : ℝ × (P × unitInterval) ↦ pairProfile q.2.2 q.1) B := by
  have h₀ := prefixGrid_cubeBox_last (pairGrid (P × unitInterval)) longVertices (j + 1)
    (planeDir j 1).castSucc 0 rfl
  have h₁ := prefixGrid_cubeBox_last (pairGrid (P × unitInterval)) longVertices (j + 1)
    (Fin.last (j + 2)) 1 rfl
  refine isPlanarModel_shiftedGrid (pairGrid (P × unitInterval))
    (fun r ↦ ((cubeBox (j + 1) longVertices r).toOrderHom).comp (vertexMap z r))
    (IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 z.1)
      (by unfold pairProfile; fun_prop) (φ := fun p : P × unitInterval ↦ (p.2 : ℝ))
      (continuous_subtype_val.comp continuous_snd) univ) hc (fun s ↦ ?_) (fun s X hX ↦ ?_)
    ((isBirthModel_longCubeGrid (j := j + 1) 1 z).first ho) fun s X _ hd y h ↦ ?_
  · simp only [MovingGrid.reindex, OrderHom.comp_coe, Function.comp_apply,
      OrderEmbedding.toOrderHom_coe, (h₁ _).1, (h₁ _).2]
    exact ⟨(pairGrid_bounds 0 _ s).2.1, (pairGrid_bounds 0 _ s).2.2⟩
  · simp only [MovingGrid.reindex, OrderHom.comp_coe, Function.comp_apply,
      OrderEmbedding.toOrderHom_coe, (h₀ _).1, (h₀ _).2] at hX
    exact pairProfile_mem_bounds s.2.2.1 s.2.2.2
      ⟨(pairGrid_bounds _ 0 s).1.1.trans hX.1.le, hX.2.le.trans (pairGrid_bounds _ 0 s).1.2⟩
  · simp only [MovingGrid.reindex, OrderHom.comp_coe, Function.comp_apply,
      OrderEmbedding.toOrderHom_coe, (h₁ _).1, (h₁ _).2] at h
    obtain ⟨h₁', h₂'⟩ := abs_le.1 (pairProfile_critical s.2.2.1 hd).1
    rcases (pairGrid_long_outside (P := P × unitInterval) (vertexMap z (Fin.last (j + 2)) y) s).2
      with e | e <;> linarith [h.1, h.2]

end CobordismGeneral.Generation
