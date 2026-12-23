/-
Where the lines of the layers of a picture of the stairs lie.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.Moved
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.TangleBridge.Isotopy
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SweepStrands

/-!
# The lines of the layers

The lines of a layer in a diagram form a compact subset of the open cube; between the middle levels
they are the sides alone, and a turn lies beyond its last level.

## Main results

* `FurtherProofs.Orbifold.StairPicture.isCompact_layerMarks`: they are compact.
* `FurtherProofs.Orbifold.StairPicture.layerMarks_subset`: they are in the cube.
* `FurtherProofs.Orbifold.StairPicture.mark_middle`: in the middle they are sides.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {T : C} {sl : Fin g → C}
  {coupon : RegionIndex g → Bool → Arrow C}

namespace StairPicture

variable {E : Figure C} (P : StairPicture E T sl coupon)

/-- Every triangle has its place in the order of the strands. -/
theorem exists_orderIndex (x : RegionIndex g) :
    ∃ m : Fin (regionOrder g).length, (regionOrder g)[m] = (Sum.inl x : RegionStrand g) := by
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem (mem_regionOrder (Sum.inl x : RegionStrand g))
  exact ⟨⟨n, hn⟩, e⟩

/-- The spans of the sides lie strictly between the ends. -/
theorem sideSpan_subset (i : Fin 2) (right : Bool) :
    sideSpan P.step g i right ⊆ Icc (P.step false i (regionOrder g).length)
      (P.step true i (regionOrder g).length) ∧
    0 < P.step false i (regionOrder g).length ∧ P.step true i (regionOrder g).length < 1 := by
  have l₁ := P.step_mono false i (Nat.zero_le (regionOrder g).length) le_rfl
  have l₂ := P.step_mono true i (Nat.zero_le (regionOrder g).length) le_rfl
  have b₁ := P.step_last false i
  have b₂ := P.step_last true i
  have h₀ := (P.cut_mem 0).1
  have h₃ := (P.cut_mem 3).2
  simp only [outward, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul, neg_le_neg_iff,
    neg_lt_neg_iff, cond_false, cond_true] at l₁ l₂ b₁ b₂
  refine ⟨?_, ?_, ?_⟩
  · rw [sideSpan]
    cases right
    · exact Icc_subset_Icc l₁ l₂
    · exact subset_rfl
  · exact (show (0 : ℝ) ≤ ![P.cut 0, 0] i by fin_cases i <;> simp [h₀.le]).trans_lt b₁
  · exact b₂.trans_le (show ![P.cut 3, 1] i ≤ (1 : ℝ) by fin_cases i <;> simp [h₃.le])

/-- The middle is in every span of a side. -/
theorem middle_subset_sideSpan (i : Fin 2) (right : Bool) :
    Icc (P.cut 1) (P.cut 2) ⊆ sideSpan P.step g i right := by
  have h₁ : P.cut 0 < P.cut 1 := P.cut_mono (by decide)
  have h₂ : P.cut 2 < P.cut 3 := P.cut_mono (by decide)
  have l₁ := P.step_mono false i (Nat.zero_le (regionOrder g).length) le_rfl
  have l₂ := P.step_mono true i (Nat.zero_le (regionOrder g).length) le_rfl
  simp only [outward, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul, neg_le_neg_iff,
    P.step_zero, cond_false, cond_true] at l₁ l₂
  intro z hz
  rw [sideSpan]
  cases right <;> simp only [cond_false, cond_true, P.step_zero, mem_Icc] <;>
    revert l₁ l₂ <;> fin_cases i <;> simp <;> intros <;> constructor <;> linarith [hz.1, hz.2]

/-- **A turn stays beyond its last level.** -/
theorem apex_beyond (h : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    outward h * P.step h i (regionOrder g).length ≤ outward h * (P.apex h i t).2.2 := by
  obtain ⟨e₀, e₁, -, t₀, ht₀, -, r₁, r₂⟩ := P.apex_shape h i
  set n := (regionOrder g).length
  set top := P.step h i n
  have htop : top ∈ sideSpan P.step g i true := by
    have l₁ := P.step_mono false i (Nat.zero_le n) le_rfl
    have l₂ := P.step_mono true i (Nat.zero_le n) le_rfl
    have l₃ := P.middle_subset_sideSpan i false ⟨le_rfl, (P.cut_mono.monotone (by decide))⟩
    simp only [sideSpan, outward, Bool.false_eq_true, if_false, if_true, cond_false, cond_true,
      neg_mul, one_mul, neg_le_neg_iff, mem_Icc] at l₁ l₂ l₃ ⊢
    cases h <;> exact ⟨by simp only [top, n] at *; linarith, by simp only [top, n] at *; linarith⟩
  have hn : 0 < n := by
    obtain ⟨m, -⟩ := exists_orderIndex (g := g) (.inr (0, false))
    exact m.pos
  have hp : (P.point h i n).2.2 = top := by
    obtain ⟨m, hm⟩ : ∃ m : Fin n, (m : ℕ) + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
    by_cases hc : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i
    · have e := (P.runner_ends h i m hc).2
      simp only [levelEnd, cond_true] at e
      rw [hm] at e
      rw [← e]
      refine (P.runner_shows h i m hc).2 _ ?_
      have := P.step_lt h i m m.2
      simp only [← hm]
      cases h <;> simp only [runTime, outward, Bool.false_eq_true, if_false, if_true,
        cond_false, cond_true, mem_Icc] at this ⊢ <;> constructor <;> linarith
    · push Not at hc
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨k, hk₁, hk₂, -, e⟩ := P.corner_ends h x m hx true
      simp only [levelEnd, cond_true] at e
      rw [hm] at e
      rw [← e, ((P.corner_shape h x m hx).1 k).2, hk₂]
      have := P.step_lt h (layerOf x) m m.2
      simp only [top, ← hm]
      cases h <;> simp only [hk₁, outward, Bool.false_eq_true, if_false, if_true] at this ⊢ <;>
        simp <;> linarith
  set u : ℝ → ℝ := fun t => outward h * (P.apex h i t).2.2
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (outward h * (deriv (P.apex h i) t).2.2) t :=
    fun t ht => (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t
      ((P.apex_shows h i t ht).1.differentiableAt (by simp)).hasDerivAt)).const_mul _
  have hc : ContinuousOn u (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  rcases le_or_gt t t₀ with hle | hlt
  · have hm : MonotoneOn u (Icc 0 t₀) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc le_rfl ht₀.2.le))
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hd x ⟨hx.1.le, (hx.2.trans ht₀.2).le⟩).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Icc] at hx
        rw [(hd x ⟨hx.1.le, (hx.2.trans ht₀.2).le⟩).deriv]
        exact (r₁ x ⟨hx.1.le, hx.2⟩).le
    have := hm ⟨le_rfl, ht₀.1.le⟩ ⟨ht.1, hle⟩ ht.1
    simpa only [u, e₀, hp] using this
  · have hm : AntitoneOn u (Icc t₀ 1) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc ht₀.1.le le_rfl))
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hd x ⟨(ht₀.1.trans hx.1).le, hx.2.le⟩).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Icc] at hx
        rw [(hd x ⟨(ht₀.1.trans hx.1).le, hx.2.le⟩).deriv]
        exact (r₂ x ⟨hx.1, hx.2.le⟩).le
    have := hm ⟨hlt.le, ht.2⟩ ⟨ht₀.2.le, le_rfl⟩ ht.2
    simpa only [u, e₁, (P.side_shows i true).2 _ htop] using this

/-- A turn lies in the open interval of heights, and off the open middle. -/
theorem apex_time (h : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.apex h i t).2.2 ∈ Ioo (0 : ℝ) 1 ∧ (P.apex h i t).2.2 ∉ Ioo (P.cut 1) (P.cut 2) ∧
      (i = 1 → (P.apex h i t).2.2 ∉ Ioo (P.cut 0) (P.cut 3)) := by
  obtain ⟨-, -, hall, -⟩ := P.apex_shape h i
  have h₁ := (hall t ht).2.2.2
  have h₂ := P.apex_beyond h i ht
  have l := P.step_mono h i (Nat.zero_le (regionOrder g).length) le_rfl
  rw [P.step_zero] at l
  have c₀ := (P.cut_mem 0).1
  have c₃ := (P.cut_mem 3).2
  have c01 : P.cut 0 < P.cut 1 := P.cut_mono (by decide)
  have c12 : P.cut 1 < P.cut 2 := P.cut_mono (by decide)
  have c23 : P.cut 2 < P.cut 3 := P.cut_mono (by decide)
  cases h <;>
    simp only [outward, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul,
      neg_le_neg_iff, neg_lt_neg_iff, cond_false, cond_true] at h₁ h₂ l <;>
    revert h₁ l <;> fin_cases i <;> simp at h₂ ⊢ <;> intros <;>
    (first | refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ | refine ⟨⟨?_, ?_⟩, ?_⟩) <;>
    (try intro) <;> linarith

/-- **Between the middle levels the lines of a layer are its sides.** -/
theorem mark_middle {i : Fin 2} {y : ℝ × ℝ × ℝ} (hy : y ∈ P.layerMarks i)
    (hz : y.2.2 ∈ Ioo (P.cut 1) (P.cut 2)) : ∃ right, y = P.side i right y.2.2 := by
  simp only [layerMarks, mem_union, mem_iUnion, mem_image] at hy
  rcases hy with (⟨r, z, hz', rfl⟩ | ⟨h, m, hm, z, hz', rfl⟩) | (⟨h, x, -, k, t, ht, rfl⟩ |
    ⟨h, t, ht, rfl⟩)
  · exact ⟨r, by rw [(P.side_shows i r).2 z hz']⟩
  · rw [(P.runner_shows h i m hm).2 z hz'] at hz
    exact absurd hz (P.band_mem h i m.2 (runTime_subset h _ _ hz')).2
  · obtain ⟨m, hm⟩ := exists_orderIndex x
    exact absurd hz (P.band_mem h _ m.2 (((P.corner_shape h x m hm).2.2.2.2 k t ht).1)).2
  · exact absurd hz (P.apex_time h i ht).2.1

variable {P}

/-- The lines of a layer are points of the figure, at times between the ends. -/
theorem mark_shown {i : Fin 2} {y : ℝ × ℝ × ℝ} (hy : y ∈ P.layerMarks i) :
    (∃ z ∈ E.1, z.1 = y) ∧ y.2.2 ∈ Ioo (0 : ℝ) 1 := by
  simp only [layerMarks, mem_union, mem_iUnion, mem_image] at hy
  obtain ⟨hsub, h₀, h₁⟩ := P.sideSpan_subset i true
  have hT : ∀ w ∈ sideSpan P.step g i true, w ∈ Ioo (0 : ℝ) 1 := fun w hw =>
    ⟨h₀.trans_le (hsub hw).1, (hsub hw).2.trans_lt h₁⟩
  rcases hy with (⟨r, z, hz', rfl⟩ | ⟨h, m, hm, z, hz', rfl⟩) | (⟨h, x, hx, k, t, ht, rfl⟩ |
    ⟨h, t, ht, rfl⟩)
  · obtain ⟨-, -, ν, -, hmem⟩ := (P.side_shows i r).1 z hz'
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    rw [(P.side_shows i r).2 z hz']
    exact ⟨h₀.trans_le ((P.sideSpan_subset i r).1 hz').1,
      ((P.sideSpan_subset i r).1 hz').2.trans_lt h₁⟩
  · obtain ⟨-, -, ν, -, hmem⟩ := (P.runner_shows h i m hm).1 z hz'
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    rw [(P.runner_shows h i m hm).2 z hz']
    exact hT z (P.band_mem h i m.2 (runTime_subset h _ _ hz')).1
  · obtain ⟨-, -, ν, -, hmem⟩ := P.corner_shows h x k t ht
    obtain ⟨m, hm⟩ := exists_orderIndex x
    subst hx
    exact ⟨⟨_, hmem, rfl⟩,
      hT _ (P.band_mem h _ m.2 (((P.corner_shape h x m hm).2.2.2.2 k t ht).1)).1⟩
  · obtain ⟨-, -, ν, -, hmem⟩ := P.apex_shows h i t ht
    exact ⟨⟨_, hmem, rfl⟩, (P.apex_time h i ht).1⟩

variable (P)

/-- **The lines of a layer form a compact set.** -/
theorem isCompact_layerMarks (i : Fin 2) : IsCompact (P.layerMarks i) := by
  have hc : ∀ {F : Figure C} {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ},
      ShowsPath F X d γ I → IsCompact I → IsCompact (γ '' I) := fun h hI =>
    hI.image_of_continuousOn fun t ht => (h t ht).1.continuousAt.continuousWithinAt
  refine (IsCompact.union ?_ ?_).union (IsCompact.union ?_ ?_)
  · exact isCompact_iUnion fun r => hc (P.side_shows i r).1 isCompact_Icc
  · exact isCompact_iUnion fun h => isCompact_iUnion fun m => isCompact_iUnion fun hm =>
      hc (P.runner_shows h i m hm).1 (by cases h <;> exact isCompact_Icc)
  · exact isCompact_iUnion fun h => isCompact_iUnion fun x => isCompact_iUnion fun _ =>
      isCompact_iUnion fun k => hc (P.corner_shows h x k) isCompact_Icc
  · exact isCompact_iUnion fun h => hc (P.apex_shows h i) isCompact_Icc

variable {P}

/-- **The lines of a layer of a picture in a diagram are in the open cube.** -/
theorem layerMarks_subset [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
    {D : Diagram A B} (hD : D.figure = E) (i : Fin 2) :
    P.layerMarks i ⊆ openCube := by
  intro y hy
  obtain ⟨⟨z, hz, rfl⟩, hT⟩ := mark_shown hy
  rw [← hD] at hz
  rcases D.mem_openCube_or_of_mem_figure hz with h | ⟨top, a, -, e⟩
  · exact h
  · rw [e] at hT
    cases top <;> simp [level] at hT

end StairPicture

end FurtherProofs.Orbifold

end
