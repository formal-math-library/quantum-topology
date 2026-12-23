/-
The jumps across the graphs of a band on one fibre.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxOctagon
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps

/-!
# Jumps on a fibre of a band

On one fibre of each band two points next to a graph give a function its jump across that graph.
For a function constant on the regions of some of the four families the jump is zero at a graph
of another family, and as the fibre begins and ends in the connected outside the jumps at the
auxiliary and the third graph add up to zero when these two families are all the curves.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.loopPoint`, `loopJump`: the points and the jumps.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.loopJump_eq_zero`: a jump off the families.
* `FloerAnalysis.Surgery.TriangleFrame.loopJump_zero_add_three`: the jumps of the pair.
* `FloerAnalysis.Surgery.TriangleFrame.loopPoint_notMem`: the points are off the families.
-/

open Set Filter Topology Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The four heights on the fibre at `2 π / 3`. -/
theorem auxGraphs_fibre (ε : ℝ) (c : Fin 4) :
    auxGraphs ε c (2 * π / 3) = ![ε / 2, 0, ε * (√3 / 2), ε * √3] c := by
  have h1 : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.sin (2 * π / 3 - π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three]
  fin_cases c <;> simp [auxGraphs, h1, h2, h3] <;> ring

/-- **The fibre at `2 π / 3`**: its four heights are at least `ε / 3` apart. -/
theorem abs_auxGraphs_sub_gt {ε : ℝ} (hε : 0 < ε) {a c : Fin 4} (h : a ≠ c) :
    ε / 3 < |auxGraphs ε a (2 * π / 3) - auxGraphs ε c (2 * π / 3)| := by
  have hs : (17 / 10 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlt : ε * (17 / 10) < ε * √3 := mul_lt_mul_of_pos_left hs hε
  rw [auxGraphs_fibre, auxGraphs_fibre, lt_abs]
  fin_cases a <;> fin_cases c <;> first
    | exact absurd rfl h
    | (left; simp; linarith)
    | (right; simp; linarith)

/-- The heights on that fibre are small. -/
theorem abs_auxGraphs_le {ε : ℝ} (hε : 0 < ε) (c : Fin 4) (θ : ℝ) :
    |auxGraphs ε c θ| ≤ 2 * ε := by
  fin_cases c <;> simp only [auxGraphs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_neg, abs_mul, abs_zero,
    abs_of_pos hε, abs_two]
  · nlinarith [Real.abs_cos_le_one θ]
  · linarith
  · nlinarith [Real.abs_sin_le_one θ]
  · nlinarith [Real.abs_sin_le_one (θ - π / 3)]

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The point of a fibre of a band beside the graph `c`. -/
def loopPoint (ε : ℝ) (i : Fin t) (r : ℝ) (c : Fin 4) : S :=
  F.band i (2 * π / 3, auxGraphs ε c (2 * π / 3) + r)

/-- The increase of a function across the graph `c` on that fibre. -/
def loopJump (ε : ℝ) (i : Fin t) (c : Fin 4) (f : S → ℤ) : ℤ :=
  f (F.loopPoint ε i (ε / 10) c) - f (F.loopPoint ε i (-(ε / 10)) c)

/-- In a band a point is on a family when its height is that of the graph. -/
theorem band_mem_auxFamilies_iff (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius) (i : Fin t) {θ y : ℝ} (hy : |y| < 1) (c : Fin 4) :
    F.band i (θ, y) ∈ circleSet (F.auxFamilies hε hε' c) ↔ y = auxGraphs ε c θ := by
  have hsmall : ∀ s, |auxGraphs ε c s| < 1 := fun s => by linarith [abs_auxGraphs_lt hε hε4 c s]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    induction k using Fin.lastCases with
    | last =>
      obtain ⟨v, hv, he⟩ := F.range_auxFamilies_last_subset hε hε' hr c hk
      exact absurd he.symm (F.band_ne_torus i (θ, y) hy v hv)
    | cast j =>
      rw [F.range_auxFamilies_castSucc] at hk
      obtain ⟨s, hs⟩ := hk
      obtain rfl := F.band_disjoint j i _ (θ, y) (hsmall s) hy hs
      obtain ⟨h2, n, hn⟩ := (F.isBand j).injective _ _ (hsmall s) hy hs
      simp only at h2 hn
      rw [← h2, show θ = s - n * (2 * π) by linarith, (periodic_auxGraphs ε c).sub_int_mul_eq]
  · rintro rfl
    refine mem_iUnion.2 ⟨i.castSucc, ?_⟩
    rw [F.range_auxFamilies_castSucc]
    exact ⟨θ, rfl⟩

/-- **The points of the loops are off the four families.** -/
theorem loopPoint_notMem (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    (i : Fin t) (c : Fin 4) {r : ℝ} (hr0 : |r| = ε / 10) :
    F.loopPoint ε i r c ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a) := by
  intro h
  obtain ⟨a, ha⟩ := mem_iUnion.1 h
  have hy := abs_le.1 (abs_auxGraphs_le hε c (2 * π / 3))
  have hr' := abs_le.1 hr0.le
  rw [loopPoint, F.band_mem_auxFamilies_iff hε hε' (by linarith) hr i
    (abs_lt.2 ⟨by linarith, by linarith⟩)] at ha
  rcases eq_or_ne a c with rfl | hne
  · rw [add_eq_left.1 ha, abs_zero] at hr0
    linarith
  · have := abs_auxGraphs_sub_gt hε hne
    rw [← ha, add_sub_cancel_left, hr0] at this
    linarith

variable {C : Set S} {f : S → ℤ}
  (hf : ∀ u ∈ Cᶜ, ∀ u' ∈ connectedComponentIn Cᶜ u, f u' = f u)
include hf

/-- A function takes one value along a piece of a fibre off the graphs of its families. -/
theorem eq_of_fibre (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius) (i : Fin t)
    {A : Set (Fin 4)} (hC : C ⊆ ⋃ a ∈ A, circleSet (F.auxFamilies hε hε' a)) {θ y₀ y₁ : ℝ}
    (h01 : y₀ ≤ y₁) (hb : -1 < y₀ ∧ y₁ < 1) (h : ∀ a ∈ A, auxGraphs ε a θ ∉ Icc y₀ y₁) :
    f (F.band i (θ, y₀)) = f (F.band i (θ, y₁)) := by
  refine Plus.eq_of_isPreconnected hf
    ((isPreconnected_Icc (a := y₀) (b := y₁)).image (fun y => F.band i (θ, y))
      ((F.isBand i).contMDiff.continuous.comp (by fun_prop)).continuousOn) ?_
    (mem_image_of_mem _ (left_mem_Icc.2 h01)) (mem_image_of_mem _ (right_mem_Icc.2 h01))
  rintro _ ⟨y, hy, rfl⟩ hyC
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hC hyC)
  rw [F.band_mem_auxFamilies_iff hε hε' hε4 hr i
    (abs_lt.2 ⟨by linarith [hy.1, hb.1], by linarith [hy.2, hb.2]⟩)] at hya
  exact h a ha (hya ▸ hy)

/-- **Off a family** the jump at its graph is zero. -/
theorem loopJump_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    (i : Fin t) {A : Set (Fin 4)} (hC : C ⊆ ⋃ a ∈ A, circleSet (F.auxFamilies hε hε' a))
    {c : Fin 4} (hc : c ∉ A) : F.loopJump ε i c f = 0 := by
  have hy := abs_le.1 (abs_auxGraphs_le hε c (2 * π / 3))
  rw [loopJump, sub_eq_zero]
  refine (F.eq_of_fibre hf hε hε' (by linarith) hr i hC (by linarith)
    ⟨by linarith, by linarith⟩ fun a ha ⟨h0, h1⟩ => ?_).symm
  have := abs_auxGraphs_sub_gt hε (fun e => hc (e ▸ ha) : a ≠ c)
  rcases lt_abs.1 this with h | h <;> linarith

/-- **The auxiliary family and the longitude**: the fibre leaves the inner part at both ends,
so the two jumps add up to zero. -/
theorem loopJump_zero_add_three (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    (i : Fin t)
    (hC : C ⊆ ⋃ a ∈ ({0, 3} : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) :
    F.loopJump ε i 0 f + F.loopJump ε i 3 f = 0 := by
  set h₀ := auxGraphs ε 0 (2 * π / 3) with e₀
  set h₃ := auxGraphs ε 3 (2 * π / 3) with e₃
  have hy := abs_le.1 (abs_auxGraphs_le hε 0 (2 * π / 3))
  have hy' := abs_le.1 (abs_auxGraphs_le hε 3 (2 * π / 3))
  have hlt : h₀ + ε / 3 < h₃ := by
    have hs : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    simp [e₀, e₃, auxGraphs_fibre]
    nlinarith
  have key : ∀ y₀ y₁ : ℝ, -1 / 2 ≤ y₀ → y₁ ≤ 1 / 2 → y₀ ≤ y₁ →
      (y₁ < h₀ ∨ h₀ < y₀) → (y₁ < h₃ ∨ h₃ < y₀) →
      f (F.band i (2 * π / 3, y₀)) = f (F.band i (2 * π / 3, y₁)) := by
    intro y₀ y₁ a₀ a₁ h01 hh₀ hh₃
    refine F.eq_of_fibre hf hε hε' (by linarith) hr i hC h01 ⟨by linarith, by linarith⟩
      fun a ha ⟨b₀, b₁⟩ => ?_
    rcases ha with rfl | rfl
    · rcases hh₀ with h | h <;> linarith
    · rcases hh₃ with h | h <;> linarith
  have hout : f (F.band i (2 * π / 3, -1 / 2)) = f (F.band i (2 * π / 3, 1 / 2)) :=
    Plus.eq_of_isPreconnected hf F.outside_isPreconnected (compl_subset_compl.2
      (hC.trans (iUnion₂_subset fun a _ =>
        F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr a)))
      (F.band_notMem_inner i (by norm_num [abs_of_pos]))
      (F.band_notMem_inner i (by norm_num [abs_of_pos]))
  simp only [loopJump, loopPoint, ← e₀, ← e₃]
  rw [← key (-1 / 2) (h₀ + -(ε / 10)) le_rfl (by linarith) (by linarith) (Or.inl (by linarith))
      (Or.inl (by linarith)),
    key (h₀ + ε / 10) (h₃ + -(ε / 10)) (by linarith) (by linarith) (by linarith)
      (Or.inr (by linarith)) (Or.inl (by linarith)),
    key (h₃ + ε / 10) (1 / 2) (by linarith) le_rfl (by linarith) (Or.inr (by linarith))
      (Or.inr (by linarith)), hout]
  ring

end TriangleFrame

end FloerAnalysis.Surgery

end
