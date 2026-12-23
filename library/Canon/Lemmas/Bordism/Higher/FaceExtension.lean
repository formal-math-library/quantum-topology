import Canon.Bordism.Higher.ExtendedSimplex
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Extending smooth functions from the faces of an extended simplex

Smooth bounded functions on the faces of an extended simplex that agree where two faces meet are
the restrictions of one smooth bounded function. Near a vertex the function is corrected face by
face, along the projections that keep the vertex; the results are put together with weights that
vanish on the opposite faces.

## Main results

* `HigherBord.ExtSimplex.exists_smooth_extension`: the extension.
* `HigherBord.ExtSimplex.exists_smooth_faceFunction`: a smooth bounded function that vanishes
  exactly on the faces.
-/

open scoped ContDiff

namespace HigherBord.ExtSimplex

variable {l : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The projection to the face opposite to the vertex `i` in the direction of the vertex `j`. -/
noncomputable def slide (i j : Fin (l + 1)) : (Fin (l + 1) → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
  ContinuousLinearMap.id ℝ _ + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).smulRight
    (Pi.single j 1 - Pi.single i 1)

theorem slide_apply (i j : Fin (l + 1)) (s : Fin (l + 1) → ℝ) :
    slide i j s = s + s i • (Pi.single j 1 - Pi.single i 1) :=
  rfl

/-- A projection to a face keeps the sum of the coordinates. -/
theorem sum_slide (i j : Fin (l + 1)) (s : Fin (l + 1) → ℝ) :
    ∑ a, slide i j s a = ∑ a, s a := by
  simp [slide_apply, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Extension to a neighbourhood of a vertex. -/
theorem exists_smooth_extension_vertex (f : Fin (l + 1) → (Fin (l + 1) → ℝ) → V)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hb : ∀ i, ∃ C, ∀ s : ExtSimplex l, ‖f i s.1‖ ≤ C)
    (hc : ∀ i j (s : ExtSimplex l), s.1 i = 0 → s.1 j = 0 → f i s.1 = f j s.1)
    (j : Fin (l + 1)) (T : Finset (Fin (l + 1))) (hj : j ∉ T) :
    ∃ g : (Fin (l + 1) → ℝ) → V, ContDiff ℝ ∞ g ∧ (∃ C, ∀ s : ExtSimplex l, ‖g s.1‖ ≤ C) ∧
      ∀ i ∈ T, ∀ s : ExtSimplex l, s.1 i = 0 → g s.1 = f i s.1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, contDiff_const, ⟨0, fun s => by simp⟩, fun i hi => absurd hi (by simp)⟩
  | insert i T hi ih =>
    obtain ⟨hij, hjT⟩ := not_or.1 (Finset.mem_insert.not.1 hj)
    obtain ⟨g, hg, ⟨C, hC⟩, hgT⟩ := ih hjT
    obtain ⟨C', hC'⟩ := hb i
    let p : ExtSimplex l → ExtSimplex l := fun s => ⟨slide i j s.1, (sum_slide i j s.1).trans s.2⟩
    have hp : ∀ s, (p s).1 i = 0 := fun s => by
      simp [p, slide_apply, Ne.symm hij]
    refine ⟨fun s => g s + (f i (slide i j s) - g (slide i j s)),
      hg.add (((hf i).comp (slide i j).contDiff).sub (hg.comp (slide i j).contDiff)),
      ⟨C + (C' + C), fun s => ?_⟩, fun a ha s hs => ?_⟩
    · exact (norm_add_le _ _).trans (add_le_add (hC s)
        ((norm_sub_le _ _).trans (add_le_add (hC' (p s)) (hC (p s)))))
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · have : slide a j s.1 = s.1 := by simp [slide_apply, hs]
        simp only [this, add_sub_cancel]
      · have hai : a ≠ i := fun h => hi (h ▸ ha)
        have haj : a ≠ j := fun h => hjT (h ▸ ha)
        have h0 : (p s).1 a = 0 := by simp [p, slide_apply, hs, hai, haj]
        have h1 : g (slide i j s.1) = f i (slide i j s.1) :=
          (hgT a ha (p s) h0).trans (hc a i (p s) h0 (hp s))
        simp only [h1, sub_self, add_zero]
        exact hgT a ha s hs

/-- The squared length of the coordinates, made positive off the extended simplex too. -/
noncomputable def sqLength (s : Fin (l + 1) → ℝ) : ℝ :=
  ∑ i, s i ^ 2 + (1 - ∑ i, s i) ^ 2

theorem sqLength_pos (s : Fin (l + 1) → ℝ) : 0 < sqLength s := by
  by_contra h
  have h1 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 := sq_nonneg (1 - ∑ i, s i)
  unfold sqLength at h
  have h3 : ∑ i, s i ^ 2 = 0 := by linarith
  have h4 : ∀ i, s i = 0 := fun i => pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h3 i (Finset.mem_univ i))
  simp [h4] at h

/-- The weight of a vertex, which vanishes on the opposite face. -/
noncomputable def vertexWeight (i : Fin (l + 1)) (s : Fin (l + 1) → ℝ) : ℝ :=
  s i ^ 2 / sqLength s

theorem contDiff_vertexWeight (i : Fin (l + 1)) : ContDiff ℝ ∞ (vertexWeight i) := by
  refine ((contDiff_apply ℝ ℝ i).pow 2).div ?_ fun s => (sqLength_pos s).ne'
  exact (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2).add
    ((contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)).pow 2)

theorem vertexWeight_eq_zero_iff {i : Fin (l + 1)} {s : Fin (l + 1) → ℝ} :
    vertexWeight i s = 0 ↔ s i = 0 := by
  simp [vertexWeight, (sqLength_pos s).ne']

theorem vertexWeight_nonneg (i : Fin (l + 1)) (s : Fin (l + 1) → ℝ) : 0 ≤ vertexWeight i s :=
  div_nonneg (sq_nonneg _) (sqLength_pos s).le

/-- On the extended simplex the weights sum to one. -/
theorem sum_vertexWeight (s : ExtSimplex l) : ∑ i, vertexWeight i s.1 = 1 := by
  have h : sqLength s.1 = ∑ i, s.1 i ^ 2 := by simp [sqLength, s.2]
  simp only [vertexWeight]
  rw [← Finset.sum_div, ← h, div_self (sqLength_pos _).ne']

theorem vertexWeight_le_one (i : Fin (l + 1)) (s : ExtSimplex l) : vertexWeight i s.1 ≤ 1 :=
  (Finset.single_le_sum (fun i _ => vertexWeight_nonneg i s.1) (Finset.mem_univ i)).trans_eq
    (sum_vertexWeight s)

/-- **Extension from the faces**: smooth bounded functions on the faces of an extended simplex
that agree where two faces meet are the restrictions of one smooth bounded function. -/
theorem exists_smooth_extension (f : Fin (l + 1) → (Fin (l + 1) → ℝ) → V)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hb : ∀ i, ∃ C, ∀ s : ExtSimplex l, ‖f i s.1‖ ≤ C)
    (hc : ∀ i j (s : ExtSimplex l), s.1 i = 0 → s.1 j = 0 → f i s.1 = f j s.1) :
    ∃ g : (Fin (l + 1) → ℝ) → V, ContDiff ℝ ∞ g ∧ (∃ C, ∀ s : ExtSimplex l, ‖g s.1‖ ≤ C) ∧
      ∀ i (s : ExtSimplex l), s.1 i = 0 → g s.1 = f i s.1 := by
  choose g hg hgb hgf using fun j =>
    exists_smooth_extension_vertex f hf hb hc j (Finset.univ.erase j) (Finset.notMem_erase _ _)
  choose C hC using hgb
  refine ⟨fun s => ∑ j, vertexWeight j s • g j s,
    ContDiff.sum fun j _ => (contDiff_vertexWeight j).smul (hg j),
    ⟨∑ j, C j, fun s => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩,
    fun i s hs => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (vertexWeight_nonneg j s.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (vertexWeight_le_one j s)).trans (hC j s)
  · have h : ∀ j, vertexWeight j s.1 • g j s.1 = vertexWeight j s.1 • f i s.1 := fun j => by
      by_cases hij : i = j
      · subst hij
        rw [vertexWeight_eq_zero_iff.2 hs, zero_smul, zero_smul]
      · rw [hgf j i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) s hs]
    simp only [h]
    rw [← Finset.sum_smul, sum_vertexWeight, one_smul]

/-- There is a smooth bounded function that vanishes exactly on the faces. -/
theorem exists_smooth_faceFunction (l : ℕ) :
    ∃ b : (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ b ∧ (∃ C, ∀ s : ExtSimplex l, ‖b s.1‖ ≤ C) ∧
      ∀ s, b s = 0 ↔ ∃ i, s i = 0 := by
  refine ⟨fun s => ∏ i, vertexWeight i s, contDiff_prod fun i _ => contDiff_vertexWeight i,
    ⟨1, fun s => ?_⟩, fun s => ?_⟩
  · rw [norm_prod]
    exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => by
      rw [Real.norm_of_nonneg (vertexWeight_nonneg i s.1)]
      exact vertexWeight_le_one i s
  · simp [Finset.prod_eq_zero_iff, vertexWeight_eq_zero_iff]

end HigherBord.ExtSimplex
