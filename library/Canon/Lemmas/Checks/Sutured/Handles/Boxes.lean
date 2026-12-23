/-
Boxes about the saddles above the surface of a balanced diagram.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SaddleSlab
import Canon.Lemmas.Checks.Sutured.Handles.Arcs

/-!
# Boxes about the saddles

Each saddle above the level zero has a box, the product of a disc and an interval, in which the
field contracts the disc and expands the interval.

## Main definitions

* `Checks.Handles.IsBoxes u g b c`: disjoint boxes `c j` about the points `b j`.

## Main results

* `Checks.Handles.IsSide.exists_boxes`: they exist.
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Topology

noncomputable section

namespace Checks.Handles

open Sutured

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The product of a disc and an interval, both of radius two. -/
def box : Set (Plane × ℝ) := {p | ‖p.1‖ ≤ 2 ∧ |p.2| ≤ 2}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Disjoint boxes about the points `b j`, above the level zero, in which the field contracts the
disc and expands the interval. -/
structure IsBoxes {d : ℕ} (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (b : Fin d → M)
    (c : Fin d → Plane × ℝ → M) : Prop where
  zero : ∀ j, c j 0 = b j
  pos : ∀ j, ∀ p ∈ box, 0 < g (c j p)
  mem_interior : ∀ j, ∀ p ∈ box, c j p ∈ (𝓡∂ 3).interior M
  inj : ∀ j k, ∀ p ∈ box, ∀ q ∈ box, c j p = c k q → j = k ∧ p = q
  continuousAt : ∀ j, ∀ p ∈ box, ContinuousAt (c j) p
  inverse : ∀ j, ∃ κ : M → Plane × ℝ, ∀ p ∈ box, Tendsto κ (𝓝 (c j p)) (𝓝 p) ∧
    ∀ᶠ q in 𝓝 (c j p), c j (κ q) = q
  reaches : ∀ j p t, p ∈ box → (Real.exp (-t) • p.1, Real.exp t * p.2) ∈ box →
    CurveReaches u (c j p) t (c j (Real.exp (-t) • p.1, Real.exp t * p.2))

/-- Between two points of a box the linear flow stays in it. -/
theorem mem_box_of_mem_uIcc {p : Plane × ℝ} {s t : ℝ} (hs : s ∈ uIcc 0 t) (hp : p ∈ box)
    (hp' : (Real.exp (-t) • p.1, Real.exp t * p.2) ∈ box) :
    (Real.exp (-s) • p.1, Real.exp s * p.2) ∈ box := by
  simp only [box, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, Real.abs_exp, abs_mul] at hp hp' ⊢
  rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans hp.1,
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) (abs_nonneg _)).trans hp'.2⟩
  · exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)).trans
      hp'.1, (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 h2)).trans hp.2⟩

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {d : ℕ} {b : Fin d → M}

omit [CompactSpace M] in
/-- **The saddles of a side have boxes.** -/
theorem IsSide.exists_boxes (h : IsSide u g b) : ∃ c, IsBoxes u g b c := by
  choose k Φ hΦ using h.saddle
  obtain ⟨U, hU, hdisj⟩ := (finite_range b).t2_separation
  have hev : ∀ᶠ a in 𝓝 ((0 : ℝ), (0 : Plane)), ∀ j, axialPoint (k j) a.1 a.2 ∈ (Φ j).target ∧
      (Φ j).symm (axialPoint (k j) a.1 a.2) ∈ U (b j) ∩ {q | 0 < g q} := by
    refine eventually_all.2 fun j => ?_
    have h1 : ContinuousAt (fun a : ℝ × Plane => axialPoint (k j) a.1 a.2) (0, 0) :=
      (continuous_axialPoint (k j)).continuousAt
    have ht : axialPoint (k j) 0 0 ∈ (Φ j).target := by
      rw [axialPoint_zero]; exact (hΦ j).zero_mem_target
    refine (h1.eventually ((Φ j).open_target.mem_nhds ht)).and
      ((((Φ j).continuousAt_symm ht).comp (f := fun a : ℝ × Plane => axialPoint (k j) a.1 a.2)
        h1).eventually (((hU _).2.inter (isOpen_lt continuous_const h.continuous)).mem_nhds ?_))
    show (Φ j).symm (axialPoint (k j) 0 0) ∈ _
    rw [axialPoint_zero, (hΦ j).symm_zero]
    exact ⟨(hU _).1, h.pos j⟩
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  set A : Fin d → Plane × ℝ → EuclideanSpace ℝ (Fin 3) := fun j p =>
    axialPoint (k j) (R / 2 * p.2) ((R / 2) • p.1)
  have hA : ∀ j, Continuous (A j) := fun j => (continuous_axialPoint (k j)).comp
    (by fun_prop : Continuous fun p : Plane × ℝ => (R / 2 * p.2, (R / 2) • p.1))
  have hbox : ∀ j, ∀ p ∈ box, A j p ∈ (Φ j).target ∧ (Φ j).symm (A j p) ∈ U (b j) ∩ {q | 0 < g q} :=
    fun j p hp => hsub (x := (R / 2 * p.2, (R / 2) • p.1)) (by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, dist_zero_right, sub_zero,
        abs_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hR)]
      exact ⟨by nlinarith [hp.2], by nlinarith [hp.1]⟩) j
  have hR2 : R / 2 ≠ 0 := (half_pos hR).ne'
  refine ⟨fun j p => (Φ j).symm (A j p), fun j => ?_, fun j p hp => (hbox j p hp).2.2,
    fun j p hp => (hΦ j).subset_interior ((Φ j).map_target (hbox j p hp).1),
    fun i j p hp q hq he => ?_, fun j p hp => ((Φ j).continuousAt_symm (hbox j p hp).1).comp
      (hA j).continuousAt, fun j => ?_, fun j p t hp hp' => ?_⟩
  · simp [A, (hΦ j).symm_zero]
  · obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hdisj (mem_range_self i) (mem_range_self j) (h.injective.ne hne))
        (hbox i p hp).2.1 (he ▸ (hbox j q hq).2.1)
    have h1 := axialPoint_inj.1 ((Φ i).symm.injOn (hbox i p hp).1 (hbox i q hq).1 he)
    exact ⟨rfl, Prod.ext (smul_right_injective _ hR2 h1.2) (mul_left_cancel₀ hR2 h1.1)⟩
  · set κ : M → Plane × ℝ := fun q =>
      ((R / 2)⁻¹ • planePart (k j) (Φ j q), (R / 2)⁻¹ * Φ j q (k j))
    refine ⟨κ, fun p hp => ?_⟩
    have hs := (Φ j).map_target (hbox j p hp).1
    have hκ : κ ((Φ j).symm (A j p)) = p := by
      simp only [κ, (Φ j).right_inv (hbox j p hp).1, A, planePart_axialPoint,
        axialPoint_apply_self, inv_smul_smul₀ hR2, inv_mul_cancel_left₀ hR2]
    refine ⟨?_, ((Φ j).open_source.eventually_mem hs).mono fun q hq => ?_⟩
    · have h1 : ContinuousAt κ ((Φ j).symm (A j p)) :=
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
          (((R / 2)⁻¹ • planePart (k j) x, (R / 2)⁻¹ * x (k j)) : Plane × ℝ)).continuousAt.comp
            ((Φ j).continuousAt hs)
      rwa [ContinuousAt, hκ] at h1
    · simp only [A, κ, smul_inv_smul₀ hR2, mul_inv_cancel_left₀ hR2, axialPoint_planePart,
        (Φ j).left_inv hq]
  · have hflow : ∀ s, A j (Real.exp (-s) • p.1, Real.exp s * p.2) =
        saddleFlow (k j) (-s) (A j p) := fun s => by
      simp only [A, saddleFlow_axialPoint, neg_neg]
      congr 1
      · ring
      · exact smul_comm _ _ _
    refine curveReaches_neg_iff.1 ⟨fun s => (Φ j).symm (saddleFlow (k j) s (A j p)), fun s hs => ?_,
      by simp [saddleFlow_zero], by simp only [hflow]⟩
    have hs' : -s ∈ uIcc 0 t := by
      rcases mem_uIcc.1 hs with h1 | h1 <;> refine mem_uIcc.2 ?_
      · exact Or.inr ⟨by linarith [h1.2], by linarith [h1.1]⟩
      · exact Or.inl ⟨by linarith [h1.2], by linarith [h1.1]⟩
    refine ((hΦ j).hasMFDerivAt_symm_saddleFlow ?_).hasMFDerivWithinAt
    have h1 := (hbox j _ (mem_box_of_mem_uIcc hs' hp hp')).1
    rwa [hflow, neg_neg] at h1

end Checks.Handles

end
