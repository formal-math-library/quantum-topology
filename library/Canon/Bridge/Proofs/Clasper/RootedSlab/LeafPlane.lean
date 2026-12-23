/-
The plane section of the chart of a disk-leaf, product charts, and the free places of trees.
-/
import Canon.Bridge.Proofs.Clasper.Model.ForthMaps
import Canon.Bridge.Proofs.Clasper.RootedSlab.BranchPicture
import Canon.Lemmas.Clasper.RootedSlab.BallChart
import Canon.Lemmas.Clasper.RootedSlab.SideTree

/-!
# The plane under the picture of a branch

A tree of places has a free place, and the branch there is the whole tree.  The domain of the
chart of this place is a product of heights with a star-shaped part of the plane, which contains
the column of a picture; and product charts with increasing heights preserve the orientations.

## Main definitions and results

* `Clasper.TreeSurgery.PlaceSystem.IsTreeSet.exists_isFree`, `branch_eq_univ`.
* `Clasper.RootedSlab.leafPlaneSection`: the section of the domain of a disk-leaf chart.
* `Clasper.RootedSlab.ProductChart.preserves_map`: product charts preserve the orientations.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Clasper

namespace TreeSurgery.PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*} {S : PlaceSystem o ι V}

/-- A tree of places has a free place. -/
theorem IsTreeSet.exists_isFree {C : Set ι} {m : ℕ} (hC : S.IsTreeSet C m) :
    ∃ x, S.IsFree C x := by
  cases hC with
  | edge x =>
    refine ⟨x, Or.inl rfl, ?_⟩
    rintro y (rfl | rfl) h
    · rfl
    · exact absurd h (S.con_partner_ne x)
  | @grow C m y₀ y₁ y₂ hC hy₀ h₁ h₂ h₀₁ h₀₂ h₁₂ hf₁ hf₂ =>
    refine ⟨S.partner y₁, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    rintro y (hy | rfl | rfl | rfl | rfl) h
    · exact absurd h (hf₁ y hy)
    · exact absurd h.symm (S.con_partner_ne y)
    · rfl
    · exact absurd ((h₁.trans h₂.symm).trans h).symm (S.con_partner_ne y₁)
    · exact absurd (S.eq_of_con_eq (h₁.trans h₂.symm) h.symm) h₁₂

/-- The branch at a free place of a tree of places is the whole tree. -/
theorem branch_eq_univ {m : ℕ} (hC : S.IsTreeSet univ m) {x : ι} (hx : S.IsFree univ x) :
    S.branch x = univ :=
  eq_univ_of_forall fun y => (eq_or_ne y x).imp id (hC.con_mem_side hx)

end TreeSurgery.PlaceSystem

namespace RootedSlab

/-- The plane section of the domain of a disk-leaf chart. -/
def leafPlaneSection : Set ℂ :=
  Metric.ball 0 3 ∪ {ζ | 0 < ζ.re ∧ ζ.re < 7 / 2 ∧ |ζ.im| < 11 / 5}

/-- The section is open. -/
theorem isOpen_leafPlaneSection : IsOpen leafPlaneSection :=
  Metric.isOpen_ball.union ((isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)))

/-- The section is star-shaped about `1`. -/
theorem starConvex_leafPlaneSection : StarConvex ℝ 1 leafPlaneSection := by
  refine StarConvex.union ((convex_ball _ _).starConvex ?_) (Convex.starConvex ?_ ?_)
  · simp
  · have h : {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 7 / 2 ∧ |ζ.im| < 11 / 5} =
        Complex.reCLM ⁻¹' Ioo 0 (7 / 2) ∩ Complex.imCLM ⁻¹' Ioo (-(11 / 5)) (11 / 5) := by
      ext ζ
      simp [abs_lt, and_assoc]
    rw [h]
    exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)
  · simp; norm_num

/-- In the heights less than `1` the section lies in the domain of a disk-leaf chart. -/
theorem mem_diskLeafDomain {q : ℝ × ℂ} (h : |q.1| < 1) (hq : q.2 ∈ leafPlaneSection) :
    q ∈ diskLeafDomain := by
  rcases hq with hq | hq
  · exact Or.inl ⟨h, mem_ball_zero_iff.1 hq⟩
  · exact Or.inr ⟨h, hq.1, hq.2.1, hq.2.2⟩

/-- The column lies over the section. -/
theorem column_snd_mem {q : ℝ × ℂ} (hq : q ∈ column) : q.2 ∈ leafPlaneSection := by
  rcases hq.2 with h | ⟨h1, h2, h3⟩
  · have hre := abs_le.1 ((Complex.abs_re_le_norm (q.2 - 1)).trans h)
    have him := (Complex.abs_im_le_norm (q.2 - 1)).trans h
    simp only [Complex.sub_re, Complex.one_re] at hre
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at him
    by_cases h0 : 0 < q.2.re
    · exact Or.inr ⟨h0, by linarith, by linarith⟩
    · refine Or.inl (mem_ball_zero_iff.2 ?_)
      have h4 : ‖q.2‖ ^ 2 ≤ ‖q.2 - 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith
      nlinarith [norm_nonneg q.2, norm_nonneg (q.2 - 1)]
  · exact Or.inr ⟨by linarith, h2, h3⟩

/-- A product chart with increasing heights preserves the orientations. -/
theorem ProductChart.preserves_map (Θ : ProductChart) (hΘ : ∀ z, 0 < deriv Θ.height z) :
    (Manifold.Orientation.euclidean 3).Preserves stdOr Θ.map := by
  intro x
  have hP : SmoothPosAt (Prod.map Θ.height Θ.plane) (ModelBridge.planeChart x) := by
    refine smoothPosAt_productMap Θ.height.contMDiff.contDiff (hΘ _) Θ.plane.contMDiff.contDiff ?_
    exact pos_of_mul_pos_right (Θ.pos _ (x 2)) (hΘ _).le
  have hid : (Manifold.Orientation.euclidean 3).PreservesAt stdOr ModelBridge.planeChart x :=
    ModelBridge.preservesAt_planeChart_comp (g := id)
      ⟨ContinuousLinearMap.id ℝ _, hasFDerivAt_id _, by simp⟩
  exact Manifold.Orientation.PreservesAt.comp hP.preservesAt hid
    (hP.contMDiffAt.mdifferentiableAt (by simp))
    (ModelBridge.planeChart.contDiff.contMDiff.mdifferentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) _)

end RootedSlab

end Clasper

end
