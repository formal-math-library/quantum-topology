/-
Plumbed discs with a smaller radius, and subfamilies of plumbed discs.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing

/-!
# Smaller radii and subfamilies

Plumbed discs stay plumbed discs when the radius of the fibres and boxes is made smaller, and when
some of the discs are forgotten or renamed by an injection of indices.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_radius`: the same discs with a smaller radius.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M] {ι : Type*}

/-- Plumbed discs with the radius made smaller. -/
theorem exists_radius (D : PlumbedDiscs J M ι) {r : ℝ} (hr : 0 < r) (hrD : r ≤ D.radius) :
    ∃ D' : PlumbedDiscs J M ι, D'.toFun = D.toFun ∧ D'.radius = r ∧ D'.pairs = D.pairs ∧
      D'.sign = D.sign ∧
      ∀ ν o, D.PreservesOrientation ν o → D'.PreservesOrientation ν o := by
  have hsub : ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    prod_mono_right (ball_subset_ball hrD)
  refine ⟨{
      toFun := D.toFun
      radius := r
      pairs := D.pairs
      sign := D.sign
      radius_pos := hr
      contMDiffOn := fun i => (D.contMDiffOn i).mono hsub
      bijective_mfderiv := fun i p hp => D.bijective_mfderiv i p (hsub hp)
      mem_interior := fun i p hp => D.mem_interior i p (hsub hp)
      norm_pairs := fun pq h => by constructor <;> linarith [D.norm_pairs pq h]
      separated := fun pq h pq' h' => ?_
      plumbed := fun pq h a b ha hb => D.plumbed pq h a b (ha.trans_le hrD) (hb.trans_le hrD)
      eq_imp := fun i j x hx y hy v w hv hw he => ?_ },
    rfl, rfl, rfl, rfl, fun ν o ho i p hp => ho i p (hsub hp)⟩
  · obtain ⟨h1, h2, h3⟩ := D.separated pq h pq' h'
    have hle : 2 * r ≤ 2 * D.radius := by linarith
    exact ⟨fun a b => hle.trans_lt (h1 a b), fun a b => hle.trans_lt (h2 a b),
      fun a => hle.trans_lt (h3 a)⟩
  · obtain h | ⟨pq, h, ⟨h1, h2, hxp, hyp⟩ | ⟨h1, h2, hyp, hxp⟩⟩ :=
      eq_cases hx hy (hv.trans_le hrD) (hw.trans_le hrD) he
    · exact Or.inl h
    · refine Or.inr ⟨pq, h, Or.inl ⟨h1, h2, ?_, ?_⟩⟩
      · simpa [hxp, norm_sheetFlip] using hw
      · simpa [hyp, norm_sheetFlip] using hv
    · refine Or.inr ⟨pq, h, Or.inr ⟨h1, h2, ?_, ?_⟩⟩
      · simpa [hxp, norm_sheetFlip] using hw
      · simpa [hyp, norm_sheetFlip] using hv

end DiscEmbedding.PlumbedDiscs
