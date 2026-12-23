/-
The handlebody fillings are member models.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.MemberModel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning.HandlebodyAtoms

/-!
# The fillings of the model surfaces have member models

The model handlebody of genus `g`, of weight zero, has a member model at the holed rectangle of
`max g 1` holes, inside of which lies a thickened rectangle without boxes about the holes.

## Main results

* `FieldTheoryResults.Orbifold.exists_isMemberModel`: the models.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

open SkeinStructure.GraphBasis in
/-- The model handlebody of genus `g` as an extended filling of weight zero. -/
abbrev memberFilling (g : ℕ) :
    BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty (atomSurface g) :=
  ⟨Model.bordism g, 0⟩

open SkeinStructure.GraphBasis in
/-- **The model handlebodies have member models**, injective, with a thickened rectangle without
boxes about the holes inside, squeezed along any chart of the reference region. -/
theorem exists_isMemberModel {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
    {K : ℝ × ℝ × ℝ → ℂ} {h₀ : 1 + g ≤ g + 2} (hδ : IsRegionPattern g δ)
    (hK : IsRegionChart h₀ δ K) :
    ∃ (ι : (Model.bordism g).carrier → EuclideanSpace ℝ (Fin 3))
      (V : Set (EuclideanSpace ℝ (Fin 3))),
      IsMemberModel (memberFilling g) (max g 1) ι V ∧ Injective ι ∧
      (∃ Θ, (∀ w, ι w = Θ (Skein.ofCoords3 (Model.toSpace g w))) ∧
        IsModelSqueeze g K (Canon.StandardCollar.level g / 2) Θ) ∧
      ∃ (O : Set (EuclideanSpace ℝ (Fin 3))) (δ X₀ X₁ Y₀ Y₁ r₁ r₂ : ℝ), IsOpen O ∧ O ⊆ range ι ∧
        (∀ w, ι w ∈ O → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ ι w ∧
          (Model.bordism g).orientation.PreservesAt (Manifold.Orientation.euclidean 3) ι w) ∧
        0 < δ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₂ < 1 / 2 ∧
        -1 ≤ X₀ ∧ X₀ < X₁ ∧ X₁ ≤ g ∧ -1 ≤ Y₀ ∧ Y₀ < -r₁ ∧ r₁ < Y₁ ∧ Y₁ ≤ 1 ∧
        (∀ j : Fin g, X₀ < (j : ℕ) - r₂ ∧ (j : ℕ) + r₂ < X₁) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), x 1 ∈ Ioo (-δ) δ → x 0 ∈ Ioo X₀ X₁ → x 2 ∈ Ioo Y₀ Y₁ →
          (∀ j : Fin g, r₁ < |x 2| ∨ r₂ < |x 0 - (j : ℕ)|) → x ∈ O := by
  obtain ⟨ι, V, hc, hinj, -, hseg, hin, hVo, hιV, hrect, hO, hsq, hext⟩ :=
    exists_memberModel g hδ hK
  refine ⟨ι, V, ⟨hc, hVo, hrect, fun w s hs => hιV (hseg w s hs), fun w => ?_, ?_⟩, hinj, hsq,
    hO⟩
  · obtain ⟨h0, h2, hi⟩ := hin w
    exact ⟨by simp [scaleNormal], by simpa [scaleNormal] using Ioo_subset_Icc_self h0,
      by simpa [scaleNormal] using Ioo_subset_Icc_self h2,
      fun i => by simpa [scaleNormal] using (hi i).le⟩
  · intro X j β _ hj hjloc hβ hβloc _ hβj hβoff
    obtain ⟨e, he1, he2, he3, he4⟩ := hext X.orientation j β hj hjloc hβ hβloc
      (fun y t ht => hβj t y ht) (fun y t ht => hβoff t y ht)
    exact ⟨e, he1, he2, fun w => congrFun he3 w, he4⟩

end FieldTheoryResults.Orbifold

end
