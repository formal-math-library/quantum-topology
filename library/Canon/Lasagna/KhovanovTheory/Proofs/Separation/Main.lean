/-
The traces of -5₂ and P(3, -3, -8) have different skein lasagna modules.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Discharge
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Assembly
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.CoreImage
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.DotRows
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.RibbonShell
import Canon.Lasagna.KhovanovTheory.Statements

/-!
# Skein lasagna modules tell the two traces apart

The inputs of the separation hold in `gl₂` Khovanov–Rozansky homology: the dots of all strands
are jointly injective two below the lines, every tube has the saddle relation, and ribbon annuli
are onto.

## Main results

* `Lasagna.skeinModule_traces_fiveTwo_pretzel_nonisomorphic_proved`: the theorem.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna

/-- **Khovanov skein lasagna modules tell apart the traces of `-5₂` and `P(3, -3, -8)`.**

Route: Ren and Willis read the modules off Lee homology and their lasagna s-invariant: by their
theorem on positive knots for `-5₂`, which has `s = 2`, and for the unknot, by the invariance of
the Lee module under framed concordance for `P(3, -3, -8)`, which is slice, and by the rank
inequality between the two modules.  Departure: none of these is used; here one part is compared,
of a generator and the bidegree `(0, -1)`, through the formula for two-handlebodies
(`Lasagna.IsHandleMaps.exists_isHandleCoordinates_equiv_of_isKhRTwo`).  For `-5₂` the dimensions of
the cables below their top line (`Lasagna.Theory.IsKhRTwo.cableRow_bounds_doubleTwist`,
`Lasagna.Theory.IsKhRTwo.finrank_cableRow_add_one_le_choose_doubleTwist`) and the dots on their
strands (`Lasagna.Theory.IsKhRTwo.eq_zero_of_strandDot_doubleTwist`) make it zero.  For the unknot
the class of one strand survives (`Lasagna.CabledHomology.cableClass_ne_zero`, with
`Lasagna.Theory.IsKhRTwo.eq_zero_of_strandDot_unknot`); so for `P(3, -3, -8)` it is not zero, as its
trace embeds in that of the unknot through a ribbon disc (`Lasagna.exists_coreImage_of_isPretzel`)
and ribbon annuli act onto (`Lasagna.Theory.IsKhRTwo.exists_evaluate_eq_of_isRibbonAnnulus`). -/
theorem skeinModule_traces_fiveTwo_pretzel_nonisomorphic_proved :
    (∃ A : Theory.{0} ℚ 2, FoamCat.IsFoamKhRAlgebra A) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    ∀ A : Theory.{0} ℚ 2, FoamCat.IsFoamKhRAlgebra A →
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
        (o : Manifold.Orientation (𝓡∂ 4) X), Kirby.IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
        (o : Manifold.Orientation (𝓡∂ 4) X), Kirby.IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) ∞ X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [T2Space X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) ∞ X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        Kirby.IsKnotTrace K₁ (-1) X₁ o₁ → Kirby.IsKnotTrace K₂ (-1) X₂ o₂ →
          Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of X₁) ≃ₗ[ℤ] ℤ) ∧
          Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of X₂) ≃ₗ[ℤ] ℤ) ∧
          (iSupIndep (fun x : (singularHomologyB ℤ 2).obj (TopCat.of X₁) × (ℤ × ℤ) =>
              SkeinModule.classPiece o₁ A x.1 ⊓ SkeinModule.gradedPiece A o₁ _ x.2) ∧
            ⨆ x : (singularHomologyB ℤ 2).obj (TopCat.of X₁) × (ℤ × ℤ),
              SkeinModule.classPiece o₁ A x.1 ⊓ SkeinModule.gradedPiece A o₁ _ x.2 = ⊤) ∧
          (iSupIndep (fun x : (singularHomologyB ℤ 2).obj (TopCat.of X₂) × (ℤ × ℤ) =>
              SkeinModule.classPiece o₂ A x.1 ⊓ SkeinModule.gradedPiece A o₂ _ x.2) ∧
            ⨆ x : (singularHomologyB ℤ 2).obj (TopCat.of X₂) × (ℤ × ℤ),
              SkeinModule.classPiece o₂ A x.1 ⊓ SkeinModule.gradedPiece A o₂ _ x.2 = ⊤) ∧
          ¬ ∃ φ : (singularHomologyB ℤ 2).obj (TopCat.of X₁) ≃+
              (singularHomologyB ℤ 2).obj (TopCat.of X₂),
            ∀ α p, Nonempty
              ((SkeinModule.classPiece o₁ A α ⊓ SkeinModule.gradedPiece A o₁ _ p :
                  Submodule ℚ _) ≃ₗ[ℚ]
                (SkeinModule.classPiece o₂ A (φ α) ⊓ SkeinModule.gradedPiece A o₂ _ p :
                  Submodule ℚ _)) := by
  obtain ⟨-, h₁, h₂, h⟩ := skeinModule_traces_fiveTwo_pretzel_nonisomorphic_of
    (fun _ hA _ hK _ hT _ hα _ hx k _ hu hdot =>
      hA.eq_zero_of_strandDot_doubleTwist hx hK hT hα k hu hdot)
    (fun _ hA _ hT _ hx k _ hu hdot =>
      hA.eq_zero_of_strandDot_unknot hx isotopic_greatCircle_unknot hT (Or.inl rfl) k hu hdot)
    (fun _ hA T _ hx => hA.hasSaddleRelation hx T)
    fun A hA => exists_coreImage_of_isPretzel A fun _ h p u =>
      hA.exists_evaluate_eq_of_isRibbonAnnulus h p u
  exact ⟨KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl, h₁, h₂, fun A hA =>
    h A (GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA)⟩

end Lasagna

end
