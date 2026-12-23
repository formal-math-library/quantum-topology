/-
The splitting of skein lasagna modules of 2-handlebodies by second homology: proof.
-/
import Canon.Lasagna.HomologyClass.Proofs
import Canon.Lasagna.HomologyClass.Statements
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.Exists

/-!
# Decomposition by second homology: proof

The lasagna algebra of foam homology exists over a field, and for every lasagna algebra the skein
lasagna module of a 2-handlebody splits by bidegree and by second homology.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna

/-- **Decomposition of skein lasagna modules by second homology.**

Route: the source states the decomposition and refers to Morrison, Walker and Wedrich.  Their
lasagna algebra is the mirrored theory of foam homology with its split product
(`KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`).  A filling has one class
(`Lasagna.Filling.exists_hasClass`, `Lasagna.Filling.HasClass.unique`), and for any lasagna algebra
the relations keep the bidegree and the class (`Lasagna.filter_mem_relators_of_degree`,
`Lasagna.filter_mem_relators_of_class`), which gives the decomposition
(`Lasagna.skeinModule_decomposition_of_algebra`).  The second homology of the handlebody comes from
its handles by Mayer–Vietoris (`Kirby.nonempty_homologyTwo_twoHandlebody`). -/
theorem skeinModule_decomposition_proved {N : ℕ} (hN : 2 ≤ N) :
    (∃ A : Theory.{0} ℚ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ A : Theory.{0} ℚ N, FoamCat.IsFoamKhRAlgebra A → ∀ {m : ℕ}
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
    (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W), Kirby.IsTwoHandlebody L W o) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W),
      Kirby.IsTwoHandlebody L W o →
    Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)) ∧
    (∀ F : LabelledFilling A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      ∃! α, F.filling.HasClass α) ∧
    (iSupIndep (SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W)) ∧
      ⨆ p, SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p = ⊤) ∧
    (∀ α, SkeinModule.classPiece o A α =
      ⨆ p, SkeinModule.classPiece o A α ⊓
        SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
    iSupIndep (SkeinModule.classPiece o A) ∧ ⨆ α, SkeinModule.classPiece o A α = ⊤ :=
  ⟨KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra hN,
    fun A _ _ L => skeinModule_decomposition_of_algebra A L⟩

end Lasagna

end
