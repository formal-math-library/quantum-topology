/-
The summands of the skein lasagna module of a 2-handlebody.
-/
import Canon.Lasagna.CabledHomology.Proofs.TwoHandle
import Canon.Lasagna.CabledHomology.Statements
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.Exists
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Top.Proofs.Algebra
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.Proofs.BirthDeath

/-!
# The summands at the homology classes

Foam homology over `ℂ` is a lasagna algebra whose cable braids act through the symmetric groups,
so each summand of the skein lasagna module of a 2-handlebody is a cabled homology.

## Main result

* `Lasagna.skeinModule_classPiece_cabledHomology_proved`: the proof.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology FurtherTheory FurtherNotions

noncomputable section

namespace Lasagna

/-- **The homology-class summands as colimits of cables.**

Route: foams give the lasagna algebra (`KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`),
braids of parallels act through the symmetric groups
(`KhovanovStudies.LasagnaBraid.factorsThroughSymmetricGroups_of_birthDeath`), so the colimit is the
cabled homology of the algebra (`FurtherNotions.exists_cableColimit_equiv`), and foam homology cuts
necks (`FurtherNotions.FoamAlgebra.isNeckCutting`), so the general two-handle formula applies
(`Lasagna.IsHandleMaps.exists_isHandleCoordinates_equiv`).  These are put together in
`Lasagna.skeinModule_classPiece_cabledHomology_of`. -/
theorem skeinModule_classPiece_cabledHomology_proved {N : ℕ} (hN : 2 ≤ N) :
    (∃ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ (K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A}) {m : ℕ}
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
      (∀ k, (∃! ρ, IsParallelAction K T k ρ) ∧
        ∀ i, ∃ (E : Diagram (fun b : Option Unit => b.elim (β := OrientedFramedLink (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) roundUnknot fun _ => cable T k)
            (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)))
          (x : K.1.space roundUnknot (0, (N : ℤ) - 1)), K.1.IsDot x ∧ E.IsDottedAnnulus T i) ∧
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin m → ℂ × ℂ → W), IsHandleMaps o T g η) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W),
      IsHandleMaps o T g η →
      (iSupIndep (SkeinModule.classPiece o K.1) ∧ ⨆ α, SkeinModule.classPiece o K.1 α = ⊤) ∧
      ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
        IsHandleCoordinates o g η T κ ∧
        ∀ α : Fin m → ℤ, ∃ e : (⨁ p, cableColimit K T ∅ α p) ≃ₗ[ℂ]
            SkeinModule.classPiece o K.1 (κ.symm α),
          ∀ p y, (e y).1 ∈ SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty (𝓡∂ 4) W) p ↔
            y ∈ LinearMap.range (DirectSum.lof ℂ (ℤ × ℤ) (fun q => cableColimit K T ∅ α q) p) :=
  skeinModule_classPiece_cabledHomology_of hN
    (KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra hN)
    fun _ hA {_} {_} T k =>
      KhovanovStudies.LasagnaBraid.factorsThroughSymmetricGroups_of_birthDeath hN
        (KhovanovStudies.LasagnaBraid.isHomotopic_of_birthDeath hN) hA T k

end Lasagna

end
