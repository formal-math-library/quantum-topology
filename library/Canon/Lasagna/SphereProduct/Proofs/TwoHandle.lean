/-
The two-handle formula for gl₂.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.Lasagna.Cable.Proofs.HandleMapsExist
import Canon.Lasagna.CabledHomology.Proofs.KhRTwo
import Canon.Lasagna.KhovanovTheory.Proofs.Existence
import Canon.Lasagna.SphereProduct.Statements

/-!
# The two-handle formula for `gl₂`

`gl₂` Khovanov–Rozansky homology exists over every field of characteristic zero, cuts necks and
is invariant under turned products, so the general two-handle formula gives the summands of the
skein lasagna module of a 2-handlebody as cabled homologies.

## Main results

* `StatementNotions.exists_classPiece_equiv_cabledHomology`
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology

noncomputable section

namespace StatementNotions

open Lasagna

/-- **The two-handle formula for `gl₂` over `CabledHomology`**, in which braids permute the
parallels of one direction and the undotted annuli are killed.

`gl₂` homology exists (`Lasagna.GlTwo.exists_isKhRTwo`), every link framed by a tube has a
2-handlebody (`Lasagna.exists_isHandleMaps`) and braids of parallels act through permutations
(`Lasagna.Theory.IsKhRTwo.factorsThroughSymmetricGroups`).  As `gl₂` homology cuts necks, turned
products of parallels act trivially, so the cabled homologies make up the skein lasagna module
(`Lasagna.IsHandleMaps.exists_isHandleCoordinates_equiv_of_isKhRTwo`); the direct sum is then split
by classes (`Lasagna.exists_equiv_classPiece`). -/
theorem exists_classPiece_equiv_cabledHomology (k : Type) [Field k] [CharZero k] :
    (∃ A : Theory.{0} k 2, A.IsKhRTwo) ∧
    ∀ A : Theory.{0} k 2, A.IsKhRTwo →
    ∀ {n : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube L),
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin n → ℂ × ℂ → W), IsHandleMaps o T g η) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
      IsHandleMaps o T g η →
      (∀ c, A.FactorsThroughSymmetricGroups T c) ∧
      ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ),
        IsHandleCoordinates o g η T κ ∧
        ∀ α : Fin n → ℤ, ∃ e : CabledHomology A T α ≃ₗ[k] SkeinModule.classPiece o A (κ.symm α),
          (∀ p : ℤ × ℤ,
            (CabledHomology.gradedPiece A T α p).map
                ((SkeinModule.classPiece o A (κ.symm α)).subtype.comp e.toLinearMap) =
              SkeinModule.classPiece o A (κ.symm α) ⊓
                SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
          ∀ (c : (Fin n → ℕ) × (Fin n → ℕ)) (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) (d : ℤ × ℤ)
            (v : A.space (cable T c) d)
            (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T c)),
            IsCoreFilling g η T F →
              (e (CabledHomology.mk c hc d v) : SkeinModule A o _) =
                SkeinModule.mk ⟨1, fun _ => cable T c, F, fun _ => d, fun _ => v⟩ := by
  refine ⟨GlTwo.exists_isKhRTwo k, fun A hA {n} L T => ⟨exists_isHandleMaps T, ?_⟩⟩
  intro W _ _ _ _ o g η h
  obtain ⟨κ, hκ, Ψ, hr, hg, hc⟩ := h.exists_isHandleCoordinates_equiv_of_isKhRTwo hA
  refine ⟨fun c => hA.factorsThroughSymmetricGroups T c, κ, hκ, fun α => ?_⟩
  obtain ⟨e, he, hx⟩ := exists_equiv_classPiece Ψ κ hr hg α
  exact ⟨e, he, fun c hc' d v F hF => (hx _).trans (hc c α hc' d v F hF)⟩

end StatementNotions

end
