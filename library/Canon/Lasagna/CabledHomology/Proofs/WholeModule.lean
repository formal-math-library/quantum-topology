/-
The skein lasagna module of a 2-handlebody as a sum of colimits of cables.
-/
import Canon.Lasagna.CabledHomology.Proofs.TwoHandle
import Canon.Lasagna.CabledHomology.Statements
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.Exists
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Top.Proofs.Algebra
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.Proofs.BirthDeath

/-!
# The whole module of a 2-handlebody

Foam homology over `ℂ` is a lasagna algebra whose cable braids act through the symmetric groups,
so the skein lasagna module of a 2-handlebody is the direct sum of the colimits of the cables.

## Main result

* `Lasagna.skeinModule_equiv_cabledHomology_proved`: the proof.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology FurtherNotions

noncomputable section

namespace Lasagna

/-- **The whole module as colimits of cables.**

Route: the source quotes Theorem 1.1 of Manolescu and Neithalath, the two-handle formula, here
`Lasagna.IsHandleMaps.exists_isHandleCoordinates_equiv`. It needs that foam homology cuts necks
(`FurtherNotions.FoamAlgebra.isNeckCutting`) and that turned products of parallels act as the identity
(`Lasagna.TwistModel.twistInvariant_of_modelCut`); `Lasagna.skeinModule_equiv_cabledHomology_of`
puts this together. That the homology of Ehrig, Tubbenhauer and Wedrich is functorial and, by
Morrison, Walker and Wedrich, gives a lasagna algebra is
`KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`. That braids of parallels act through the
symmetric groups (Grigsby, Licata and Wehrli) is
`KhovanovStudies.LasagnaBraid.factorsThroughSymmetricGroups_of_birthDeath`, so that the colimits are
the cabled homologies of the algebra (`Lasagna.exists_cableColimit_equiv_mk`). -/
theorem skeinModule_equiv_cabledHomology_proved {N : ℕ} (hN : 2 ≤ N) :
    (∃ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A},
    (∀ (V : Type) [TopologicalSpace V] [T2Space V] [CompactSpace V]
      [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V]
      (o : Manifold.Orientation (𝓡∂ 4) V),
      iSupIndep (SkeinModule.classPiece o K.1) ∧ ⨆ α, SkeinModule.classPiece o K.1 α = ⊤) ∧
    ∀ {m : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
      (∀ k, (∀ σ : ∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i)),
          ∃ b : CableBraid k, ∀ i, b.perm i = σ i) ∧
        (∃! ρ, IsParallelAction K T k ρ ∧ ∀ b : CableBraid k, IsBraidMap K T b (ρ b.perm)) ∧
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
      ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
        IsHandleCoordinates o g η T κ ∧
        (∀ k, ∃ F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k),
          IsCoreFilling g η T F) ∧
        ∃ Ψ : (⨁ α : Fin m → ℤ, ⨁ p, cableColimit K T ∅ α p) ≃ₗ[ℂ]
            SkeinModule K.1 o (OrientedFramedLink.empty (𝓡∂ 4) W),
          (∀ α, LinearMap.range (Ψ.toLinearMap.comp (DirectSum.lof ℂ (Fin m → ℤ)
              (fun β => ⨁ p, cableColimit K T ∅ β p) α)) =
            SkeinModule.classPiece o K.1 (κ.symm α)) ∧
          ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (α : Fin m → ℤ)
            (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : K.1.space (cable T k) d)
            (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k)),
            IsCoreFilling g η T F →
              Ψ (DirectSum.lof ℂ (Fin m → ℤ) (fun β => ⨁ p, cableColimit K T ∅ β p) α
                  (cableColimit.mk K T k (by simp) (fun i _ => hk i) d v)) =
                SkeinModule.mk ⟨1, fun _ => cable T k, F, fun _ => d, fun _ => v⟩ :=
  skeinModule_equiv_cabledHomology_of hN
    (KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra hN)
    fun _ hA {_} {_} T k =>
      KhovanovStudies.LasagnaBraid.factorsThroughSymmetricGroups_of_birthDeath hN
        (KhovanovStudies.LasagnaBraid.isHomotopic_of_birthDeath hN) hA T k

end Lasagna

end
