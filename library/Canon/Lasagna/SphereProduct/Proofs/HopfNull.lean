/-
The cabling directed system of the 0-framed Hopf link is null: the proof.
-/
import Canon.Lasagna.SphereProduct.Proofs.CabledColimit
import Canon.Lasagna.SphereProduct.Proofs.FixedClasses
import Canon.Lasagna.SphereProduct.Proofs.HopfHandles
import Canon.Lasagna.SphereProduct.Proofs.NullSystem
import Canon.Lasagna.SphereProduct.Statements

/-!
# The null cabling directed system of the 0-framed Hopf link

The handlebody of the 0-framed Hopf link is `S² × S²` less an open ball, whose skein lasagna
module vanishes, and the two-handle formula carries this to the cabling directed system.

## Main results

* `Lasagna.hopfLink_cablingSystem_null_proved`: the theorem.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna

/-- **The cabling directed system of the 0-framed Hopf link is null.**

Route: the published proof rests on the two-handle formula of Manolescu and Neithalath, here
`StatementNotions.exists_classPiece_equiv_cabledHomology`, and on the action of the symmetric groups
on the homology of cables, found by Grigsby, Licata and Wehrli, here
`Theory.IsKhRTwo.factorsThroughSymmetricGroups`; the homology itself is
`KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`.  Departure: the further results of the
published proof are not used: the resolution of the identity braid by higher order projectors,
the colimits of Kirby-belted tangles, which vanish for an odd number of strands, the slide of the
belt off a complex of through-degree zero, and the module of `S² × B²` without boundary link, which
Manolescu and Neithalath computed.  In their place the two-handle formula is read backwards.  The
vanishing for `S² × S²` is proved by itself, after Ren and Willis
(`SphereSquare.subsingleton_skeinModule_sphereProduct`); the handlebody of the link is `S² × S²`
less an open ball (`StatementNotions.exists_hopf_handles`), so the formula empties the cabled homology
(`subsingleton_cabledHomology_hopf`).  In characteristic zero an empty colimit means that every
symmetrised class dies at a finite stage (`exists_forall_map_eq_zero`).  That there is exactly one
system is `existsUnique_isCablingDirectedSystem_parabolicSubgroup`. -/
theorem hopfLink_cablingSystem_null_proved :
    (∃ A : Theory.{0} ℚ 2, FoamCat.IsFoamKhRAlgebra A) ∧
    (∃ T : Knot.Tube Knot.hopfLink.toSphere, T.IsZeroFramed) ∧
    Nonempty (Manifold.Orientation ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    ∀ (o : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
      L.UnorientedEquivalent Knot.hopfLink.toSphere → ∀ T : Knot.Tube L, T.IsZeroFramed →
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
          (o' : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
          (η : Fin 2 → ℂ × ℂ → W)
          (κ' : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin 2 → ℤ))
          (ι : C(W, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (b : Ball o)
          (κ : (singularHomologyB ℤ 2).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₗ[ℤ] (Fin 2 → ℤ)),
        IsHandleCoordinates o' g η T κ' ∧ ContMDiff (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ ι ∧
        Function.Injective ι ∧ o'.Preserves o ι ∧ Set.range ι = (b.toFun '' ball 0 1)ᶜ ∧
        ∀ x, κ ((singularHomologyB ℤ 2).map (TopCat.ofHom ι) x) = κ' x) ∧
      ∀ K : {A : Theory.{0} ℚ 2 // FoamCat.IsFoamKhRAlgebra A},
        (∀ c, ∀ σ ∈ parabolicSubgroup c, ∃! f, StatementNotions.IsStrandPermutation K T σ f) ∧
        ∀ α : Fin 2 → ℤ, (∃! φ, IsCablingDirectedSystem K T parabolicSubgroup α φ) ∧
          ∀ φ, IsCablingDirectedSystem K T parabolicSubgroup α φ →
            (∀ (c : {c : (Fin 2 → ℕ) × (Fin 2 → ℕ) // ∀ i, (c.1 i : ℤ) - c.2 i = α i})
              (v : ⨁ p, symmetrizedKhR K T c.1 (parabolicSubgroup c.1)
                (p + (0, ∑ i, ((c.1.1 i : ℤ) + c.1.2 i)))), ∃ c' h, ∀ p, φ p c c' h (v p) = 0) ∧
            ∀ p, Subsingleton (Module.DirectLimit _ (φ p)) ∧
              ∀ κ : (singularHomologyB ℤ 2).obj (TopCat.of
                  (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
                    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₗ[ℤ] (Fin 2 → ℤ),
                Nonempty (Module.DirectLimit _ (φ p) ≃ₗ[ℚ]
                  ↥(SkeinModule.classPiece o K.1 (κ.symm α) ⊓
                    SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty _ _) p)) := by
  refine ⟨KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl, exists_isZeroFramed_hopf,
    ⟨SphereSquare.productOrientation⟩, fun o L hL T hT =>
      ⟨StatementNotions.exists_hopf_handles L hL T hT o, fun K => ?_⟩⟩
  have hA := GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2
  have hA' := fun c => hA.factorsThroughSymmetricGroups T c
  have hσ := fun c σ => StatementNotions.existsUnique_isStrandPermutation K T (c := c) σ
  have hψ := fun c i => StatementNotions.existsUnique_isPairInsertion K T c i
  have h0 := subsingleton_cabledHomology_hopf hA hL hT
  refine ⟨fun c σ _ => hσ c σ, fun α =>
    ⟨existsUnique_isCablingDirectedSystem_parabolicSubgroup hA hA' hσ hψ α, fun φ hφ =>
      ⟨exists_forall_map_eq_zero hA hA' hσ h0 hφ, fun p => ?_⟩⟩⟩
  have h : Subsingleton (Module.DirectLimit _ (φ p)) :=
    subsingleton_directLimit hA hA' hσ h0 hφ p
  refine ⟨h, fun κ => ?_⟩
  have := SphereSquare.subsingleton_skeinModule_sphereProduct hA o
  exact ⟨0⟩

end Lasagna

end
