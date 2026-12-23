/-
The number of a correlator of the round two-point sphere against the outside of the shell.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Gluing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Placed
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.DefectTQFT.Proofs.FRS.VectorReplacement

/-!
# A correlator of the two-point sphere against the outside

The shell with the network of the two-point sphere is a cobordism of the construction.  Closed by
the outside of the shell with the two copairings it is the closed drawing, so its vector has the
number of that drawing.

## Main results

* `DefectTQFT.FRS.SphereSketch.exists_isCorrelator_closing`: the correlator and its number.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB DGGPR BordismB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DefectTQFT.FrobeniusNetwork (bareField)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {A : C} [FrobeniusObj A]

/-- **A correlator of the two-point sphere and its number against the outside of the shell**: the
value of the two fields through the two copairings times the number of the three-sphere. -/
theorem exists_isCorrelator_closing (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
    (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false) :
    ∃ x : Z.obj (sphereDouble φ hφ).surface, IsCorrelator Z (sphereDouble φ hφ) x ∧
      ∀ G : CobordismGraph (S := doubleSurface l r)
          (S' := (DecoratedSurface.empty : DecoratedSurface C)) outerShell,
        G.figure = (outerBands a c).figure →
        Z.unit.inv.hom ((Z.map (⟨outerShell, G, 0⟩ :
            DecoratedCobordism (doubleSurface l r) DecoratedSurface.empty)).hom x) =
          TensorCat.endScalar k (fieldCopairing a c ≫
              (bareField A (φ true) ⊗ₘ bareField A (φ false)) ≫ μ[A] ≫ ε[A]) *
            closedValue Z.map Z.unit
              (DecoratedCobordism.plain (S := (DecoratedSurface.empty : DecoratedSurface C))
                (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) := by
  have he := isConnectingManifold_shell φ hφ
  obtain ⟨G₁, h₁, h₁'⟩ := (isFitted_network φ hφ a c).exists_graph he
  set M : DecoratedCobordism DecoratedSurface.empty (sphereDouble φ hφ).surface :=
    ⟨shellFilling, G₁, 0⟩
  have hM : IsFRSCobordism (sphereDouble φ hφ) M :=
    ⟨rfl, shellEmbedding, network φ hφ a c, he,
      ⟨isAssembled_network φ hφ a c, isPlacedIn_network φ hφ a c,
        hasCellDecomposition_network φ hφ a c⟩, h₁, h₁'⟩
  refine ⟨fillingVector Z.map Z.unit M, ⟨M, hM, rfl⟩, fun G hG => ?_⟩
  rw [← closedValue_closedSphere hθ hD Z hμΔ φ hφ a c, closedValue,
    Z.vector_of_isGluing (isGluing_closedSphere φ hφ a c h₁ h₁' hG)]
  rfl

end DefectTQFT.FRS.SphereSketch

end
