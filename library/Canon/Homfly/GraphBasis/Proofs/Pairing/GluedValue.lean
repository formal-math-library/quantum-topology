/-
Fillings and closings glued to drawings of the pairing word pair as the pairing drawing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.DrawnValue
import Canon.Homfly.GraphBasis.Proofs.Pairing.ModelCount

/-!
# The pairing from drawn composites

Let fillings of a surface on one manifold and closings on another glue on the three-sphere to
graphs of space drawn by the pairing word.  The value of such a composite is the value of the
pairing drawing times the power of the anomaly at the weight, divided by `D`, and the weight is
the same for all colours.

## Main results

* `SkeinStructure.GraphBasis.Pairing.isPaired_of_isDrawing`
-/

noncomputable section

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open DGGPR.StateSpace.SphereGluing (near)

universe w v u

namespace SkeinStructure.GraphBasis.Pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}

open scoped Manifold in
/-- **Drawn composites pair as the pairing drawing.** -/
theorem isPaired_of_isDrawing (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C)) {ι : Type*} {V : ι → C}
    {S : DecoratedSurface C} {R : FreeMonoidalCategory (C × Bool)} {G : ℕ}
    (A : ∀ a : Fin G → ι, (𝟙_ C ⟶ RibbonDiagramB.obj R ⊗ lowerLoops G fun i => V (a i)) →
      DecoratedCobordism DecoratedSurface.empty S)
    (B : ∀ b : Fin G → ι, (RibbonDiagramB.obj R ⊗ upperLoops G (fun i => V (b i)) ⟶ 𝟙_ C) →
      DecoratedCobordism S DecoratedSurface.empty)
    (hA : ∀ a φ a' φ', (A a φ).toBordismB = (A a' φ').toBordismB ∧
      (A a φ).weight = (A a' φ').weight)
    (hB : ∀ b ψ b' ψ', (B b ψ).toBordismB = (B b' ψ').toBordismB ∧
      (B b ψ).weight = (B b' ψ').weight)
    (hdrawn : ∀ a φ b ψ, ∃ (g : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := (DecoratedSurface.empty : DecoratedSurface C)) (BordismB.sphere 2)) (n : ℤ)
      (Q : InManifold.Drawing C
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation))
      (ρ : Q.diagram.Realisation) (G' : ClosedGraph C),
      (A a φ).IsGluing (B b ψ) ⟨BordismB.sphere 2, g, n⟩ ∧
      g.figure = ManifoldFigure.map (𝓡∂ (2 + 1)) near Q.graph.figure ∧
      (ρ.embedded Q.diagram.colourLabelling (isEmbeddingOn_ofCoords3_comp Q)
        Q.support_subset_nhd Q.diagram.not_isFree_empty).IsIsotopic G' ∧
      IsDrawing (RibbonPicture.ofGraph G'.1) (pairingWord R
        (loopPairs G (fun i => V (a i)) fun i => V (b i))
        (CategoryStruct.comp φ
          (RibbonDiagramB.obj R ◁ eqToHom (obj_lowerRow_loopPairs G _ _).symm))
        (CategoryStruct.comp (RibbonDiagramB.obj R ◁ eqToHom (obj_upperRow_loopPairs G _ _)) ψ))) :
    IsPaired (TensorCat.otherTwist C) (closedValue k (TensorCat.otherTwist C) D) V S R G := by
  by_cases hι : Nonempty (Fin G → ι)
  swap
  · exact ⟨A, B, 1, one_ne_zero, fun a => absurd ⟨a⟩ hι⟩
  obtain ⟨a₀⟩ := hι
  obtain ⟨g₀, n₀, _, _, _, hg₀, -⟩ := hdrawn a₀ 0 a₀ 0
  have hD0 : D ≠ 0 := ne_zero_of_sq_eq (hD.trans premodularDim_eq_gaussSum_mul)
  have hδ : D / gaussSumInv k C ≠ 0 := div_ne_zero hD0
    (gaussSumInv_ne_zero (k := k) (C := C) IsModularCategory.isUnit_sMatrix)
  refine ⟨A, B, (D / gaussSumInv k C) ^ n₀ * D⁻¹,
    mul_ne_zero (zpow_ne_zero _ hδ) (inv_ne_zero hD0), fun a φ b ψ => ?_⟩
  obtain ⟨g, n, Q, ρ, G', hg, hfig, hiso, hdraw⟩ := hdrawn a φ b ψ
  have hn : n = n₀ := weight_eq_of_isGluing (hA a φ a₀ 0).1 (hB b ψ a₀ 0).1 (hA a φ a₀ 0).2
    (hB b ψ a₀ 0).2 hg hg₀
  refine ⟨_, hg, ?_⟩
  rw [closedValue_eq_of_isDrawing hmod hS hD g n Q ρ hfig hiso hdraw, hn, ← mul_assoc, mul_smul,
    diagramValue_pairingWord, eval_pairingDiagram]
  rfl

end SkeinStructure.GraphBasis.Pairing

end
