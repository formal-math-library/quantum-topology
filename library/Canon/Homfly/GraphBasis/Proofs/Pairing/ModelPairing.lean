/-
The fillings and the closings of the models pair as the pairing drawing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Drawing
import Canon.Homfly.GraphBasis.Proofs.Pairing.Glued
import Canon.Homfly.GraphBasis.Proofs.Pairing.GluedValue

/-!
# The pairing on the models

The standard fillings and closings of a model surface, with the coupons read in the word, pair as
the pairing drawing.

## Main results

* `SkeinStructure.GraphBasis.Pairing.isPaired_pairingSurface`
-/

noncomputable section

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonDiagramB.OtherBridge (nest)

universe w v u

namespace SkeinStructure.GraphBasis.Pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {ι : Type*} {V : ι → C}

/-- **The models are paired.** -/
theorem isPaired_pairingSurface (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (G : ℕ) (L : Model.Lagrangian G) (row : List (C × Bool)) :
    IsPaired θ (closedValue k θ D) V (pairingSurface G L row) (nest row) G := by
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have : Finite (Canon.SimpleClass C) := Canon.IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  rw [← htw] at hmod hD ⊢
  refine isPaired_of_isDrawing hmod hS hD
    (fun b φ => lowerFilling L row _ (lowerCouponColour row (fun i => V (b i)) φ))
    (fun b ψ => upperClosing G row _ (upperCouponColour row (fun i => V (b i)) ψ) L)
    (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    fun a φ b ψ => ?_
  obtain ⟨c, hc, ρ, G', hiso, hdraw⟩ := exists_isIsotopic_isDrawing row _ _ φ ψ
  obtain ⟨n, hn⟩ := exists_weight_isGluing_picture L row
  obtain ⟨g, hg, hfig⟩ := hn _ _ _ _ c hc
  exact ⟨g, n, _, ρ, G', hg, hfig, hiso, hdraw⟩

end SkeinStructure.GraphBasis.Pairing

end
