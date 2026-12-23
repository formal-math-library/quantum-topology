/-
Closed graphs of a modular category have one invariant.
-/
import Canon.Homfly.GraphBasis.Proofs.Closed.Invariant
import Canon.Homfly.GraphBasis.Proofs.Theory.ClosedValue

/-!
# The invariant of graphs in closed manifolds is single-valued

For a modular category whose simple objects have only scalar endomorphisms, over any field, a graph
in a connected closed manifold has at most one invariant.

## Main results

* `SkeinStructure.GraphBasis.hasUniqueInvariant`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **A graph in a connected closed manifold has at most one invariant.** -/
theorem hasUniqueInvariant (hmod : TensorCat.IsModular k θ) : HasUniqueInvariant k θ D := by
  intro N _ T z z' hz hz'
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
    TensorCat.hasScalarEnd_other k (IsGraphInvariant.isSimpleObject hz s.rep inferInstance)
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  rw [← htw] at hz hz'
  exact isGraphInvariant_unique hz hz'

end SkeinStructure.GraphBasis

end
