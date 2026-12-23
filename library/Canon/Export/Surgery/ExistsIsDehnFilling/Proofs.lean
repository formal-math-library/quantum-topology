import Canon.Export.Surgery.ExistsIsDehnFilling.Statements
import Canon.Bridge.Proofs.Export.Surgery.DehnFillingSpace

/-!
# Proof of the existence of Dehn fillings
-/

open Topology

namespace Export

/-- Dehn fillings along an embedded torus exist for every coprime pair, Hausdorff and locally
path connected.

Route: standard gluing argument.  The linear reparametrisation `φ` exists by Bézout
(`Export.DehnFillingSpace.exists_linear_gluing`); the quotient along it is identified with the
filling of `Canon.exists_isDehnFilling`, reparametrised by `Canon.IsDehnFillingBy.exists_gluing`,
through `Export.DehnFillingSpace.nonempty_homeomorph`, which gives both topological properties.
The older slope convention has the two factors exchanged, so it is applied to the pair `(q, p)`. -/
theorem exists_isDehnFilling_proved (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] (e : Circle × Circle → M) (he : IsEmbedding e) (p q : ℤ)
    (hpq : IsCoprime p q) :
    ∃ (N : Type) (_ : TopologicalSpace N),
      T2Space N ∧ LocallyPathConnectedSpace N ∧ Manifold3.IsTorusFilling e p q N := by
  obtain ⟨φ, hφ, hT, hL⟩ := DehnFillingSpace.exists_linear_gluing he hpq
  exact ⟨DehnFilling fun _ : Unit => (⟨e, he.continuous⟩ : C(Circle × Circle, M)).comp
      (φ : C(Circle × Circle, Circle × Circle)), inferInstance, hT, hL, he, φ, hφ,
    ⟨Homeomorph.refl _⟩⟩

end Export
