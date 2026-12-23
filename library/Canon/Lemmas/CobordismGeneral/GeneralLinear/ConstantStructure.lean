import Canon.Bordism.Higher.StructurePresheaf
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# Constant structures on trivial families

A point `x` of the base of a bundle `E` of rank `n` and a linear isomorphism from `ℝ^n` onto the
fibre over `x` give the constant `(X, E)`-structure on every trivial family `ℝ^n × U → U`; an
orthonormal frame gives one by its isometry.

## Main definitions

* `CobordismGeneral.constStructure U x L`: the constant structure.
* `CobordismGeneral.frameStructure U p`: the constant structure of an orthonormal frame.
-/

open Bundle HigherBord

namespace CobordismGeneral

variable {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  (U : Type) [TopologicalSpace U]

/-- A linear isomorphism onto a fibre embeds the constant tangent spaces of a trivial family. -/
theorem isInducing_constStructure (x : X) (L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E x) :
    Topology.IsInducing fun z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n) =>
      (z.1, (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (L z.2) :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E)) := by
  have : FiniteDimensional ℝ (E x) := LinearEquiv.finiteDimensional L
  have h := (FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin n)) E x).comp
    L.toContinuousLinearEquiv.toHomeomorph.isInducing
  exact Topology.IsInducing.id.prodMap h

/-- The constant structure of a linear isomorphism from `ℝ^n` onto a fibre. -/
def constStructure (x : X) (L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E x) : FamilyStructure n E U :=
  ⟨⟨ContinuousMap.const _ x, fun _ => L⟩, isInducing_constStructure U x L⟩

/-- The constant structure of an orthonormal frame: a tangent vector goes to the combination of
the vectors of the frame with its coordinates. -/
noncomputable def frameStructure (p : OrthonormalFrameB n E) : FamilyStructure n E U :=
  constStructure U p.proj p.basis.repr.symm.toLinearEquiv

end CobordismGeneral
