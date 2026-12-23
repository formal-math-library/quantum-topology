import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Comparison
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Matrix
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.Theory

/-!
# An orbifold theory of a spherical datum is the Turaev–Viro theory

The trivial theory with the datum of a spherical fusion category gives orbifold theories that are
Turaev–Viro theories of the category, and are isomorphic to every such theory.

## Main results

* `DefectTQFT.exists_isTuraevViroTQFT_and_iso`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u v₁ u₁

namespace DefectTQFT

open Comparison

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] [TensorCat.IsSphericalFusion k C] {n : ℕ}
  {S : Fin n → C} {hS : ∀ i, IsSimpleObject k (S i)}
  {Z : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{u} k} [Z.Braided] {A : OrbifoldDatum Z}

/-- An orbifold theory of the datum of a spherical fusion category with representatives `S` of the
simple objects is a Turaev–Viro theory of it, and any other is isomorphic to it. -/
theorem exists_isTuraevViroTQFT_and_iso [IsAlgClosed k]
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) (hZ : Prebordism.IsTrivialRTTheory Z)
    (hA : _root_.IsSphericalOrbifoldDatum S hS A.toOrbifoldLabels)
    {T : BordismB.TQFT 2 (ModuleCat.{u} k)} (hT : IsOrbifoldTheory A T) :
    IsTuraevViroTQFT (simples hS) T ∧
      ∀ T' : BordismB.TQFT 2 (ModuleCat.{u} k),
        IsTuraevViroTQFT (simples hS) T' → Nonempty (T ≅ T') := by
  obtain ⟨K, hK⟩ := exists_isStateSumTransfer (k := k)
  have ⟨Δ, _⟩ := hT
  exact exists_isTuraevViroTQFT_and_iso_of hS_ne hS_all hdim hZ hK hA
    (fun ψ φ hψ hφ hA2 hA1 hA0 hpos hneg _ _ _ _ _ t μ ν d =>
      stateSumMap_bordism t (TensorCat.IsSphericalFusion.isFiniteSemisimpleSpherical k).1 hψ hφ
        hS_ne hS_all hA2 hA1 hA0 hpos hneg Δ μ ν d) hT

end DefectTQFT

end
