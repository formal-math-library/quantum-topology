/-
The field theory without points of a modular category.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClosedInvariant
import Canon.Homfly.GraphBasis.Proofs.Theory.GraphTheory
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.CutRelation
import Canon.Homfly.SUNTQFT.Proofs.ClosedNumber
import Canon.Homfly.SUNTQFT.Proofs.EmptyGraph
import Canon.Homfly.SUNTQFT.Proofs.Restriction

/-!
# The field theory without points of a modular category

The graph theory of a modular category, restricted to surfaces without points and bordisms
without ribbons, is a field theory on extended surfaces whose numbers are the invariants.

## Main results

* `SkeinStructure.SUNTQFT.exists_restrictedTheory`: the theory and its numbers.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff TensorProduct

universe u

namespace SkeinStructure.SUNTQFT

/-- **The restricted theory.** A modular category with a square root `D` of its dimension has a
graph theory, whose restriction to extended surfaces is a field theory with finite-dimensional
spaces; the number of a closed bordism of weight `n` is its invariant times `(D / Δ) ^ n`. -/
theorem exists_restrictedTheory {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}
    (hmod : TensorCat.IsModular ℂ θ) (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) :
    ∃ (obj : DecoratedSurface C → ModuleCat.{0} ℂ)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, (obj S ⊗ obj T : ModuleCat.{0} ℂ) ≅ obj (S.sum T))
      (u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map μ u ∧
      ∃ Z : ExtendedTQFTB fun S => obj (DecoratedSurface.ofExtended S),
        Z.unit.symm 1 = u.hom.hom (1 : ℂ) ∧
        (∀ (S S' : BordismB.ExtendedSurface) (X : ExtendedBordismB S S'),
          ∃ M : DecoratedCobordism (DecoratedSurface.ofExtended (C := C) S)
              (DecoratedSurface.ofExtended S'),
            M.toBordismB = X.toBordismB ∧ M.weight = X.weight ∧ M.graph.nhd = ∅ ∧
              Z.map X = (map M).hom) ∧
        (∀ (S S' : BordismB.ExtendedSurface) (M : DecoratedCobordism
            ((DecoratedSurface.ofExtended (C := C) S).sum (DecoratedSurface.ofExtended S'))
            (DecoratedSurface.ofExtended (S.sum S'))),
          M.IsMappingCylinder (Diffeomorph.refl _ (S.sum S').surface.carrier _) →
            ∀ (v : obj (DecoratedSurface.ofExtended S)) (w : obj (DecoratedSurface.ofExtended S')),
              Z.tensor S S' (v ⊗ₜ[ℂ] w) = (map M).hom ((μ _ _).hom.hom (v ⊗ₜ[ℂ] w))) ∧
        (∀ S, Module.Finite ℂ (obj S)) ∧
        ∀ X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty,
          ∃ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θ D X.toBordismB.carrier
              X.toBordismB.orientation z ∧
            Z.unit (Z.map X (Z.unit.symm 1)) =
              (D / TensorCat.gaussSum ℂ θ (-1)) ^ X.weight * z := by
  have hfin : Finite (TensorCat.SimpleClass C) := hmod.2.1
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  obtain ⟨t, ht, -⟩ := ReshetikhinTuraev.exists_closedInvariant hmod hD
  have hS : ∀ Y : C, Simple Y → IsSimpleObject ℂ Y :=
    ((ht (ClosedOrientedManifold.empty 3) _).2 rfl).1.2
  have hδ := SkeinStructure.GraphBasis.anomaly_ne_zero hmod hS hD
  have huniq : SkeinStructure.GraphBasis.HasUniqueInvariant ℂ θ D :=
    SkeinStructure.GraphBasis.hasUniqueInvariant hmod
  have hspans : ∀ S : SkeinStructure.GraphBasis.GraphCob C, ∃ (n : ℕ) (g : Fin n → (𝟙_ _ ⟶ S)),
      DGGPR.Universal.SpansBeside (SkeinStructure.GraphBasis.classValue ℂ θ D) g :=
    SkeinStructure.GraphBasis.exists_spansBeside hmod hS hD
  obtain ⟨obj, map, μ, u, hgraph, -, -, hfin, hval⟩ :=
    SkeinStructure.GraphBasis.exists_graphTheory hmod hS hD huniq hδ hspans
  obtain ⟨Z, hu, hZmap, hZtensor⟩ := exists_restriction hgraph.1
  have hnum : ∀ X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty,
      ∃ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θ D X.toBordismB.carrier X.toBordismB.orientation z ∧
        Z.unit (Z.map X (Z.unit.symm 1)) = (D / TensorCat.gaussSum ℂ θ (-1)) ^ X.weight * z :=
    fun X => by
    obtain ⟨z, hz, hv⟩ := SkeinStructure.GraphBasis.exists_isInvariant_closedValue_plain hmod hS
      hD (fun M _ T z hT hz =>
        SkeinStructure.GraphBasis.isSurgeryValue_of_isGraphInvariant M hT hz) X
    refine ⟨z, hz, Eq.trans ?_ hv⟩
    rw [hu, hZmap]
    have hu' : ∀ w, Z.unit w = u.inv.hom w := fun w => by
      obtain ⟨a, rfl⟩ := Z.unit.symm.surjective w
      have h1 : Z.unit.symm a = u.hom.hom a := by
        rw [← mul_one a, ← smul_eq_mul, map_smul, hu]
        exact (map_smul u.hom.hom a (1 : ℂ)).symm
      rw [LinearEquiv.apply_symm_apply, h1]
      exact (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom a)
        u.hom_inv_id).symm
    rw [hu']
    exact (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom (1 : ℂ))
      (hval _)).trans (mul_one _)
  exact ⟨obj, map, μ, u, hgraph, Z, hu, fun S S' X => ⟨_, rfl, rfl, rfl, hZmap S S' X⟩,
    hZtensor, hfin, hnum⟩

end SkeinStructure.SUNTQFT

end
