/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedVectors
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.Value

/-!
# The vector of a closed filling over the point

In a Reshetikhin–Turaev theory the vector of a closed connected filling over the point is the
value of any of its surgery presentations times the anomaly to the weight less the signature.

## Main results

* `ShortProofs.SurgeryHQFT.unitIso_bridgedVector_of_isGraphInvariant`: the graph invariant.
* `ShortProofs.SurgeryHQFT.unitIso_bridgedVector`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT DefectTQFT.MappingCylinder
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [BraidedCategory A]

/-- The vector of a closed connected filling over the point is the graph invariant of its figure,
whenever all graphs with that figure have this invariant. -/
theorem unitIso_bridgedVector_of_isGraphInvariant [RightRigidCategory A] {D : k} {θ : 𝟭 A ≅ 𝟭 A}
    (Z : RTTheory k θ D)
    (hfin : ∀ T : DecoratedSurface A, T.marks = ∅ → Module.Finite k (Z.obj T))
    (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (h : IsEmpty P.surface.toXManifold.M) (hc : ConnectedSpace P.toFilling.bare.W) {z : k}
    (hz : ∀ T : RibbonGraphB.InManifold A P.toFilling.bare.orientation.toOrientation,
      T.figure = (fillingColours P.toFilling).figure →
        ReshetikhinTuraev.IsGraphInvariant k θ D T P.weight z) :
    (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).unitIso P.surface h
        (bridgedVector Z.isGraphTQFT.1 hfin P) = z := by
  have hZ := Z.isGraphTQFT.1
  let g := rtEmpty (C := A) P.surface h
  let M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface A) DecoratedSurface.empty :=
    (bridgedCobordism P).relabelOut g.symm
  obtain ⟨T, hT, -, hval⟩ := Z.isGraphTQFT.2.2 M hc
  have : IsEmpty P.toFilling.bare.base₀.M := P.toFilling.isEmpty₀
  replace hz := hval _ (hz T (Eq.trans hT ((fillingColours P.toFilling).figure_toDecorated
    (baseOutlet P.toFilling.bare) P.lagrangian P.isLagrangian P.weight)))
  have hmap : Z.map M = Z.map (bridgedCobordism P) ≫ (operator hZ g.symm).hom :=
    map_relabelOut hZ _ _
  have hsymm : (operator hZ g.symm).hom = (operator hZ g).inv := by
    rw [← Iso.comp_hom_eq_id, ← Iso.trans_hom, ← operator_trans, SurfaceIso.symm_trans,
      operator_refl, Iso.refl_hom]
  replace hz := (congrArg (fun F => Z.unit.hom ≫ F ≫ Z.unit.inv)
    (hmap.trans (congrArg (_ ≫ ·) hsymm))).symm.trans hz
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) (1 : k)).trans ?_
  exact mul_one _

variable [IsAlgClosed k] [MonoidalLinear k A] [RigidCategory A] [PivotalCategoryB A]
  [IsSpherical A] {D : k} {θ : 𝟭 A ≅ 𝟭 A}

/-- **The vector of a closed connected filling over the point** is the presented value. -/
theorem unitIso_bridgedVector (Z : RTTheory k θ D)
    (hfin : ∀ T : DecoratedSurface A, T.marks = ∅ → Module.Finite k (Z.obj T))
    (hθ : θ = pivotalTwist A pivotalIso pivotalIso_naturality)
    (hmod : IsModular k θ) (hD : D ^ 2 = premodularDim k θ)
    (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (h : IsEmpty P.surface.toXManifold.M) (hc : ConnectedSpace P.toFilling.bare.W)
    (Q : SurgeryPresentation P.toFilling) (N : PUnit.{1} → ℕ) (R : ∀ a, Fin (N a) → A)
    (hR : ∀ a i, (BraidedGCrossed.overPUnit k A).grading.component a (R a i))
    (e : Fin (N 1) ≃ TensorCat.SimpleClass A) (he : ∀ i, Nonempty (R 1 i ≅ (e i).out)) :
    (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).unitIso P.surface h
        (bridgedVector Z.isGraphTQFT.1 hfin P) =
      (D / gaussSum k θ (-1)) ^ (P.weight - DefectTQFT.linkSignature Q) * Q.value D N R hR := by
  subst hθ
  exact unitIso_bridgedVector_of_isGraphInvariant Z hfin P h hc fun T hT =>
    isGraphInvariant_presentation Q hmod hD T hT P.weight N R hR e he

end ShortProofs.SurgeryHQFT

end
