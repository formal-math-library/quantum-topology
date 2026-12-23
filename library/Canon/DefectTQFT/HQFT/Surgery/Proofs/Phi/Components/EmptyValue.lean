/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightShift
import Canon.DefectTQFT.RT.Theory

/-!
# The number of a cobordism without points

A cobordism without points from the empty surface to itself is, up to its weight, the cylinder
of the empty surface, so in a graph functor its number is a power of the anomaly.

## Main results

* `ShortProofs.SurgeryHQFT.closedValue_ne_zero_of_isEmpty`: it is not zero.
-/

open Set CategoryTheory MonoidalCategory DGGPR DefectTQFT DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {k : Type v}
  [Field k] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **The number of a cobordism without points is not zero.** -/
theorem closedValue_ne_zero_of_isEmpty (hZ : IsGraphFunctor obj map μ ε)
    (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (he : IsEmpty M.toBordismB.carrier) : DefectTQFT.closedValue map ε M ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_weightFactor hZ
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl
    (DecoratedSurface.empty : DecoratedSurface C)
  have hid := hZ.map_id _ I hI
  obtain ⟨ψ, -, -, -⟩ := hI
  have hS : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have he' : IsEmpty I.toBordismB.carrier :=
    have : IsEmpty (Icc (0 : ℝ) 1 ×
        (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) :=
      Prod.isEmpty_right
    ψ.toEquiv.isEmpty
  let e : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ I.toBordismB.carrier :=
    { Equiv.equivOfIsEmpty M.toBordismB.carrier I.toBordismB.carrier with
      contMDiff_toFun := fun p => isEmptyElim p
      contMDiff_invFun := fun p => isEmptyElim p }
  have hsq : IsEmpty (RibbonGraphB.unitSquare → I.toBordismB.carrier) :=
    ⟨fun w => he'.false (w ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)⟩
  have hmap : map M = map (reweight I M.weight) := hZ.map_congr M (reweight I M.weight)
    ⟨e, ⟨fun p => isEmptyElim p, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      1, one_pos, fun p _ => isEmptyElim p.2⟩,
      Prod.ext (Set.ext fun z => isEmptyElim (α := I.toBordismB.carrier) z.1)
        (Set.ext fun w => hsq.elim w.1), rfl⟩
  intro h0
  have h1 : ε.inv.hom ((ε.hom ≫ map M).hom (1 : k)) = 0 := h0
  rw [hmap, hc I M.weight, hid, Linear.comp_smul, Category.comp_id] at h1
  have h2 : ε.inv.hom (ε.hom.hom (1 : k)) = (1 : k) := Iso.hom_inv_id_apply ε (1 : k)
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, map_smul, h2] at h1
  exact (c ^ (M.weight - I.weight)).ne_zero ((mul_one _).symm.trans h1)

end ShortProofs.SurgeryHQFT

end
