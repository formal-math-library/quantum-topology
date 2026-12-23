/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Homfly.GraphBasis.Proofs.Existence.SpineComplement
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample

/-!
# A collared bordism out of the empty surface as a cobordism over a point

A collared bordism from the empty surface to a surface with one point chosen in every component
is a cobordism over a point from the empty surface: its orientation rule at the outgoing end is
that of the collar.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.pointedSurface`: a closed surface with base points, as a pointed one.
* `FieldTheoryResults.SurgeryHQFT.bareOfBordism`: the cobordism.

## Main results

* `FieldTheoryResults.SurgeryHQFT.orientation_rule_of_reverses`: the rule of the outgoing end from a collar.
-/

open Set Function Manifold HQFT DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- Where a collar reverses the orientations its bottom obeys the sign rule of an outgoing
end. -/
theorem orientation_rule_of_reverses {W Y : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) ∞ W]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) W) (oY : Manifold.Orientation (𝓡 2) Y)
    {c : EuclideanHalfSpace 1 × Y → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hrev : (BordismB.halfLine.prod oY).Reverses o c) {y : Y}
    (hb : c (halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary W) :
    0 < ((((SphereCobordism.ofOrientation o).sign (c (halfLineMk 0, y)) *
        (SphereCobordism.ofOrientation oY).sign y : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk 0, x)) y) := by
  have hne : boundaryOrientationDet
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk 0, x)) y) ≠ 0 :=
    boundaryOrientationDet_ne_zero_of_injective _
      (BordismB.injective_mfderiv_comp_prodMk_zero hc y) fun v =>
        Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary
          (((hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) y).mdifferentiableAt
            (by simp)) hb v
  rcases lt_or_gt_of_ne (mul_ne_zero (show ((((SphereCobordism.ofOrientation o).sign
      (c (halfLineMk 0, y)) * (SphereCobordism.ofOrientation oY).sign y : ℤˣ) : ℤ) : ℝ) ≠ 0 by
        exact_mod_cast Units.ne_zero _) hne) with h | h
  · have hp := DefectTQFT.SurgeryHQFT.preservesAt_collar (SphereCobordism.ofOrientation o)
      (SphereCobordism.ofOrientation oY) hc (fun _ => rfl) hb h
    rw [SphereCobordism.toOrientation_ofOrientation,
      SphereCobordism.toOrientation_ofOrientation] at hp
    obtain ⟨A, hA, hA'⟩ := hp
    obtain ⟨B, hB, hB'⟩ := hrev (halfLineMk 0, y)
    obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
    exact absurd (hA'.symm.trans hB') (Module.Ray.ne_neg_self _)
  · exact h

/-- A closed surface with one base point in every component. -/
def pointedSurface (S : BordismB.ClosedOrientedManifold 2) (B : Set S.carrier)
    (hB : ∀ m : S.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) :
    PointedClosedManifold.{0} 2 where
  M := S.carrier
  orientation := SphereCobordism.ofOrientation S.orientation
  basepoints := B
  existsUnique_basepoint := hB

/-- A collared bordism out of the empty surface, with base points, as a cobordism over a point. -/
def bareOfBordism {M N : BordismB.ClosedOrientedManifold 2} [IsEmpty M.carrier]
    (V : BordismB M N) (B : Set N.carrier)
    (hB : ∀ m : N.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) :
    XCobordism.{0} PUnit.{1} PUnit.unit 2 where
  W := V.carrier
  orientation := SphereCobordism.ofOrientation V.orientation
  base₀ := SphereCobordism.emptySurface
  base₁ := pointedSurface N B hB
  incl₀ e := isEmptyElim e
  incl₁ := V.outEnd
  isClosedEmbedding₀ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  isClosedEmbedding₁ := V.outEnd.continuous.isClosedEmbedding fun a b h =>
    congrArg Prod.snd (V.injective_outCollar h)
  contMDiff₀ e := isEmptyElim e
  contMDiff₁ := V.contMDiff_outEnd
  disjoint_range := by simp [Set.range_eq_empty]
  range_union := by
    refine Eq.trans ?_ V.boundary_eq.symm
    ext w
    constructor
    · rintro (⟨e, -⟩ | ⟨y, rfl⟩)
      · exact isEmptyElim e
      · exact Or.inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · rintro (⟨p, -, -⟩ | ⟨⟨u, y⟩, hu, rfl⟩)
      · exact isEmptyElim p.2
      · refine Or.inr ⟨y, ?_⟩
        obtain rfl : u = halfLineMk 0 := by
          rw [← halfLineMk_coord u]
          exact congrArg halfLineMk hu
        rfl
  orientation₀ e := isEmptyElim e
  orientation₁ m := orientation_rule_of_reverses V.orientation N.orientation
    V.isLocalDiffeomorph_outCollar V.reverses_outCollar (by
      rw [V.boundary_eq]
      exact Or.inr ⟨(halfLineMk 0, m), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  charMap := ContinuousMap.const _ PUnit.unit
  charMap_basepoint₀ e := isEmptyElim e
  charMap_basepoint₁ _ _ := rfl

end FieldTheoryResults.SurgeryHQFT

end
