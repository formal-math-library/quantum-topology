import Canon.Bridge.Proofs.InfinityCat.Presheaves.DensityExtension
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies

/-!
# Colimits of spaces through the total space of their points

Let `p : E ⟶ B` be a left fibration and let a transformation out of the point exhibit every fibre
of `p` as the space of points of the value of a diagram of spaces on `B`.  A cocone on the diagram
is then a colimit cocone as soon as the family of points of its apex that it gives on `E` is a weak
equivalence onto the mapping space: the colimit of a diagram of spaces is its total space.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.6.

## Main results

* `InfinityCat.isColimitCylinder_of_totalSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {E B : SSet.{u + 1}} {p : E ⟶ B} [kanComplexNerve.{u}.Quasicategory]

/-- **A colimit of spaces is the total space of its points.** -/
theorem isColimitCylinder_of_totalSpace (hp : SSet.leftFibrations p)
    {c : B ⊗ Δ[1] ⟶ kanComplexNerve.{u}} {z : kanComplexNerve.{u} _⦋0⦌}
    (hc : ι₁ ≫ c = SSet.const z) {a : E ⊗ Δ[1] ⟶ kanComplexNerve.{u}}
    (ha₀ : ι₀ ≫ a = SSet.const kanComplexNerve.point) (ha₁ : ι₁ ≫ a = p ≫ ι₀ ≫ c)
    (hfib : ∀ b : B _⦋0⦌, ∃ θ : (fibre p b : SSet.{u + 1}) ⟶
        SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point ((ι₀ ≫ c).app _ b),
      MapSpace.family θ = (fibre p b).ι ▷ Δ[1] ≫ a ∧ HigherCat.IsWeakEquivalence θ)
    (θ : E ⟶ SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point z)
    (hθ : HigherCat.IsWeakEquivalence θ)
    (hcls : MapEdge.cls a ha₀ ha₁ ≫
      MapEdge.cls (f := p ≫ ι₀ ≫ c) (p ▷ Δ[1] ≫ c) (ι₀_comp_assoc p c)
        ((ι₁_comp_assoc p c).trans (by rw [hc, comp_const])) = MapSpace.cls θ) :
    IsColimitCylinder c z := by
  obtain ⟨ξ, hξa, hξc, hξ₁⟩ := mappingCylinder_o.exists_cocone_extension p a ha₁ hc
  have hstart₀ : ι₀ ≫ mappingCylinder_o.start p ▷ Δ[1] ≫ ξ =
      SSet.const kanComplexNerve.point := by
    rw [ι₀_comp_assoc, mappingCylinder_o.start_eq, Category.assoc, hξa, ha₀]
  have hfib' : ∀ b : B _⦋0⦌, IsColimitCylinder
      ((fibre p b).ι ▷ Δ[1] ≫ mappingCylinder_o.body p ≫ ι₀ ≫ ξ)
      ((mappingCylinder_o.top p ≫ ι₀ ≫ ξ).app _ b) := by
    intro b
    obtain ⟨θb, hθb, hθbw⟩ := hfib b
    rw [hξa, ← ι₀_comp_assoc, hξc]
    exact isColimitCylinder_of_isWeakEquivalence_points _ _ θb hθb hθbw
  rw [← hξc, ← mappingCylinder_o.isColimitCylinder_start_iff_top hp hξ₁ hfib']
  obtain ⟨θ', hθ'⟩ := MapSpace.exists_family_eq (a := kanComplexNerve.point.{u}) (b := z)
    (mappingCylinder_o.start p ▷ Δ[1] ≫ ξ) hstart₀
    (by rw [ι₁_comp_assoc, hξ₁, comp_const])
  refine isColimitCylinder_of_isWeakEquivalence_points _ _ θ' hθ' ?_
  obtain ⟨H⟩ : Nonempty (SSet.Homotopy θ θ') := by
    rw [MapSpace.nonempty_homotopy_iff, ← hcls]
    have hsq := MapEdge.cls_square (mappingCylinder_o.body p ▷ Δ[1] ≫ ξ) a (p ▷ Δ[1] ≫ c)
      (MapSpace.family θ') (fst E Δ[1] ≫ SSet.const z) ha₀ ha₁ (ι₀_comp_assoc p c)
      ((ι₁_comp_assoc p c).trans (by rw [hc, comp_const]))
      (MapSpace.ι₀_family _) (MapSpace.ι₁_family _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      (by rw [ι₀_comp_assoc, hξa])
      (by rw [← comp_whiskerRight_assoc, mappingCylinder_o.ι₁_body, comp_whiskerRight_assoc, hξc])
      (by rw [← comp_whiskerRight_assoc, ← mappingCylinder_o.start_eq, hθ'])
      (by rw [ι₁_comp_assoc, hξ₁, comp_const, comp_const])
    rw [MapEdge.cls_fst, Category.comp_id] at hsq
    exact hsq
  exact HigherCat.IsWeakEquivalence.of_homotopyClass_eq hθ
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H)

end InfinityCat

end
