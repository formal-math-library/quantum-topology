/-
Surfaces of links followed or preceded by the cylinders of a relabelling.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap

/-!
# Renamed surfaces of links

A surface of links between marked points, followed or preceded by the cylinders of a relabelling,
is the surface of the renamed links, with its handles renamed.

## Main results

* `Canon.LinkHomology.pointSurface_comp_relabel`, `relabel_comp_pointSurface`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory

variable (k : Type*) [CommRing k]

/-- Renaming by nothing is the product. -/
theorem relabel_refl {S : BarNatan.Smoothing 0} :
    Cobordism.relabel (Equiv.refl S.Circle) (rfl : S.matching = S.matching) = Cobordism.id S := by
  refine Cobordism.ext ?_
  rw [Cobordism.relabel_components, Cobordism.id_components]
  conv_rhs => rw [← Multiset.map_id' (Cobordism.idComponents S)]
  exact Multiset.map_congr rfl fun p _ => ComponentData.ext (by simp [atomMap]) rfl rfl

variable {D D₁ D₂ : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar)
  (h₂ : (VirtualTangleDiagram.ofLinkDiagram D₂).IsPlanar)

/-- A surface followed by renaming cylinders. -/
theorem pointSurface_comp_relabel (M : D₁.Relabelling D₂) (B : Finset (Fin D.numCrossings))
    (B₁ : Finset (Fin D₁.numCrossings))
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D₁.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D₁.toUnorientedDiagram)) :
    pointSurface k hD h₁ B B₁ R H ≫
        pointSurface k h₁ h₂ B₁ (B₁.image M.crossing) (fun p q => q = M.point p) =
      pointSurface k hD h₂ B (B₁.image M.crossing) (fun p q => ∃ q₀, R p q₀ ∧ q = M.point q₀)
        (H.image M.point) := by
  rw [pointSurface_relabel k h₁ h₂ M B₁]
  unfold pointSurface
  refine (UndottedCob.ofCobordism_comp _ _ _ _).trans ?_
  congr 1
  refine (Cobordism.relabel_comp_eq (Equiv.refl _) rfl _ (relabel_matching h₁ h₂ M B₁) _ _
    (Cobordism.spanned_components_map _
      (fun C C' => ∃ p q, (∃ q₀, R p q₀ ∧ q = M.point q₀) ∧ closedCircleOf hD B p = C ∧
        closedCircleOf h₂ (B₁.image M.crossing) q = C') _ _ (fun C C' => ?_) _
      (Sum.elim (fun _ => 0) (Sum.elim (fun C' => ((H.image M.point).filter fun q =>
        closedCircleOf h₂ (B₁.image M.crossing) q = C').card) fun _ => 0))
      fun a => ?_)).symm.trans (?_)
  · constructor
    · rintro ⟨p, q, ⟨q₀, hR, rfl⟩, hp, hq⟩
      exact ⟨p, q₀, hR, hp, (relabelCircle h₁ h₂ M B₁).injective
        ((relabelCircle_closedCircleOf h₁ h₂ M B₁ q₀).trans hq)⟩
    · rintro ⟨p, q, hR, hp, rfl⟩
      exact ⟨p, M.point q, ⟨q, hR, rfl⟩, hp,
        (relabelCircle_closedCircleOf h₁ h₂ M B₁ q).symm⟩
  · have hM : Function.Injective M.point := slotMatch_point M ▸ M.slotMatch.point.injective
    rcases a with a | a | a
    · rfl
    · show ((H.image M.point).filter fun q =>
        closedCircleOf h₂ (B₁.image M.crossing) q = relabelCircle h₁ h₂ M B₁ a).card =
          (H.filter fun q => closedCircleOf h₁ B₁ q = a).card
      refine (congrArg Finset.card Finset.filter_image).trans
        ((Finset.card_image_of_injective _ hM).trans ?_)
      refine congrArg Finset.card (Finset.ext fun q => ?_)
      refine Iff.trans ?_ (@Finset.mem_filter _ _ (fun _ => _) _ _).symm
      refine Finset.mem_filter.trans (and_congr_right' ?_)
      rw [← relabelCircle_closedCircleOf h₁ h₂ M B₁ q]
      exact (relabelCircle h₁ h₂ M B₁).injective.eq_iff
    · rfl
  · rw [relabel_refl]
    exact Cobordism.id_comp _

/-- Renaming cylinders followed by a surface. -/
theorem relabel_comp_pointSurface (M : D.Relabelling D₁) (B : Finset (Fin D.numCrossings))
    (B₂ : Finset (Fin D₂.numCrossings))
    (R : MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D₂.toUnorientedDiagram)) :
    pointSurface k hD h₁ B (B.image M.crossing) (fun p q => q = M.point p) ≫
        pointSurface k h₁ h₂ (B.image M.crossing) B₂ R H =
      pointSurface k hD h₂ B B₂ (fun p q => R (M.point p) q) H := by
  rw [pointSurface_relabel k hD h₁ M B]
  unfold pointSurface
  refine (UndottedCob.ofCobordism_comp _ _ _ _).trans ?_
  congr 1
  refine (Cobordism.relabel_comp_eq _ (relabel_matching hD h₁ M B) (Equiv.refl _) rfl _ _
    (Cobordism.spanned_components_map
      (fun C C' => ∃ p q, R (M.point p) q ∧ closedCircleOf hD B p = C ∧
        closedCircleOf h₂ B₂ q = C') _ _ _ (fun C C' => ?_)
      (Sum.elim (fun _ => 0) (Sum.elim (fun C' => (H.filter fun q =>
        closedCircleOf h₂ B₂ q = C').card) fun _ => 0)) _
      fun a => ?_)).trans (?_)
  · constructor
    · rintro ⟨q, q', hR, hp, hq⟩
      obtain ⟨p, rfl⟩ : ∃ p, M.point p = q :=
        (slotMatch_point M) ▸ M.slotMatch.point.surjective q
      exact ⟨p, q', hR, (relabelCircle hD h₁ M B).injective
        ((relabelCircle_closedCircleOf hD h₁ M B p).trans hp), hq⟩
    · rintro ⟨p, q, hR, rfl, hq⟩
      exact ⟨M.point p, q, hR, (relabelCircle_closedCircleOf hD h₁ M B p).symm, hq⟩
  · rcases a with a | a | a <;> rfl
  · rw [relabel_refl]
    exact Cobordism.comp_id _

end Canon.LinkHomology
