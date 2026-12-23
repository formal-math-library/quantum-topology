import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers
import Canon.Lemmas.HigherCat.HoArrow

/-!
# The components underlying arrows up to homotopy

An arrow of the homotopy category of a simplicial space lies over a component of 1-simplices,
whose ends are the components of its source and target, and which is that of a degenerate simplex
when the arrow is invertible and the space is complete. The arrow comes from a union of components
as soon as its ends and the component under it do.

## Main results

* `FusionFieldTheory.Dualizable.mapπ₀_const_edgeClass`
* `FusionFieldTheory.Dualizable.edgeClass_of_isIso`
* `FusionFieldTheory.Dualizable.exists_hoArrow_map_eq`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DualLink
open CobordismLow.DimensionTwo.DualPart (π₀_fst_eq_π₀_snd isInvertible_of_isIso_arrow
  exists_mapπ₀_eq)

namespace FusionFieldTheory.Dualizable

universe u

variable {X X' : SimplicialObject SSet.{u}}

/-- The component under an arrow starts and ends in the components of its source and target. -/
theorem mapπ₀_const_edgeClass (a : HoArrow X) :
    SSet.mapπ₀ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) a.edgeClass = SSet.π₀.mk a.src ∧
      SSet.mapπ₀ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) a.edgeClass =
        SSet.π₀.mk a.tgt := by
  obtain ⟨x, y, c⟩ := a
  obtain ⟨t, rfl⟩ := c.mk_surjective
  have h := π₀_fst_eq_π₀_snd t
  have e : ∀ i : Fin 2, SSet.mapπ₀ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
      (HoArrow.edgeClass (⟨x, y, SSet.π₀.mk t⟩ : HoArrow X)) =
        SSet.π₀.mk ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
          ((hoPullback.fst _ _).app (op ⦋0⦌) t)) := fun i =>
    (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ t)).trans (SSet.mapπ₀_mk _ _)
  constructor
  · refine (e 0).trans ?_
    have h₀ := π₀_mk_app_eq (fst _ _) h
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, lift_fst, lift_fst] at h₀
    exact h₀.trans (congrArg SSet.π₀.mk (const_app_vertex _ _))
  · refine (e 1).trans ?_
    have h₁ := π₀_mk_app_eq (snd _ _) h
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, lift_snd, lift_snd] at h₁
    exact h₁.trans (congrArg SSet.π₀.mk (const_app_vertex _ _))

/-- In a complete space the component under an invertible arrow is that of the degenerate simplex
on its source. -/
theorem edgeClass_of_isIso (hc : IsCompleteSegalSpace X) (a : HoArrow X) (ha : a.IsIso) :
    a.edgeClass = SSet.mapπ₀ (X.σ 0) (SSet.π₀.mk a.src) := by
  have hends := (mapπ₀_const_edgeClass a).1
  obtain ⟨x, y, c⟩ := a
  obtain ⟨t, rfl⟩ := c.mk_surjective
  let e := (hoPullback.fst _ _).app (op ⦋0⦌) t
  have he : IsInvertible X e := isInvertible_of_isIso_arrow hc.1.1 t ha
  obtain ⟨d, hd⟩ := hc.2.bijective_mapπ₀.2
    (SSet.π₀.mk (X := (invSpace X : SSet.{u})) ⟨e, fun i => by
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ from Subsingleton.elim _ _, op_id,
        CategoryTheory.Functor.map_id]
      exact he⟩)
  obtain ⟨z, rfl⟩ := d.mk_surjective
  rw [SSet.mapπ₀_mk] at hd
  have hz : SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) z) = SSet.π₀.mk e := π₀_mk_app_eq (invSpace _).ι hd
  have hclass : HoArrow.edgeClass (⟨x, y, SSet.π₀.mk t⟩ : HoArrow X) =
      SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) z) := (SSet.mapπ₀_mk _ t).trans hz.symm
  rw [hclass, SSet.mapπ₀_mk] at hends
  rw [hclass, SSet.mapπ₀_mk]
  refine π₀_mk_app_eq (X.σ 0) (Eq.trans (congrArg SSet.π₀.mk ?_) hends)
  have hid : (X.σ (0 : Fin 1)) ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = 𝟙 _ := by
    rw [SimplicialObject.σ, ← X.map_comp, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1)) (𝟙 _),
      op_id, X.map_id]
  exact (congrArg (fun k => k.app (op ⦋0⦌) z) hid).symm

variable {φ : X' ⟶ X}

/-- An arrow between images of objects of a union of components comes from it when the component
under it does. -/
theorem exists_hoArrow_map_eq (hφ : ∀ l, IsComponentInclusion (φ.app l)) (a : HoArrow X)
    {x y : (X' _⦋0⦌) _⦋0⦌} (hs : a.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : a.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    (he : ∀ e, SSet.π₀.mk e = a.edgeClass →
      e ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))) :
    ∃ b : HoArrow X', b.src = x ∧ b.tgt = y ∧ b.map φ = a := by
  obtain ⟨x', y', c⟩ := a
  change x' = _ at hs
  change y' = _ at ht
  subst hs ht
  obtain ⟨t, rfl⟩ := c.mk_surjective
  obtain ⟨d, hd⟩ := exists_mapπ₀_eq (φ := φ) hφ t (he _ (SSet.mapπ₀_mk _ t).symm)
  exact ⟨⟨x, y, d⟩, rfl, rfl, congrArg (fun w => (⟨_, _, w⟩ : HoArrow X)) hd⟩

end FusionFieldTheory.Dualizable
