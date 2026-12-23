/-
The join as a morphism of extended surfaces and the bordisms of the two pairings.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Gluing
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Relation
import Canon.Bridge.Proofs.TQFT.Reconstruction.Dagger

/-!
# The join in the category of extended surfaces

With the image of the Lagrangian of the two surfaces on the connected sum, the join of weight `0`
is a morphism `J` whose double `J ≫ dag J` has weight `0` and the boundary relation of the
identity.  So `x ≫ J ≫ dag (y ≫ J)` has the weight of `x ≫ dag y`, and their bordisms are the two
fillings glued through the join and through cylinders.

## Main definitions

* `Canon.BoundaryJoin.sumSurface`, `Canon.BoundaryJoin.joinHom`.

## Main results

* `Canon.BoundaryJoin.weight_pairing`, `Canon.BoundaryJoin.bordism_pairing`.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.BoundaryJoin

open ExtendedSurface

variable {S S' : ExtendedSurface} {F : ClosedOrientedManifold 2} {iL : Plane → S.surface.carrier}
  {iR : Plane → S'.surface.carrier} {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier}
  {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
  (h : IsOrientedConnectedSumBy S.surface.orientation S'.surface.orientation F.orientation iL iR
    ψ₁ ψ₂)

/-- The connected sum with the Lagrangian pushed through the join. -/
@[reducible]
def sumSurface : ExtendedSurface where
  surface := F
  lagrangian := (join h).pushLagrangian (S.disjointUnion S').lagrangian
  isLagrangian := Bordism.isLagrangian_pushLagrangian _ (S.disjointUnion S').isLagrangian

/-- The join with weight `0`. -/
def joinHom : S ⊗ S' ⟶ sumSurface h :=
  ⟨Bord.homMk (X := (S ⊗ S').toBord) (Y := (sumSurface h).toBord) (join h), 0⟩

/-- The join carries the Lagrangian of the two surfaces to that of their connected sum. -/
theorem relationImage_joinHom :
    relationImage (relation (joinHom h).bordism) (S ⊗ S').lagrangian =
      (sumSurface h).lagrangian :=
  ((join h).pushLagrangian_eq _).symm

/-- The double of the join has the relation of the identity. -/
theorem relation_double :
    relation (joinHom h ≫ dag (joinHom h)).bordism = relation (𝟙 (S ⊗ S') : _).bordism := by
  ext p
  refine (boundaryRelation_double h p).trans ?_
  refine Iff.trans ?_ (Bordism.boundaryRelation_cylinder (Diffeomorph.refl (𝓡 2) _ ∞)
    (isOrientationPreserving_id (S ⊗ S').surface.orientation) p).symm
  exact ⟨fun e => e.symm.trans (RealFirstCohomology.map_id_apply p.1).symm,
    fun e => (e.trans (RealFirstCohomology.map_id_apply p.1)).symm⟩

/-- The double of the join of weight `0` has weight `0`. -/
theorem weight_double : (joinHom h ≫ dag (joinHom h)).weight = 0 := by
  rw [comp_weight_of_image (relationImage_joinHom h), dag_weight]
  rfl

/-- The pairing through the join has the weight of the pairing. -/
theorem weight_pairing (x y : 𝟙_ ExtendedSurface ⟶ S ⊗ S') :
    ((x ≫ joinHom h) ≫ dag (y ≫ joinHom h)).weight = (x ≫ dag y).weight := by
  set K := joinHom h ≫ dag (joinHom h) with hK
  have hi : relationImage (relation K.bordism) (S ⊗ S').lagrangian = (S ⊗ S').lagrangian := by
    rw [hK, relation_double]
    exact relationImage_id _
  have hw : (K ≫ dag y).weight = (dag y).weight := by
    rw [comp_weight_of_image hi, hK, weight_double, zero_add]
  have hr : relation (K ≫ dag y).bordism = relation (dag y).bordism :=
    ((Bord.boundaryRelation_comp _ _).trans
      (congrArg (fun r => relationComp r _) (relation_double h))).trans
      ((Bord.boundaryRelation_comp _ _).symm.trans
        (congrArg relation (Category.id_comp (dag y).bordism)))
  rw [dag_comp, Category.assoc, ← Category.assoc (joinHom h), ← hK, comp_weight x, comp_weight x,
    hw, gluingDefect_eq, gluingDefect_eq, hr]

/-- The bordisms of the two pairings: the fillings glued through the join and through cylinders. -/
theorem bordism_pairing (x y : 𝟙_ ExtendedSurface ⟶ S ⊗ S') :
    ∃ a b : Bordism ExtendedSurface.empty.surface (S.surface.disjointUnion S'.surface),
      (x ≫ dag y).bordism = Bord.homMk (doubleBordism a b) ∧
        ((x ≫ joinHom h) ≫ dag (y ≫ joinHom h)).bordism = Bord.homMk (joinBordism h a b) := by
  obtain ⟨b₁, n⟩ := x
  obtain ⟨b₂, m⟩ := y
  obtain ⟨a, rfl⟩ : ∃ a : Bordism ExtendedSurface.empty.surface
      (S.surface.disjointUnion S'.surface), Bord.homMk a = b₁ := Bord.homMk_surjective b₁
  obtain ⟨b, rfl⟩ : ∃ a : Bordism ExtendedSurface.empty.surface
      (S.surface.disjointUnion S'.surface), Bord.homMk a = b₂ := Bord.homMk_surjective b₂
  refine ⟨a, b, ?_, rfl⟩
  have hU : (Bord.homMk (X := (S ⊗ S').toBord) (Y := (S ⊗ S').toBord)
      (unjoined S.surface S'.surface)) = 𝟙 (S ⊗ S').toBord :=
    Bord.id_tensorHom_id_hom S.toBord S'.toBord
  have hd : ∀ c : Bordism ExtendedSurface.empty.surface (S.surface.disjointUnion S'.surface),
      Bord.homMk (X := (𝟙_ ExtendedSurface).toBord) (Y := (S ⊗ S').toBord)
        (c.comp (unjoined S.surface S'.surface)) =
        Bord.homMk (X := (𝟙_ ExtendedSurface).toBord) (Y := (S ⊗ S').toBord) c := fun c => by
    rw [← Bord.homMk_comp (X := (𝟙_ ExtendedSurface).toBord) (Y := (S ⊗ S').toBord)
      (Z := (S ⊗ S').toBord), hU, Category.comp_id]
  show Bord.homMk (a.comp b.reverse) = _
  refine Bord.homMk_sound (Bordism.comp_equiv (Bord.homMk_eq_iff.1 (hd a).symm)
    (Bord.homMk_eq_iff.1 (hd b).symm).reverse)

end Canon.BoundaryJoin

end
