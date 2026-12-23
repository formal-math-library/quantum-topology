/-
The pivotal structures of a braided category and its twists.
-/
import Canon.Lemmas.Checks.PivotalCategory
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Lemmas.TensorCat.PivotalTwistTrace

/-!
# Twists and pivotal structures of a braided category

Etingof, Gelaki, Nikshych and Ostrik write a natural isomorphism `ψ` from the identity to the double
dual of a braided tensor category as `ψ = u θ`, with the Drinfeld isomorphism `u` and an
automorphism `θ` of the identity functor (formula 8.35), and remark that `ψ` is a tensor isomorphism
exactly when `θ` is a twist.  By their Proposition 8.10.12 a twist of a braided fusion category is a
ribbon structure exactly when its pivotal structure is spherical.

Both are proved here for `TensorCat.pivotalTwist`, which takes `ψ` to `θ`, and
`TensorCat.twistPivotal`, which takes a twist to its pivotal structure.

* `Checks.PivotalTwist.natIsoEquiv`: the automorphisms of the identity functor and the natural
  isomorphisms to the double dual.
* `Checks.PivotalTwist.isMonoidalIso_natIsoEquiv_iff`: the twists are the `θ` for which `u θ` is an
  isomorphism of monoidal functors.
* `Checks.PivotalTwist.twistEquiv`: the twists and the pivotal structures.
* `Checks.PivotalTwist.isSpherical_twistPivotal_iff` and
  `Checks.PivotalTwist.isRibbon_pivotalTwist_iff`: Proposition 8.10.12, for the pivotal structure of
  a twist and for the twist of a pivotal structure.
-/

universe w v u

namespace Checks.PivotalTwist

open CategoryTheory MonoidalCategory TensorCat PivotalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

variable (C) in
/-- The automorphisms `θ` of the identity functor of a braided category with duals correspond to the
natural isomorphisms `ψ = u θ` from the identity functor to the double dual functor. -/
noncomputable def natIsoEquiv : (𝟭 C ≅ 𝟭 C) ≃ (𝟭 C ≅ doubleDualFunctor C) where
  toFun θ := NatIso.ofComponents (fun X => θ.app X ≪≫ drinfeldIso X) fun {X Y} f => by
    change f ≫ θ.hom.app Y ≫ drinfeldMorphism Y =
      (θ.hom.app X ≫ drinfeldMorphism X) ≫ (fᘁ)ᘁ
    exact twist_comp_drinfeldMorphism_naturality θ f
  invFun a := pivotalTwist C (fun X => a.app X) (fun f => a.hom.naturality f)
  left_inv θ := by
    ext X
    change (θ.hom.app X ≫ drinfeldMorphism X) ≫ inv (drinfeldMorphism X) = _
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  right_inv a := by
    ext X
    exact (Iso.eq_comp_inv (asIso (drinfeldMorphism X))).1 rfl

/-- The isomorphism `u θ` to the double dual is one of monoidal functors exactly when `θ` is a
twist. -/
theorem isMonoidalIso_natIsoEquiv_iff (θ : 𝟭 C ≅ 𝟭 C) :
    IsMonoidalIso (natIsoEquiv C θ) ↔ IsTwist θ := by
  constructor
  · intro h
    exact (isTwist_iff_comp_drinfeldMorphism_tensor θ).2 h.tensor
  · intro h
    let _ := twistPivotal θ h
    exact isMonoidalIso_pivotalIso

/-- The twists of a braided category with duals correspond to its pivotal structures. -/
noncomputable def twistEquiv : {θ : 𝟭 C ≅ 𝟭 C // IsTwist θ} ≃ PivotalCategoryB C where
  toFun θ := twistPivotal θ.1 θ.2
  invFun P := ⟨pivotalTwist C P.pivotalIso P.pivotalIso_naturality, isTwist_pivotalTwist C⟩
  left_inv θ := Subtype.ext ((natIsoEquiv C).left_inv θ.1)
  right_inv _ := twistPivotal_pivotalTwist

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]

include k

/-- The twist of a pivotal structure on a braided fusion category is a ribbon structure exactly when
the pivotal structure is spherical. -/
theorem isRibbon_pivotalTwist_iff [PivotalCategoryB C] :
    IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality) ↔ IsSpherical C :=
  ⟨isSpherical_of_isRibbon_pivotalTwist, fun _ =>
    isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist C) fun X _ =>
      exists_eq_smul_id_of_surjective_algebraMap
        (IsLocallyFinite.bijective_algebraMap_end k X).2⟩

/-- The pivotal structure of a twist on a braided fusion category is spherical exactly when the
twist is a ribbon structure. -/
theorem isSpherical_twistPivotal_iff (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) :
    @IsSpherical C _ _ _ (twistPivotal θ h) ↔ IsRibbon θ := by
  let P := twistPivotal θ h
  have e : pivotalTwist C P.pivotalIso P.pivotalIso_naturality = θ := (natIsoEquiv C).left_inv θ
  rw [← isRibbon_pivotalTwist_iff k, e]

end Fusion

end Checks.PivotalTwist
