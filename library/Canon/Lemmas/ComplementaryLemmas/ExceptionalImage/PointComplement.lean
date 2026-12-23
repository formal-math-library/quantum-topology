import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.PointSheaves
import Canon.Lemmas.MicrolocalSheaf.SupportBridge
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AcyclicObjects

/-!
# Extension by zero from the complement of a point

Let `U` be the complement of a point in `Z`. The restriction to `U` of an injective sheaf of vector
spaces, extended by zero, has no higher extensions of constant sheaves, because the sections of an
injective sheaf extend to all of `Z`.

## Main results

* `ComplementaryLemmas.extAcyclic_cutOpen`
-/

universe w u

open CategoryTheory Abelian Limits TopologicalSpace Opposite Topology TopCat.Sheaf
open TopCat.Sheaf.Microlocal FurtherNotions.WebsterWilliamson

noncomputable section

namespace ComplementaryLemmas

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be an exact sequence with `X₂` and `X₃` injective, and let all
morphisms from the objects in `Φ` to `X₃` lift to `X₂`. Then `X₁` has no higher extensions of the
objects in `Φ`. -/
theorem extAcyclic_of_injective {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {Φ : ObjectProperty C} {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
    [Injective S.X₃] (h : ∀ F : C, Φ F → ∀ a : F ⟶ S.X₃, ∃ b : F ⟶ S.X₂, b ≫ S.g = a) :
    extAcyclic Φ S.X₁ := by
  intro F hF n x
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ F hS x (Ext.eq_zero_of_injective _) rfl
  obtain _ | n := n
  · obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨b, rfl⟩ := h F hF a
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  · rw [Ext.eq_zero_of_injective y, Ext.zero_comp]

variable {k : Type u} [Field k] {Y Z : TopCat.{u}}

/-- A section of the restriction of an injective sheaf to a point extends. -/
theorem surjective_cutClosedMap_app {C : Closeds Z} (hC : (C : Set Z).Subsingleton)
    (J : Z.Sheaf (ModuleCat.{u} k)) [Injective J] (W : Opens Z) :
    Function.Surjective (((cutClosedMap k C).app J).hom.app (op W)).hom := by
  intro t
  have h₀ (x : Z) (hx : x ∈ W) (hxC : x ∉ C) (a b : ((cutClosed k C).obj J).obj.obj (op W)) :
      ((cutClosed k C).obj J).presheaf.germ W x hx a =
        ((cutClosed k C).obj J).presheaf.germ W x hx b :=
    (ModuleCat.subsingleton_of_isZero (isSupportedIn_cutClosed C J x hxC)).elim _ _
  by_cases h : ∃ z ∈ W, z ∈ C
  · obtain ⟨z, hzW, hzC⟩ := h
    have := isIso_stalk_cutClosedMap C hzC J
    obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective ((moduleStalk k z).map
      ((cutClosedMap k C).app J))).1 inferInstance
        (((cutClosed k C).obj J).presheaf.germ W z hzW t)
    obtain ⟨N, hzN, s, rfl⟩ := J.presheaf.exists_germ_eq a
    obtain ⟨s', hs'⟩ := (ModuleCat.epi_iff_surjective _).1
      ((MicrolocalSheaf.isFlasque_of_injective J).epi (homOfLE (inf_le_right : N ⊓ W ≤ W)).op)
        ((J.obj.map (homOfLE (inf_le_left : N ⊓ W ≤ N)).op).hom s)
    refine ⟨s', TopCat.Presheaf.section_ext _ W _ _ fun x hx ↦ ?_⟩
    by_cases hxC : x ∈ C
    · obtain rfl := hC hxC hzC
      refine (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hx
        ((cutClosedMap k C).app J).hom s').symm.trans ((congrArg _ ?_).trans ha)
      exact (J.presheaf.germ_res_apply (homOfLE inf_le_right) x ⟨hzN, hzW⟩ s').symm.trans
        ((congrArg (J.presheaf.germ _ x _).hom hs').trans
          (J.presheaf.germ_res_apply (homOfLE inf_le_left) x ⟨hzN, hzW⟩ s))
    · exact h₀ x hx hxC _ _
  · exact ⟨0, TopCat.Presheaf.section_ext _ W _ _ fun x hx ↦ h₀ x hx (fun hxC ↦ h ⟨x, hx, hxC⟩) _ _⟩

/-- The direct image to a point takes the restriction of an injective sheaf to a point to a
surjection. -/
theorem exists_lift_cutClosedMap [Subsingleton Y] (y : Y) (p : Z ⟶ Y) {C : Closeds Z}
    (hC : (C : Set Z).Subsingleton) (J : Z.Sheaf (ModuleCat.{u} k)) [Injective J]
    (F : Z.Sheaf (ModuleCat.{u} k)) (hF : (pullback (ModuleCat.{u} k) p).essImage F)
    (a : F ⟶ (cutClosed k C).obj J) : ∃ b : F ⟶ J, b ≫ (cutClosedMap k C).app J = a := by
  obtain ⟨Q, ⟨e⟩⟩ := hF
  let adj := pullbackPushforwardAdjunction (ModuleCat.{u} k) p
  let g := (pushforward (ModuleCat.{u} k) p).map ((cutClosedMap k C).app J)
  have : Epi g := by
    have (V : (Opens Y)ᵒᵖ) : Epi (((sheafToPresheaf _ _).map g).app V) :=
      (ModuleCat.epi_iff_surjective _).2 (surjective_cutClosedMap_app hC J _)
    have := NatTrans.epi_of_epi_app ((sheafToPresheaf _ _).map g)
    exact (sheafToPresheaf _ _).epi_of_epi_map this
  have := splitMonoCategory_sheaf k y
  have := isSplitEpi_of_epi_of_splitMonoCategory g
  refine ⟨e.inv ≫ (adj.homEquiv _ _).symm (adj.homEquiv _ _ (e.hom ≫ a) ≫ section_ g), ?_⟩
  rw [Category.assoc, ← adj.homEquiv_naturality_right_symm, Category.assoc, IsSplitEpi.id,
    Category.comp_id, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]

/-- Let `U` be the complement of a point. The extension by zero of the restriction of an injective
sheaf to `U` has no higher extensions of constant sheaves. -/
theorem extAcyclic_cutOpen [Subsingleton Y] (y : Y) (p : Z ⟶ Y) {U : Opens Z} {z : Z}
    (hU : (U : Set Z) = {z}ᶜ) [HasExt.{w} (Z.Sheaf (ModuleCat.{u} k))]
    (J : Z.Sheaf (ModuleCat.{u} k)) [Injective J] :
    extAcyclic (pullback (ModuleCat.{u} k) p).essImage ((cutOpen k U).obj J) := by
  let C : Closeds Z := ⟨(U : Set Z)ᶜ, U.isOpen.isClosed_compl⟩
  have hC : (C : Set Z) = {z} := (congrArg _ hU).trans (compl_compl _)
  have hC' : (C : Set Z).Subsingleton := hC ▸ Set.subsingleton_singleton
  have : Subsingleton (TopCat.of (C : Set Z)) := hC'.coe_sort
  have := splitMonoCategory_sheaf k (X := TopCat.of (C : Set Z)) ⟨z, hC ▸ rfl⟩
  have : Injective ((cutClosed k C).obj J) :=
    (pullbackPushforwardAdjunction (ModuleCat.{u} k) (closedIncl C)).map_injective _
      (injective_of_splitMonoCategory _)
  exact extAcyclic_of_injective (cutShortComplex_shortExact (fun x ↦ not_not.symm) J)
    (exists_lift_cutClosedMap y p hC' J)

end ComplementaryLemmas
