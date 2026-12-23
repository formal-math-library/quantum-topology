import Canon.Lemmas.CategoryTheory.Bicategory.GrothendieckEquivalence

/-!
# Vertical endomorphisms in the covariant Grothendieck construction

The endomorphisms over an identity of a point of `∫ F` are those of its object in the fibre, and
one commuting with a morphism of points commutes with its component in the fibre.

## Main definitions and results

* `CategoryTheory.Pseudofunctor.Grothendieck.verticalEndEquiv`, `verticalEndEquiv_comm`.
-/

universe v₂ u₂

noncomputable section

namespace CategoryTheory.Pseudofunctor.Grothendieck

open CategoryTheory.Functor Bicategory

variable {𝒮 : Type*} [Category* 𝒮] {F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂}}

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
attribute [local simp] PrelaxFunctor.map₂_eqToHom Strict.leftUnitor_eqToIso
  Strict.rightUnitor_eqToIso in
/-- Vertical endomorphisms that commute with a morphism of points commute in the fibre. -/
theorem fiber_comm_of_fibreInclusion {S T : 𝒮} {a : F.obj ⟨S⟩} {b : F.obj ⟨T⟩}
    (h : (⟨S, a⟩ : ∫ F) ⟶ ⟨T, b⟩) (φ : a ⟶ a) (ψ : b ⟶ b)
    (eq : h ≫ (fibreInclusion F T).map ψ = (fibreInclusion F S).map φ ≫ h) :
    h.fiber ≫ ψ = (F.map h.base.toLoc).toFunctor.map φ ≫ h.fiber := by
  obtain ⟨hb, hf⟩ := (Hom.ext_iff _ _).1 eq
  simp [F.mapComp_id_right_hom_app, F.mapComp_id_left_hom_app] at hf
  rw [← Functor.map_comp_assoc, show (F.mapId ⟨S⟩).inv.toNatTrans.app a ≫
      (F.mapId ⟨S⟩).hom.toNatTrans.app a = 𝟙 _ from
        (Cat.Hom.toNatIso (F.mapId ⟨S⟩)).inv_hom_id_app a] at hf
  refine (cancel_epi _).1 (hf.trans (congrArg (eqToHom _ ≫ ·) ?_))
  exact (congrArg (· ≫ _) (Functor.map_id _ _)).trans (Category.id_comp _)

/-- An endomorphism over an identity comes from a unique one in the fibre. -/
theorem existsUnique_fibreInclusion_map_eq {S : 𝒮} {a : F.obj ⟨S⟩}
    (g : (⟨S, a⟩ : ∫ F) ⟶ ⟨S, a⟩) (hg : g.base = 𝟙 S) :
    ∃! φ : a ⟶ a, (fibreInclusion F S).map φ = g := by
  have := isEquivalence_inducedFunctor_fibreInclusion F S
  let j := Fiber.inducedFunctor (fibreInclusion_comp_forget F S)
  have : (forget F).IsHomLift (𝟙 S) g := IsHomLift.of_fac' (forget F) (𝟙 S) g rfl rfl
    (hg.trans ((Category.id_comp (𝟙 S)).symm.trans
      (congrArg (𝟙 S ≫ ·) (Category.comp_id (𝟙 S)).symm)))
  obtain ⟨φ, hφ⟩ := j.map_surjective (X := a) (Y := a) ⟨g, this⟩
  exact ⟨φ, congrArg (fun t => t.1) hφ, fun ψ hψ => j.map_injective
    (Fiber.hom_ext (hψ.trans (congrArg (fun t => t.1) hφ).symm))⟩

/-- The endomorphisms over the identity of a point are those of its object in the fibre. -/
def verticalEndEquiv (x : ∫ F) :
    {g : x ⟶ x // (forget F).map g = 𝟙 _} ≃ (x.fiber ⟶ x.fiber) where
  toFun g := (existsUnique_fibreInclusion_map_eq g.1 g.2).choose
  invFun φ := ⟨(fibreInclusion F x.base).map φ, rfl⟩
  left_inv g := Subtype.ext (existsUnique_fibreInclusion_map_eq g.1 g.2).choose_spec.1
  right_inv φ := ((existsUnique_fibreInclusion_map_eq ((fibreInclusion F x.base).map φ)
    rfl).choose_spec.2 φ rfl).symm

/-- Endomorphisms over identities that commute with a morphism of points commute in the fibre. -/
theorem verticalEndEquiv_comm {x y : ∫ F} (h : x ⟶ y)
    (g : {g : x ⟶ x // (forget F).map g = 𝟙 _}) (g' : {g : y ⟶ y // (forget F).map g = 𝟙 _})
    (eq : h ≫ g'.1 = g.1 ≫ h) :
    h.fiber ≫ verticalEndEquiv y g' =
      (F.map h.base.toLoc).toFunctor.map (verticalEndEquiv x g) ≫ h.fiber := by
  refine fiber_comm_of_fibreInclusion h _ _ ?_
  have hφ := congrArg Subtype.val ((verticalEndEquiv x).symm_apply_apply g)
  have hψ := congrArg Subtype.val ((verticalEndEquiv y).symm_apply_apply g')
  exact (congrArg (h ≫ ·) hψ).trans (eq.trans (congrArg (· ≫ h) hφ.symm))

end CategoryTheory.Pseudofunctor.Grothendieck
