/-
Every cocontinuous balanced functor on pairs of vector spaces over the representations of a group
comes from a cocontinuous functor on families of vector spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.GradedCoinvariants.Extension
import Mathlib.CategoryTheory.Idempotents.FunctorCategories

/-!
# Descent of a balanced functor to families of vector spaces

A balanced functor `G` on pairs of vector spaces over the representations of a group `A` has
values at all morphisms of constant families. A family `X` of vector spaces is a direct summand
of the constant family at its sum, so `G` carries the projector on this constant family to an
idempotent on `G (⨁ X, k)`, natural in `X`. Its image is the value at `X` of the functor on
families that belongs to `G`.

* `ComplementaryLemmas.GradedCoinvariants.exists_functor`: for a cocontinuous balanced functor with values
  in a category in which idempotents split, there is a cocontinuous linear functor on families
  whose restriction to the constant families at `V ⊗ W` is the given functor, as a balanced
  functor.
-/

universe u

namespace ComplementaryLemmas.GradedCoinvariants

open CategoryTheory Limits MonoidalCategory

attribute [local instance] rightAction leftAction

noncomputable section

/-- Idempotents split in a locally presentable category. -/
theorem isIdempotentComplete_of_isLocallyPresentable (L : Type (u + 1)) [Category.{u} L]
    [IsLocallyPresentable.{u} L] : IsIdempotentComplete L := by
  have : HasColimitsOfSize.{u, u} L := by
    obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal (C := L)
    infer_instance
  have : HasColimitsOfSize.{0, 0} L := hasColimitsOfSizeShrink.{0, 0, u, u} L
  rw [← Idempotents.isIdempotentComplete_iff_opposite,
    Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intro X p _
  infer_instance

variable {k : Type u} [Field k] {A : Type} [Group A] {L : Type (u + 1)} [Category.{u} L]
  [Preadditive L] [Linear k L]
  (G : TensorCat.BalancedFunctor k (Action (ModuleCat.{u} k) A) (ModuleCat.{u} k)
    (ModuleCat.{u} k) L)

/-- The functor that sends a family `X` to `G (⨁ X, k)`. -/
abbrev total : (Discrete A ⥤ ModuleCat.{u} k) ⥤ L :=
  colim ⋙ G.functor.flip.obj (𝟙_ (ModuleCat.{u} k))

/-- The idempotent on `G (⨁ X, k)` that belongs to the direct summand `X` of the constant family at
its sum. -/
def projector : total G ⟶ total G where
  app X := extend G (ofConst X ≫ toConst X) (𝟙_ (ModuleCat.{u} k))
  naturality X Y f := by
    change mapL G (colimMap f) _ ≫ _ = _ ≫ mapL G (colimMap f) _
    rw [← extend_map, ← extend_comp, ← extend_comp, ← ofConst_naturality_assoc, toConst_naturality,
      Category.assoc]

/-- The endomorphism `projector G` is idempotent. -/
theorem projector_projector : projector G ≫ projector G = projector G := by
  ext X
  change extend G _ _ ≫ extend G _ _ = extend G _ _
  rw [← extend_comp, Category.assoc, toConst_ofConst_assoc]

variable {G}

/-- For a cocontinuous balanced functor, `G (⨁ X, k)` is cocontinuous and linear in the family
`X`. -/
theorem isCocontinuousLinear_total (hG : PrTensor.IsCocontinuousBilinear k G.functor) :
    PrTensor.IsCocontinuousLinear k (total G) := by
  obtain ⟨h₁, h₂, h₃⟩ := hG.2 (𝟙_ (ModuleCat.{u} k))
  have : PreservesColimitsOfSize.{u, u} (colim : (Discrete A ⥤ ModuleCat.{u} k) ⥤ _) :=
    colimConstAdj.leftAdjoint_preservesColimits
  have : (colim : (Discrete A ⥤ ModuleCat.{u} k) ⥤ _).Additive :=
    ⟨fun {X Y f g} => colimit.hom_ext fun a => by simp [Preadditive.comp_add]⟩
  have : (colim : (Discrete A ⥤ ModuleCat.{u} k) ⥤ _).Linear k :=
    ⟨fun {X Y} f r => colimit.hom_ext fun a => by simp⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A direct summand of a cocontinuous linear functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_of_retract {M N : Type (u + 1)} [Category.{u} M] [Preadditive M]
    [Linear k M] [Category.{u} N] [Preadditive N] [Linear k N] {F T : M ⥤ N} (i : F ⟶ T)
    (r : T ⟶ F) (h : i ≫ r = 𝟙 F) (hT : PrTensor.IsCocontinuousLinear k T) :
    PrTensor.IsCocontinuousLinear k F := by
  obtain ⟨h₁, h₂, h₃⟩ := hT
  have e {X Y : M} (f : X ⟶ Y) : F.map f = i.app X ≫ T.map f ≫ r.app Y := by
    rw [← i.naturality_assoc, ← NatTrans.comp_app, h, NatTrans.id_app, Category.comp_id]
  refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f c => ?_⟩,
    PrTensorLemmas.preservesColimitsOfSize_of_retract i r h⟩
  · rw [e, e, e, T.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · rw [e, e, T.map_smul, Linear.smul_comp, Linear.comp_smul]

section Retract

variable {F : (Discrete A ⥤ ModuleCat.{u} k) ⥤ L} {i : F ⟶ total G} {r : total G ⟶ F}
  (hir : i ≫ r = 𝟙 F) (hri : r ≫ i = projector G)

/-- The value of the image of the idempotent at the constant family at `V` is `G (V, k)`. -/
def constIso (V : ModuleCat.{u} k) :
    F.obj ((const k A).obj V) ≅ val G V (𝟙_ (ModuleCat.{u} k)) where
  hom := i.app _ ≫ extend G (ofConst ((const k A).obj V)) _
  inv := extend G (toConst ((const k A).obj V)) _ ≫ r.app _
  hom_inv_id := by
    have h₁ := congrArg (fun t => NatTrans.app t ((const k A).obj V)) hir
    have h₂ := congrArg (fun t => NatTrans.app t ((const k A).obj V)) hri
    change i.app _ ≫ r.app _ = 𝟙 _ at h₁
    change r.app _ ≫ i.app _ = extend G _ _ at h₂
    rw [Category.assoc, ← extend_comp_assoc, ← h₂, Category.assoc, reassoc_of% h₁, h₁]
  inv_hom_id := by
    have h₂ := congrArg (fun t => NatTrans.app t ((const k A).obj V)) hri
    change r.app _ ≫ i.app _ = extend G _ _ at h₂
    rw [Category.assoc, reassoc_of% h₂, ← extend_comp, ← extend_comp, Category.assoc,
      toConst_ofConst, Category.comp_id, toConst_ofConst, ← CategoryTheory.Functor.map_id,
      extend_map, mapL_id]

/-- The identification of the values at constant families is natural for all morphisms of constant
families. -/
@[reassoc]
theorem constIso_naturality {V V' : ModuleCat.{u} k}
    (t : (const k A).obj V ⟶ (const k A).obj V') :
    F.map t ≫ (constIso hir hri V').hom = (constIso hir hri V).hom ≫ extend G t _ := by
  change F.map t ≫ i.app _ ≫ extend G _ _ = (i.app _ ≫ extend G _ _) ≫ extend G t _
  rw [i.naturality_assoc]
  change i.app _ ≫ mapL G (colimMap t) _ ≫ _ = _
  rw [← extend_map, ← extend_comp, ← ofConst_naturality, Category.assoc, ← extend_comp]

/-- The value of the image of the idempotent at the constant family at `V ⊗ W` is `G (V, W)`. -/
def valueIso (V W : ModuleCat.{u} k) : F.obj ((const k A).obj (V ⊗ W)) ≅ val G V W :=
  constIso hir hri (V ⊗ W) ≪≫ beta G (1 : A →* End W) V (𝟙_ (ModuleCat.{u} k)) ≪≫
    (G.functor.obj V).mapIso (ρ_ W)

/-- The identification of the values at `V ⊗ W` is natural in `V`. -/
theorem valueIso_left {V V' : ModuleCat.{u} k} (f : V ⟶ V') (W : ModuleCat.{u} k) :
    F.map ((const k A).map (f ▷ W)) ≫ (valueIso hir hri V' W).hom =
      (valueIso hir hri V W).hom ≫ mapL G f W := by
  change _ ≫ (constIso hir hri (V' ⊗ W)).hom ≫ (beta G (1 : A →* End W) V' _).hom ≫
    mapR G V' (ρ_ W).hom = ((constIso hir hri (V ⊗ W)).hom ≫ (beta G (1 : A →* End W) V _).hom ≫
    mapR G V (ρ_ W).hom) ≫ mapL G f W
  rw [constIso_naturality_assoc, extend_map, beta_left_assoc, mapL_mapR]
  simp only [Category.assoc]

/-- The identification of the values at `V ⊗ W` is natural in `W`. -/
theorem valueIso_right (V : ModuleCat.{u} k) {W W' : ModuleCat.{u} k} (g : W ⟶ W') :
    F.map ((const k A).map (V ◁ g)) ≫ (valueIso hir hri V W').hom =
      (valueIso hir hri V W).hom ≫ mapR G V g := by
  change _ ≫ (constIso hir hri (V ⊗ W')).hom ≫ (beta G (1 : A →* End W') V _).hom ≫
    mapR G V (ρ_ W').hom = ((constIso hir hri (V ⊗ W)).hom ≫ (beta G (1 : A →* End W) V _).hom ≫
    mapR G V (ρ_ W).hom) ≫ mapR G V g
  rw [constIso_naturality_assoc, extend_map, beta_mid_assoc (ρ := (1 : A →* End W)) G V
    (fun _ => (Category.id_comp g).trans (Category.comp_id g).symm), ← mapR_comp,
    rightUnitor_naturality, mapR_comp]
  simp only [Category.assoc]

/-- The identification of the values at `V ⊗ W` carries the balancing of constant families to the
balancing of the given functor. -/
theorem valueIso_balancing (hG : PrTensor.IsCocontinuousBilinear k G.functor)
    (V : ModuleCat.{u} k) (M : Action (ModuleCat.{u} k) A) (W : ModuleCat.{u} k) :
    F.map (bal V M W).hom ≫ (valueIso hir hri V (M.V ⊗ W)).hom =
      (valueIso hir hri (V ⊗ M.V) W).hom ≫ (beta G M.ρ V W).hom := by
  let s : (const k A).obj (V ⊗ M.V ⊗ W) ⟶ (const k A).obj (V ⊗ M.V ⊗ W) :=
    Discrete.natTrans fun a => V ◁ tensorAction M.ρ (1 : A →* End W) a.as
  have hs : (bal V M W).inv = s ≫ (const k A).map (α_ V M.V W).inv := by
    ext a : 2
    change (α_ V M.V W).inv ≫ (V ◁ M.ρ a.as) ▷ W = V ◁ (M.ρ a.as ⊗ₘ 𝟙 W) ≫ (α_ V M.V W).inv
    rw [tensorHom_id, associator_inv_naturality_middle]
  have h₁ : extend G s (𝟙_ (ModuleCat.{u} k)) =
      (beta G (1 : A →* End (M.V ⊗ W)) V _).hom ≫ (beta G (tensorAction M.ρ 1) V _).inv :=
    extend_action hG V ⟨M.V ⊗ W, tensorAction M.ρ 1⟩ s (fun _ => rfl) _
  have h₂ : (beta G (tensorAction M.ρ (1 : A →* End W)) V (𝟙_ (ModuleCat.{u} k))).inv ≫
      mapL G (α_ V M.V W).inv _ ≫ (beta G (1 : A →* End W) (V ⊗ M.V) _).hom =
        mapR G V (α_ M.V W _).hom ≫ (beta G M.ρ V _).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc _ _ (beta G M.ρ V _).inv, Iso.eq_comp_inv,
      Category.assoc, beta_tensor]
  have h₃ : (beta G M.ρ V (W ⊗ 𝟙_ (ModuleCat.{u} k))).inv ≫ mapR G (V ⊗ M.V) (ρ_ W).hom =
      mapR G V (M.V ◁ (ρ_ W).hom) ≫ (beta G M.ρ V W).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, beta_right]
  have h : F.map (bal V M W).inv ≫ (valueIso hir hri (V ⊗ M.V) W).hom =
      (valueIso hir hri V (M.V ⊗ W)).hom ≫ (beta G M.ρ V W).inv := by
    change _ ≫ (constIso hir hri ((V ⊗ M.V) ⊗ W)).hom ≫ (beta G (1 : A →* End W) (V ⊗ M.V) _).hom ≫
      mapR G (V ⊗ M.V) (ρ_ W).hom = ((constIso hir hri (V ⊗ M.V ⊗ W)).hom ≫
        (beta G (1 : A →* End (M.V ⊗ W)) V _).hom ≫ mapR G V (ρ_ (M.V ⊗ W)).hom) ≫ _
    rw [constIso_naturality_assoc, hs, extend_comp, extend_map, h₁, Category.assoc, Category.assoc,
      reassoc_of% h₂, h₃, rightUnitor_tensor_hom, mapR_comp]
    simp only [Category.assoc]
  rw [← Functor.mapIso_hom, ← Iso.eq_inv_comp, Functor.mapIso_inv, reassoc_of% h, Iso.inv_hom_id,
    Category.comp_id]

end Retract

/-- A cocontinuous balanced functor on pairs of vector spaces over the representations of a group,
with values in a category in which idempotents split, comes from a cocontinuous linear functor on
families of vector spaces. -/
theorem exists_functor [IsIdempotentComplete L]
    (hG : PrTensor.IsCocontinuousBilinear k G.functor) :
    ∃ (F : (Discrete A ⥤ ModuleCat.{u} k) ⥤ L) (hF : PrTensor.IsCocontinuousLinear k F),
      Nonempty ((pairing k A).postcomp F hF.isRightExactLinear ≅ G) := by
  obtain ⟨F, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (total G) (projector G)
    (projector_projector G)
  refine ⟨F, isCocontinuousLinear_of_retract i r hir (isCocontinuousLinear_total hG), ⟨?_⟩⟩
  refine TensorCat.BalancedFunctor.isoMk (NatIso.ofComponents (fun V => NatIso.ofComponents
    (fun W => valueIso hir hri V W) fun {W W'} g => ?_) fun {V V'} f => ?_) fun V M W => ?_
  · exact valueIso_right hir hri V g
  · ext W
    exact valueIso_left hir hri f W
  · exact valueIso_balancing hir hri hG V M W

end

end ComplementaryLemmas.GradedCoinvariants
