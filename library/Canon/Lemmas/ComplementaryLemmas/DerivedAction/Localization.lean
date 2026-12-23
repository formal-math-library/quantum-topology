/-
The action of a monoidal category on a localization.
-/
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Actions on localizations

Let a monoidal category `C` act on a category `E`, let `L` be a localization functor from `E` to
`D`, and let each functor `c ⊙ₗ -` induce a functor `F c` on `D`.  Then `C` acts on `D` by the
functors `F c`.

## Main definitions

* `ComplementaryLemmas.LocalizedAction.localizedAction`: the action on the localization.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction Localization

namespace ComplementaryLemmas.LocalizedAction

variable {C E D : Type*} [Category* C] [MonoidalCategory C] [Category* E] [MonoidalLeftAction C E]
  [Category* D] (L : E ⥤ D) (W : MorphismProperty E) [L.IsLocalization W] (F : C → D ⥤ D)
  [∀ c, Lifting L W ((curriedAction C E).obj c ⋙ L) (F c)]

/-- The values of the induced functors on objects that come from `E`. -/
def objIso (c : C) (K : E) : (F c).obj (L.obj K) ≅ L.obj (c ⊙ₗ K) :=
  (Lifting.iso L W ((curriedAction C E).obj c ⋙ L) (F c)).app K

/-- The composite of two induced functors is induced. -/
instance liftingComp (c c' : C) :
    Lifting L W ((curriedAction C E).obj c' ⋙ (curriedAction C E).obj c ⋙ L) (F c' ⋙ F c) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Lifting.iso L W ((curriedAction C E).obj c' ⋙ L) (F c')) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Lifting.iso L W ((curriedAction C E).obj c ⋙ L) (F c))⟩

/-- A morphism of `C` acts on the localization. -/
def homLeft {c c' : C} (f : c ⟶ c') : F c ⟶ F c' :=
  liftNatTrans L W ((curriedAction C E).obj c ⋙ L) ((curriedAction C E).obj c' ⋙ L) _ _
    (Functor.whiskerRight ((curriedAction C E).map f) L)

/-- The associativity of the action on the localization. -/
def assocIso (c c' : C) : F (c ⊗ c') ≅ F c' ⋙ F c :=
  liftNatIso L W ((curriedAction C E).obj (c ⊗ c') ⋙ L)
    ((curriedAction C E).obj c' ⋙ (curriedAction C E).obj c ⋙ L) _ _
    (NatIso.ofComponents (fun K => L.mapIso (αₗ c c' K)) fun {K K'} g => by
      change L.map ((c ⊗ c') ⊴ₗ g) ≫ L.map (αₗ c c' K').hom =
        L.map (αₗ c c' K).hom ≫ L.map (c ⊴ₗ c' ⊴ₗ g)
      simp [← Functor.map_comp])

/-- The unit acts on the localization as the identity. -/
def unitIso : F (𝟙_ C) ≅ 𝟭 D :=
  liftNatIso L W ((curriedAction C E).obj (𝟙_ C) ⋙ L) L _ _
    (NatIso.ofComponents (fun K => L.mapIso (λₗ K)) fun {K K'} g => by
      change L.map ((𝟙_ C) ⊴ₗ g) ≫ L.map (λₗ K').hom = L.map (λₗ K).hom ≫ L.map g
      simp [← Functor.map_comp])

omit [L.IsLocalization W] in
@[reassoc]
theorem objIso_inv_map (c : C) {K K' : E} (g : K ⟶ K') :
    (objIso L W F c K).inv ≫ (F c).map (L.map g) = L.map (c ⊴ₗ g) ≫ (objIso L W F c K').inv :=
  ((Lifting.iso L W ((curriedAction C E).obj c ⋙ L) (F c)).inv.naturality g).symm

theorem homLeft_app {c c' : C} (f : c ⟶ c') (K : E) : (homLeft L W F f).app (L.obj K) =
    (objIso L W F c K).hom ≫ L.map (f ⊵ₗ K) ≫ (objIso L W F c' K).inv :=
  liftNatTrans_app _ _ _ _ _ _ _ _

theorem assocIso_hom_app (c c' : C) (K : E) : (assocIso L W F c c').hom.app (L.obj K) =
    (objIso L W F (c ⊗ c') K).hom ≫ L.map (αₗ c c' K).hom ≫ (objIso L W F c (c' ⊙ₗ K)).inv ≫
      (F c).map (objIso L W F c' K).inv := by
  have e : (Lifting.iso L W ((curriedAction C E).obj c' ⋙ (curriedAction C E).obj c ⋙ L)
      (F c' ⋙ F c)).inv.app K =
      (objIso L W F c (c' ⊙ₗ K)).inv ≫ (F c).map (objIso L W F c' K).inv := by
    simp only [Lifting.iso]
    simp [objIso]
    rfl
  exact (liftNatTrans_app _ _ _ _ _ _ _ _).trans (by rw [e]; rfl)

theorem unitIso_hom_app (K : E) : (unitIso L W F).hom.app (L.obj K) =
    (objIso L W F (𝟙_ C) K).hom ≫ L.map (λₗ K).hom := by
  refine (liftNatTrans_app _ _ _ _ _ _ _ _).trans ?_
  simp [objIso]
  rfl

theorem homLeft_app_obj {c c' : C} (f : c ⟶ c') (b : C) (K : E) :
    (homLeft L W F f).app ((F b).obj (L.obj K)) = (F c).map (objIso L W F b K).hom ≫
      (homLeft L W F f).app (L.obj (b ⊙ₗ K)) ≫ (F c').map (objIso L W F b K).inv := by
  rw [NatTrans.naturality_assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
    Category.comp_id]

theorem assocIso_hom_app_obj (c c' b : C) (K : E) :
    (assocIso L W F c c').hom.app ((F b).obj (L.obj K)) =
      (F (c ⊗ c')).map (objIso L W F b K).hom ≫ (assocIso L W F c c').hom.app (L.obj (b ⊙ₗ K)) ≫
        (F c).map ((F c').map (objIso L W F b K).inv) := by
  rw [NatTrans.naturality_assoc, ← Functor.comp_map (F c'), ← Functor.map_comp,
    Iso.hom_inv_id, Functor.map_id, Category.comp_id]

theorem unitIso_hom_app_obj (b : C) (K : E) :
    (unitIso L W F).hom.app ((F b).obj (L.obj K)) = (F (𝟙_ C)).map (objIso L W F b K).hom ≫
      (unitIso L W F).hom.app (L.obj (b ⊙ₗ K)) ≫ (objIso L W F b K).inv := by
  rw [NatTrans.naturality_assoc, Functor.id_map, Iso.hom_inv_id, Category.comp_id]

@[simp]
theorem homLeft_id (c : C) : homLeft L W F (𝟙 c) = 𝟙 (F c) :=
  natTrans_ext L W fun K => by simp [homLeft_app]

@[simp]
theorem homLeft_comp {c c' c'' : C} (f : c ⟶ c') (g : c' ⟶ c'') :
    homLeft L W F (f ≫ g) = homLeft L W F f ≫ homLeft L W F g :=
  natTrans_ext L W fun K => by simp [homLeft_app]

/-- The associativity is natural in the objects of `C`. -/
theorem homLeft_tensor {c₁ c₂ c₃ c₄ : C} (f : c₁ ⟶ c₂) (g : c₃ ⟶ c₄) :
    homLeft L W F (f ⊗ₘ g) ≫ (assocIso L W F c₂ c₄).hom =
      (assocIso L W F c₁ c₃).hom ≫ (homLeft L W F g ◫ homLeft L W F f) :=
  natTrans_ext L W fun K => by
    have h := congrArg L.map (actionAssocIso_hom_naturality f g (𝟙 K))
    simp only [actionHom_id, actionHom_def f, Functor.map_comp] at h
    simp [homLeft_app, assocIso_hom_app, homLeft_app_obj, objIso_inv_map_assoc, reassoc_of% h]

theorem homLeft_associator (c₁ c₂ c₃ : C) :
    homLeft L W F (α_ c₁ c₂ c₃).hom ≫ (assocIso L W F c₁ (c₂ ⊗ c₃)).hom ≫
        Functor.whiskerRight (assocIso L W F c₂ c₃).hom (F c₁) =
      (assocIso L W F (c₁ ⊗ c₂) c₃).hom ≫
        Functor.whiskerLeft (F c₃) (assocIso L W F c₁ c₂).hom :=
  natTrans_ext L W fun K => by
    have h := congrArg L.map (associator_actionHom c₁ c₂ c₃ K)
    simp only [Functor.map_comp] at h
    simp [homLeft_app, assocIso_hom_app, assocIso_hom_app_obj, objIso_inv_map_assoc,
      reassoc_of% h]

theorem homLeft_leftUnitor (c : C) : homLeft L W F (λ_ c).hom =
    (assocIso L W F (𝟙_ C) c).hom ≫ Functor.whiskerLeft (F c) (unitIso L W F).hom :=
  natTrans_ext L W fun K => by
    simp [homLeft_app, assocIso_hom_app, unitIso_hom_app_obj, unitIso_hom_app]

theorem homLeft_rightUnitor (c : C) : homLeft L W F (ρ_ c).hom =
    (assocIso L W F c (𝟙_ C)).hom ≫ Functor.whiskerRight (unitIso L W F).hom (F c) :=
  natTrans_ext L W fun K => by
    simp [homLeft_app, assocIso_hom_app, unitIso_hom_app, objIso_inv_map]

/-- **The action on a localization.**  If `C` acts on `E` and each `c ⊙ₗ -` induces a functor `F c`
on the localization `D` of `E`, then `C` acts on `D` by these functors. -/
@[instance_reducible]
def localizedAction : MonoidalLeftAction C D where
  actionObj c X := (F c).obj X
  actionHomLeft f X := (homLeft L W F f).app X
  actionHomRight c _ _ g := (F c).map g
  actionAssocIso c c' X := (assocIso L W F c c').app X
  actionUnitIso X := (unitIso L W F).app X
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := Functor.map_id _ _
  id_actionHomLeft c X := by rw [homLeft_id, NatTrans.id_app]
  actionHom_comp f₁ f₂ g₁ g₂ := by simp
  actionAssocIso_hom_naturality f g h := by
    have e := NatTrans.congr_app (homLeft_tensor L W F f g)
    simp at e
    simp [reassoc_of% e]
  actionUnitIso_hom_naturality f := by
    simp
  whiskerLeft_actionHomLeft c _ _ f X := by
    have e := NatTrans.congr_app (homLeft_tensor L W F (𝟙 c) f) X
    simp at e
    simp [← reassoc_of% e]
  whiskerRight_actionHomLeft c f X := by
    have e := NatTrans.congr_app (homLeft_tensor L W F f (𝟙 c)) X
    simp at e
    simp [← reassoc_of% e]
  associator_actionHom c₁ c₂ c₃ X := NatTrans.congr_app (homLeft_associator L W F c₁ c₂ c₃) X
  leftUnitor_actionHom c X := NatTrans.congr_app (homLeft_leftUnitor L W F c) X
  rightUnitor_actionHom c X := NatTrans.congr_app (homLeft_rightUnitor L W F c) X

/-- The action of the objects of `C` on an object that comes from `E`. -/
def flipObjIso (K : E) :
    letI := localizedAction L W F
    (curriedAction C D).flip.obj (L.obj K) ≅ (curriedAction C E).flip.obj K ⋙ L :=
  letI := localizedAction L W F
  NatIso.ofComponents (fun c => objIso L W F c K) fun {c c'} f => by
    change (homLeft L W F f).app (L.obj K) ≫ (objIso L W F c' K).hom =
      (objIso L W F c K).hom ≫ L.map (f ⊵ₗ K)
    simp [homLeft_app]

end ComplementaryLemmas.LocalizedAction
