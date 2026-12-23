/-
The pseudofunctor sending an object to the module category of 1-morphisms into it.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Action
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# The pseudofunctor of 1-morphisms out of a fixed object

For an object `a` of a finite semisimple 2-category, composing afterwards with 1-morphisms and
2-morphisms makes `b ↦ HomCat a b` a pseudofunctor to `Mod (EndCat a)`.

* `CategoryTheory.Bicategory.homModulePseudofunctor`: the pseudofunctor.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

open MonoidalCategory.MonoidalRightAction Functor.LaxRightLinear

variable {B : Type u} [Bicategory.{w', v} B] {a b c d : B}

/-- Composing afterwards with a 1-morphism. -/
@[simps, implicit_reducible]
def HomCat.postcomp (f : b ⟶ c) : HomCat a b ⥤ HomCat a c where
  obj X := ⟨X.hom ≫ f⟩
  map θ := θ ▷ f
  map_id X := id_whiskerRight X.hom f
  map_comp θ θ' := comp_whiskerRight θ θ' f

theorem HomCat.postcomp_associativity {m : a ⟶ b} (c₁ c₂ : a ⟶ a) (f : b ⟶ c) :
    (α_ (c₂ ≫ c₁) m f).inv ≫ (α_ c₂ c₁ m).hom ▷ f =
      (α_ c₂ c₁ (m ≫ f)).hom ≫ c₂ ◁ (α_ c₁ m f).inv ≫ (α_ c₂ (c₁ ≫ m) f).inv := by
  bicategory

theorem HomCat.postcomp_associativity' {m : a ⟶ b} (c₁ c₂ : a ⟶ a) (f : b ⟶ c) :
    (α_ (c₂ ≫ c₁) m f).hom ≫ (α_ c₂ c₁ (m ≫ f)).hom =
      (α_ c₂ c₁ m).hom ▷ f ≫ (α_ c₂ (c₁ ≫ m) f).hom ≫ c₂ ◁ (α_ c₁ m f).hom := by
  bicategory

theorem HomCat.postcomp_comp_aux {m : a ⟶ b} (x : a ⟶ a) (f : b ⟶ c) (g : c ⟶ d) :
    x ◁ (α_ m f g).inv ≫ (α_ x (m ≫ f) g).inv ≫ (α_ x m f).inv ▷ g =
      (α_ x m (f ≫ g)).inv ≫ (α_ (x ≫ m) f g).inv := by
  bicategory

/-- Composing afterwards commutes with composing first. -/
instance HomCat.postcompRightLinear (f : b ⟶ c) :
    (HomCat.postcomp (a := a) f).RightLinear (EndCat a) where
  μᵣ X c := (α_ c.hom X.hom f).inv
  δᵣ X c := (α_ c.hom X.hom f).hom
  μᵣ_naturality_right X _ _ θ := (associator_inv_naturality_left θ X.hom f)
  μᵣ_naturality_left θ c := (associator_inv_naturality_middle c.hom θ f)
  μᵣ_associativity X c₁ c₂ := HomCat.postcomp_associativity c₁.hom c₂.hom f
  μᵣ_unitality X := by
    change (λ_ (X.hom ≫ f)).hom = (α_ (𝟙 a) X.hom f).inv ≫ (λ_ X.hom).hom ▷ f
    simp
  δᵣ_naturality_right X _ _ θ := associator_naturality_left θ X.hom f
  δᵣ_naturality_left θ c := associator_naturality_middle c.hom θ f
  δᵣ_associativity X c₁ c₂ := HomCat.postcomp_associativity' c₁.hom c₂.hom f
  δᵣ_unitality_inv X := by
    change (λ_ (X.hom ≫ f)).inv = (λ_ X.hom).inv ▷ f ≫ (α_ (𝟙 a) X.hom f).hom
    simp
  μᵣ_comp_δᵣ X c := (α_ c.hom X.hom f).inv_hom_id
  δᵣ_comp_μᵣ X c := (α_ c.hom X.hom f).hom_inv_id

variable [∀ a b : B, Preadditive (a ⟶ b)] (k : Type w) [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]
  (h : ∀ b : B, Linear.IsFiniteSemisimple k (a ⟶ b))

/-- Composing afterwards as a module functor. -/
@[reducible]
def homModuleMap (f : b ⟶ c) : homModule a b k (h b) ⟶ homModule a c k (h c) where
  functor := HomCat.postcomp f
  isRightExactLinear := by
    have ha : (HomCat.postcomp (a := a) f).Additive :=
      ⟨fun {X Y θ θ'} => LocallyLinear.add_whiskerRight k θ θ' f⟩
    have := HomCat.isFiniteAbelian (h b)
    have := HomCat.isFiniteAbelian (h c)
    have := HomCat.isSemisimple (h b)
    exact ⟨ha, ⟨fun θ r => LocallyLinear.smul_whiskerRight r θ f⟩,
      TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩

/-- A 2-morphism as a module transformation. -/
def homModuleMap₂ {f g : b ⟶ c} (θ : f ⟶ g) : homModuleMap k h f ⟶ homModuleMap k h g :=
  ⟨{ app := fun X => X.hom ◁ θ
     naturality := fun _ _ η => (whisker_exchange η θ).symm },
    fun X c => by
      change c.hom ◁ (X.hom ◁ θ) ≫ (α_ c.hom X.hom g).inv =
        (α_ c.hom X.hom f).inv ≫ (c.hom ≫ X.hom) ◁ θ
      simp⟩

/-- The constraint at an identity 1-morphism. -/
def homModuleMapId (b : B) : homModuleMap k h (𝟙 b) ≅ 𝟙 (homModule a b k (h b)) :=
  RightModuleFunctor.isoMk
    (NatIso.ofComponents (fun X => HomCat.isoMk (ρ_ X.hom))
      fun θ => rightUnitor_naturality θ)
    fun X c => by
      change c.hom ◁ (ρ_ X.hom).hom ≫ 𝟙 _ = (α_ c.hom X.hom (𝟙 b)).inv ≫ (ρ_ _).hom
      simp

/-- The constraint at a composite of 1-morphisms. -/
def homModuleMapComp (f : b ⟶ c) (g : c ⟶ d) :
    homModuleMap k h (f ≫ g) ≅ homModuleMap k h f ≫ homModuleMap k h g :=
  RightModuleFunctor.isoMk
    (NatIso.ofComponents (fun X => HomCat.isoMk (α_ X.hom f g).symm)
      fun θ => associator_inv_naturality_left θ f g)
    fun _ c => HomCat.postcomp_comp_aux c.hom f g

/-- `b ↦ HomCat a b` as a pseudofunctor to `Mod (EndCat a)`. -/
def homModulePseudofunctor : B ⥤ᵖ SemisimpleModuleCat.{w', max v w'} k (EndCat a) where
  obj b := homModule a b k (h b)
  map f := homModuleMap k h f
  map₂ θ := homModuleMap₂ k h θ
  map₂_id f := Subtype.ext <| NatTrans.ext <| funext fun X => whiskerLeft_id X.hom f
  map₂_comp θ θ' := Subtype.ext <| NatTrans.ext <| funext fun X => whiskerLeft_comp X.hom θ θ'
  mapId b := homModuleMapId k h b
  mapComp f g := homModuleMapComp k h f g
  map₂_whisker_left f g g' θ := Subtype.ext <| NatTrans.ext <| funext fun X => by
    change X.hom ◁ (f ◁ θ) = (α_ X.hom f g).inv ≫ (X.hom ≫ f) ◁ θ ≫ (α_ X.hom f g').hom
    simp
  map₂_whisker_right {_ _ _ f g} θ h' := Subtype.ext <| NatTrans.ext <| funext fun X => by
    change X.hom ◁ (θ ▷ h') = (α_ X.hom f h').inv ≫ (X.hom ◁ θ) ▷ h' ≫ (α_ X.hom g h').hom
    simp
  map₂_associator f g h' := Subtype.ext <| NatTrans.ext <| funext fun X => by
    change X.hom ◁ (α_ f g h').hom = (α_ X.hom (f ≫ g) h').inv ≫ (α_ X.hom f g).inv ▷ h' ≫
      𝟙 _ ≫ (α_ (X.hom ≫ f) g h').hom ≫ (α_ X.hom f (g ≫ h')).hom
    simp
  map₂_left_unitor f := Subtype.ext <| NatTrans.ext <| funext fun X => by
    change X.hom ◁ (λ_ f).hom = (α_ X.hom (𝟙 _) f).inv ≫ (ρ_ X.hom).hom ▷ f ≫ 𝟙 _
    simp
  map₂_right_unitor f := Subtype.ext <| NatTrans.ext <| funext fun X => by
    change X.hom ◁ (ρ_ f).hom = (α_ X.hom f (𝟙 _)).inv ≫ (ρ_ (X.hom ≫ f)).hom ≫ 𝟙 _
    simp

end CategoryTheory.Bicategory
