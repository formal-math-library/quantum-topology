/-
Objects whose values are pairs and the bifunctors of their morphisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementCompare
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Products.Basic

/-!
# Paired objects

An object is paired when two morphisms out of it identify its value with the product of the values
of their targets. Every morphism out of it then gives a functor of two variables, and every pair of
morphisms of elements to the two targets over one morphism into it a morphism of elements into it.

* `DiskFunctor.Pairing`: the data; `Pairing.pt`, `proj₁`, `proj₂`, `isPairing`.
* `Pairing.along`, `Pairing.toAlong`: the functor of two variables of a morphism and its element.
* `Pairing.pathCompare_toAlong`: a comparison of pairs followed by a morphism.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements


variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P)

/-- Composites of morphisms with invertible fibres have invertible fibres, whatever the shape of
the elements. -/
instance Elements.isIso_comp_fibre {U U' U'' : F.Elements} (f : U ⟶ U') (g : U' ⟶ U'')
    [IsIso (Hom.fibre f)] [IsIso (Hom.fibre g)] :
    @IsIso (no_index (F.obj U''.base)) _ (no_index ((F.app (Hom.base (f ≫ g))).obj U.fibre))
      (no_index U''.fibre)
      (Hom.fibre (f ≫ g)) :=
  isIso_fibre_comp' f g

instance Elements.isIso_id_fibre (U : F.Elements) :
    @IsIso (no_index (F.obj U.base)) _ (no_index ((F.app (Hom.base (𝟙 U))).obj U.fibre))
      (no_index U.fibre)
      (Hom.fibre (𝟙 U)) :=
  inferInstanceAs (IsIso ((F.mapId U.base).hom.app U.fibre))

/-- An object whose value is that of pairs, by two morphisms out of it. -/
structure Pairing (X Y Z : {D : C // P D}) where
  /-- The first morphism. -/
  fst : Z.1 ⟶ X.1
  /-- The second morphism. -/
  snd : Z.1 ⟶ Y.1
  base_ext : ∀ {U : C} (f g : U ⟶ Z.1), f ≫ fst = g ≫ fst → f ≫ snd = g ≫ snd → f = g
  isEquivalence : ((F.app fst).prod' (F.app snd)).IsEquivalence

namespace Pairing

variable {F} {X Y Z V : {D : C // P D}} (π : F.Pairing X Y Z)

instance instIsEquivalence : ((F.app π.fst).prod' (F.app π.snd)).IsEquivalence :=
  π.isEquivalence

/-- The object of a pair. -/
def value : F.obj X × F.obj Y ⥤ F.obj Z :=
  ((F.app π.fst).prod' (F.app π.snd)).inv

/-- The two parts of the object of a pair. -/
def valueIso : π.value ⋙ (F.app π.fst).prod' (F.app π.snd) ≅ 𝟭 _ :=
  ((F.app π.fst).prod' (F.app π.snd)).asEquivalence.counitIso

/-- The element of a pair. -/
abbrev pt (x : F.obj X) (y : F.obj Y) : F.Elements :=
  ⟨Z, π.value.obj (x, y)⟩

variable (x : F.obj X) (y : F.obj Y)

/-- The first part of a pair. -/
def proj₁ : π.pt x y ⟶ ⟨X, x⟩ :=
  ⟨π.fst, (π.valueIso.hom.app (x, y)).1⟩

/-- The second part of a pair. -/
def proj₂ : π.pt x y ⟶ ⟨Y, y⟩ :=
  ⟨π.snd, (π.valueIso.hom.app (x, y)).2⟩

instance isIso_proj₁ : IsIso (Hom.fibre (π.proj₁ x y)) :=
  Functor.map_isIso (CategoryTheory.Prod.fst _ _) (π.valueIso.hom.app (x, y))

instance isIso_proj₂ : IsIso (Hom.fibre (π.proj₂ x y)) :=
  Functor.map_isIso (CategoryTheory.Prod.snd _ _) (π.valueIso.hom.app (x, y))

/-- A pair is given by its two parts. -/
theorem isPairing : IsPairing (π.proj₁ x y) (π.proj₂ x y) where
  base_ext := π.base_ext
  isIso₁ := π.isIso_proj₁ x y
  isIso₂ := π.isIso_proj₂ x y
  exists_map a b :=
    ⟨((F.app π.fst).prod' (F.app π.snd)).preimage (a, b),
      congrArg Prod.fst (((F.app π.fst).prod' (F.app π.snd)).map_preimage (a, b)),
      congrArg Prod.snd (((F.app π.fst).prod' (F.app π.snd)).map_preimage (a, b))⟩
  map_ext _ _ h₁ h₂ := ((F.app π.fst).prod' (F.app π.snd)).map_injective (Prod.ext h₁ h₂)

variable {x y} {x' : F.obj X} {y' : F.obj Y}

/-- A map of pairs as a morphism of elements. -/
abbrev liftMap (f : x ⟶ x') (g : y ⟶ y') : π.pt x y ⟶ π.pt x' y' :=
  Elements.lift (π.value.map (show (x, y) ⟶ (x', y') from (f, g)))

@[reassoc]
theorem liftMap_proj₁ (f : x ⟶ x') (g : y ⟶ y') :
    π.liftMap f g ≫ π.proj₁ x' y' = π.proj₁ x y ≫ lift f := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _)
    (congrArg Prod.fst (π.valueIso.hom.naturality (show (x, y) ⟶ (x', y') from (f, g))))

@[reassoc]
theorem liftMap_proj₂ (f : x ⟶ x') (g : y ⟶ y') :
    π.liftMap f g ≫ π.proj₂ x' y' = π.proj₂ x y ≫ lift g := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _)
    (congrArg Prod.snd (π.valueIso.hom.naturality (show (x, y) ⟶ (x', y') from (f, g))))

section ToPair

variable (x y) {W : F.Elements} (c₁ : W ⟶ ⟨X, x⟩) (c₂ : W ⟶ ⟨Y, y⟩) (f : W.base.1 ⟶ Z.1)
  (h₁ : f ≫ π.fst = Hom.base (Y := ⟨X, x⟩) c₁) (h₂ : f ≫ π.snd = Hom.base (Y := ⟨Y, y⟩) c₂)

include h₁ h₂ in
theorem exists_fibre : ∃ a : (F.app f).obj W.fibre ⟶ π.value.obj (x, y),
    CategoryStruct.comp (obj := F.Elements) (X := W) (Y := π.pt x y) (Z := ⟨X, x⟩) (Hom.mk f a)
        (π.proj₁ x y) = c₁ ∧
      CategoryStruct.comp (obj := F.Elements) (X := W) (Y := π.pt x y) (Z := ⟨Y, y⟩) (Hom.mk f a)
        (π.proj₂ x y) = c₂ := by
  obtain ⟨g, rfl, h, h'⟩ := (π.isPairing x y).exists_pair f c₁ c₂ h₁ h₂
  exact ⟨Hom.fibre g, h, h'⟩

/-- The morphism over a given one into a pair with given parts. -/
def toPair : W ⟶ π.pt x y :=
  ⟨f, (π.exists_fibre x y c₁ c₂ f h₁ h₂).choose⟩

@[reassoc (attr := simp)]
theorem toPair_proj₁ : π.toPair x y c₁ c₂ f h₁ h₂ ≫ π.proj₁ x y = c₁ :=
  (π.exists_fibre x y c₁ c₂ f h₁ h₂).choose_spec.1

@[reassoc (attr := simp)]
theorem toPair_proj₂ : π.toPair x y c₁ c₂ f h₁ h₂ ≫ π.proj₂ x y = c₂ :=
  (π.exists_fibre x y c₁ c₂ f h₁ h₂).choose_spec.2

instance isIso_toPair [IsIso (Hom.fibre (Y := ⟨X, x⟩) c₁)]
    [IsIso (Hom.fibre (Y := ⟨Y, y⟩) c₂)] :
    @IsIso _ _ (no_index ((F.app (Hom.base (π.toPair x y c₁ c₂ f h₁ h₂))).obj W.fibre))
      (no_index (π.pt x y).fibre)
      (Hom.fibre (π.toPair x y c₁ c₂ f h₁ h₂)) := by
  have : IsIso (Hom.fibre (π.toPair x y c₁ c₂ f h₁ h₂ ≫ π.proj₁ x y)) := by
    rw [toPair_proj₁]; infer_instance
  have : IsIso (Hom.fibre (π.toPair x y c₁ c₂ f h₁ h₂ ≫ π.proj₂ x y)) := by
    rw [toPair_proj₂]; infer_instance
  exact (π.isPairing x y).isIso_of_coordinates _

end ToPair

/-- The functor of two variables of a morphism out of a paired object. -/
def along (h : Z.1 ⟶ V.1) : F.obj X ⥤ F.obj Y ⥤ F.obj V :=
  Functor.curry.obj (π.value ⋙ F.app h)

variable (x y) in
/-- The element of a pair carried by a morphism. -/
def toAlong (h : Z.1 ⟶ V.1) : π.pt x y ⟶ ⟨V, ((π.along h).obj x).obj y⟩ :=
  ⟨h, 𝟙 _⟩

instance isIso_toAlong (h : Z.1 ⟶ V.1) : IsIso (Hom.fibre (π.toAlong x y h)) :=
  inferInstanceAs (IsIso (𝟙 ((F.app h).obj (π.value.obj (x, y)))))

/-- A map of pairs, carried. -/
@[reassoc]
theorem liftMap_toAlong (h : Z.1 ⟶ V.1) (f : x ⟶ x') (g : y ⟶ y') :
    π.liftMap f g ≫ π.toAlong x' y' h =
      π.toAlong x y h ≫
        lift (show ((π.along h).obj x).obj y ⟶ ((π.along h).obj x').obj y' from
          (F.app h).map (π.value.map (show (x, y) ⟶ (x', y') from (f, g)))) :=
  (lift_comp _ _).trans ((congrArg
    (Hom.mk (X := π.pt x y) (Y := ⟨V, ((π.along h).obj x').obj y'⟩) h)
    ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
      (comp_lift (π.toAlong x y h) _).symm)

/-- A map of pairs is the one of the two variables in turn. -/
theorem map_value_eq (h : Z.1 ⟶ V.1) (f : x ⟶ x') (g : y ⟶ y') :
    (F.app h).map (π.value.map (show (x, y) ⟶ (x', y') from (f, g))) =
      ((π.along h).map f).app y ≫ ((π.along h).obj x').map g := by
  change _ = (F.app h).map (π.value.map (show (x, y) ⟶ (x', y) from (f, 𝟙 y))) ≫
    (F.app h).map (π.value.map (show (x', y) ⟶ (x', y') from (𝟙 x', g)))
  rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, Category.comp_id]
  simp

/-- The second variable alone. -/
@[reassoc]
theorem liftMap_id_toAlong (h : Z.1 ⟶ V.1) (g : y ⟶ y') :
    π.liftMap (𝟙 x) g ≫ π.toAlong x y' h = π.toAlong x y h ≫ lift (((π.along h).obj x).map g) :=
  π.liftMap_toAlong h (𝟙 x) g

variable {W : F.Elements} {n : W ⟶ π.pt x y} {n' : W ⟶ π.pt x' y'}

/-- A comparison of pairs followed by a morphism is the map of the two comparisons. -/
theorem pathCompare_toAlong [IsIso (Hom.fibre n)] [IsIso (Hom.fibre n')]
    (Γ : Path (Hom.base n) (Hom.base (Y := π.pt x' y') n')) (h : Z.1 ⟶ V.1)
    (δ : Path (Hom.base (n ≫ π.toAlong x y h))
      (Hom.base (Y := ⟨V, ((π.along h).obj x').obj y'⟩) (n' ≫ π.toAlong x' y' h)))
    (ht : ∀ t, δ t = Γ t ≫ h) {f : x ⟶ x'} {g : y ⟶ y'}
    (h₁ : move n Γ ≫ π.proj₁ x y ≫ lift f = n' ≫ π.proj₁ x' y')
    (h₂ : move n Γ ≫ π.proj₂ x y ≫ lift g = n' ≫ π.proj₂ x' y') :
    (pathCompare (n ≫ π.toAlong x y h) (n' ≫ π.toAlong x' y' h) δ).hom =
      ((π.along h).map f).app y ≫ ((π.along h).obj x').map g := by
  rw [← map_value_eq]
  refine pathCompare_eq δ ?_
  rw [show move (n ≫ π.toAlong x y h) δ = move n Γ ≫ π.toAlong x y h from
    (move_ext rfl δ (pathPostcomp hC Γ _ rfl rfl)
      (fun t => (ht t).trans (pathPostcomp_apply hC _ _ _ _ t).symm)).trans
        (move_comp n _ Γ).symm, Category.assoc, ← liftMap_toAlong, ← Category.assoc]
  refine congrArg (· ≫ π.toAlong x' y' h) ((π.isPairing x' y').hom_ext ?_ ?_)
  · rw [Category.assoc, liftMap_proj₁]
    exact h₁
  · rw [Category.assoc, liftMap_proj₂]
    exact h₂

end Pairing

end FactorizationHomology.Bridge.DiskFunctor

end
