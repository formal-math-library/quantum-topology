import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The maps between two objects in a family of categories

Functors from a category to the members of a strict family of linear categories turn the maps
between two objects into a functor to modules.

## Main definition

* `CategoryTheory.homFunctor`, with `CategoryTheory.homFunctorIso` for isomorphic objects.
-/

universe v

namespace CategoryTheory

section

variable {k : Type*} [CommRing k] {C D D' D'' : Type*} [Category* C] [Category* D] [Category* D']
  [Category* D''] [Preadditive D] [Preadditive D'] [Preadditive D''] [Linear k D] [Linear k D']
  [Linear k D''] {F : C ⥤ D} {F' : C ⥤ D'} {F'' : C ⥤ D''} {G : D ⥤ D'} [G.Additive] [G.Linear k]
  {G' : D' ⥤ D''} [G'.Additive] [G'.Linear k] {G'' : D ⥤ D''} [G''.Additive] [G''.Linear k]
  {N J : C}

variable (k) in
/-- The image of a map between values of a functor `F` under a linear functor, as a map between
values of the composite. -/
def mapOfComp (h : F ⋙ G = F') (N J : C) : (F.obj N ⟶ F.obj J) →ₗ[k] (F'.obj N ⟶ F'.obj J) where
  toFun f := eqToHom (Functor.congr_obj h N).symm ≫ G.map f ≫ eqToHom (Functor.congr_obj h J)
  map_add' f g := by simp
  map_smul' c f := by simp

/-- The image of a value of `F` is one of the composite. -/
theorem mapOfComp_map (h : F ⋙ G = F') (f : N ⟶ J) : mapOfComp k h N J (F.map f) = F'.map f := by
  subst h
  simp [mapOfComp]

/-- The identity functor keeps maps. -/
theorem mapOfComp_id {T : D ⥤ D} [T.Additive] [T.Linear k] (h : F ⋙ T = F) (hT : T = 𝟭 D)
    (f : F.obj N ⟶ F.obj J) : mapOfComp k h N J f = f := by
  subst hT
  simp [mapOfComp]

/-- Images under composites. -/
theorem mapOfComp_mapOfComp (h : F ⋙ G = F') (h' : F' ⋙ G' = F'') (hG : G ⋙ G' = G'')
    (h'' : F ⋙ G'' = F'') (f : F.obj N ⟶ F.obj J) :
    mapOfComp k h' N J (mapOfComp k h N J f) = mapOfComp k h'' N J f := by
  subst h hG h'
  simp [mapOfComp]

/-- Images of composites with maps between the objects. -/
theorem mapOfComp_comp (h : F ⋙ G = F') {N' J' : C} (e : N' ⟶ N) (f : F.obj N ⟶ F.obj J)
    (e' : J ⟶ J') : mapOfComp k h N' J' ((F.map e ≫ f) ≫ F.map e') =
      (F'.map e ≫ mapOfComp k h N J f) ≫ F'.map e' := by
  subst h
  simp [mapOfComp]

end

variable {k : Type*} [CommRing k] {C I : Type*} [Category* C] [Category* I] {D : I → Type*}
  [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] {R : ∀ i, C ⥤ D i}
  {T : ∀ {i j : I}, (i ⟶ j) → (D i ⥤ D j)} [∀ {i j : I} (f : i ⟶ j), (T f).Additive]
  [∀ {i j : I} (f : i ⟶ j), (T f).Linear k]

variable (k) in
/-- **The maps between the values of two objects** under functors `R i` to linear categories with
linear functors between them, as a functor to modules. -/
def homFunctor (hR : ∀ {i j : I} (f : i ⟶ j), R i ⋙ T f = R j) (h₁ : ∀ i, T (𝟙 i) = 𝟭 (D i))
    (h₂ : ∀ {i j l : I} (f : i ⟶ j) (g : j ⟶ l), T f ⋙ T g = T (f ≫ g)) (N J : C) :
    I ⥤ ModuleCat.{v} k where
  obj i := ModuleCat.of k ((R i).obj N ⟶ (R i).obj J)
  map f := ModuleCat.ofHom (mapOfComp k (hR f) N J)
  map_id i := ModuleCat.hom_ext (LinearMap.ext fun f => mapOfComp_id (hR _) (h₁ i) f)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun a =>
    (mapOfComp_mapOfComp (hR f) (hR g) (h₂ f g) (hR (f ≫ g)) a).symm)

/-- Isomorphic objects have isomorphic functors of maps. -/
def homFunctorIso (hR : ∀ {i j : I} (f : i ⟶ j), R i ⋙ T f = R j) (h₁ : ∀ i, T (𝟙 i) = 𝟭 (D i))
    (h₂ : ∀ {i j l : I} (f : i ⟶ j) (g : j ⟶ l), T f ⋙ T g = T (f ≫ g)) {N N' J J' : C}
    (e : N ≅ N') (e' : J ≅ J') : homFunctor k hR h₁ h₂ N J ≅ homFunctor k hR h₁ h₂ N' J' :=
  NatIso.ofComponents
    (fun i => (Linear.homCongr k ((R i).mapIso e) ((R i).mapIso e')).toModuleIso) fun f =>
      ModuleCat.hom_ext (LinearMap.ext fun a => (mapOfComp_comp (hR f) e.inv a e'.hom).symm)

end CategoryTheory
