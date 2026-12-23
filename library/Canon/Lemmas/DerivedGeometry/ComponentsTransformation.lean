import Canon.DerivedGeometry.AnimatedModule
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ComponentsPresheaf
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts

/-!
# Transformations of functors to spaces on components

A transformation of functors to spaces on the opposite of a small category gives a natural map
of their presheaves of connected components, compatibly with composition of classes and with
restriction.

## Main definitions and results

* `DerivedGeometry.componentsPresheafHom`: the natural map of components of a transformation.
* `DerivedGeometry.componentsPresheafHom_comp`: composites.
* `DerivedGeometry.componentsPresheafHom_precomp`: restrictions.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

open MapEdge (component cls)

variable {C D : Type} [Category.{u} C] [Category.{u} D]

section components

variable {f g j : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}}
  (h : opIndex C ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g)

/-- The map of components of a transformation at an object. -/
def componentsHomAt (a : Cᵒᵖ) : (componentsPresheaf f).obj a ⟶ (componentsPresheaf g).obj a :=
  nerve.homEquiv
    ((component h h₀ h₁ (nerveEquiv.symm ((AsSmall.up (C := Cᵒᵖ)).obj a))).map componentsMap)

/-- The natural map of components of a transformation of functors to spaces. -/
def componentsPresheafHom : componentsPresheaf f ⟶ componentsPresheaf g where
  app := componentsHomAt h h₀ h₁
  naturality a b φ := by
    have h₀' : ι₀ ≫ h ≫ componentsMap = f ≫ componentsMap := by rw [← Category.assoc, h₀]
    have h₁' : ι₁ ≫ h ≫ componentsMap = g ≫ componentsMap := by rw [← Category.assoc, h₁]
    have key := homEquiv_map_comp_componentEdge (h ≫ componentsMap) h₀' h₁'
      (nerve.edgeMk ((AsSmall.up (C := Cᵒᵖ)).map φ))
    have e : ∀ x, componentEdge (h ≫ componentsMap) h₀' h₁' x =
        (component h h₀ h₁ x).map componentsMap := fun x =>
      SSet.Edge.ext (component_eq_app_σ (h ≫ componentsMap) x).symm
    exact ((congrArg (fun z => _ ≫ nerve.homEquiv z) (e _).symm).trans key).trans
      (congrArg (fun z => nerve.homEquiv z ≫ _) (e _))

/-- Composable classes of transformations have composable maps of components. -/
theorem componentsPresheafHom_comp {a b c : opIndex C ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = j}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = j}
    (e : have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
      cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) (x : Cᵒᵖ) :
    (componentsPresheafHom a a₀ a₁).app x ≫ (componentsPresheafHom b b₀ b₁).app x =
      (componentsPresheafHom c c₀ c₁).app x := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 e
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := c₀) (c₁ := c₁) h₂ h₀ h₁ (nerveEquiv.symm ((AsSmall.up (C := Cᵒᵖ)).obj x))
  exact nerve.homEquiv_comp (s.map componentsMap)

end components

/-- The components of a restriction are the restriction of the components. -/
theorem componentsPresheaf_comp (F : C ⥤ D) (p : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    componentsPresheaf (opIndexMap F ≫ p) = F.op ⋙ componentsPresheaf p :=
  (congrArg FunctorNerve.functorOfMap (Category.assoc _ _ _)).trans
    (FunctorNerve.functorOfMap_comp F.op (p ≫ componentsMap))

/-- The map of components of a restricted transformation is that at the image. -/
theorem componentsPresheafHom_precomp {f g : opIndex D ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {f' g' : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (h : opIndex D ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) (F : C ⥤ D) (h'₀ : ι₀ ≫ opIndexMap F ▷ Δ[1] ≫ h = f')
    (h'₁ : ι₁ ≫ opIndexMap F ▷ Δ[1] ≫ h = g') (a : C) :
    (componentsPresheafHom _ h'₀ h'₁).app (op a) ≍
      (componentsPresheafHom h h₀ h₁).app (op (F.obj a)) := by
  refine FunctorNerve.heq_homEquiv _ _ (congrArg (componentsMap.app _) ?_)
  refine (MapEdge.component_precomp_edge h h₀ h₁ (opIndexMap F) h'₀ h'₁ _).trans ?_
  exact congrArg (fun x => (component h h₀ h₁ x).edge) (opIndexMap_opVertex F a)

end DerivedGeometry

end
