import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

/-!
# Sheaves on a diagram of topological spaces

A sheaf of modules on a diagram `X : D ⥤ TopCat` of topological spaces, for example on a simplicial
space, is a sheaf `F_d` on each of the spaces `X d`, with transition maps `F_{d'} → f_* F_d` for the
maps `f : d ⟶ d'` of the diagram. These are the sheaves on the site of all open subsets of all the
spaces. A sheaf is cartesian if the maps `f⁻¹ F_{d'} → F_d` are isomorphisms.

## Main definitions

* `ComplementaryLemmas.DiagramSheaf X k`: the abelian category of sheaves of `k`-modules on the diagram.
* `ComplementaryLemmas.DiagramSheaf.restrict X k d`: the exact restriction to the space `X d`.
* `ComplementaryLemmas.DiagramSheaf.IsCartesian`: the cartesian sheaves.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace ComplementaryLemmas

variable {D : Type u} [SmallCategory D] (X : D ⥤ TopCat.{u})

/-- An open subset of one of the spaces of a diagram of topological spaces. -/
structure DiagramOpen where
  /-- The index of the space. -/
  index : D
  /-- The open subset of that space. -/
  opens : Opens (X.obj index)

namespace DiagramOpen

variable {X}

/-- A map of the diagram that carries one open subset into another. -/
@[ext]
structure Hom (V W : DiagramOpen X) where
  /-- The map of indices. -/
  index : V.index ⟶ W.index
  mapsTo : V.opens ≤ (Opens.map (X.map index)).obj W.opens

/-- The category of the open subsets of the spaces of a diagram. -/
instance : SmallCategory (DiagramOpen X) where
  Hom := Hom
  id V := ⟨𝟙 _, fun x hx => by rw [X.map_id]; exact hx⟩
  comp f g := ⟨f.index ≫ g.index, fun x hx => by
    rw [X.map_comp]; exact g.mapsTo (f.mapsTo hx)⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

variable (X) in
/-- The open subsets of one space of the diagram. -/
def inclusion (d : D) : Opens (X.obj d) ⥤ DiagramOpen X where
  obj V := ⟨d, V⟩
  map f := ⟨𝟙 d, fun x hx => by rw [X.map_id]; exact leOfHom f hx⟩
  map_id _ := rfl
  map_comp _ _ := Hom.ext (Category.id_comp _).symm

variable (X) in
/-- The topology of the site of open subsets of a diagram of spaces: an open subset is covered by
smaller open subsets of the same space. -/
def grothendieckTopology : GrothendieckTopology (DiagramOpen X) where
  sieves V := {S | ∀ x ∈ V.opens, ∃ (W : Opens (X.obj V.index)) (h : W ≤ V.opens), x ∈ W ∧
    S ((inclusion X V.index).map (homOfLE h))}
  top_mem' V x hx := ⟨V.opens, le_rfl, hx, trivial⟩
  pullback_stable' V V' S f hS x hx := by
    obtain ⟨W, h, hxW, hW⟩ := hS _ (f.mapsTo hx)
    refine ⟨V'.opens ⊓ (Opens.map (X.map f.index)).obj W, inf_le_left, ⟨hx, hxW⟩, ?_⟩
    have h₁ := S.downward_closed hW (⟨f.index, inf_le_right⟩ :
      (⟨V'.index, V'.opens ⊓ (Opens.map (X.map f.index)).obj W⟩ : DiagramOpen X) ⟶ ⟨_, W⟩)
    refine cast (congrArg (fun g => S.arrows g) (Hom.ext ?_)) h₁
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  transitive' V S hS R hR x hx := by
    obtain ⟨W, h, hxW, hW⟩ := hS x hx
    obtain ⟨W', h', hxW', hW'⟩ := hR hW x hxW
    exact ⟨W', h'.trans h, hxW',
      cast (congrArg (fun g => R.arrows g) (Hom.ext (Category.id_comp _))) hW'⟩

instance (d : D) : (inclusion X d).IsCocontinuous (Opens.grothendieckTopology (X.obj d))
    (grothendieckTopology X) where
  cover_lift hS x hx := by
    obtain ⟨W, h, hxW, hW⟩ := hS x hx
    exact ⟨W, homOfLE h, hW, hxW⟩

instance (d : D) : (inclusion X d).IsContinuous (Opens.grothendieckTopology (X.obj d))
    (grothendieckTopology X) := by
  refine Functor.isContinuous_of_coverPreserving ⟨fun ℱ _ _ _ hx Y₁ Y₂ V f₁ f₂ _ _ hg₁ hg₂ h => ?_⟩
    ⟨fun hS x hx => ?_⟩
  · have h₀ : f₁.index = f₂.index :=
      (Category.comp_id _).symm.trans ((congrArg Hom.index h).trans (Category.comp_id _))
    let f : V ⟶ (inclusion X d).obj (Y₁ ⊓ Y₂) := ⟨f₁.index, fun y hy => ⟨f₁.mapsTo hy, by
      have hy₂ := f₂.mapsTo hy
      rw [← h₀] at hy₂
      exact hy₂⟩⟩
    have e₁ : f₁ = f ≫ (inclusion X d).map (homOfLE inf_le_left) :=
      Hom.ext (Category.comp_id _).symm
    have e₂ : f₂ = f ≫ (inclusion X d).map (homOfLE inf_le_right) :=
      Hom.ext (h₀.symm.trans (Category.comp_id _).symm)
    rw [e₁, e₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (ℱ.obj.map f.op)
      (hx (homOfLE inf_le_left) (homOfLE inf_le_right) hg₁ hg₂ (Subsingleton.elim _ _))
  · obtain ⟨W, h, hW, hxW⟩ := hS x hx
    exact ⟨W, leOfHom h, hxW, W, h, 𝟙 _, hW, (Category.id_comp _).symm⟩

end DiagramOpen

variable (k : Type u) [Ring k]

/-- The sheaves of `k`-modules on a diagram of topological spaces. -/
abbrev DiagramSheaf := Sheaf (DiagramOpen.grothendieckTopology X) (ModuleCat.{u} k)

namespace DiagramSheaf

/-- The restriction of a sheaf on a diagram of spaces to one of the spaces. -/
def restrict (d : D) : DiagramSheaf X k ⥤ TopCat.Sheaf (ModuleCat.{u} k) (X.obj d) :=
  (DiagramOpen.inclusion X d).sheafPushforwardContinuous _ _ _

instance (d : D) : PreservesFiniteColimits (restrict X k d) :=
  have : (restrict X k d).IsLeftAdjoint :=
    ((DiagramOpen.inclusion X d).sheafAdjunctionCocontinuous (ModuleCat.{u} k) _ _).isLeftAdjoint
  inferInstance

instance (d : D) : PreservesFiniteLimits (restrict X k d) :=
  have : (restrict X k d).IsRightAdjoint :=
    inferInstanceAs (Functor.IsRightAdjoint (Functor.sheafPushforwardContinuous _ _ _ _))
  inferInstance

instance (d : D) : (restrict X k d).Additive where
  map_add := rfl

variable {X k}

/-- The transition map `F_{d'} ⟶ f_* F_d` of a sheaf on a diagram of spaces. -/
def transition (F : DiagramSheaf X k) {d d' : D} (f : d ⟶ d') :
    (restrict X k d').obj F ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{u} k) (X.map f)).obj ((restrict X k d).obj F) where
  hom :=
    { app := fun V => F.obj.map (Quiver.Hom.op
        (⟨f, le_rfl⟩ : (⟨d, (Opens.map (X.map f)).obj V.unop⟩ : DiagramOpen X) ⟶ ⟨d', V.unop⟩))
      naturality := fun V W i => by
        refine (F.obj.map_comp _ _).symm.trans
          (Eq.trans (congrArg F.obj.map ?_) (F.obj.map_comp _ _))
        exact congrArg Quiver.Hom.op (DiagramOpen.Hom.ext
          ((Category.comp_id _).trans (Category.id_comp _).symm)) }

/-- A sheaf on a diagram of spaces is cartesian if the maps `f⁻¹ F_{d'} ⟶ F_d` are isomorphisms, for
all maps `f : d ⟶ d'` of the diagram. -/
def IsCartesian (F : DiagramSheaf X k) : Prop :=
  ∀ ⦃d d' : D⦄ (f : d ⟶ d'), IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction
    (ModuleCat.{u} k) (X.map f)).homEquiv _ _).symm (F.transition f))

end DiagramSheaf

end ComplementaryLemmas
