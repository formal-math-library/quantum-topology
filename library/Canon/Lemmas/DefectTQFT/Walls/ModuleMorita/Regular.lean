/-
The bimodule of a module functor between categories of right modules.
-/
import Canon.DefectTQFT.RightModulePseudofunctor
import Canon.Lemmas.TensorCat.RightModule.Separable

/-!
# The bimodule of a module functor

A module functor `G` from right `A`-modules to right `B`-modules sends the regular module to an
`A`–`B`-bimodule, and the action of a module gives a morphism `N ⊗ G A ⟶ G N`.

* `DefectTQFT.Walls.ModuleMorita.actHom N`: the action `N ⊙ₗ A ⟶ N`.
* `DefectTQFT.Walls.ModuleMorita.ewProj G N`: the morphism `N ⊗ G A ⟶ G N`.
* `DefectTQFT.Walls.ModuleMorita.ofModuleFunctor G`: the bimodule.
* `DefectTQFT.Walls.ModuleMorita.ofTransformation τ`: the map of bimodules of a transformation.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
  Functor.LaxLeftLinear Functor.OplaxLeftLinear
open TensorCat (RightMod IsSeparableAlgebra)

namespace DefectTQFT.Walls.ModuleMorita

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {A B : AlgebraBicat C}

/-- An algebra as a right module over itself. -/
abbrev regular (A : AlgebraBicat C) : RightMod A.toMon.X :=
  TensorCat.RightMod.regular A.toMon.X

/-- The action of an algebra on a module, as a map from the free module. -/
def actHom (N : RightMod A.toMon.X) : N.X ⊙ₗ regular A ⟶ N :=
  ⟨N.act, by
    change ((α_ N.X A.toMon.X A.toMon.X).hom ≫ N.X ◁ μ[A.toMon.X]) ≫ N.act =
      N.act ▷ A.toMon.X ≫ N.act
    rw [Category.assoc, N.act_mul, Iso.hom_inv_id_assoc]⟩

/-- The action commutes with maps of modules. -/
theorem actHom_naturality {N N' : RightMod A.toMon.X} (f : N ⟶ N') :
    f.1 ⊵ₗ regular A ≫ actHom N' = actHom N ≫ f :=
  RightMod.hom_ext f.2.symm

/-- The action on `c ⊙ₗ N` is that on `N`. -/
theorem actHom_actionObj (c : C) (N : RightMod A.toMon.X) :
    (αₗ c N.X (regular A)).hom ≫ c ⊴ₗ actHom N = actHom (c ⊙ₗ N) :=
  RightMod.hom_ext rfl

/-- The unit of the algebra followed by its action on the regular module is the unitor. -/
theorem one_actHom_regular (A : AlgebraBicat C) :
    η[A.toMon.X] ⊵ₗ regular A ≫ actHom (regular A) = (λₗ (regular A)).hom :=
  RightMod.hom_ext (MonObj.one_mul A.toMon.X)

/-- A map of modules out of a free module is the action after its restriction to the
generator. -/
theorem eq_whiskerRight_actHom {X : C} {N : RightMod A.toMon.X} (p : X ⊙ₗ regular A ⟶ N) :
    p = ((ρ_ X).inv ≫ X ◁ η[A.toMon.X] ≫ p.1) ⊵ₗ regular A ≫ actHom N := by
  refine RightMod.hom_ext ?_
  change p.1 = ((ρ_ X).inv ≫ X ◁ η[A.toMon.X] ≫ p.1) ▷ A.toMon.X ≫ N.act
  have h : ((α_ X A.toMon.X A.toMon.X).hom ≫ X ◁ μ[A.toMon.X]) ≫ p.1 =
      p.1 ▷ A.toMon.X ≫ N.act := p.2
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, ← h, Category.assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonObj.one_mul]
  simp

/-- Over a separable algebra the action of every module has a section by a map of modules. -/
theorem exists_section_actHom (hA : IsSeparableAlgebra A.toMon.X) (N : RightMod A.toMon.X) :
    ∃ σ : N ⟶ N.X ⊙ₗ regular A, σ ≫ actHom N = 𝟙 N := by
  obtain ⟨i, p, h⟩ := TensorCat.RightMod.exists_retract_free hA N
  let i' : N ⟶ N.X ⊙ₗ regular A := i
  let p' : N.X ⊙ₗ regular A ⟶ N := p
  refine ⟨i' ≫ ((ρ_ N.X).inv ≫ N.X ◁ η[A.toMon.X] ≫ p'.1) ⊵ₗ regular A, ?_⟩
  rw [Category.assoc, ← eq_whiskerRight_actHom]
  exact h

section Functor

variable (G : RightMod A.toMon.X ⥤ RightMod B.toMon.X) [G.LeftLinear C]

/-- The morphism `N ⊗ G A ⟶ G N` of a module functor. -/
def ewProj (N : RightMod A.toMon.X) : N.X ⊙ₗ G.obj (regular A) ⟶ G.obj N :=
  μₗ G N.X (regular A) ≫ G.map (actHom N)

/-- It commutes with maps of modules. -/
theorem ewProj_naturality {N N' : RightMod A.toMon.X} (f : N ⟶ N') :
    f.1 ⊵ₗ G.obj (regular A) ≫ ewProj G N' = ewProj G N ≫ G.map f := by
  rw [ewProj, ewProj, μₗ_naturality_left_assoc, Category.assoc, ← G.map_comp, ← G.map_comp,
    actHom_naturality]

/-- It commutes with the structure morphisms. -/
theorem ewProj_μₗ (c : C) (N : RightMod A.toMon.X) :
    (αₗ c N.X (G.obj (regular A))).hom ≫ c ⊴ₗ ewProj G N ≫ μₗ G c N = ewProj G (c ⊙ₗ N) := by
  have h : μₗ G (c ⊗ N.X) (regular A) ≫ G.map (αₗ c N.X (regular A)).hom =
      (αₗ c N.X (G.obj (regular A))).hom ≫ c ⊴ₗ μₗ G N.X (regular A) ≫
        μₗ G c (N.X ⊙ₗ regular A) := μₗ_associativity G c N.X (regular A)
  rw [ewProj, ewProj, actionHomRight_comp, Category.assoc, μₗ_naturality_right,
    ← reassoc_of% h, ← G.map_comp, actHom_actionObj]
  rfl

/-- It commutes with the inverse structure morphisms. -/
theorem ewProj_δₗ (c : C) (N : RightMod A.toMon.X) :
    ewProj G (c ⊙ₗ N) ≫ δₗ G c N =
      (αₗ c N.X (G.obj (regular A))).hom ≫ c ⊴ₗ ewProj G N := by
  rw [← ewProj_μₗ, Category.assoc, Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ,
    Category.comp_id]

/-- It identifies the two actions of the algebra. -/
theorem ewProj_balanced (N : RightMod A.toMon.X) :
    N.act ▷ (G.obj (regular A)).X ≫ (ewProj G N).1 =
      ((α_ N.X A.toMon.X (G.obj (regular A)).X).hom ≫ N.X ◁ (ewProj G (regular A)).1) ≫
        (ewProj G N).1 := by
  have h1 : (actHom N).1 ⊵ₗ G.obj (regular A) ≫ ewProj G N =
      ewProj G (N.X ⊙ₗ regular A) ≫ G.map (actHom N) := ewProj_naturality G (actHom N)
  rw [← ewProj_μₗ, Category.assoc, Category.assoc] at h1
  have h2 := congrArg Subtype.val h1
  simp only [RightMod.comp_val] at h2
  rw [Category.assoc]
  exact h2

/-- The image of the regular module is a bimodule. -/
def ofModuleFunctor : Bimod A.toMon B.toMon where
  X := (G.obj (regular A)).X
  actLeft := (ewProj G (regular A)).1
  actRight := (G.obj (regular A)).act
  one_actLeft := by
    have h : η[A.toMon.X] ⊵ₗ G.obj (regular A) ≫ ewProj G (regular A) =
        (λₗ (G.obj (regular A))).hom := by
      rw [ewProj, μₗ_naturality_left_assoc, ← G.map_comp, one_actHom_regular, μₗ_unitality]
    exact congrArg Subtype.val h
  left_assoc := (ewProj_balanced G (regular A)).trans (Category.assoc _ _ _)
  actRight_one := (G.obj (regular A)).act_one
  right_assoc := (G.obj (regular A)).act_mul
  middle_assoc := by
    have h : ((α_ A.toMon.X (G.obj (regular A)).X B.toMon.X).hom ≫
        A.toMon.X ◁ (G.obj (regular A)).act) ≫ (ewProj G (regular A)).1 =
          (ewProj G (regular A)).1 ▷ B.toMon.X ≫ (G.obj (regular A)).act :=
      (ewProj G (regular A)).2
    rw [Category.assoc] at h
    exact h.symm

variable {G} {G' : RightMod A.toMon.X ⥤ RightMod B.toMon.X} [G'.LeftLinear C]

/-- A module transformation commutes with the morphisms `N ⊗ G A ⟶ G N`. -/
theorem ewProj_app (τ : G ⟶ G') (hτ : τ.IsLeftModuleTransformation C)
    (N : RightMod A.toMon.X) :
    N.X ⊴ₗ τ.app (regular A) ≫ ewProj G' N = ewProj G N ≫ τ.app N := by
  have h : N.X ⊴ₗ τ.app (regular A) ≫ μₗ G' N.X (regular A) =
      μₗ G N.X (regular A) ≫ τ.app (N.X ⊙ₗ regular A) := by
    rw [← cancel_mono (δₗ G' N.X (regular A)), Category.assoc, Category.assoc,
      Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id, ← hτ,
      Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  rw [ewProj, ewProj, reassoc_of% h, Category.assoc, τ.naturality]

/-- The component of a module transformation at the regular module is a map of bimodules. -/
def ofTransformation (τ : G ⟶ G') (hτ : τ.IsLeftModuleTransformation C) :
    ofModuleFunctor G ⟶ ofModuleFunctor G' where
  hom := (τ.app (regular A)).1
  left_act_hom := (congrArg Subtype.val (ewProj_app τ hτ (regular A))).symm
  right_act_hom := (τ.app (regular A)).2

end Functor

end DefectTQFT.Walls.ModuleMorita
