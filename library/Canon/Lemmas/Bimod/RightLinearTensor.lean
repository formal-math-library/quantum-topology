/-
Module functors between categories of left modules are tensor products with bimodules.
-/
import Canon.CategoryTheory.Monoidal.Module.RelativeTensor
import Canon.Lemmas.Bimod.Regular
import Canon.TensorCat.SeparableAlgebra

/-!
# Eilenberg–Watts for left modules over a separable algebra

Let `R` be a separable algebra of a monoidal category `A`, `S` an algebra and `F` a functor from
left `R`-modules to left `S`-modules that commutes with the right actions of `A`. Then `F R` is
an `S`-`R`-bimodule, and the composites `F R ⊗ X ⟶ F (R ⊗ X) ⟶ F X` exhibit `F` as
`F R ⊗_R -`: the action `R ⊗ X ⟶ X` is split by a map of left modules.

* `Bimod.ofRightLinear F`: the bimodule `F R`.
* `Bimod.tensorFunctorDataOfRightLinear F hR`: the projections exhibiting `F` as `F R ⊗_R -`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
  Functor.OplaxRightLinear
open scoped MonObj

namespace Bimod

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S : Mon A}

/-- An algebra as a left module over itself: `Mod.regular`, with a reducible underlying
object. -/
abbrev regularLeft (R : Mon A) : Mod A R.X :=
  letI : ModObj R.X R.X := ModObj.regular R.X
  ⟨R.X⟩

/-- The action of an algebra on a left module `X`, as a map from the free module `R ⊗ X`. -/
def actModHom (X : Mod A R.X) : regularLeft R ⊙ᵣ X.X ⟶ X :=
  Mod.Hom.mk' (ModObj.smul (M := R.X) (X := X.X)) (by
    change ((α_ R.X R.X X.X).inv ≫ μ[R.X] ▷ X.X) ≫ ModObj.smul (M := R.X) (X := X.X) =
      R.X ◁ ModObj.smul (M := R.X) (X := X.X) ≫ ModObj.smul (M := R.X) (X := X.X)
    rw [Category.assoc]
    exact (ModObj.mul_smul_self_flip X.X).symm)

@[simp]
theorem actModHom_hom (X : Mod A R.X) :
    (actModHom X).hom = ModObj.smul (M := R.X) (X := X.X) :=
  rfl

/-- The action commutes with maps of left modules. -/
theorem actModHom_naturality {X Y : Mod A R.X} (f : X ⟶ Y) :
    regularLeft R ⊴ᵣ f.hom ≫ actModHom Y = actModHom X ≫ f :=
  Mod.hom_ext _ _ f.isModHom.smul_hom.symm

/-- The action on `X ⊗ a` is that on `X`. -/
theorem actModHom_actionObj (X : Mod A R.X) (a : A) :
    (αᵣ (regularLeft R) X.X a).hom ≫ actModHom X ⊵ᵣ a = actModHom (X ⊙ᵣ a) :=
  Mod.hom_ext _ _ rfl

/-- The section of the action given by a separability element is a map of left modules. -/
def actModSection (s : R.X ⟶ R.X ⊗ R.X)
    (hl : R.X ◁ s ≫ (α_ R.X R.X R.X).inv ≫ μ[R.X] ▷ R.X = μ[R.X] ≫ s)
    (hr : s ▷ R.X ≫ (α_ R.X R.X R.X).hom ≫ R.X ◁ μ[R.X] = μ[R.X] ≫ s) (X : Mod A R.X) :
    X ⟶ regularLeft R ⊙ᵣ X.X :=
  Mod.Hom.mk' (TensorCat.Bimod.leftSection s (ModObj.smul (M := R.X) (X := X.X)))
    (TensorCat.Bimod.comp_leftSection_eq s hl hr _ (ModObj.mul_smul_self R.X X.X))

/-- The section of the action is a section. -/
theorem actModSection_comp (s : R.X ⟶ R.X ⊗ R.X) (h : s ≫ μ[R.X] = 𝟙 R.X)
    (hl : R.X ◁ s ≫ (α_ R.X R.X R.X).inv ≫ μ[R.X] ▷ R.X = μ[R.X] ≫ s)
    (hr : s ▷ R.X ≫ (α_ R.X R.X R.X).hom ≫ R.X ◁ μ[R.X] = μ[R.X] ≫ s) (X : Mod A R.X) :
    actModSection s hl hr X ≫ actModHom X = 𝟙 X :=
  Mod.hom_ext _ _ (TensorCat.Bimod.leftSection_comp s h _
    (ModObj.one_smul_self R.X X.X) (ModObj.mul_smul_self R.X X.X))

section Functor

variable (F : Mod A R.X ⥤ Mod A S.X) [F.LaxRightLinear A]

/-- The map `F R ⊗ X ⟶ F X` of left `S`-modules. -/
def actProj (X : Mod A R.X) : F.obj (regularLeft R) ⊙ᵣ X.X ⟶ F.obj X :=
  μᵣ F (regularLeft R) X.X ≫ F.map (actModHom X)

/-- The projection commutes with maps of left modules. -/
theorem actProj_naturality {X Y : Mod A R.X} (f : X ⟶ Y) :
    F.obj (regularLeft R) ⊴ᵣ f.hom ≫ actProj F Y = actProj F X ≫ F.map f := by
  rw [actProj, actProj, μᵣ_naturality_right_assoc, Category.assoc, ← F.map_comp,
    ← F.map_comp, actModHom_naturality]

/-- The projection commutes with the lineator. -/
theorem actProj_μᵣ (X : Mod A R.X) (a : A) :
    (αᵣ (F.obj (regularLeft R)) X.X a).hom ≫ actProj F X ⊵ᵣ a ≫ μᵣ F X a =
      actProj F (X ⊙ᵣ a) := by
  have h : (αᵣ (F.obj (regularLeft R)) X.X a).hom ≫ μᵣ F (regularLeft R) X.X ⊵ᵣ a ≫
      μᵣ F (regularLeft R ⊙ᵣ X.X) a =
        μᵣ F (regularLeft R) (X.X ⊗ a) ≫ F.map (αᵣ (regularLeft R) X.X a).hom :=
    (μᵣ_associativity F (regularLeft R) X.X a).symm
  rw [actProj, actProj, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    μᵣ_naturality_left, reassoc_of% h, ← F.map_comp, actModHom_actionObj]
  rfl

/-- The projection identifies the two actions of `R`. -/
theorem actProj_balanced (X : Mod A R.X) :
    (actProj F (regularLeft R)).hom ▷ X.X ≫ (actProj F X).hom =
      ((α_ (F.obj (regularLeft R)).X R.X X.X).hom ≫
        (F.obj (regularLeft R)).X ◁ ModObj.smul (M := R.X) (X := X.X)) ≫ (actProj F X).hom := by
  have h1 := congrArg Mod.Hom.hom (actProj_naturality F (actModHom X))
  have h2 := congrArg Mod.Hom.hom (actProj_μᵣ F (regularLeft R) X.X)
  change (F.obj (regularLeft R)).X ◁ ModObj.smul (M := R.X) (X := X.X) ≫ (actProj F X).hom =
    (actProj F (regularLeft R ⊙ᵣ X.X)).hom ≫ (F.map (actModHom X)).hom at h1
  change (α_ (F.obj (regularLeft R)).X R.X X.X).inv ≫
      (actProj F (regularLeft R)).hom ▷ X.X ≫ (μᵣ F (regularLeft R) X.X).hom =
    (actProj F (regularLeft R ⊙ᵣ X.X)).hom at h2
  rw [Category.assoc, h1, ← h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- The bimodule of a module functor: the image of the regular module, with `R` acting on the
right through the lineator. -/
def ofRightLinear : Bimod S R where
  X := (F.obj (regularLeft R)).X
  actLeft := ModObj.smul (M := S.X) (X := (F.obj (regularLeft R)).X)
  actRight := (actProj F (regularLeft R)).hom
  one_actLeft := ModObj.one_smul_self S.X _
  left_assoc := ModObj.mul_smul_self S.X _
  actRight_one := by
    have h1 : regularLeft R ⊴ᵣ η[R.X] ≫ actModHom (regularLeft R) =
        (ρᵣ (regularLeft R)).hom := Mod.hom_ext _ _ (MonObj.mul_one R.X)
    have h2 : F.obj (regularLeft R) ⊴ᵣ η[R.X] ≫ actProj F (regularLeft R) =
        (ρᵣ (F.obj (regularLeft R))).hom := by
      rw [μᵣ_unitality, ← h1, F.map_comp]
      exact μᵣ_naturality_right_assoc F (regularLeft R) η[R.X] _
    exact congrArg Mod.Hom.hom h2
  right_assoc := by
    have h := actProj_balanced F (regularLeft R)
    rw [Category.assoc] at h
    change (F.obj (regularLeft R)).X ◁ μ[R.X] ≫ (actProj F (regularLeft R)).hom =
      (α_ (F.obj (regularLeft R)).X R.X R.X).inv ≫
        (actProj F (regularLeft R)).hom ▷ R.X ≫ (actProj F (regularLeft R)).hom
    refine ((Iso.inv_comp_eq _).2 ?_).symm
    exact h
  middle_assoc := by
    have h : ((α_ S.X (F.obj (regularLeft R)).X R.X).inv ≫
        ModObj.smul (M := S.X) (X := (F.obj (regularLeft R)).X) ▷ R.X) ≫
          (actProj F (regularLeft R)).hom =
        S.X ◁ (actProj F (regularLeft R)).hom ≫
          ModObj.smul (M := S.X) (X := (F.obj (regularLeft R)).X) :=
      (actProj F (regularLeft R)).isModHom.smul_hom
    rw [Category.assoc] at h
    exact (Iso.inv_comp_eq _).1 h

end Functor

/-- A module functor from left modules over a separable algebra is the tensor product with its
bimodule. -/
noncomputable def tensorFunctorDataOfRightLinear (F : Mod A R.X ⥤ Mod A S.X) [F.RightLinear A]
    (hR : TensorCat.IsSeparableAlgebra R.X) : TensorFunctorData (ofRightLinear F) F where
  π X := (actProj F X).hom
  balanced X := actProj_balanced F X
  isColimit X := Cofork.IsColimit.mk _
    (fun c => (F.map (actModSection hR.choose hR.choose_spec.2.1 hR.choose_spec.2.2 X)).hom ≫
      (δᵣ F (regularLeft R) X.X).hom ≫ c.π)
    (fun c => by
      let σ := actModSection hR.choose hR.choose_spec.2.1 hR.choose_spec.2.2 X
      have h1 := congrArg Mod.Hom.hom (actProj_naturality F σ)
      have h2 := congrArg Mod.Hom.hom (actProj_μᵣ F (regularLeft R) X.X)
      have h3 := congrArg Mod.Hom.hom (Functor.RightLinear.μᵣ_comp_δᵣ F (regularLeft R) X.X)
      have h4 := congrArg Mod.Hom.hom
        (actModSection_comp hR.choose hR.choose_spec.1 hR.choose_spec.2.1 hR.choose_spec.2.2 X)
      have hc : (actProj F (regularLeft R)).hom ▷ X.X ≫ c.π =
          (α_ (F.obj (regularLeft R)).X R.X X.X).hom ≫
            (F.obj (regularLeft R)).X ◁ ModObj.smul (M := R.X) (X := X.X) ≫ c.π :=
        c.condition.trans (Category.assoc _ _ _)
      change (F.obj (regularLeft R)).X ◁ σ.hom ≫ (actProj F (regularLeft R ⊙ᵣ X.X)).hom =
        (actProj F X).hom ≫ (F.map σ).hom at h1
      change (α_ (F.obj (regularLeft R)).X R.X X.X).inv ≫
          (actProj F (regularLeft R)).hom ▷ X.X ≫ (μᵣ F (regularLeft R) X.X).hom =
        (actProj F (regularLeft R ⊙ᵣ X.X)).hom at h2
      change (μᵣ F (regularLeft R) X.X).hom ≫ (δᵣ F (regularLeft R) X.X).hom = 𝟙 _ at h3
      change σ.hom ≫ ModObj.smul (M := R.X) (X := X.X) = 𝟙 _ at h4
      change (actProj F X).hom ≫ (F.map σ).hom ≫ (δᵣ F (regularLeft R) X.X).hom ≫ c.π = c.π
      rw [← reassoc_of% h1, ← h2]
      simp only [Category.assoc]
      erw [reassoc_of% h3, hc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, h4, whiskerLeft_id,
        Category.id_comp])
    (fun c m hm => by
      let σ := actModSection hR.choose hR.choose_spec.2.1 hR.choose_spec.2.2 X
      have h : F.map σ ≫ δᵣ F (regularLeft R) X.X ≫ actProj F X = 𝟙 _ := by
        rw [actProj, Functor.RightLinear.δᵣ_comp_μᵣ_assoc, ← F.map_comp, actModSection_comp
          hR.choose hR.choose_spec.1 hR.choose_spec.2.1 hR.choose_spec.2.2 X, F.map_id]
      change (actProj F X).hom ≫ m = c.π at hm
      rw [← hm]
      have h' := congrArg Mod.Hom.hom h
      change (F.map σ).hom ≫ (δᵣ F (regularLeft R) X.X).hom ≫ (actProj F X).hom = 𝟙 _ at h'
      exact (Category.id_comp m).symm.trans ((congrArg (· ≫ m) h'.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
  π_smul X := by
    have h : ((α_ S.X (F.obj (regularLeft R)).X X.X).inv ≫
        ModObj.smul (M := S.X) (X := (F.obj (regularLeft R)).X) ▷ X.X) ≫
          (actProj F X).hom =
        S.X ◁ (actProj F X).hom ≫ ModObj.smul (M := S.X) (X := (F.obj X).X) :=
      (actProj F X).isModHom.smul_hom
    rw [Category.assoc] at h
    exact h.symm
  naturality f := congrArg Mod.Hom.hom (actProj_naturality F f)
  π_μᵣ X a := congrArg Mod.Hom.hom (actProj_μᵣ F X a)

end Bimod
