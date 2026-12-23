import Canon.CategoryTheory.Bicategory.PseudofunctorCore
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# A natural transformation followed by a pseudofunctor

A natural transformation `τ : F ⟶ F'` of functors into a category `D` gives, for every
category-valued pseudofunctor `Φ` on `D`, a transformation of the two composites with `Φ`: the
value of `Φ` at the components of `τ`, with the isomorphisms of the naturality squares.

## Main results

* `CategoryTheory.Pseudofunctor.natTransComp`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

universe v v' u u' w w'

namespace CategoryTheory.Pseudofunctor

section Square

variable {B : Type u} [Bicategory.{w, v} B] [Strict B] (Φ : B ⥤ᵖ Cat.{v', u'})

/-- The isomorphism on one object of a commutative square with the given diagonal. -/
def squareApp {x₁ x₂ y₁ y₂ : B} {t : x₁ ⟶ y₁} {l : x₁ ⟶ x₂} {r : y₁ ⟶ y₂} {b : x₂ ⟶ y₂}
    {q : x₁ ⟶ y₂} (h : t ≫ r = q) (h' : l ≫ b = q) :
    Φ.map t ≫ Φ.map r ≅ Φ.map l ≫ Φ.map b :=
  (Φ.mapComp' t r q h).symm ≪≫ Φ.mapComp' l b q h'

/-- The isomorphism of an identity square. -/
lemma squareApp_id {x y : B} {t : x ⟶ x} {b : y ⟶ y} {τ q : x ⟶ y} (ht : t = 𝟙 x) (hb : b = 𝟙 y)
    (h : t ≫ τ = q) (h' : τ ≫ b = q) (M : Φ.obj x) :
    (squareApp Φ h h').hom.toNatTrans.app M ≫
      (Φ.map₂ (eqToHom hb)).toNatTrans.app ((Φ.map τ).toFunctor.obj M) ≫
        (Φ.mapId y).hom.toNatTrans.app ((Φ.map τ).toFunctor.obj M) =
      (Φ.map τ).toFunctor.map
        ((Φ.map₂ (eqToHom ht)).toNatTrans.app M ≫ (Φ.mapId x).hom.toNatTrans.app M) := by
  subst ht hb
  obtain rfl : q = τ := by rw [← h, Category.id_comp]
  simp [squareApp, mapComp'_id_comp, mapComp'_comp_id]

/-- The isomorphisms of squares compose. -/
lemma squareApp_comp {x₀ x₁ x₂ y₀ y₁ y₂ : B} {f : x₀ ⟶ x₁} {g : x₁ ⟶ x₂} {fg : x₀ ⟶ x₂}
    {f' : y₀ ⟶ y₁} {g' : y₁ ⟶ y₂} {fg' : y₀ ⟶ y₂} {τ₀ : x₀ ⟶ y₀} {τ₁ : x₁ ⟶ y₁}
    {τ₂ : x₂ ⟶ y₂} {q : x₀ ⟶ y₂} {qf : x₀ ⟶ y₁} {qg : x₁ ⟶ y₂}
    (hfg : f ≫ g = fg) (hfg' : f' ≫ g' = fg') (h₁ : fg ≫ τ₂ = q) (h₁' : τ₀ ≫ fg' = q)
    (h₂ : f ≫ τ₁ = qf) (h₂' : τ₀ ≫ f' = qf) (h₃ : g ≫ τ₂ = qg) (h₃' : τ₁ ≫ g' = qg)
    (M : Φ.obj x₀) :
    (squareApp Φ h₁ h₁').hom.toNatTrans.app M ≫
      (Φ.mapComp' f' g' fg' hfg').hom.toNatTrans.app ((Φ.map τ₀).toFunctor.obj M) =
      (Φ.map τ₂).toFunctor.map ((Φ.mapComp' f g fg hfg).hom.toNatTrans.app M) ≫
        (squareApp Φ h₃ h₃').hom.toNatTrans.app ((Φ.map f).toFunctor.obj M) ≫
          (Φ.map g').toFunctor.map ((squareApp Φ h₂ h₂').hom.toNatTrans.app M) := by
  have hq : f ≫ qg = q := by rw [← h₃, ← Category.assoc, hfg, h₁]
  have hA := Φ.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app τ₀ f' g' qf fg' q h₂' hfg'
    h₁' M
  have hB := Φ.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app f τ₁ g' qf qg q h₂ h₃' hq M
  have hC := Φ.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app f g τ₂ fg qg q hfg h₃ hq M
  rw [← cancel_epi ((Φ.mapComp' fg τ₂ q h₁).hom.toNatTrans.app M)]
  simp [squareApp]
  rw [hA, ← reassoc_of% hC]
  simp
  rw [reassoc_of% hB]
  simp [← Functor.map_comp]

end Square

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{w'} D] {F F' : C ⥤ D}

/-- A natural transformation followed by a pseudofunctor. -/
def natTransComp (τ : F ⟶ F') (Φ : LocallyDiscrete D ⥤ᵖ Cat.{v', u'}) :
    StrongTrans (F.toPseudofunctor.comp Φ) (F'.toPseudofunctor.comp Φ) where
  app c := Φ.map (τ.app c.as).toLoc
  naturality {c d} f := squareApp Φ (q := (F.map f.as ≫ τ.app d.as).toLoc)
    (by rfl) (by rw [τ.naturality]; rfl)
  naturality_naturality {c d f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  naturality_id c := by
    apply Cat.Hom₂.ext
    ext M
    have h := squareApp_id Φ (t := (F.map (𝟙 c.as)).toLoc) (b := (F'.map (𝟙 c.as)).toLoc)
      (τ := (τ.app c.as).toLoc) (q := (F.map (𝟙 c.as) ≫ τ.app c.as).toLoc)
      (by rw [F.map_id]; rfl) (by rw [F'.map_id]; rfl) (by rfl) (by rw [τ.naturality]; rfl) M
    exact h.trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  naturality_comp {a b c} f g := by
    apply Cat.Hom₂.ext
    ext M
    have h := squareApp_comp Φ (f := (F.map f.as).toLoc) (g := (F.map g.as).toLoc)
      (fg := (F.map (f.as ≫ g.as)).toLoc) (f' := (F'.map f.as).toLoc) (g' := (F'.map g.as).toLoc)
      (fg' := (F'.map (f.as ≫ g.as)).toLoc) (τ₀ := (τ.app a.as).toLoc) (τ₁ := (τ.app b.as).toLoc)
      (τ₂ := (τ.app c.as).toLoc) (q := (F.map (f.as ≫ g.as) ≫ τ.app c.as).toLoc)
      (qf := (F.map f.as ≫ τ.app b.as).toLoc) (qg := (F.map g.as ≫ τ.app c.as).toLoc)
      (by rw [F.map_comp]; rfl) (by rw [F'.map_comp]; rfl) (by rfl) (by rw [τ.naturality]; rfl)
      (by rfl) (by rw [τ.naturality]; rfl) (by rfl) (by rw [τ.naturality]; rfl) M
    exact h.trans (congrArg (_ ≫ ·) ((Category.id_comp _).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))).symm)

end CategoryTheory.Pseudofunctor
