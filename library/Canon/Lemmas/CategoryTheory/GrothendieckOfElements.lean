import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Elements

/-!
# Functors into a category of elements classified by one object

An object `c` of a pseudofunctor `G` at `d₀` gives, from the category of points of any functor `P`
with a natural family of morphisms out of `d₀`, a functor to the category of elements of the
restriction of `G`: a point goes to the image of `c` under its morphism.

## Main definitions

* `CategoryTheory.Pseudofunctor.Grothendieck.ofElements`.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (F : C ⥤ D) (G : LocallyDiscrete D ⥤ᵖ Cat.{w, w + 1}) {d₀ : D} (c : G.obj ⟨d₀⟩)
  {P : C ⥤ Type w} (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
  (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q)

/-- The map between the images of `c` at the points `p` and `q` over `φ : p ⟶ q`: the coherence
of `G` at the composite `ξ p ≫ F.map φ = ξ q`. -/
def ofElementsFiber {p q : P.Elements} (φ : p ⟶ q) :
    (G.map (F.map φ.1).toLoc).toFunctor.obj ((G.map (ξ p).toLoc).toFunctor.obj c) ⟶
      (G.map (ξ q).toLoc).toFunctor.obj c :=
  (G.mapComp' (ξ p).toLoc (F.map φ.1).toLoc (ξ q).toLoc
    (by rw [← Quiver.Hom.comp_toLoc, hξ φ])).inv.toNatTrans.app c

/-- The comparison at an identity, as a coherence of `G`. -/
theorem ofElementsFiber_id_aux {a b : LocallyDiscrete D} (t : a ⟶ b) (i : b ⟶ b) (hi : i = 𝟙 b)
    (x : G.obj a) :
    (G.mapComp' t i t (by rw [hi, Category.comp_id])).inv.toNatTrans.app x =
      (G.map₂Iso (eqToIso hi) ≪≫ G.mapId b).hom.toNatTrans.app ((G.map t).toFunctor.obj x) := by
  subst hi
  rw [G.mapComp'_comp_id_inv_app]
  have h : G.map₂Iso (eqToIso (Eq.refl (𝟙 b))) ≪≫ G.mapId b = G.mapId b := by
    ext1
    simp only [eqToIso_refl, Iso.trans_hom]
    exact (congrArg (· ≫ _) (G.map₂_id _)).trans (Category.id_comp _)
  rw [h]

/-- The comparison at a composite, as a coherence of `G`. -/
theorem ofElementsFiber_comp_aux {a b b' b'' : LocallyDiscrete D} (t : a ⟶ b) (f : b ⟶ b')
    (g : b' ⟶ b'') (fg : b ⟶ b'') (t' : a ⟶ b') (t'' : a ⟶ b'') (hfg : fg = f ≫ g)
    (h' : t ≫ f = t') (h'' : t' ≫ g = t'') (x : G.obj a) :
    (G.mapComp' t fg t'' (by rw [hfg, ← Category.assoc, h', h''])).inv.toNatTrans.app x =
      (G.map₂Iso (eqToIso hfg) ≪≫ G.mapComp f g).hom.toNatTrans.app ((G.map t).toFunctor.obj x) ≫
        (G.map g).toFunctor.map ((G.mapComp' t f t' h').inv.toNatTrans.app x) ≫
          (G.mapComp' t' g t'' h'').inv.toNatTrans.app x := by
  have := G.mapComp'₀₁₃_inv_app t f g t' fg t'' h' hfg.symm
    (by rw [hfg, ← Category.assoc, h', h'']) x
  rw [this]
  simp [Pseudofunctor.mapComp']

/-- The functor from the points of `P` to the category of elements of `G` over `C` classified by
an object `c` of `G` at `d₀` and a natural family of morphisms `ξ` out of `d₀`: it sends a point
`p` to the image of `c` under `ξ p`. -/
def ofElements : P.Elements ⥤ Grothendieck (F.toPseudofunctor.comp G) where
  obj p := ⟨p.1, (G.map (ξ p).toLoc).toFunctor.obj c⟩
  map φ := ⟨φ.1, ofElementsFiber F G c ξ hξ φ⟩
  map_id p := by
    refine Hom.ext _ _ rfl ?_
    exact (Category.id_comp _).trans (ofElementsFiber_id_aux G (ξ p).toLoc _
      (congrArg Quiver.Hom.toLoc (F.map_id p.1)) c)
  map_comp {p q r} φ ψ := by
    refine Hom.ext _ _ rfl ?_
    exact (Category.id_comp _).trans (ofElementsFiber_comp_aux G (ξ p).toLoc (F.map φ.1).toLoc
      (F.map ψ.1).toLoc _ (ξ q).toLoc (ξ r).toLoc
      (congrArg Quiver.Hom.toLoc (F.map_comp φ.1 ψ.1))
      (congrArg Quiver.Hom.toLoc (hξ φ)) (congrArg Quiver.Hom.toLoc (hξ ψ)) c)

end CategoryTheory.Pseudofunctor.Grothendieck
