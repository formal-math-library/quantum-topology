import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Actions on reflective subcategories and actions of products without a unit

An action of a monoidal category on a category descends to a reflective subcategory if the
reflection inverts enough maps. The convolution product of sheaves on the Ran space has no unit; for
such products we define actions and restrict actions of monoidal categories along monoidal functors.

## Main definitions

* `AlgebraicGeometry.reflectedAction`: the action `c · n = L(c · R n)` on a reflective subcategory;
* `AlgebraicGeometry.NonUnitalTensor C`: an associative product on `C` without a unit, with its
  actions `NonUnitalTensor.Action` and monoidal functors `NonUnitalTensor.Monoidal`.
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

noncomputable section

namespace AlgebraicGeometry

/-- Let `C` act on `M`, and let `R : N ⥤ M` be fully faithful with left adjoint `L`. If `L`
takes the maps `c · m → c · R(L m)` to isomorphisms, then `C` acts on `N` by `c · n = L(c · R n)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.5, unnumbered.
Catalogue: rt-con-induced-action-pointwise-monoidal-category-d-local-lax-ran-u. -/
@[instance_reducible]
def reflectedAction {C M N : Type*} [Category C] [Category M] [Category N] [MonoidalCategory C]
    (act : MonoidalLeftAction C M) {L : M ⥤ N} {R : N ⥤ M} (adj : L ⊣ R) [IsIso adj.counit]
    (h : ∀ (c : C) (m : M), IsIso (L.map (c ⊴ₗ adj.unit.app m))) : MonoidalLeftAction C N :=
  have nat {c₁ c₂ c₃ c₄ : C} {n₁ n₂ : N} (f : c₁ ⟶ c₂) (g : c₃ ⟶ c₄) (k : n₁ ⟶ n₂) :
      L.map ((f ⊗ₘ g) ⊙ₗₘ R.map k) ≫ L.map (αₗ c₂ c₄ (R.obj n₂)).hom ≫
          L.map (c₂ ⊴ₗ adj.unit.app (c₄ ⊙ₗ R.obj n₂)) =
        L.map (αₗ c₁ c₃ (R.obj n₁)).hom ≫ L.map (c₁ ⊴ₗ adj.unit.app (c₃ ⊙ₗ R.obj n₁)) ≫
          L.map (f ⊙ₗₘ R.map (L.map (g ⊙ₗₘ R.map k))) := by
    have e := adj.unit_naturality (g ⊙ₗₘ R.map k)
    simp only [← L.map_comp]
    rw [MonoidalLeftAction.actionAssocIso_hom_naturality_assoc, ← MonoidalLeftAction.id_actionHom,
      ← MonoidalLeftAction.id_actionHom, ← MonoidalLeftAction.actionHom_comp,
      ← MonoidalLeftAction.actionHom_comp, Category.comp_id, Category.id_comp, e]
  { actionObj c n := L.obj (c ⊙ₗ R.obj n)
    actionHomLeft f n := L.map (f ⊵ₗ R.obj n)
    actionHomRight c _ _ g := L.map (c ⊴ₗ R.map g)
    actionHom f g := L.map (f ⊙ₗₘ R.map g)
    actionAssocIso c c' n := L.mapIso (αₗ c c' (R.obj n)) ≪≫
      @asIso _ _ _ _ (L.map (c ⊴ₗ adj.unit.app (c' ⊙ₗ R.obj n))) (h _ _)
    actionUnitIso n := L.mapIso (λₗ (R.obj n)) ≪≫ asIso (adj.counit.app n)
    actionHom_def f g := by rw [← L.map_comp, ← MonoidalLeftAction.actionHom_def]
    actionHomRight_id _ _ := by simp
    id_actionHomLeft _ _ := by simp
    actionHom_comp _ _ _ _ := by simp
    actionAssocIso_hom_naturality f g k := by simpa using nat f g k
    actionUnitIso_hom_naturality f := by
      simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
      rw [← adj.counit_naturality, ← L.map_comp_assoc, ← L.map_comp_assoc,
        MonoidalLeftAction.actionUnitIso_hom_naturality]
    whiskerLeft_actionHomLeft c _ _ f n := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      simpa using nat (𝟙 c) f (𝟙 n)
    whiskerRight_actionHomLeft c f n := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      simpa using nat f (𝟙 c) (𝟙 _)
    associator_actionHom c₁ c₂ c₃ n := by
      have e := adj.unit_naturality
        ((αₗ c₂ c₃ (R.obj n)).hom ≫ c₂ ⊴ₗ adj.unit.app (c₃ ⊙ₗ R.obj n))
      simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, ← L.map_comp, Category.assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp, e]
      simp [MonoidalLeftAction.associator_actionHom_assoc]
    leftUnitor_actionHom c n := by
      simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
      rw [MonoidalLeftAction.unit_actionHomRight, L.map_comp, L.map_comp, Category.assoc,
        Category.assoc, ← L.map_comp_assoc (λₗ _).inv, Iso.inv_hom_id, L.map_id, Category.id_comp,
        adj.left_triangle_components, Category.comp_id, ← L.map_comp,
        MonoidalLeftAction.leftUnitor_actionHom]
    rightUnitor_actionHom c n := by
      have e := adj.unit_naturality (λₗ[C] (R.obj n)).hom
      simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
      rw [← L.map_comp, ← L.map_comp, ← MonoidalLeftAction.actionHomRight_comp, R.map_comp,
        reassoc_of% e, adj.right_triangle_components, Category.comp_id,
        MonoidalLeftAction.rightUnitor_actionHom] }

/-- A product `a ⋆ b` on a category, without a unit: a functor of two variables with an
associator that satisfies the pentagon identity.
See more: GLC II (Kac–Moody localization and the FLE), §H.5.1–H.5.2.
Catalogue: rt-con-induced-action-convolution-category-non-unital-ran-space-loc. -/
structure NonUnitalTensor (C : Type*) [Category C] where
  /-- The functor `(a, b) ↦ a ⋆ b`. -/
  prod : C ⥤ C ⥤ C
  /-- `(a ⋆ b) ⋆ c ≅ a ⋆ (b ⋆ c)`. -/
  assoc : bifunctorComp₁₂ prod prod ≅ bifunctorComp₂₃ prod prod
  pentagon (a b c d : C) :
    (prod.map (((assoc.hom.app a).app b).app c)).app d ≫
        ((assoc.hom.app a).app ((prod.obj b).obj c)).app d ≫
          (prod.obj a).map (((assoc.hom.app b).app c).app d) =
      ((assoc.hom.app ((prod.obj a).obj b)).app c).app d ≫
        ((assoc.hom.app a).app b).app ((prod.obj c).obj d)

namespace NonUnitalTensor

variable {C : Type*} [Category C] (T : NonUnitalTensor C)

/-- An action `a · n` of a category with a product `⋆` on a category `N`, with isomorphisms
`(a ⋆ b) · n ≅ a · (b · n)` that satisfy the pentagon identity.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.8.
Catalogue: rt-con-induced-action-convolution-category-non-unital-ran-space-loc. -/
structure Action (N : Type*) [Category N] where
  /-- The functor `(a, n) ↦ a · n`. -/
  act : C ⥤ N ⥤ N
  /-- `(a ⋆ b) · n ≅ a · (b · n)`. -/
  assoc : bifunctorComp₁₂ T.prod act ≅ bifunctorComp₂₃ act act
  pentagon (a b c : C) (n : N) :
    (act.map (((T.assoc.hom.app a).app b).app c)).app n ≫
        ((assoc.hom.app a).app ((T.prod.obj b).obj c)).app n ≫
          (act.obj a).map (((assoc.hom.app b).app c).app n) =
      ((assoc.hom.app ((T.prod.obj a).obj b)).app c).app n ≫
        ((assoc.hom.app a).app b).app ((act.obj c).obj n)

/-- The functor `F` to a monoidal category is monoidal for the product `⋆`: isomorphisms
`F(a ⋆ b) ≅ F(a) ⊗ F(b)`, compatible with the associators.
See more: GLC II (Kac–Moody localization and the FLE), §H.5.3.
Catalogue: rt-con-induced-action-convolution-category-non-unital-ran-space-loc. -/
structure Monoidal {B : Type*} [Category B] [MonoidalCategory B] (F : C ⥤ B) where
  /-- `F(a ⋆ b) ≅ F(a) ⊗ F(b)`. -/
  δ : T.prod ⋙ (Functor.whiskeringRight _ _ _).obj F ≅
    F ⋙ curriedTensor B ⋙ (Functor.whiskeringLeft _ _ _).obj F
  associativity (a b c : C) :
    (δ.hom.app ((T.prod.obj a).obj b)).app c ≫ (δ.hom.app a).app b ▷ F.obj c ≫
        (α_ (F.obj a) (F.obj b) (F.obj c)).hom =
      F.map (((T.assoc.hom.app a).app b).app c) ≫ (δ.hom.app a).app ((T.prod.obj b).obj c) ≫
        F.obj a ◁ (δ.hom.app b).app c

variable {T}

/-- An action of a monoidal category, restricted along a monoidal functor `F`: `a` acts as
`F(a)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.6.8.
Catalogue: rt-con-induced-action-convolution-category-non-unital-ran-space-loc. -/
def Monoidal.action {B N : Type*} [Category B] [Category N] [MonoidalCategory B] {F : C ⥤ B}
    (δ : T.Monoidal F) (act : MonoidalLeftAction B N) : T.Action N where
  act := F ⋙ MonoidalLeftAction.curriedAction B N
  assoc := NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => NatIso.ofComponents (fun n =>
    ((MonoidalLeftAction.curriedAction B N).mapIso ((δ.δ.app a).app b)).app n ≪≫
      αₗ (F.obj a) (F.obj b) n) (by
        intro n n' f
        have key {x y z : B} (g : x ⟶ y ⊗ z) : x ⊴ₗ f ≫ g ⊵ₗ n' ≫ (αₗ y z n').hom =
            (g ⊵ₗ n ≫ (αₗ y z n).hom) ≫ y ⊴ₗ z ⊴ₗ f := by
          rw [MonoidalLeftAction.action_exchange_assoc]
          simp
        exact key ((δ.δ.hom.app a).app b))) (by
      intro b b' f
      ext n
      have key {x x' y z z' : B} (g : x ⟶ y ⊗ z) (g' : x' ⟶ y ⊗ z') (p : x ⟶ x') (q : z ⟶ z')
          (h : p ≫ g' = g ≫ y ◁ q) : p ⊵ₗ n ≫ g' ⊵ₗ n ≫ (αₗ y z' n).hom =
            (g ⊵ₗ n ≫ (αₗ y z n).hom) ≫ y ⊴ₗ q ⊵ₗ n := by
        rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
        simp
      exact key ((δ.δ.hom.app a).app b) _ (F.map ((T.prod.obj a).map f)) (F.map f)
        ((δ.δ.hom.app a).naturality f))) (by
    intro a a' f
    ext b n
    have key {x x' y y' z : B} (g : x ⟶ y ⊗ z) (g' : x' ⟶ y' ⊗ z) (p : x ⟶ x') (q : y ⟶ y')
        (h : p ≫ g' = g ≫ q ▷ z) : p ⊵ₗ n ≫ g' ⊵ₗ n ≫ (αₗ y' z n).hom =
          (g ⊵ₗ n ≫ (αₗ y z n).hom) ≫ q ⊵ₗ (z ⊙ₗ n) := by
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
      simp
    exact key ((δ.δ.hom.app a).app b) _ (F.map ((T.prod.map f).app b)) (F.map f)
      (congrArg (·.app b) (δ.δ.hom.naturality f)))
  pentagon a b c n := by
    have key {x y z p q r s : B} (f : p ⟶ q) (g : q ⟶ x ⊗ r) (h : r ⟶ y ⊗ z) (k : p ⟶ s ⊗ z)
        (l : s ⟶ x ⊗ y) (e : k ≫ l ▷ z ≫ (α_ x y z).hom = f ≫ g ≫ x ◁ h) :
        f ⊵ₗ n ≫ (g ⊵ₗ n ≫ (αₗ x r n).hom) ≫ x ⊴ₗ (h ⊵ₗ n ≫ (αₗ y z n).hom) =
          (k ⊵ₗ n ≫ (αₗ s z n).hom) ≫ l ⊵ₗ (z ⊙ₗ n) ≫ (αₗ x y (z ⊙ₗ n)).hom := by
      have h₁ : (αₗ x r n).hom ≫ x ⊴ₗ h ⊵ₗ n = (x ◁ h) ⊵ₗ n ≫ (αₗ x (y ⊗ z) n).hom := by simp
      have h₂ : (αₗ s z n).hom ≫ l ⊵ₗ (z ⊙ₗ n) = (l ▷ z) ⊵ₗ n ≫ (αₗ (x ⊗ y) z n).hom := by simp
      rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc, reassoc_of% h₁,
        reassoc_of% h₂, ← MonoidalLeftAction.associator_actionHom]
      simp only [← MonoidalLeftAction.comp_actionHomLeft_assoc, e]
    exact key _ _ _ _ _ (δ.associativity a b c)

end NonUnitalTensor

end AlgebraicGeometry
