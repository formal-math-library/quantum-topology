import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists

/-!
# The tensor product of the Picard stack

The tensor product of line bundles is a morphism from the square of the Picard stack of a scheme
`X` to the Picard stack.  A point of the square over `R` is a pair of line bundles, the second with
an identification of its algebra with `R`; it is moved to `R` along this identification and then
multiplied with the first one, and morphisms are multiplied in the same way.

## Main definitions

* `FurtherTheory.picardTensor X`: the morphism `(L, M) ↦ L ⊗ M`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands
open AlgebraicGeometry.LineBundleTensor
open scoped CategoryTheory.Bicategory

namespace FurtherTheory

namespace PairProduct

variable {k : Type u} [CommRing k] {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  {hΦ : ∀ R, IsGroupoid (Φ.obj R)}

/-- The pairs of points over one algebra. -/
abbrev Pair (hΦ : ∀ R, IsGroupoid (Φ.obj R)) :=
  ClassicalPrestack.FiberProductPoint (ClassicalPrestack.ofPseudofunctor Φ hΦ).toFinal
    (ClassicalPrestack.ofPseudofunctor Φ hΦ).toFinal

/-- The first point of a pair. -/
abbrev left (P : Pair hΦ) : Pseudofunctor.Grothendieck Φ := P.fst

/-- The second point of a pair. -/
abbrev right (P : Pair hΦ) : Pseudofunctor.Grothendieck Φ := P.snd

theorem base_eq (P : Pair hΦ) : (right P).base = (left P).base := P.base_eq

/-- The second point of a pair, moved to the algebra of the first along their equality. -/
def moved (P : Pair hΦ) : Pseudofunctor.Grothendieck Φ :=
  ⟨(left P).base, (Φ.map (eqToHom (base_eq P)).toLoc).toFunctor.obj (right P).fiber⟩

/-- The isomorphism from the second point to the moved one. -/
def toMoved (P : Pair hΦ) : right P ⟶ moved P where
  base := eqToHom (base_eq P)
  fiber := 𝟙 _

/-- A morphism of points is an isomorphism if its map of algebras is. -/
theorem isIso_of_isIso_base {c d : Pseudofunctor.Grothendieck Φ} (ψ : c ⟶ d)
    (hΦ : ∀ R, IsGroupoid (Φ.obj R)) (hψ : IsIso ψ.base) : IsIso ψ := by
  let Z := ClassicalPrestack.ofPseudofunctor Φ hΦ
  have : IsIso (Z.p.map ψ) := hψ
  have := Z.isStronglyCocartesian ψ
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map ψ) ψ

instance (P : Pair hΦ) : IsIso (toMoved P) :=
  isIso_of_isIso_base _ hΦ (inferInstanceAs (IsIso (eqToHom (base_eq P))))

/-- The first component of a morphism of pairs. -/
abbrev leftMap {P Q : Pair hΦ} (μ : P ⟶ Q) : left P ⟶ left Q := μ.fst

/-- The second component of a morphism of pairs. -/
abbrev rightMap {P Q : Pair hΦ} (μ : P ⟶ Q) : right P ⟶ right Q := μ.snd

/-- The second component of a morphism of pairs, on the moved points. -/
def movedMap {P Q : Pair hΦ} (μ : P ⟶ Q) : moved P ⟶ moved Q :=
  inv (toMoved P) ≫ rightMap μ ≫ toMoved Q

theorem toMoved_movedMap {P Q : Pair hΦ} (μ : P ⟶ Q) :
    toMoved P ≫ movedMap μ = rightMap μ ≫ toMoved Q :=
  IsIso.hom_inv_id_assoc _ _

/-- The moved morphism lies over the same map of algebras as the first one. -/
theorem movedMap_base {P Q : Pair hΦ} (μ : P ⟶ Q) : (movedMap μ).base = (leftMap μ).base := by
  have h₂ : (rightMap μ).base =
      eqToHom (base_eq P) ≫ (leftMap μ).base ≫ eqToHom (base_eq Q).symm :=
    Functor.congr_hom (ClassicalPrestack.fiberProductSnd
      (ClassicalPrestack.ofPseudofunctor Φ hΦ).toFinal
      (ClassicalPrestack.ofPseudofunctor Φ hΦ).toFinal).w μ
  refine (cancel_epi (eqToHom (base_eq P))).1 ?_
  refine (congrArg Pseudofunctor.Grothendieck.Hom.base (toMoved_movedMap μ)).trans ?_
  change (rightMap μ).base ≫ eqToHom (base_eq Q) = eqToHom (base_eq P) ≫ (leftMap μ).base
  rw [h₂]
  simp

theorem movedMap_comp {P Q R : Pair hΦ} (μ : P ⟶ Q) (ν : Q ⟶ R) :
    movedMap (μ ≫ ν) = movedMap μ ≫ movedMap ν := by
  rw [← cancel_epi (toMoved P), toMoved_movedMap, ← Category.assoc, toMoved_movedMap,
    Category.assoc, toMoved_movedMap, ← Category.assoc]
  rfl

variable (hΦ) in
/-- The product of the two points of a pair, for products `t` of points over one algebra and
products `th` of morphisms over one map that respect composition. -/
def productMap {t : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
    {th : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
        ((Φ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}
    (hth : ∀ {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) {x y : Φ.obj ⟨R⟩}
      {x' y' : Φ.obj ⟨S⟩} {x'' y'' : Φ.obj ⟨T⟩} (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x')
      (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') (u' : (Φ.map g.toLoc).toFunctor.obj x' ⟶ x'')
      (v' : (Φ.map g.toLoc).toFunctor.obj y' ⟶ y''),
      th (f ≫ g)
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫
            (Φ.map g.toLoc).toFunctor.map u ≫ u')
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app y ≫
            (Φ.map g.toLoc).toFunctor.map v ≫ v') =
        (Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (t x y) ≫
          (Φ.map g.toLoc).toFunctor.map (th f u v) ≫ th g u' v') :
    ((ClassicalPrestack.ofPseudofunctor Φ hΦ).prod
        (ClassicalPrestack.ofPseudofunctor Φ hΦ)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofPseudofunctor Φ hΦ).toBasedCategory :=
  have base_comp {P Q R : Pair hΦ} (μ : P ⟶ Q) (ν : Q ⟶ R) :
      (movedMap μ ≫ movedMap ν).base = (leftMap μ ≫ leftMap ν).base :=
    (congrArg Pseudofunctor.Grothendieck.Hom.base (movedMap_comp μ ν)).symm.trans (movedMap_base _)
  have map_comp {P Q R : Pair hΦ} (μ : P ⟶ Q) (ν : Q ⟶ R) :
      Pseudofunctor.productArrow th (leftMap (μ ≫ ν)) (movedMap (μ ≫ ν)) (movedMap_base _) =
        Pseudofunctor.productArrow th (leftMap μ) (movedMap μ) (movedMap_base μ) ≫
          Pseudofunctor.productArrow th (leftMap ν) (movedMap ν) (movedMap_base ν) := by
    refine Eq.trans ?_ (Pseudofunctor.productArrow_comp hth _ _ _ _ (movedMap_base μ)
      (movedMap_base ν) (base_comp μ ν))
    congr 1
    exact movedMap_comp μ ν
  { obj P := (⟨(left P).base, t (left P).fiber (moved P).fiber⟩ : Pseudofunctor.Grothendieck Φ)
    map μ := Pseudofunctor.productArrow th (leftMap μ) (movedMap μ) (movedMap_base μ)
    map_id P := by
      have : IsIso (Pseudofunctor.productArrow th (leftMap (𝟙 P)) (movedMap (𝟙 P))
          (movedMap_base _)) :=
        isIso_of_isIso_base _ hΦ (inferInstanceAs (IsIso (𝟙 (left P).base)))
      exact (cancel_mono (Pseudofunctor.productArrow th (leftMap (𝟙 P)) (movedMap (𝟙 P))
        (movedMap_base _))).1 (by
          refine (map_comp (𝟙 P) (𝟙 P)).symm.trans ?_
          exact (congrArg (fun ν : P ⟶ P => Pseudofunctor.productArrow th (leftMap ν) (movedMap ν)
            (movedMap_base _)) (Category.id_comp (𝟙 P))).trans (Category.id_comp _).symm)
    map_comp μ ν := map_comp μ ν
    w := rfl }

end PairProduct

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The tensor product of the line bundles on the schemes `F (H R)`, for algebras `R`. -/
def tensorOfPairs {C : Type (u + 1)} [Category.{u} C] {k : Type u} [CommRing k] (F : C ⥤ Scheme.{u})
    (H : CommAlgCat.{u} k ⥤ Cᵒᵖ) (hΦ : ∀ R, IsGroupoid ((points F H).obj R)) :
    ((ClassicalPrestack.ofPseudofunctor (points F H) hΦ).prod
        (ClassicalPrestack.ofPseudofunctor (points F H) hΦ)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).toBasedCategory :=
  PairProduct.productMap hΦ (th := fun {_ _} f {_ _ _ _} => tensorFiberHom f) tensorFiberHom_comp

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The tensor product of line bundles, as a morphism `Pic × Pic ⟶ Pic` for the Picard stack of a
scheme `X`: it sends a pair `(L, M)` of line bundles on `X_R` to `L ⊗ M`, and a pair of isomorphisms
over a map of algebras to their tensor product.

See more: standard textbooks -/
def picardTensor {k : CommRingCat.{u}} (X : Over (Spec k)) :
    (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  tensorOfPairs (tensorLeft X ⋙ Over.forget (Spec k)) (algSpec k).rightOp
    fun R => isGroupoid_picardPoints X R

end FurtherTheory

end
