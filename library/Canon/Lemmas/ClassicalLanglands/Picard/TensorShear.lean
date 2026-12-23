import Canon.Lemmas.FurtherTheory.PicardTranslation.Translation
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence

/-!
# The shear of the Picard stack

For line bundles on a scheme `X` the map `(L, M) ↦ (L ⊗ M, M)` is an equivalence of the square of
the Picard stack with itself.

## Main definitions and results

* `ClassicalLanglands.tensorShear X`: the shear of the square of the Picard stack.
* `ClassicalLanglands.full_tensorShear`, `ClassicalLanglands.faithful_tensorShear` and
  `ClassicalLanglands.reachesPoints_tensorShear`: it is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsTheory.BunPicard
open scoped CategoryTheory.Bicategory

namespace FurtherTheory.PairProduct

variable {k : Type u} [CommRing k] {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  {hΦ : ∀ R, IsGroupoid (Φ.obj R)}
  {t : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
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
        (Φ.map g.toLoc).toFunctor.map (th f u v) ≫ th g u' v')

/-- The shear `(x, y) ↦ (x y, y)` of the pairs of points. -/
abbrev shear : ((ClassicalPrestack.ofPseudofunctor Φ hΦ).prod
      (ClassicalPrestack.ofPseudofunctor Φ hΦ)).toBasedCategory ⥤ᵇ
    ((ClassicalPrestack.ofPseudofunctor Φ hΦ).prod
      (ClassicalPrestack.ofPseudofunctor Φ hΦ)).toBasedCategory :=
  ClassicalPrestack.prodLift (productMap hΦ hth) (ClassicalPrestack.fiberProductSnd _ _)

variable (hb : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
  (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y'),
  Function.Bijective fun u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x' => th f u v)
include hb

/-- If multiplication with a morphism over a map of algebras is bijective, so is the product with a
morphism of points. -/
theorem existsUnique_productArrow {a a' : Pseudofunctor.Grothendieck Φ} {s : Φ.obj ⟨a.base⟩}
    {s' : Φ.obj ⟨a'.base⟩}
    (y : (⟨a.base, s⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨a'.base, s'⟩)
    (z : (⟨a.base, t a.fiber s⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨a'.base, t a'.fiber s'⟩)
    (h : y.base = z.base) :
    ∃! x : a ⟶ a', ∃ h : y.base = x.base, Pseudofunctor.productArrow th x y h = z := by
  obtain ⟨f, v⟩ := y
  obtain ⟨g, w⟩ := z
  obtain rfl : f = g := h
  obtain ⟨u, hu, hu'⟩ := (hb f (x := a.fiber) (x' := a'.fiber) (𝟙 _ ≫ v)).existsUnique w
  refine ⟨⟨f, u⟩, ⟨rfl, Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_⟩, ?_⟩
  · exact (Category.id_comp _).trans hu
  rintro ⟨g, u'⟩ ⟨h, h'⟩
  obtain rfl : f = g := h
  injection h' with _ h'
  exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans (hu' u' h'))

/-- If multiplication with a morphism over a map of algebras is bijective, the shear is fully
faithful. -/
theorem bijective_shear_map (P Q : Pair hΦ) :
    Function.Bijective ((shear hth).map : (P ⟶ Q) → _) := by
  refine ⟨fun μ ν h => ?_, fun χ => ?_⟩
  · have h₂ : rightMap μ = rightMap ν :=
      congrArg (fun χ : (shear hth).obj P ⟶ (shear hth).obj Q => χ.snd) h
    have h₁ : (productMap hΦ hth).map μ = (productMap hΦ hth).map ν :=
      congrArg (fun χ : (shear hth).obj P ⟶ (shear hth).obj Q => χ.fst) h
    have h₃ : movedMap μ = movedMap ν := congrArg (inv (toMoved P) ≫ · ≫ toMoved Q) h₂
    refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ h₂
    refine (existsUnique_productArrow hb (movedMap ν) _ (movedMap_base ν)).unique
      ⟨h₃ ▸ movedMap_base μ, Eq.trans ?_ h₁⟩ ⟨movedMap_base ν, rfl⟩
    congr 1
    exact h₃.symm
  · let z : (shear hth).obj P ⟶ (shear hth).obj Q := χ
    have hz := movedMap_base z
    obtain ⟨x, ⟨h, hx⟩, -⟩ := existsUnique_productArrow (th := th) hb (a := left P) (a' := left Q)
      (s := (moved P).fiber) (s' := (moved Q).fiber) (movedMap z :) (leftMap z :) hz
    refine ⟨{ fst := x, snd := χ.snd, w := ?_ }, ClassicalPrestack.FiberProductPoint.Hom.ext hx rfl⟩
    have hi (P : Pair hΦ) : P.iso.hom = ((shear hth).obj P).iso.hom := prod_iso_hom_eq P
    rw [hi P, hi Q]
    exact (congrArg (· ≫ ((shear hth).obj Q).iso.hom) (h.symm.trans hz)).trans χ.w

omit hb in
/-- If every point over an algebra is a product with any other, the shear reaches every pair. -/
theorem reachesPoints_shear
    (hs : ∀ {R : CommAlgCat.{u} k} (x y : Φ.obj ⟨R⟩), ∃ z : Φ.obj ⟨R⟩, Nonempty (t z y ⟶ x)) :
    ReachesPoints (shear (hΦ := hΦ) hth) := fun (b : Pair hΦ) => by
  obtain ⟨z, ⟨e⟩⟩ := hs (left b).fiber (moved b).fiber
  let P : Pair hΦ :=
    { fst := (⟨(left b).base, z⟩ : Pseudofunctor.Grothendieck Φ)
      snd := b.snd
      iso := b.iso
      isHomLift := b.isHomLift }
  let ψ : (⟨(left b).base, t z (moved b).fiber⟩ : Pseudofunctor.Grothendieck Φ) ⟶ left b :=
    { base := 𝟙 _, fiber := (Φ.mapId _).hom.toNatTrans.app _ ≫ e }
  let φ : (shear hth).obj P ⟶ b :=
    { fst := ψ
      snd := 𝟙 (right b)
      w := by
        have hi : b.iso.hom = ((shear hth).obj P).iso.hom := prod_iso_hom_eq b
        rw [hi]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  exact ⟨P, φ, IsHomLift.map ((ClassicalPrestack.ofPseudofunctor Φ hΦ).prod
    (ClassicalPrestack.ofPseudofunctor Φ hΦ)).p φ⟩

end FurtherTheory.PairProduct

namespace FurtherTheory.InvertibleFactor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry.LineBundleTensor

variable {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Scheme.{u}} {k : Type u} [CommRing k]
  {H : CommAlgCat.{u} k ⥤ Cᵒᵖ} (hΦ : ∀ R, IsGroupoid ((points F H).obj R))

/-- The shear `(L, M) ↦ (L ⊗ M, M)` of the pairs of line bundles. -/
abbrev shearPoints : ((ClassicalPrestack.ofPseudofunctor (points F H) hΦ).prod
      (ClassicalPrestack.ofPseudofunctor (points F H) hΦ)).toBasedCategory ⥤ᵇ
    ((ClassicalPrestack.ofPseudofunctor (points F H) hΦ).prod
      (ClassicalPrestack.ofPseudofunctor (points F H) hΦ)).toBasedCategory :=
  ClassicalPrestack.prodLift (tensorOfPairs F H hΦ) (ClassicalPrestack.fiberProductSnd _ _)

theorem bijective_shearPoints_map (P Q : PairProduct.Pair hΦ) :
    Function.Bijective ((shearPoints hΦ).map : (P ⟶ Q) → _) :=
  PairProduct.bijective_shear_map (hΦ := hΦ) (th := fun {_ _} f {_ _ _ _} => tensorFiberHom f)
    tensorFiberHom_comp (fun f _ _ _ _ v => bijective_tensorFiberHom f v) P Q

theorem reachesPoints_shearPoints : ReachesPoints (shearPoints hΦ) :=
  PairProduct.reachesPoints_shear (hΦ := hΦ) (th := fun {_ _} f {_ _ _ _} => tensorFiberHom f)
    tensorFiberHom_comp fun x y => by
      have := isEquivalence_twist y.of
      exact ⟨⟨(twist y.of).objPreimage x.of⟩, ⟨⟨(twist y.of).objObjPreimageIso x.of⟩⟩⟩

end FurtherTheory.InvertibleFactor

namespace ClassicalLanglands

open FurtherTheory

variable {k : CommRingCat.{u}} (X : Over (Spec k))

/-- The shear `(L, M) ↦ (L ⊗ M, M)` of the square of the Picard stack. -/
def tensorShear : (picardSquare X).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
  ClassicalPrestack.prodLift (picardTensor X) (picardSquareSnd X)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pairs of isomorphisms `(u, v)` correspond to the pairs `(u ⊗ v, v)`. -/
theorem bijective_tensorShear_map (P Q : (picardSquare X).obj) :
    Function.Bijective ((tensorShear X).map : (P ⟶ Q) → _) :=
  InvertibleFactor.bijective_shearPoints_map (fun R => isGroupoid_picardPoints X R) P Q

instance full_tensorShear : (tensorShear X).toFunctor.Full :=
  ⟨fun {P Q} => (bijective_tensorShear_map X P Q).2⟩

instance faithful_tensorShear : (tensorShear X).toFunctor.Faithful :=
  ⟨fun {P Q} => (bijective_tensorShear_map X P Q).1⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Every pair of line bundles is a pair `(L ⊗ M, M)`.** -/
theorem reachesPoints_tensorShear : ReachesPoints (tensorShear X) :=
  InvertibleFactor.reachesPoints_shearPoints (fun R => isGroupoid_picardPoints X R)

end ClassicalLanglands

end
