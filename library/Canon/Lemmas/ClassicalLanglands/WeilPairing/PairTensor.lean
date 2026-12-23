import Canon.ClassicalLanglands.Picard.TensorMap
import Canon.Lemmas.ClassicalLanglands.WeilPairing.TensorFamily

/-!
# Families of bundles on pairs

A product of the points of a prestack gives a map from its square to it.  If the bundles of a family
respect the product, then the inverse image of the family along this map is the tensor product of
its inverse images along the two projections, the second one moved to the algebra of the first.

## Main definitions and results

* `FurtherTheory.PairProduct.movedMapOfPairs`, `FurtherTheory.PairProduct.fiberProductSndIso`: the
  second projection, over the algebra of the first point.
* `FurtherTheory.PairProduct.isTensor_productMap`, `FurtherTheory.isTensor_tensorOfPairs`
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry AlgebraicGeometry AlgebraicGeometry.DetCohomology
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {g g' : X ⟶ Y}

/-- Products of comparisons in a square, along equal maps. -/
theorem IsPullbackSquare.congr_tensor (h : g = g') {L M N : Y.Modules} {L' M' N' : X.Modules}
    {c : N ⟶ tensorObj L M} {c' : N' ⟶ tensorObj L' M'} {l : (pullback g').obj N ⟶ N'}
    {a : (pullback g').obj L ⟶ L'} {b : (pullback g').obj M ⟶ M'}
    (H : IsPullbackSquare g' c c' l (tensorPullback _ _ _ ≫ tensorMap a b))
    {l₁ : (pullback g).obj N ⟶ N'} (hl : l₁ = (pullbackCongr h).hom.app N ≫ l)
    {a₁ : (pullback g).obj L ⟶ L'} (ha : a₁ = (pullbackCongr h).hom.app L ≫ a)
    {b₁ : (pullback g).obj M ⟶ M'} (hb : b₁ = (pullbackCongr h).hom.app M ≫ b) :
    IsPullbackSquare g c c' l₁ (tensorPullback _ _ _ ≫ tensorMap a₁ b₁) := by
  subst h hl ha hb
  simpa [pullbackCongr] using H

end AlgebraicGeometry.Scheme.Modules

namespace FurtherTheory

open LanglandsStatement DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.Scheme.Modules (tensorObj tensorPullback tensorMap IsPullbackSquare
  pullbackCongr)
open LanglandsStatement.StackLine (familyAlong)

namespace PairProduct

variable {k : Type u} [Field k] {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  (hΦ : ∀ R, IsGroupoid (Φ.obj R))

/-- The second point of a pair, moved to the algebra of the first. -/
def movedMapOfPairs : ((ofPseudofunctor Φ hΦ).prod (ofPseudofunctor Φ hΦ)).toBasedCategory ⥤ᵇ
    (ofPseudofunctor Φ hΦ).toBasedCategory :=
  productMap hΦ (t := fun _ y => y) (th := fun _ _ _ _ _ _ v => v)
    fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- The second factor of a pair of morphisms. -/
theorem productArrow_snd {a a' : Pseudofunctor.Grothendieck Φ} {s : Φ.obj ⟨a.base⟩}
    {s' : Φ.obj ⟨a'.base⟩} (x : a ⟶ a')
    (y : (⟨a.base, s⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨a'.base, s'⟩) (h : y.base = x.base) :
    Pseudofunctor.productArrow (t := fun _ y => y) (fun _ _ _ _ _ _ v => v) x y h = y := by
  obtain ⟨f, v⟩ := y
  obtain rfl : f = x.base := h
  exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl
    ((Category.id_comp _).trans (Category.id_comp _))

theorem movedMapOfPairs_map {P Q : Pair hΦ} (μ : P ⟶ Q) : (movedMapOfPairs hΦ).map μ = movedMap μ :=
  productArrow_snd _ _ (movedMap_base μ)

/-- The isomorphism from the second point of a pair to the moved one. -/
def movedIso (P : Pair hΦ) : right P ≅ moved P :=
  asIso (toMoved P)

/-- **The second projection** is isomorphic to the one over the algebra of the first point. -/
def fiberProductSndIso : fiberProductSnd (ofPseudofunctor Φ hΦ).toFinal
    (ofPseudofunctor Φ hΦ).toFinal ≅ movedMapOfPairs hΦ :=
  BasedNatIso.mkNatIso (NatIso.ofComponents (movedIso hΦ) fun {P _} μ =>
    (toMoved_movedMap μ).symm.trans (congrArg (toMoved P ≫ ·) (movedMapOfPairs_map hΦ μ).symm))
    fun P => IsHomLift.of_fac' _ _ _ (base_eq P) rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  (U : BundleFamily f (StackLine.spectra (ofPseudofunctor Φ hΦ)))
  {t : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
  {th : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
    ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
      ((Φ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}
  (hth : ∀ {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) {x y : Φ.obj ⟨R⟩}
    {x' y' : Φ.obj ⟨S⟩} {x'' y'' : Φ.obj ⟨T⟩} (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x')
    (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') (u' : (Φ.map g.toLoc).toFunctor.obj x' ⟶ x'')
    (v' : (Φ.map g.toLoc).toFunctor.obj y' ⟶ y''),
    th (f ≫ g)
        ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫ (Φ.map g.toLoc).toFunctor.map u ≫ u')
        ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app y ≫ (Φ.map g.toLoc).toFunctor.map v ≫ v') =
      (Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (t x y) ≫
        (Φ.map g.toLoc).toFunctor.map (th f u v) ≫ th g u' v')

/-- The family of the products of pairs. -/
private def productFamily :
    BundleFamily f (StackLine.spectra ((ofPseudofunctor Φ hΦ).prod (ofPseudofunctor Φ hΦ))) :=
  StackFamily.pullback U (productMap hΦ (th := @th) @hth).toFunctor.op

/-- The family of the first points of pairs. -/
private def firstFamily :
    BundleFamily f (StackLine.spectra ((ofPseudofunctor Φ hΦ).prod (ofPseudofunctor Φ hΦ))) :=
  StackFamily.pullback U (fiberProductFst (ofPseudofunctor Φ hΦ).toFinal
    (ofPseudofunctor Φ hΦ).toFinal).toFunctor.op

/-- The family of the second points of pairs. -/
private def secondFamily :
    BundleFamily f (StackLine.spectra ((ofPseudofunctor Φ hΦ).prod (ofPseudofunctor Φ hΦ))) :=
  StackFamily.pullback U (movedMapOfPairs hΦ).toFunctor.op

private theorem familyAlong_productMap :
    familyAlong U (productMap hΦ (th := @th) @hth) = productFamily hΦ U @hth :=
  rfl

private theorem familyAlong_fst : familyAlong U (fiberProductFst (ofPseudofunctor Φ hΦ).toFinal
    (ofPseudofunctor Φ hΦ).toFinal) = firstFamily hΦ U :=
  rfl

private theorem familyAlong_movedMapOfPairs :
    familyAlong U (movedMapOfPairs hΦ) = secondFamily hΦ U :=
  rfl

/-- **Products of pairs.**  The comparison maps `μ` of the bundles of a family are given along maps
`B` equal to the base changes, and the isomorphisms `θ` of the bundles of products with the tensor
products respect them. -/
theorem isTensor_productMap
    {B : ∀ {R S : CommAlgCat.{u} k} (_ : R ⟶ S),
      Total f ((algSpec (CommRingCat.of k)).obj (op S)) ⟶
        Total f ((algSpec (CommRingCat.of k)).obj (op R))}
    (μ : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {x : Φ.obj ⟨R⟩} {x' : Φ.obj ⟨S⟩},
      ((Φ.map φ.toLoc).toFunctor.obj x ⟶ x') → ((Scheme.Modules.pullback (B φ)).obj
        (U.obj (op (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ))) ⟶
          U.obj (op (⟨S, x'⟩ : Pseudofunctor.Grothendieck Φ))))
    (hB : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S),
      totalMap f ((algSpec (CommRingCat.of k)).map φ.op) = B φ)
    (hU : ∀ {a b : (ofPseudofunctor Φ hΦ).obj} (g : a ⟶ b), (U.map g.op).hom =
      (pullbackCongr (hB g.base)).hom.app (U.obj (op a)) ≫ μ g.base g.fiber)
    (θ : ∀ {R : CommAlgCat.{u} k} (x y : Φ.obj ⟨R⟩),
      U.obj (op (⟨R, t x y⟩ : Pseudofunctor.Grothendieck Φ)) ≅
        tensorObj (U.obj (op (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ)))
          (U.obj (op (⟨R, y⟩ : Pseudofunctor.Grothendieck Φ))))
    (hθ : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
      (v : (Φ.map φ.toLoc).toFunctor.obj x ⟶ x') (w : (Φ.map φ.toLoc).toFunctor.obj y ⟶ y'),
      IsPullbackSquare (B φ) (θ x y).hom (θ x' y').hom (μ φ (th φ v w))
        (tensorPullback _ _ _ ≫ tensorMap (μ φ v) (μ φ w))) :
    BundleFamily.IsTensor (familyAlong U (productMap hΦ (th := @th) @hth))
      (familyAlong U (fiberProductFst (ofPseudofunctor Φ hΦ).toFinal
        (ofPseudofunctor Φ hΦ).toFinal)) (familyAlong U (movedMapOfPairs hΦ)) := by
  rw [familyAlong_productMap, familyAlong_fst, familyAlong_movedMapOfPairs]
  refine ⟨fun P => θ (left P.unop).fiber (moved P.unop).fiber, fun {a b} g => ?_⟩
  exact (hθ (leftMap g.unop).base (leftMap g.unop).fiber _).congr_tensor (hB (leftMap g.unop).base)
    (hU _) (hU _) (hU _)

end PairProduct

open AlgebraicGeometry.LineBundleTensor FurtherTheory.PairProduct

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {C : Type (u + 1)}
  [Category.{u} C] {F : C ⥤ Scheme.{u}} {H : CommAlgCat.{u} k ⥤ Cᵒᵖ}
  {hΦ : ∀ R, IsGroupoid ((points F H).obj R)}
  {U : BundleFamily f (StackLine.spectra (ofPseudofunctor (points F H) hΦ))}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Tensor products of pairs**, for families over a stack of line bundles. -/
theorem isTensor_tensorOfPairs
    {B : ∀ {R S : CommAlgCat.{u} k} (_ : R ⟶ S),
      Total f ((algSpec (CommRingCat.of k)).obj (op S)) ⟶
        Total f ((algSpec (CommRingCat.of k)).obj (op R))}
    (μ : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {x : (points F H).obj ⟨R⟩}
      {x' : (points F H).obj ⟨S⟩},
      (((points F H).map φ.toLoc).toFunctor.obj x ⟶ x') → ((Scheme.Modules.pullback (B φ)).obj
        (U.obj (op (⟨R, x⟩ : Pseudofunctor.Grothendieck (points F H)))) ⟶
          U.obj (op (⟨S, x'⟩ : Pseudofunctor.Grothendieck (points F H)))))
    (hB : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S),
      totalMap f ((algSpec (CommRingCat.of k)).map φ.op) = B φ)
    (hU : ∀ {a b : (ofPseudofunctor (points F H) hΦ).obj} (g : a ⟶ b), (U.map g.op).hom =
      (pullbackCongr (hB g.base)).hom.app (U.obj (op a)) ≫ μ g.base g.fiber)
    (θ : ∀ {R : CommAlgCat.{u} k} (x y : (points F H).obj ⟨R⟩),
      U.obj (op (⟨R, tensorFiber x y⟩ : Pseudofunctor.Grothendieck (points F H))) ≅
        tensorObj (U.obj (op (⟨R, x⟩ : Pseudofunctor.Grothendieck (points F H))))
          (U.obj (op (⟨R, y⟩ : Pseudofunctor.Grothendieck (points F H)))))
    (hθ : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {x y : (points F H).obj ⟨R⟩}
      {x' y' : (points F H).obj ⟨S⟩}
      (v : ((points F H).map φ.toLoc).toFunctor.obj x ⟶ x')
      (w : ((points F H).map φ.toLoc).toFunctor.obj y ⟶ y'),
      IsPullbackSquare (B φ) (θ x y).hom (θ x' y').hom (μ φ (tensorFiberHom φ v w))
        (tensorPullback _ _ _ ≫ tensorMap (μ φ v) (μ φ w))) :
    BundleFamily.IsTensor (familyAlong U (tensorOfPairs F H hΦ))
      (familyAlong U (fiberProductFst (ofPseudofunctor (points F H) hΦ).toFinal
        (ofPseudofunctor (points F H) hΦ).toFinal)) (familyAlong U (movedMapOfPairs hΦ)) :=
  isTensor_productMap hΦ U (th := fun {_ _} f {_ _ _ _} => tensorFiberHom f) tensorFiberHom_comp
    μ hB hU θ hθ

end FurtherTheory

end
