import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TensorTrivialPullback
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PicardFamily
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsSpectral.RK1.TensorValues
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps

/-!
# The unit of the Picard stack

The trivial line bundle, over every algebra, drops out of tensor products.  So the shear
`(L, M) ↦ (L ⊗ M, M)` of the square of the Picard stack takes `(𝒪, M)` to `(M, M)`.

## Main results

* `ClassicalLanglands.nonempty_tensor_trivial_iso`: the map `M ↦ 𝒪 ⊗ M` is isomorphic to the
  identity.
* `ClassicalLanglands.areNaturallyEquivalentOver_tensor_trivial`: on derived algebras.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open scoped CategoryTheory.Bicategory

namespace ClassicalLanglands.ConstantPicardMap

variable {k : Type u} [CommRing k] (F : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1})
  (hF : ∀ R, IsGroupoid (F.obj R)) (x : F.obj ⟨CommAlgCat.of k k⟩)

/-- The image over an algebra of a point over the ground ring. -/
abbrev pushed (R : CommAlgCat.{u} k) : F.obj ⟨R⟩ :=
  (F.map (fromGround R).toLoc).toFunctor.obj x

/-- The images over all algebras of a point over the ground ring. -/
abbrev constantFamily : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofPseudofunctor F hF).toBasedCategory where
  toFunctor := pushedFunctor F hF x
  w := pushedFunctor_base F hF x

/-- The maps between the images of a point over the ground ring. -/
theorem exists_pushedFunctor_map {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ∃ u : (F.map f.toLoc).toFunctor.obj (pushed F x R) ⟶ pushed F x S,
      (pushedFunctor F hF x).map f = (⟨f, u⟩ : pushedPoint F x R ⟶ pushedPoint F x S) ∧
        pushTo F x R ≫ (⟨f, u⟩ : pushedPoint F x R ⟶ pushedPoint F x S) = pushTo F x S := by
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = (pushedFunctor F hF x).map f := ⟨_, rfl⟩
  have hb : χ.base = f ∧ pushTo F x R ≫ χ = pushTo F x S := by
    subst hχ
    exact (existsUnique_pushed F hF x f).choose_spec.1
  rw [← hχ]
  clear hχ
  obtain ⟨g, u⟩ := χ
  obtain ⟨rfl, hc⟩ := hb
  exact ⟨u, rfl, hc⟩

end ClassicalLanglands.ConstantPicardMap

namespace FurtherTheory.PairProduct

open ClassicalLanglands.ConstantPicardMap LanglandsTheory.BunPicard
open Pseudofunctor.Grothendieck (fibreInclusion comp_fibreInclusion_map)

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

/-- If the images of a point over the ground ring drop out of products, naturally in the other
factor, then so does their family. -/
theorem nonempty_productMap_constantFamily_iso (o : Φ.obj ⟨CommAlgCat.of k k⟩)
    (d : ∀ {R : CommAlgCat.{u} k} (y : Φ.obj ⟨R⟩), t (pushed Φ o R) y ⟶ y)
    (hd : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {y : Φ.obj ⟨R⟩} {y' : Φ.obj ⟨S⟩}
      (u : (Φ.map f.toLoc).toFunctor.obj (pushed Φ o R) ⟶ pushed Φ o S)
      (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y'),
      pushTo Φ o R ≫ (⟨f, u⟩ : pushedPoint Φ o R ⟶ pushedPoint Φ o S) = pushTo Φ o S →
        th f u v ≫ d y' = (Φ.map f.toLoc).toFunctor.map (d y) ≫ v) :
    Nonempty ((ClassicalPrestack.prodLift ((ClassicalPrestack.toFinal
      (ClassicalPrestack.ofPseudofunctor Φ hΦ)).comp (constantFamily Φ hΦ o))
        (BasedFunctor.id _)).comp (productMap hΦ hth) ≅
      BasedFunctor.id (ClassicalPrestack.ofPseudofunctor Φ hΦ).toBasedCategory) := by
  obtain ⟨e, he, hn⟩ := isNaturalProduct_productMap hΦ hth
  let Z := ClassicalPrestack.ofPseudofunctor Φ hΦ
  let G := (ClassicalPrestack.prodLift (Z.toFinal.comp (constantFamily Φ hΦ o))
    (BasedFunctor.id _)).comp (productMap hΦ hth)
  let p (a : Pseudofunctor.Grothendieck Φ) : Pseudofunctor.Grothendieck Φ :=
    ⟨a.base, t (pushed Φ o a.base) a.fiber⟩
  let e' (a : Pseudofunctor.Grothendieck Φ) : p a ⟶ G.obj a := e a.base (pushed Φ o a.base) a.fiber
  let d' (a : Pseudofunctor.Grothendieck Φ) : p a ⟶ a := (fibreInclusion Φ a.base).map (d a.fiber)
  have he' (a : Pseudofunctor.Grothendieck Φ) : Z.p.IsHomLift (𝟙 a.base) (e' a) := he _ _ _
  have hd' (a : Pseudofunctor.Grothendieck Φ) : Z.p.IsHomLift (𝟙 a.base) (d' a) :=
    IsHomLift.map Z.p (d' a)
  let i (a : Pseudofunctor.Grothendieck Φ) :=
    @asIso _ _ _ _ (e' a) (isIso_of_isHomLift_id Z (R := a.base) (e' a))
  let j (a : Pseudofunctor.Grothendieck Φ) :=
    @asIso _ _ _ _ (d' a) (isIso_of_isHomLift_id Z (R := a.base) (d' a))
  refine ⟨BasedNatIso.mkNatIso (F := G) (G := BasedFunctor.id _)
    (NatIso.ofComponents (fun a => (i a).symm ≪≫ j a) fun {a a'} φ => ?_) fun a => ?_⟩
  · obtain ⟨f, v⟩ : Pseudofunctor.Grothendieck.Hom a a' := φ
    obtain ⟨u, hu, hp⟩ := exists_pushedFunctor_map Φ hΦ o f
    have h₁ : e' a ≫ G.map (⟨f, v⟩ : a ⟶ a') = (⟨f, th f u v⟩ : p a ⟶ p a') ≫ e' a' := by
      refine Eq.trans (congrArg (fun μ => e' a ≫ (productMap hΦ hth).map μ) ?_)
        (hn a.base a'.base f _ a.fiber _ a'.fiber u v)
      exact ClassicalPrestack.FiberProductPoint.Hom.ext hu rfl
    refine ((i a).eq_inv_comp.2 ?_).trans (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (i a').inv ≫ d' a') h₁).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((i a').hom_inv_id_assoc (d' a'))).trans
      (comp_fibreInclusion_map f (th f u v) v (d a.fiber) (d a'.fiber) (hd f u v hp)))
  · have := hd' a
    have := @IsHomLift.lift_id_inv _ _ _ _ Z.p a.base _ _ (i a) (he' a)
    exact IsHomLift.comp_lift_id_left' Z.p a.base (i a).inv (𝟙 a.base) (d' a)

end FurtherTheory.PairProduct

namespace AlgebraicGeometry.LineBundleTensor

open Scheme.Modules ClassicalLanglands.ConstantPicardMap FurtherTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ}

/-- A trivialised line bundle drops out of a tensor product. -/
def dropFiber {R : D} {x : (points F H).obj ⟨R⟩} (e : x.of.obj ≅ structureModule _)
    (y : (points F H).obj ⟨R⟩) : tensorFiber x y ⟶ y :=
  ⟨ObjectProperty.isoMk _ (tensorTrivLeftIso e y.of.obj)⟩

/-- Dropping trivialised line bundles commutes with compatible morphisms over a map. -/
theorem tensorFiberHom_comp_dropFiber {R S : D} (f : R ⟶ S) {x y : (points F H).obj ⟨R⟩}
    {x' y' : (points F H).obj ⟨S⟩} (u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ x')
    (v : ((points F H).map f.toLoc).toFunctor.obj y ⟶ y') (e : x.of.obj ≅ structureModule _)
    (e' : x'.of.obj ≅ structureModule _)
    (h : (pullback (baseMap f)).map e.hom ≫ unitPullback (baseMap f) = moduleHom u ≫ e'.hom) :
    tensorFiberHom f u v ≫ dropFiber e' y' =
      ((points F H).map f.toLoc).toFunctor.map (dropFiber e y) ≫ v := by
  refine hom_ext_moduleHom ?_
  rw [moduleHom_comp, moduleHom_comp, moduleHom_map, moduleHom_tensorFiberHom, Category.assoc]
  exact (map_tensorTrivLeftIso (baseMap f) e e' (moduleHom u) (moduleHom v) h).symm

end

variable {C : Type (u + 1)} [Category.{u} C] {k : Type u} [CommRing k]
  {F : C ⥤ Scheme.{u}} {H : CommAlgCat.{u} k ⥤ Cᵒᵖ}
  (h₀ : (structureModule (F.obj (H.obj (CommAlgCat.of k k)).unop)).IsInvertible)

/-- The inverse images of the structure sheaf are trivialised compatibly. -/
theorem map_unitPullback_pushed {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (u : ((points F H).map f.toLoc).toFunctor.obj (pushed (points F H) ⟨⟨_, h₀⟩⟩ R) ⟶
      pushed (points F H) ⟨⟨_, h₀⟩⟩ S)
    (hu : pushTo (points F H) ⟨⟨_, h₀⟩⟩ R ≫ (⟨f, u⟩ : pushedPoint (points F H) ⟨⟨_, h₀⟩⟩ R ⟶
      pushedPoint (points F H) ⟨⟨_, h₀⟩⟩ S) = pushTo (points F H) ⟨⟨_, h₀⟩⟩ S) :
    (pullback (baseMap f)).map (unitPullback (baseMap (fromGround R))) ≫
        unitPullback (baseMap f) =
      moduleHom u ≫ unitPullback (baseMap (fromGround S)) := by
  have e : baseMap (F := F) (H := H) f ≫ baseMap (fromGround R) = baseMap (fromGround S) :=
    (baseMap_comp _ _).trans (congrArg (baseMap (F := F) (H := H)) (fromGround_comp f))
  have h := isPullbackComp_moduleHom (pushTo (points F H) ⟨⟨_, h₀⟩⟩ R)
    (⟨f, u⟩ : pushedPoint (points F H) ⟨⟨_, h₀⟩⟩ R ⟶ pushedPoint (points F H) ⟨⟨_, h₀⟩⟩ S)
    hu.symm e
  have h₁ : moduleHom u = (pullbackCompCongrIso e (structureModule _)).hom := by
    have h₂ : (pullback (baseMap f)).map (𝟙 _) ≫ moduleHom u =
        (pullbackCompCongrIso e (structureModule _)).hom ≫ 𝟙 _ := h
    rwa [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h₂
  rw [h₁]
  exact unitPullback_comp (baseMap f) (baseMap (fromGround R)) e

/-- An inverse image of the structure sheaf drops out of a tensor product. -/
def dropPushed {R : CommAlgCat.{u} k} (y : (points F H).obj ⟨R⟩) :
    tensorFiber (pushed (points F H) ⟨⟨_, h₀⟩⟩ R) y ⟶ y :=
  dropFiber (pullbackUnitIso (baseMap (fromGround R))) y

theorem tensorFiberHom_comp_dropPushed {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    {y : (points F H).obj ⟨R⟩} {y' : (points F H).obj ⟨S⟩}
    (u : ((points F H).map f.toLoc).toFunctor.obj (pushed (points F H) ⟨⟨_, h₀⟩⟩ R) ⟶
      pushed (points F H) ⟨⟨_, h₀⟩⟩ S)
    (v : ((points F H).map f.toLoc).toFunctor.obj y ⟶ y')
    (hu : pushTo (points F H) ⟨⟨_, h₀⟩⟩ R ≫ (⟨f, u⟩ : pushedPoint (points F H) ⟨⟨_, h₀⟩⟩ R ⟶
      pushedPoint (points F H) ⟨⟨_, h₀⟩⟩ S) = pushTo (points F H) ⟨⟨_, h₀⟩⟩ S) :
    tensorFiberHom f u v ≫ dropPushed h₀ y' =
      ((points F H).map f.toLoc).toFunctor.map (dropPushed h₀ y) ≫ v :=
  tensorFiberHom_comp_dropFiber f u v _ _ (map_unitPullback_pushed h₀ f u hu)

/-- The family of the structure sheaves drops out of tensor products. -/
theorem nonempty_tensorOfPairs_constantFamily_iso (hF : ∀ R, IsGroupoid ((points F H).obj R)) :
    Nonempty ((ClassicalPrestack.prodLift ((ClassicalPrestack.toFinal
      (ClassicalPrestack.ofPseudofunctor (points F H) hF)).comp
        (constantFamily (points F H) hF ⟨⟨_, h₀⟩⟩)) (BasedFunctor.id _)).comp
          (tensorOfPairs F H hF) ≅
      BasedFunctor.id (ClassicalPrestack.ofPseudofunctor (points F H) hF).toBasedCategory) :=
  PairProduct.nonempty_productMap_constantFamily_iso (hΦ := hF)
    (th := fun {_ _} f {_ _ _ _} => tensorFiberHom f) tensorFiberHom_comp ⟨⟨_, h₀⟩⟩ (dropPushed h₀)
    (tensorFiberHom_comp_dropPushed h₀)

end AlgebraicGeometry.LineBundleTensor

namespace ClassicalLanglands

open DerivedGeometry.ClassicalPrestack FurtherTheory InfinityCat LanglandsSpectral.RK1

variable {k : CommRingCat.{u}} (X : Over (Spec k))

/-- The map `M ↦ (𝒪, M)` to the square of the Picard stack. -/
def trivialPair : (picardPrestack X).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
  ClassicalPrestack.prodLift ((picardPrestack X).toFinal.comp (trivialPicardPoint X))
    (BasedFunctor.id _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The trivial line bundle is a unit** for the tensor product of the Picard stack. -/
theorem nonempty_tensor_trivial_iso : Nonempty ((trivialPair X).comp (picardTensor X) ≅
    BasedFunctor.id (picardPrestack X).toBasedCategory) :=
  LineBundleTensor.nonempty_tensorOfPairs_constantFamily_iso (Scheme.LineBundle.trivial _).2
    (fun R => isGroupoid_picardPoints X R)

/-- The trivial line bundle is a unit for the tensor product on derived algebras. -/
theorem areNaturallyEquivalentOver_tensor_trivial :
    AreNaturallyEquivalentOver (picardPrestack X).toPrestack.proj
      (Prestack.Hom.points (toPrestackMap (trivialPair X) ≫ toPrestackMap (picardTensor X)))
      (Prestack.Hom.points (𝟙 (picardPrestack X).toPrestack)) := by
  obtain ⟨i⟩ := nonempty_tensor_trivial_iso X
  rw [← toPrestackMap_comp, ← toPrestackMap_id]
  exact areNaturallyEquivalentOver_toPrestackMap i.hom

end ClassicalLanglands

end
