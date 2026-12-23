import Canon.Lemmas.Algebra.Homology.ExtAdjunction
import Canon.Lemmas.CategoryTheory.FinsuppPushforward
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.FiniteStability
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Cohomology of a functor of points on ordinary algebras

For a functor `G` of sets on finitely generated algebras over `k` and a module `W`, the derived
limit of `A ↦ A ⊗ W` over the points `(A, s)` of `G`, as `Ext` from the constant functor `k`; its
pullbacks along maps of functors, and its restriction from `G × G` to the fibre over a point.

## Main definitions

* `DerivedGeometry.RanContractible.Cohomology`
* `DerivedGeometry.RanContractible.pullback`
* `DerivedGeometry.RanContractible.fibre`
-/

universe u

open CategoryTheory Limits Opposite TensorProduct Abelian

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [CommRing k]

attribute [local instance 2000] Functor.hasLimits_moduleCat_succ

/-- Functors to modules have `Ext` groups.  This instance has no instance hypotheses that are
searched for, so it enters the types of `Ext` as a constant. -/
instance hasExt_functor {K : Type (u + 1)} [Category.{u} K] :
    HasExt.{u + 1} (K ⥤ ModuleCat.{u + 1} k) :=
  IsGrothendieckAbelian.hasExt _

variable (k) in
/-- Finitely generated `k`-algebras in the universe of `k`. -/
abbrev Algebras : Type (u + 1) := FGAlgCat.{u, u} k

/-- The functor `A ↦ A ⊗ W`. -/
def coeffObj (W : ModuleCat.{u + 1} k) : Algebras k ⥤ ModuleCat.{u + 1} k where
  obj A := ModuleCat.of k (A.1 ⊗[k] W)
  map {A B} f := ModuleCat.ofHom (LinearMap.rTensor W f.hom.hom.toLinearMap)
  map_id A := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_id W A.1
  map_comp {A B C} f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_comp W g.hom.hom.toLinearMap f.hom.hom.toLinearMap

/-- The map `A ⊗ φ`. -/
def coeffMap {W W' : ModuleCat.{u + 1} k} (φ : W ⟶ W') : coeffObj W ⟶ coeffObj W' where
  app A := ModuleCat.ofHom (LinearMap.lTensor A.1 φ.hom)
  naturality A B f := by
    apply ModuleCat.hom_ext
    exact (LinearMap.lTensor_comp_rTensor (M := A.1) (N := W) f.hom.hom.toLinearMap φ.hom).trans
      (LinearMap.rTensor_comp_lTensor (M := A.1) (N := W) f.hom.hom.toLinearMap φ.hom).symm

/-- The functor `W ↦ (A ↦ A ⊗ W)`. -/
def coeff : ModuleCat.{u + 1} k ⥤ Algebras k ⥤ ModuleCat.{u + 1} k where
  obj := coeffObj
  map := coeffMap
  map_id W := by
    apply NatTrans.ext
    funext A
    exact ModuleCat.hom_ext (LinearMap.lTensor_id (M := A.1) (N := W))
  map_comp {W W' W''} φ ψ := by
    apply NatTrans.ext
    funext A
    exact ModuleCat.hom_ext (LinearMap.lTensor_comp A.1 ψ.hom φ.hom)

/-- `w ↦ 1 ⊗ w`. -/
def unit (A : Algebras k) (W : ModuleCat.{u + 1} k) : W ⟶ (coeff.obj W).obj A :=
  ModuleCat.ofHom (TensorProduct.mk k A.1 W 1)

theorem unit_apply (A : Algebras k) (W : ModuleCat.{u + 1} k) (w : W) :
    unit A W w = (1 : A.1) ⊗ₜ[k] w := rfl

/-- `unit` is natural in the algebra. -/
theorem unit_naturality {A B : Algebras k} (f : A ⟶ B) (W : ModuleCat.{u + 1} k) :
    unit A W ≫ (coeff.obj W).map f = unit B W := by
  ext w
  exact congrArg (· ⊗ₜ[k] w) (map_one f.hom.hom)

variable (G : Algebras k ⥤ Type u)

/-- The points of `G`. -/
abbrev Points : Type (u + 1) := G.Elements

/-- The constant functor `k` on the points. -/
abbrev one : Points G ⥤ ModuleCat.{u + 1} k :=
  (Functor.const _).obj (ModuleCat.of k (ULift.{u + 1} k))

/-- The functor `W ↦ ((A, s) ↦ A ⊗ W)` on the points. -/
def sections : ModuleCat.{u + 1} k ⥤ Points G ⥤ ModuleCat.{u + 1} k :=
  coeff ⋙ (Functor.whiskeringLeft _ _ _).obj (CategoryOfElements.π G)

/-- The derived limit of `A ⊗ W` over the points of `G`. -/
abbrev Cohomology (W : ModuleCat.{u + 1} k) (n : ℕ) : Type (u + 1) :=
  Ext.{u + 1} (one G) ((sections G).obj W) n

/-- The cohomology as a functor of the coefficients. -/
def cohomologyFunctor (n : ℕ) : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1} :=
  sections G ⋙ extFunctorObj (one G) n

instance : (sections G).Additive where
  map_add {W W' φ ψ} := by
    apply NatTrans.ext
    funext a
    exact ModuleCat.hom_ext (LinearMap.lTensor_add a.1.1 φ.hom ψ.hom)

instance (n : ℕ) : (cohomologyFunctor G n).Additive where
  map_add {W W' φ ψ} := by
    ext (e : Cohomology G W n)
    change e.comp (Ext.mk₀ ((sections G).map (φ + ψ))) (add_zero n) =
      e.comp (Ext.mk₀ ((sections G).map φ)) (add_zero n) +
        e.comp (Ext.mk₀ ((sections G).map ψ)) (add_zero n)
    rw [(sections G).map_add, Ext.mk₀_add, Ext.comp_add]

theorem cohomologyFunctor_map_apply {n : ℕ} {W W' : ModuleCat.{u + 1} k} (φ : W ⟶ W')
    (e : (cohomologyFunctor G n).obj W) :
    (cohomologyFunctor G n).map φ e = (e : Cohomology G W n).comp (Ext.mk₀ ((sections G).map φ)) (add_zero n) :=
  rfl

variable {G}

/-- Restriction of functors along the functor of points of a map. -/
abbrev restrict {G' : Algebras k ⥤ Type u} (α : G ⟶ G') :
    (Points G' ⥤ ModuleCat.{u + 1} k) ⥤ (Points G ⥤ ModuleCat.{u + 1} k) :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryOfElements.map α)

/-- Pullback of classes along a map of functors. -/
def pullback {G' : Algebras k ⥤ Type u} (α : G ⟶ G') {W : ModuleCat.{u + 1} k} {n : ℕ} :
    Cohomology G' W n →+ Cohomology G W n :=
  (restrict α).mapExtAddHom (one G') ((sections G').obj W) n

/-- Pullback is functorial. -/
theorem pullback_comp {G' G'' : Algebras k ⥤ Type u} (α : G ⟶ G') (β : G' ⟶ G'')
    {W : ModuleCat.{u + 1} k} {n : ℕ} (e : Cohomology G'' W n) :
    pullback (α ≫ β) e = pullback α (pullback β e) :=
  Ext.mapExactFunctor_comp_functor (restrict β) (restrict α) e

/-- Pullback along the identity. -/
theorem pullback_id {W : ModuleCat.{u + 1} k} {n : ℕ} (e : Cohomology G W n) :
    pullback (𝟙 G) e = e :=
  Ext.mapExactFunctor_id e

variable (G)

/-- The functor of pairs of points. -/
def pairs : Algebras k ⥤ Type u where
  obj A := G.obj A × G.obj A
  map f := ↾fun p => (G.map f p.1, G.map f p.2)
  map_id A := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- The first point of a pair. -/
def pairs.fst : pairs G ⟶ G where app A := ↾fun p : G.obj A × G.obj A => p.1

/-- The second point of a pair. -/
def pairs.snd : pairs G ⟶ G where app A := ↾fun p : G.obj A × G.obj A => p.2

/-- The pair of two maps. -/
def pairs.lift {H : Algebras k ⥤ Type u} (α β : H ⟶ G) : H ⟶ pairs G where
  app A := ↾fun h => ((α.app A h, β.app A h) : G.obj A × G.obj A)
  naturality A B f := by
    ext h
    exact Prod.ext (NatTrans.naturality_apply α f _) (NatTrans.naturality_apply β f _)

variable {G}

/-- The tensor product of two finitely generated algebras. -/
def tensor (A B : Algebras k) : Algebras k :=
  ⟨CommAlgCat.of k (A.1 ⊗[k] B.1),
    have : Algebra.FiniteType k B.1 := B.2
    Algebra.FiniteType.trans (S := A.1) A.2 (Algebra.FiniteType.baseChange A.1)⟩

/-- The inclusion of the first factor. -/
def tensorInl (A B : Algebras k) : A ⟶ tensor A B :=
  ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)

/-- The inclusion of the second factor. -/
def tensorInr (A B : Algebras k) : B ⟶ tensor A B :=
  ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)

/-- The map of tensor products given by two maps. -/
def tensorMap {A A' B B' : Algebras k} (f : A ⟶ A') (g : B ⟶ B') : tensor A B ⟶ tensor A' B' :=
  ObjectProperty.homMk (CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom.hom g.hom.hom))

theorem tensorInl_map {A A' B B' : Algebras k} (f : A ⟶ A') (g : B ⟶ B') :
    tensorInl A B ≫ tensorMap f g = f ≫ tensorInl A' B' := by
  refine ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))
  exact congrArg (fun b => f.hom.hom a ⊗ₜ[k] b) (map_one g.hom.hom)

theorem tensorInr_map {A A' B B' : Algebras k} (f : A ⟶ A') (g : B ⟶ B') :
    tensorInr A B ≫ tensorMap f g = g ≫ tensorInr A' B' := by
  refine ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun b => ?_))
  exact congrArg (fun a => a ⊗ₜ[k] g.hom.hom b) (map_one f.hom.hom)

theorem tensorMap_id (A B : Algebras k) : tensorMap (𝟙 A) (𝟙 B) = 𝟙 (tensor A B) := by
  refine ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_))
  all_goals exact AlgHom.ext fun a => rfl

theorem tensorMap_comp {A A' A'' B B' B'' : Algebras k} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : B ⟶ B') (g' : B' ⟶ B'') :
    tensorMap (f ≫ f') (g ≫ g') = tensorMap f g ≫ tensorMap f' g' := by
  refine ObjectProperty.hom_ext _ (CommAlgCat.hom_ext ?_)
  exact Algebra.TensorProduct.map_comp f'.hom.hom f.hom.hom g'.hom.hom g.hom.hom

/-- Adjoining the point `a`: `(B, t) ↦ (A ⊗ B, (s, t))`. -/
def adjoinPoint (a : Points G) : Points G ⥤ Points (pairs G) where
  obj y := ⟨tensor a.1 y.1,
    ((G.map (tensorInl a.1 y.1) a.2, G.map (tensorInr a.1 y.1) y.2) : G.obj _ × G.obj _)⟩
  map {y y'} g := ⟨tensorMap (𝟙 a.1) g.1, by
    refine Prod.ext ?_ ?_
    · change G.map _ (G.map _ a.2) = G.map _ a.2
      rw [← ConcreteCategory.comp_apply, ← G.map_comp, tensorInl_map, Category.id_comp]
    · change G.map _ (G.map _ y.2) = G.map _ y'.2
      rw [← ConcreteCategory.comp_apply, ← G.map_comp, tensorInr_map, G.map_comp,
        ConcreteCategory.comp_apply, g.2]⟩
  map_id y := by
    apply CategoryOfElements.ext
    exact tensorMap_id a.1 y.1
  map_comp g g' := by
    apply CategoryOfElements.ext
    exact (congrArg (fun f => tensorMap f (g.1 ≫ g'.1)) (Category.id_comp (𝟙 a.1)).symm).trans
      (tensorMap_comp (𝟙 a.1) (𝟙 a.1) g.1 g'.1)

/-- The map from `a` to the first point of an adjoined pair. -/
def adjoinInl (a : Points G) :
    (Functor.const _).obj a ⟶ adjoinPoint a ⋙ CategoryOfElements.map (pairs.fst G) where
  app y := ⟨tensorInl a.1 y.1, rfl⟩
  naturality y y' g := by
    apply CategoryOfElements.ext
    exact (Category.id_comp _).trans
      ((tensorInl_map (𝟙 a.1) g.1).trans (Category.id_comp _)).symm

/-- The map from `y` to the second point of an adjoined pair. -/
def adjoinInr (a : Points G) :
    𝟭 _ ⟶ adjoinPoint a ⋙ CategoryOfElements.map (pairs.snd G) where
  app y := ⟨tensorInr a.1 y.1, rfl⟩
  naturality y y' g := by
    apply CategoryOfElements.ext
    exact (tensorInr_map (𝟙 a.1) g.1).symm

/-- Maps out of an adjoined pair are pairs of maps. -/
theorem adjoin_bijective (a y : Points G) (x : Points (pairs G)) :
    Function.Bijective fun g : (adjoinPoint a).obj y ⟶ x =>
      (((adjoinInl a).app y ≫ (CategoryOfElements.map (pairs.fst G)).map g,
        (adjoinInr a).app y ≫ (CategoryOfElements.map (pairs.snd G)).map g) :
        (a ⟶ (CategoryOfElements.map (pairs.fst G)).obj x) ×
          (y ⟶ (CategoryOfElements.map (pairs.snd G)).obj x)) := by
  constructor
  · intro g g' h
    apply CategoryOfElements.ext
    refine ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_))
    · exact congr(($(congr(($h).1.1))).hom.hom)
    · exact congr(($(congr(($h).2.1))).hom.hom)
  · intro ⟨f, g⟩
    let L : a.1.1 ⊗[k] y.1.1 →ₐ[k] x.1.1 :=
      Algebra.TensorProduct.productMap f.1.hom.hom g.1.hom.hom
    let l : tensor a.1 y.1 ⟶ x.1 := ObjectProperty.homMk (CommAlgCat.ofHom L)
    have h1 : tensorInl a.1 y.1 ≫ l = f.1 := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
      Algebra.TensorProduct.productMap_left f.1.hom.hom g.1.hom.hom
    have h2 : tensorInr a.1 y.1 ≫ l = g.1 := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
      Algebra.TensorProduct.productMap_right f.1.hom.hom g.1.hom.hom
    refine ⟨⟨l, Prod.ext ?_ ?_⟩, Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
    · change G.map l (G.map _ a.2) = _
      rw [← ConcreteCategory.comp_apply, ← G.map_comp, h1]
      exact f.2
    · change G.map l (G.map _ y.2) = _
      rw [← ConcreteCategory.comp_apply, ← G.map_comp, h2]
      exact g.2

/-- `(A ⊗ B) ⊗ W = B ⊗ (A ⊗ W)`, naturally in the point `(B, t)`. -/
def fibreIso (a : Points G) (W : ModuleCat.{u + 1} k) :
    adjoinPoint a ⋙ (sections (pairs G)).obj W ≅
      (sections G).obj ((coeff.obj W).obj a.1) :=
  NatIso.ofComponents
    (fun y => (LinearEquiv.trans
      (TensorProduct.congr (TensorProduct.comm k a.1.1 y.1.1) (LinearEquiv.refl k W))
      (TensorProduct.assoc k y.1.1 a.1.1 W)).toModuleIso)
    fun g => ModuleCat.hom_ext <| TensorProduct.ext <| TensorProduct.ext <| by
      ext x b w
      rfl

theorem fibreIso_hom_app_tmul (a : Points G) (W : ModuleCat.{u + 1} k) (y : Points G)
    (x : a.1.1) (b : y.1.1) (w : W) :
    (fibreIso a W).hom.app y (((x ⊗ₜ[k] b : a.1.1 ⊗[k] y.1.1)) ⊗ₜ[k] w) =
      (b ⊗ₜ[k] (x ⊗ₜ[k] w) : y.1.1 ⊗[k] (a.1.1 ⊗[k] W)) := rfl

/-- Restriction of functors along adjoining a point. -/
abbrev restrictFibre (a : Points G) :
    (Points (pairs G) ⥤ ModuleCat.{u + 1} k) ⥤ (Points G ⥤ ModuleCat.{u + 1} k) :=
  (Functor.whiskeringLeft _ _ _).obj (adjoinPoint a)

/-- The restriction of a class on pairs to the fibre over a point. -/
def fibre (a : Points G) {W : ModuleCat.{u + 1} k} {n : ℕ} :
    Cohomology (pairs G) W n →+ Cohomology G ((coeff.obj W).obj a.1) n :=
  ((Ext.mk₀ (fibreIso a W).hom).postcomp (one G) (add_zero n)).comp
    ((restrictFibre a).mapExtAddHom (one (pairs G)) ((sections (pairs G)).obj W) n)

theorem fibre_apply (a : Points G) {W : ModuleCat.{u + 1} k} {n : ℕ}
    (e : Cohomology (pairs G) W n) :
    fibre a e = (e.mapExactFunctor (restrictFibre a)).comp (Ext.mk₀ (fibreIso a W).hom)
      (add_zero n) := rfl

end DerivedGeometry.RanContractible
