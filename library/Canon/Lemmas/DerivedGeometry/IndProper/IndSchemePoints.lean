import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.DerivedGeometry.FunctorPrestackPoints
import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Points of ind-schemes and of their base changes

Over a full subcategory of algebras the points of the prestack of a functor to sets are the elements
of that functor.  Filtered colimits of sets commute with products, so for the colimit of a filtered
diagram of schemes the points of the base change to an affine scheme `S` are those of the colimit
of the products with `S`.

## Main definitions and results

* `DerivedGeometry.exists_isEquivalenceOver_functorPrestack`: points over a subcategory of algebras.
* `DerivedGeometry.productDiagram D S`, with its projections `DerivedGeometry.productDiagramFst` and
  `DerivedGeometry.productDiagramSnd`: the products of a diagram of schemes with a scheme.
* `DerivedGeometry.exists_indSchemePoints`: the points of the base change.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [CommRing k]

/-- Over a full subcategory of algebras the points of the prestack of a functor are the elements of
any functor isomorphic to it. -/
theorem exists_isEquivalenceOver_functorPrestack {F G : CommAlgCat.{u} k ⥤ Type u} (t : F ≅ G)
    (P : ObjectProperty (CommAlgCat.{u} k)) :
    ∃ e, InfinityCat.IsEquivalenceOver
      (restrictedPoints.base (functorPrestack F)
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k))
      (nerveMap (CategoryOfElements.π (P.ι ⋙ G))) e := by
  have hG : IsPullback ((elementsIso t).inv ≫ elementsInclusion F)
      (nerveMap (CategoryOfElements.π G)) (functorPrestack F).proj
      (animatedAlgebras.ofAlgebraFunctor k) :=
    (isPullback_elementsInclusion F).of_iso (elementsIso t) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp; rfl) (by simp) (by simp)
  let i := (isPullback_fibreProduct (functorPrestack F).proj
    (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)).isoIsPullback _ _
      ((InfinityCat.isPullback_nerve_elementsBaseMap P.ι G).flip.paste_horiz hG)
  have := InfinityCat.quasicategory_of_iso i.symm
  exact ⟨i.hom, (InfinityCat.isEquivalence_of_isIso i.hom).isEquivalenceOver
    (leftFibrations.isCoCartesianFibration (MorphismProperty.of_isPullback
      (P := leftHornInclusions.rlp) (isPullback_fibreProduct _ _) (functorPrestack F).property))
    (leftFibrations.isCoCartesianFibration (leftFibrations_nerveMap_π_small _))
    (IsPullback.isoIsPullback_hom_snd _ _ _ _)⟩

variable {J : Type u} [SmallCategory J]
  (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
  (S : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- The products of the schemes of a diagram with a scheme. -/
def productDiagram : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)) :=
  D ⋙ Over.pullback S.hom ⋙ Over.map S.hom

/-- Their projections to that scheme. -/
def productDiagramSnd : productDiagram D S ⟶ (Functor.const J).obj S where
  app a := Over.homMk (pullback.snd (D.obj a).hom S.hom)
  naturality _ _ _ := Over.OverMorphism.ext
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)

/-- Their projections to the diagram. -/
def productDiagramFst : productDiagram D S ⟶ D where
  app a := Over.homMk (pullback.fst (D.obj a).hom S.hom) pullback.condition
  naturality _ _ _ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)

/-- Products keep closed immersions. -/
theorem isClosedImmersion_productDiagram {a b : J} (t : a ⟶ b)
    (h : IsClosedImmersion (D.map t).left) :
    IsClosedImmersion ((productDiagram D S).map t).left :=
  MorphismProperty.overPullbackMap (P := @IsClosedImmersion) S.hom (D.map t) h

/-- The projection of the product with a proper scheme is proper. -/
theorem isProper_productDiagramSnd {a : J} (h : IsProper (D.obj a).hom) :
    IsProper ((productDiagramSnd D S).app a).left :=
  (inferInstance : IsProper (pullback.snd (D.obj a).hom S.hom))

variable [IsFiltered J]

/-- **The points of the products are the pairs of points.** -/
theorem bijective_productDiagram (B : CommAlgCat.{u} k) :
    Function.Bijective fun x :
        (colimit (productDiagram D S ⋙ Scheme.schemePoints (CommRingCat.of k))).obj B =>
      ((colimMap (Functor.whiskerRight (productDiagramFst D S)
          (Scheme.schemePoints (CommRingCat.of k)))).app B x,
        (colimit.desc (productDiagram D S ⋙ Scheme.schemePoints (CommRingCat.of k))
          ((Scheme.schemePoints (CommRingCat.of k)).mapCocone
            (Cocone.mk S (productDiagramSnd D S)))).app B x) := by
  let h := Scheme.schemePoints (CommRingCat.of k)
  have hc' := isColimitOfPreserves ((CategoryTheory.evaluation (CommAlgCat.{u} k) (Type u)).obj B)
    (colimit.isColimit (productDiagram D S ⋙ h))
  have hc := isColimitOfPreserves ((CategoryTheory.evaluation (CommAlgCat.{u} k) (Type u)).obj B)
    (colimit.isColimit (D ⋙ h))
  have h₁ (a : J) (x : (algSpec (CommRingCat.of k)).obj (op B) ⟶ (productDiagram D S).obj a) :
      (colimMap (Functor.whiskerRight (productDiagramFst D S) h)).app B
        ((colimit.ι (productDiagram D S ⋙ h) a).app B x) =
      (colimit.ι (D ⋙ h) a).app B (x ≫ (productDiagramFst D S).app a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (ι_colimMap (Functor.whiskerRight (productDiagramFst D S) h) a) B) x
  have h₂ (a : J) (x : (algSpec (CommRingCat.of k)).obj (op B) ⟶ (productDiagram D S).obj a) :
      (colimit.desc (productDiagram D S ⋙ h)
          (h.mapCocone (Cocone.mk S (productDiagramSnd D S)))).app B
        ((colimit.ι (productDiagram D S ⋙ h) a).app B x) =
      x ≫ (productDiagramSnd D S).app a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (colimit.ι_desc (h.mapCocone (Cocone.mk S (productDiagramSnd D S))) a) B) x
  have h₃ {a b : J} (f : a ⟶ b)
      (x y : (algSpec (CommRingCat.of k)).obj (op B) ⟶ (productDiagram D S).obj a)
      (e₁ : (x ≫ (productDiagramFst D S).app a) ≫ D.map f =
        (y ≫ (productDiagramFst D S).app a) ≫ D.map f)
      (e₂ : x ≫ (productDiagramSnd D S).app a = y ≫ (productDiagramSnd D S).app a) :
      x ≫ (productDiagram D S).map f = y ≫ (productDiagram D S).map f := by
    rw [Category.assoc, Category.assoc, ← (productDiagramFst D S).naturality f] at e₁
    have hs (w : (algSpec (CommRingCat.of k)).obj (op B) ⟶ (productDiagram D S).obj a) :
        (w ≫ (productDiagram D S).map f) ≫ (productDiagramSnd D S).app b =
          w ≫ (productDiagramSnd D S).app a := by
      rw [Category.assoc, (productDiagramSnd D S).naturality f]
      exact congrArg (w ≫ ·) (Category.comp_id _)
    exact Over.OverMorphism.ext (pullback.hom_ext (congrArg Over.Hom.left e₁)
      (congrArg Over.Hom.left ((hs x).trans (e₂.trans (hs y).symm))))
  constructor
  · intro x y hxy
    obtain ⟨a, x', y', rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc' x y
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hxy
    obtain ⟨b, f, e⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc _ _).1
      ((h₁ a x').symm.trans (e₁.trans (h₁ a y')))
    exact (Types.FilteredColimit.isColimit_eq_iff' hc' _ _).2
      ⟨b, f, h₃ f x' y' e ((h₂ a x').symm.trans (e₂.trans (h₂ a y')))⟩
  · rintro ⟨z, s⟩
    obtain ⟨a, z', rfl⟩ := Types.jointly_surjective_of_isColimit hc z
    let w : (algSpec (CommRingCat.of k)).obj (op B) ⟶ (productDiagram D S).obj a :=
      Over.homMk (pullback.lift (Over.Hom.left z') (Over.Hom.left s)
        ((Over.w z').trans (Over.w s).symm)) ((pullback.lift_snd_assoc _ _ _ _).trans (Over.w s))
    refine ⟨(colimit.ι (productDiagram D S ⋙ h) a).app B w, Prod.ext ((h₁ a w).trans ?_)
      ((h₂ a w).trans (Over.OverMorphism.ext (pullback.lift_snd _ _ _)))⟩
    exact congrArg ((colimit.ι (D ⋙ h) a).app B) (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- **Points of a base change of an ind-scheme.**  Over a full subcategory of algebras let the
points of a prestack `X` be those of the colimit of a filtered diagram of schemes.  The points of
the base change of `X` to the affine prestack of an object `R` are then those of the colimit of
the products with `Spec R`, compatibly with the points of `Spec R`. -/
theorem exists_indSchemePoints {P : ObjectProperty (CommAlgCat.{u} k)} (R : P.FullSubcategory)
    {X : Prestack k}
    {eX : (restrictedPoints X (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) :
      SSet.{u + 1}) ⟶ nerve (P.ι ⋙ colimit (D ⋙ Scheme.schemePoints (CommRingCat.of k))).Elements}
    (heX : InfinityCat.IsEquivalenceOver (restrictedPoints.base _ _)
      (nerveMap (CategoryOfElements.π
        (P.ι ⋙ colimit (D ⋙ Scheme.schemePoints (CommRingCat.of k))))) eX)
    (f : X ⟶ Prestack.point k)
    (g : Prestack.Spec ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)) ⟶ Prestack.point k)
    {b : (restrictedPoints (Prestack.fibreProduct f g)
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
      restrictedPoints _ (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)}
    (hb : b ≫ (restrictedPoints _ _).ι = (restrictedPoints _ _).ι ≫
      Hom.points (Prestack.fibreProduct.snd f g) ▷ _)
    (x : (restrictedPoints (Prestack.Spec ((nerveMap P.ι ≫
        animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)))
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) _⦋0⦌)
    (hx : (restrictedPoints.point _ _).app _ x = Prestack.Spec.identityPoint
      ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)))
    (hv : (restrictedPoints.base _ _).app _ x = ComposableArrows.mk₀ R) :
    let S := (algSpec (CommRingCat.of k)).obj (op R.obj)
    let h := Scheme.schemePoints (CommRingCat.of k)
    ∃ (e₀ : (restrictedPoints (Prestack.Spec ((nerveMap P.ι ≫
          animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)))
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
        nerve (P.ι ⋙ h.obj S).Elements)
      (e : (restrictedPoints (Prestack.fibreProduct f g)
          (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
        nerve (P.ι ⋙ colimit (productDiagram D S ⋙ h)).Elements),
      InfinityCat.IsEquivalenceOver (restrictedPoints.base _ _)
        (nerveMap (CategoryOfElements.π (P.ι ⋙ h.obj S))) e₀ ∧
      e₀.app _ x = specIdentityVertex R ∧
      InfinityCat.IsEquivalenceOver (restrictedPoints.base _ _)
        (nerveMap (CategoryOfElements.π (P.ι ⋙ colimit (productDiagram D S ⋙ h)))) e ∧
      e ≫ nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι
        (colimit.desc (productDiagram D S ⋙ h)
          (h.mapCocone (Cocone.mk S (productDiagramSnd D S)))))) = b ≫ e₀ := by
  intro S h
  obtain ⟨e₀, he₀, he₀', hev⟩ := exists_isEquivalenceOver_specPoints R x hx hv
  have hX : SSet.leftFibrations
      (restrictedPoints.base X (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_fibreProduct _ _)
      X.property
  have := hX.innerFibration
  have : Quasicategory (restrictedPoints X
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration
      (restrictedPoints.base X (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k))
  obtain ⟨e, he, he', heb⟩ := exists_isEquivalence_productPoints heX.isEquivalence heX.1 f g hb
    he₀ he₀'.1 (Functor.whiskerLeft P.ι (colimMap (Functor.whiskerRight (productDiagramFst D S) h)))
    (Functor.whiskerLeft P.ι (colimit.desc (productDiagram D S ⋙ h)
      (h.mapCocone (Cocone.mk S (productDiagramSnd D S)))))
    (fun B => bijective_productDiagram D S B.obj)
  have hp : SSet.leftFibrations (restrictedPoints.base (Prestack.fibreProduct f g)
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _) (Prestack.fibreProduct f g).property
  exact ⟨e₀, e, he₀', hev, he.isEquivalenceOver
      (leftFibrations.isCoCartesianFibration hp)
      (leftFibrations.isCoCartesianFibration (leftFibrations_nerveMap_π_small _)) he', heb⟩

end DerivedGeometry

end
