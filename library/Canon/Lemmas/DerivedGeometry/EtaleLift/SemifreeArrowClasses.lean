import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsNerve
import Canon.Lemmas.DerivedGeometry.EtaleLift.StrictSections
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.FullInclusionClasses
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.StrictArrows

/-!
# Classes of squares of semifree algebras

When the comparison with animated algebras is an equivalence, two commutative squares of semifree
algebras have the same class in the homotopy category of arrows as soon as their squares of
functors of points have.

## Main results

* `DerivedGeometry.strictArrows_toPresheaves`: on squares the comparison is the functor of points.
* `DerivedGeometry.nerveClasses_map_eq_of_semifreePoints`: the reflection.
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace InfinityCat

/-- The values of chains of arrows commute with functors. -/
theorem arrowsEvaluation_naturality {X Y : Type u} [Category.{w} X] [Category.{w} Y]
    (F : X ⥤ Y) :
    arrowsEvaluation X ≫ nerveMap F =
      ((Δ[1] : SSet.{max u w}) ◁ nerveMap F.mapArrow) ≫ arrowsEvaluation Y := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have key : ∀ {t : Fin 2} (a : Arrow X),
      F.obj ((ComposableArrows.mk₁ a.hom).obj t) =
        (ComposableArrows.mk₁ (F.mapArrow.obj a).hom).obj t := fun {t} a => by
    fin_cases t <;> rfl
  refine CategoryTheory.Functor.hext (fun i => key _) fun i j g => ?_
  let p : Fin (d.unop.len + 1) →o Fin 2 := SSet.stdSimplex.asOrderHom x.1
  have main : ∀ {t t' : Fin 2} (ht : t ⟶ t') {a b : Arrow X} (φ : a ⟶ b),
      F.map ((ComposableArrows.mk₁ a.hom).map ht ≫
        (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ a.hom)
          (G := ComposableArrows.mk₁ b.hom) φ.left φ.right φ.w.symm).app t') ≍
      (ComposableArrows.mk₁ (F.mapArrow.obj a).hom).map ht ≫
        (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ (F.mapArrow.obj a).hom)
          (G := ComposableArrows.mk₁ (F.mapArrow.obj b).hom) (F.mapArrow.map φ).left
          (F.mapArrow.map φ).right (F.mapArrow.map φ).w.symm).app t' := by
    rintro t t' ht a b φ
    have hle := leOfHom ht
    fin_cases t <;> fin_cases t'
    · exact heq_of_eq ((F.map_comp _ _).trans (congrArg (· ≫ _) (F.map_id _)))
    · exact heq_of_eq (F.map_comp _ _)
    · exact absurd hle (by decide)
    · exact heq_of_eq ((F.map_comp _ _).trans (congrArg (· ≫ _) (F.map_id _)))
  exact main (p.monotone.functor.map g) ((x.2 : ComposableArrows (Arrow X) d.unop.len).map g)

end InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- On chains of squares the comparison with functors to spaces is the functor of points. -/
theorem strictArrows_toPresheaves :
    CoherentNerve.strictArrows (SemifreeObj k) ≫ (ihom (Δ[1] : SSet.{u + 1})).map (toPresheaves k) =
      nerveMap (semifreePoints k).mapArrow ≫ arrowPresheaves (PolynomialAlgebraCat k) := by
  refine (curry_natural_right _ _).symm.trans (Eq.trans ?_ (curry_natural_left _ _))
  refine congrArg curry ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ofNerve_toPresheaves k)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (InfinityCat.arrowsEvaluation_naturality (semifreePoints k))).trans (Category.assoc _ _ _))

variable {k}

/-- Squares of semifree algebras with the same class of points have the same class. -/
theorem nerveClasses_map_eq_of_semifreePoints
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {p q : Arrow (SemifreeObj k)} (a b : p ⟶ q)
    (h : (arrowClasses (PolynomialAlgebraCat k)).map ((semifreePoints k).mapArrow.map a) =
      (arrowClasses (PolynomialAlgebraCat k)).map ((semifreePoints k).mapArrow.map b)) :
    (InfinityCat.nerveClasses (CoherentNerve.strictArrows (SemifreeObj k))).map a =
      (InfinityCat.nerveClasses (CoherentNerve.strictArrows (SemifreeObj k))).map b := by
  have hι : toAnimated k ≫ animatedAlgebras.ι k = toPresheaves k := Subcomplex.lift_ι _ _
  let G := CoherentNerve.strictArrows (SemifreeObj k) ≫
    (ihom (Δ[1] : SSet.{u + 1})).map (toAnimated k)
  have hG : ∀ c : p ⟶ q, (InfinityCat.nerveClasses
      (G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k))).map c ≍
      (arrowClasses (PolynomialAlgebraCat k)).map ((semifreePoints k).mapArrow.map c) := fun c => by
    rw [show G ≫ (ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k) =
        nerveMap (semifreePoints k).mapArrow ≫ arrowPresheaves (PolynomialAlgebraCat k) from
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (((ihom (Δ[1] : SSet.{u + 1})).map_comp _ _).symm.trans
          (congrArg (ihom (Δ[1] : SSet.{u + 1})).map hι))).trans (strictArrows_toPresheaves k))]
    exact InfinityCat.homMk_map_heq (arrowPresheaves (PolynomialAlgebraCat k))
      ((nerve.edgeMk c).map (nerveMap (semifreePoints k).mapArrow))
      _ (nerveMap_app_mk₁ _ _)
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have hc : (InfinityCat.nerveClasses G).map a = (InfinityCat.nerveClasses G).map b :=
    ((SSet.isFullInclusion_infinityCat_fullSubcomplex _).ihom _).homMk_eq_of_map
      (e := (nerve.edgeMk a).map G) (e' := (nerve.edgeMk b).map G)
      (eq_of_heq ((hG a).trans ((heq_of_eq h).trans (hG b).symm)))
  have := hT.1
  have := InfinityCat.isEquivalence_hoFunctor_map (hT.ihom_map (Δ[1] : SSet.{u + 1}))
  exact (hoFunctor.map ((ihom (Δ[1] : SSet.{u + 1})).map (toAnimated k))).toFunctor.map_injective hc

end DerivedGeometry

end
