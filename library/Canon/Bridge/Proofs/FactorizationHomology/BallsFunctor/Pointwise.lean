import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Lemmas.FactorizationHomology.FramedOperadFibre
import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps

/-!
# Simplicial functors into families of pieces, given pointwise

A simplicial functor with values in `FrFam n` is the same as a rule that turns a simplex of a
mapping space into a continuous family of morphisms, compatibly with restriction, identities and
composition at every point.

## Main definitions

* `FactorizationHomology.FrFam.pointwiseFunctor`, with `pointwiseFunctor_simplexMap`.
* `FactorizationHomology.FrOp.nerveMapOf`: the map of nerves of such a functor, with
  `nerveMapOf_comp_proj`: over pointed finite sets.
-/

universe w v

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {C : Type v} [EnrichedCategory SSet.{0} C]

/-- The family of morphisms of a composite of simplices of mapping objects is the pointwise
composite. -/
theorem FrFam.simplexMap_eComp {X Y Z : FrFam.{w} n} {d : SimplexCategoryᵒᵖ}
    (x : (SimplicialCategory.sHom X Y).obj d) (y : (SimplicialCategory.sHom Y Z).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    FrFam.simplexMap ((eComp SSet.{0} X Y Z).app d (x, y)) t =
      FrFam.simplexMap x t ≫ FrFam.simplexMap y t := by
  have hc : eComp SSet.{0} X Y Z = Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)) ≫ TopCat.toSSet.map (eComp TopCat X Y Z) := rfl
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d
    (x, y) with hw
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  rw [hc]
  change (eComp TopCat X Y Z) (TopCat.toSSetObjEquiv _ d w t) = _
  rw [← h1, ← h2]
  rfl

/-- The simplicial functor to families of pieces given by continuous families of morphisms over
the simplices of the mapping spaces. -/
def FrFam.pointwiseFunctor (obj : C → FrFam.{w} n)
    (map : ∀ {X Y : C} {L : SimplexCategoryᵒᵖ}, (X ⟶[SSet.{0}] Y).obj L →
      C(stdSimplex ℝ (Fin (L.unop.len + 1)), obj X ⟶ obj Y))
    (restrict : ∀ {X Y : C} {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L')
      (f : (X ⟶[SSet.{0}] Y).obj L) t,
      map ((X ⟶[SSet.{0}] Y).map u f) t = map f (stdSimplex.map u.unop t))
    (map_id : ∀ (X : C) (L : SimplexCategoryᵒᵖ) t,
      map ((eId SSet.{0} X).app L PUnit.unit) t = 𝟙 (obj X))
    (map_comp : ∀ {X Y Z : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L)
      (g : (Y ⟶[SSet.{0}] Z).obj L) t,
      map ((eComp SSet.{0} X Y Z).app L (f, g)) t = map f t ≫ map g t) :
    EnrichedFunctor SSet.{0} C (FrFam.{w} n) where
  obj := obj
  map X Y :=
    { app := fun L ↦ ↾fun f ↦ (TopCat.toSSetObjEquiv (TopCat.of (obj X ⟶ obj Y)) L).symm (map f)
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by
        apply (TopCat.toSSetObjEquiv _ L').injective
        ext t
        exact restrict u f t }
  map_id X := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
    apply (TopCat.toSSetObjEquiv _ L).injective
    ext t
    exact map_id X L t)
  map_comp X Y Z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    apply (TopCat.toSSetObjEquiv _ L).injective
    ext t
    obtain ⟨f, g⟩ := p
    refine (map_comp f g t).trans ?_
    refine Eq.trans ?_ (FrFam.simplexMap_eComp ((TopCat.toSSetObjEquiv _ L).symm (map f))
      ((TopCat.toSSetObjEquiv _ L).symm (map g)) t).symm
    rfl)

/-- The family of morphisms of a simplex under a pointwise functor. -/
theorem FrFam.pointwiseFunctor_simplexMap (obj : C → FrFam.{w} n)
    (map : ∀ {X Y : C} {L : SimplexCategoryᵒᵖ}, (X ⟶[SSet.{0}] Y).obj L →
      C(stdSimplex ℝ (Fin (L.unop.len + 1)), obj X ⟶ obj Y))
    (restrict : ∀ {X Y : C} {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L')
      (f : (X ⟶[SSet.{0}] Y).obj L) t,
      map ((X ⟶[SSet.{0}] Y).map u f) t = map f (stdSimplex.map u.unop t))
    (map_id : ∀ (X : C) (L : SimplexCategoryᵒᵖ) t,
      map ((eId SSet.{0} X).app L PUnit.unit) t = 𝟙 (obj X))
    (map_comp : ∀ {X Y Z : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L)
      (g : (Y ⟶[SSet.{0}] Z).obj L) t,
      map ((eComp SSet.{0} X Y Z).app L (f, g)) t = map f t ≫ map g t)
    {X Y : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L) :
    FrFam.simplexMap
        ((((FrFam.pointwiseFunctor obj map restrict map_id map_comp).map X Y).app L) f) =
      map f :=
  (TopCat.toSSetObjEquiv _ L).apply_symm_apply _

/-- The map of coherent nerves of a simplicial functor into families of pieces. -/
def FrOp.nerveMapOf {C : Type} [EnrichedCategory SSet.{0} C]
    (F : EnrichedFunctor SSet.{0} C (FrFam.{0} n)) :
    SimplicialNerve (ForgetEnrichment SSet.{0} C) ⟶ FrOp.{0} n where
  app _ := ↾fun S ↦ EnrichedFunctor.comp SSet.{0} S
    (F : EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} C) (FrFam.{0} n))
  naturality d d' f := by
    ext S
    rfl

/-- The map of nerves of a pointwise functor lies over pointed finite sets, when the morphisms
have the index maps of a projection. -/
theorem FrOp.nerveMapOf_comp_proj {C : Type} [EnrichedCategory SSet.{0} C]
    (P : Canon.CoherentProjection C Canon.SegalGamma)
    (piece : ∀ X : C, Fin (P.obj X).card → Piece n)
    (map : ∀ {X Y : C} {L : SimplexCategoryᵒᵖ}, (X ⟶[SSet.{0}] Y).obj L →
      C(stdSimplex ℝ (Fin (L.unop.len + 1)), FrFam.of (piece X) ⟶ FrFam.of.{0} (piece Y)))
    (restrict : ∀ {X Y : C} {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L')
      (f : (X ⟶[SSet.{0}] Y).obj L) t,
      map ((X ⟶[SSet.{0}] Y).map u f) t = map f (stdSimplex.map u.unop t))
    (map_id : ∀ (X : C) (L : SimplexCategoryᵒᵖ) t,
      map ((eId SSet.{0} X).app L PUnit.unit) t = 𝟙 (FrFam.of (piece X)))
    (map_comp : ∀ {X Y Z : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L)
      (g : (Y ⟶[SSet.{0}] Z).obj L) t,
      map ((eComp SSet.{0} X Y Z).app L (f, g)) t = map f t ≫ map g t)
    (hindex : ∀ {X Y : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L) t,
      FrFam.Hom.index (map f t) = (P.map f).toFun) :
    FrOp.nerveMapOf (FrFam.pointwiseFunctor (fun X ↦ FrFam.of (piece X)) map restrict map_id
      map_comp) ≫ FrOp.proj n =
      P.toNerve ≫ CategoryTheory.nerveMap InfinityCat.FinPtd.ofSegal.{0} := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j h ↦ heq_of_eq ?_
  change (FrFam.indexFunctor n).map ((CoherentNerve.underlying _).map
    (CoherentNerve.edgePath (CoherentNerve.up.{0} d.unop.len |>.obj i) _ _)) = _
  refine (congrArg (FrFam.indexFunctor n).map
    ((CoherentNerve.underlying_map _ _).trans (FrFam.homEquiv'_symm_eq _))).trans ?_
  exact hindex _ _

end FactorizationHomology
