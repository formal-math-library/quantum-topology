import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Compatibility
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Basic

/-!
# The functors to families of pieces in another universe

The maps from the nerves of little discs and of discs and open subsets to families of pieces of
the universe `w`.  They lie over pointed finite sets, and the second agrees with the functor of
open pieces on tuples of open subsets.

## Main definitions

* `FactorizationHomology.FrOp.upNerveMapOf`, `Canon.LittleDiscs.upToFrOp`,
  `Canon.DiscsAndOpens.upToFrOp`.

## Main results

* `Canon.LittleDiscs.upToFrOp_proj`, `Canon.DiscsAndOpens.upToFrOp_proj`.
* `Canon.DiscsAndOpens.upToFrOp_ofOpens`.
-/

universe w

open CategoryTheory MonoidalCategory Opposite Simplicial
open InfinityCat InfinityCat.Rectification

noncomputable section

namespace FactorizationHomology.FrOp

variable {n : ℕ} {C : Type} [EnrichedCategory SSet.{0} C]

/-- The map of coherent nerves of a simplicial functor into families of pieces, in the
universe `w`. -/
def upNerveMapOf (F : EnrichedFunctor SSet.{0} C (FrFam.{0} n)) :
    SSet.uliftFunctor.{w, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)) ⟶
      FrOp.{w} n where
  app d := ↾fun S ↦ EnrichedFunctor.comp SSet.{0} ((nerveMapOf F).app d S.down)
    CubeCollage.liftFunctor
  naturality d d' f := by
    ext S
    rfl

/-- The map of nerves of a pointwise functor lies over pointed finite sets in every universe. -/
theorem upNerveMapOf_proj (P : Canon.CoherentProjection C Canon.SegalGamma)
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
    upNerveMapOf.{w} (FrFam.pointwiseFunctor (fun X ↦ FrFam.of (piece X)) map restrict map_id
      map_comp) ≫ FrOp.proj n = SSet.uliftFunctor.map P.toNerve ≫ segalNerve.{w} := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun S ↦ ?_
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j h ↦ heq_of_eq ?_
  refine (congrArg (FrFam.indexFunctor n).map
    ((CoherentNerve.underlying_map _ _).trans (FrFam.homEquiv'_symm_eq _))).trans ?_
  exact hindex _ _

end FactorizationHomology.FrOp

namespace Canon

open FactorizationHomology (FrFam FrOp)

namespace LittleDiscs

/-- The map from the nerve of little discs to families of pieces, in the universe `w`. -/
def upToFrOp (n : ℕ) : SSet.uliftFunctor.{w, 0}.obj (nerve n) ⟶ FrOp.{w} n :=
  FrOp.upNerveMapOf (toFrFam n)

theorem upToFrOp_proj (n : ℕ) :
    upToFrOp.{w} n ≫ FrOp.proj n = SSet.uliftFunctor.map (toGamma n) ≫ segalNerve.{w} :=
  FrOp.upNerveMapOf_proj (projection n) _ frFamMap (fun _ _ _ ↦ rfl)
    (fun X _ t ↦ RectilinearFamily.toBalls_id X.index t)
    (fun f g t ↦ RectilinearFamily.toBalls_comp f g t)
    fun f t ↦ RectilinearFamily.index_toBalls f t

end LittleDiscs

namespace DiscsAndOpens

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : FramedSubmanifold n E) (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- The map from the nerve of discs and open subsets to families of pieces, in the
universe `w`. -/
def upToFrOp : SSet.uliftFunctor.{w, 0}.obj (nerve M) ⟶ FrOp.{w} n :=
  FrOp.upNerveMapOf (toFrFam M L hL)

theorem upToFrOp_proj : upToFrOp.{w} M L hL ≫ FrOp.proj n =
    SSet.uliftFunctor.map (toGamma M).toNerve ≫ segalNerve.{w} :=
  FrOp.upNerveMapOf_proj (toGamma M) (fun x ↦ piece L hL x.obj)
    (frFamMap L hL) (fun _ f t ↦ pieceHom_comap L hL f _ t)
    (fun x _ t ↦ pieceHom_id L hL x.obj t) (fun f g t ↦ pieceHom_comp L hL f g t)
    fun f t ↦ index_pieceHom L hL f t

/-- On a chain of tuples of open subsets the map is the chain of open pieces. -/
theorem upToFrOp_ofOpens {d : SimplexCategoryᵒᵖ}
    (c : (CategoryTheory.nerve (OpenTuple M.carrier)).obj d) :
    (upToFrOp.{w} M L hL).app d (ULift.up ((ofOpens M).ofNerve.app d c)) =
      (FrOp.ofNerve n).app d (c ⋙ OpenTuple.piecesFunctor.{w} M L hL) := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) fun x y ↦ (Category.comp_id _).trans ?_
  refine SSet.hom_ext fun d' ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine (TopCat.toSSetObjEquiv _ d').injective (ContinuousMap.ext fun t ↦ ?_)
  exact (FrFam.simplexMap_constSimplex _ d' t).symm

end DiscsAndOpens

end Canon
