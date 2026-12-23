import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.HigherFusion.Condensation.Proofs.Presheaves.Enrichment
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherFusion.Condensation.EnrichedNerveSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections

/-!
# The Segal conditions of the category of a family over a base

At each index the morphisms of the enriched category of a family over a base are the fibre, over
the projection, of composition with the structure map on the level `(0, k)` of exponentials.  So
over an injectively fibrant n-uple Segal base, and for members which are injectively fibrant over
it and are n-uple Segal spaces, the morphisms form n-uple Segal spaces with Kan levels.

## Main results

* `HigherFusion.Condensation.kanComplex_mapsAlongLevels_obj`
* `HigherFusion.Condensation.isNUpleSegal_mapsAlongLevels`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift toUnit)

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ}

/-- A levelwise pullback of n-uple Segal spaces along a levelwise fibration has Kan levels and is
an n-uple Segal space. -/
theorem isNUpleSegal_of_isPullback {W X Y Z : NUpleSimplicialSpace.{u} n} {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : ∀ k, IsPullback (a.app k) (b.app k) (f.app k) (g.app k))
    (hf : ∀ k, Fibration (f.app k)) (kX : ∀ k, SSet.KanComplex (X.obj k))
    (kY : ∀ k, SSet.KanComplex (Y.obj k)) (kZ : ∀ k, SSet.KanComplex (Z.obj k)) :
    (∀ k, SSet.KanComplex (W.obj k)) ∧
      (IsNUpleSegal X → IsNUpleSegal Y → IsNUpleSegal Z → IsNUpleSegal W) := by
  have kW : ∀ k, SSet.KanComplex (W.obj k) := fun k => by
    have := hf k
    have := kY k
    have := fibration_of_isPullback (sq k)
    exact isFibrant_of_fibration (b.app k)
  refine ⟨kW, fun hX hY hZ => ?_⟩
  have w : a ≫ f = b ≫ g := NatTrans.ext (funext fun k => (sq k).w)
  have kP : ∀ k, SSet.KanComplex ((hoPullbackFunctor f g).obj k) := fun k => by
    have := kX k
    have := kY k
    have := kZ k
    exact kanComplex_hoPullback (f.app k) (g.app k)
  refine (isNUpleSegal_iff_of_levelwise (hoPullbackFunctor.lift w) kW kP fun k => ?_).2
    fun i k => isSegalSpace_hoPullbackFunctor (Functor.whiskerLeft (sliceFunctor i k).op f)
      (Functor.whiskerLeft (sliceFunctor i k).op g) (hX i k) (hZ i k) (hY i k)
  have := hf k
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (sq k)

/-- The level `(0, k)` of an exponential as maps out of a product with a shape. -/
noncomputable def rowIso (E Z : MultiSimplicialSpace.{u} (n + 1)) (k : (MultiSimplex n)ᵒᵖ) :
    mapSpace (E ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop))) Z ≅
      (diagramExp E Z).obj (op ((zeroFirst n).obj k.unop)) :=
  (mapSpace.diagramExpIso E _ Z).symm ≪≫ mapSpace.evalUliftCorep _ _

/-- The identification is natural in the index. -/
theorem rowIso_map (E Z : MultiSimplicialSpace.{u} (n + 1)) {k k' : (MultiSimplex n)ᵒᵖ}
    (φ : k ⟶ k') :
    mapSpace.precomp (E ◁ mapSpace.uliftCorepMap ((zeroFirst n).map φ.unop).op) Z ≫
        (rowIso E Z k').hom =
      (rowIso E Z k).hom ≫ (diagramExp E Z).map ((zeroFirst n).map φ.unop).op := by
  have h := mapSpace.diagramExpIso_precomp
    (mapSpace.uliftCorepMap ((zeroFirst n).map φ.unop).op) E Z
  have e := mapSpace.precomp_uliftCorepMap ((zeroFirst n).map φ.unop).op (diagramExp E Z)
  simp only [rowIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, ← e, ← cancel_epi (mapSpace.diagramExpIso E _ Z).hom,
    Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]

/-- The identification is natural in the target. -/
theorem rowIso_postcomp (E : MultiSimplicialSpace.{u} (n + 1))
    {Z Z' : MultiSimplicialSpace.{u} (n + 1)} (g : Z ⟶ Z') (k : (MultiSimplex n)ᵒᵖ) :
    mapSpace.postcomp _ g ≫ (rowIso E Z' k).hom =
      (rowIso E Z k).hom ≫ ((ihom E).map g).app (op ((zeroFirst n).obj k.unop)) := by
  have h := diagramExpIso_map g E (mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop)))
  have e := mapSpace.postcomp_evalUliftCorep (op ((zeroFirst n).obj k.unop)) ((ihom E).map g)
  simp only [rowIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, ← e, ← cancel_epi (mapSpace.diagramExpIso E _ Z).hom,
    Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]

variable {B : MultiSimplicialSpace.{u} (n + 1)} (x y : Over B)

/-- Regrouping the product with a shape and a simplex. -/
def levelShapeAssoc (E : MultiSimplicialSpace.{u} (n + 1)) (k : MultiSimplex n)
    (l : SimplexCategory) :
    (E ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k))) ⋙ tensorRight (SSet.stdSimplex.obj l) ≅
      E ⊗ (levelShape n).obj (k, l) :=
  NatIso.ofComponents (fun j => α_ _ _ _) fun {i j} a => by
    ext m z
    rfl

/-- A map of degrees acts on the shapes through the simplex alone. -/
theorem levelShape_map_right (k : MultiSimplex n) {l l' : SimplexCategory} (ψ : l ⟶ l') :
    (levelShape.{u} n).map ((𝟙 k, ψ) : (k, l) ⟶ (k, l')) =
      mapSpace.uliftCorep (op ((zeroFirst n).obj k)) ◁
        (Functor.const _).map (SSet.stdSimplex.map ψ) := by
  have e : mapSpace.uliftCorepMap.{u} ((zeroFirst n).map (𝟙 k)).op = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, op_id]
    ext j m ⟨f⟩
    exact ULift.ext _ _ (Category.id_comp f)
  change (mapSpace.uliftCorepMap ((zeroFirst n).map (𝟙 k)).op ⊗ₘ _) = _
  rw [e, id_tensorHom]
  rfl

/-- A map of indices acts on the shapes through the simplices of shape `(0, k)` alone. -/
theorem levelShape_map_left {k k' : MultiSimplex n} (φ : k ⟶ k') (l : SimplexCategory) :
    (levelShape.{u} n).map ((φ, 𝟙 l) : (k, l) ⟶ (k', l)) =
      mapSpace.uliftCorepMap ((zeroFirst n).map φ).op ▷
        (Functor.const _).obj (SSet.stdSimplex.obj l) := by
  have e : (Functor.const (MultiSimplex (n + 1))ᵒᵖ).map (SSet.stdSimplex.{u}.map (𝟙 l)) = 𝟙 _ :=
    (congrArg _ (SSet.stdSimplex.map_id l)).trans ((Functor.const _).map_id _)
  exact (congrArg (mapSpace.uliftCorepMap ((zeroFirst n).map φ).op ⊗ₘ ·) e).trans
    (tensorHom_id _ _)

/-- The morphisms as maps out of the products with the shapes. -/
def mapsAlongForget (k : (MultiSimplex n)ᵒᵖ) :
    (mapsAlongLevels x y).obj k ⟶
      mapSpace (x.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop))) y.left where
  app l := ↾fun f => (levelShapeAssoc x.left k.unop l.unop).hom ≫ f.1
  naturality l l' θ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    refine (congrArg (fun g => (levelShapeAssoc x.left k.unop l'.unop).hom ≫ (x.left ◁ g) ≫ f.1)
      (levelShape_map_right k.unop θ.unop)).trans (NatTrans.ext (funext fun j => ?_))
    refine SSet.hom_ext fun m => ?_
    ext z
    rfl

/-- The structure map of the products of the source with the shapes. -/
abbrev alongBase (k : (MultiSimplex n)ᵒᵖ) :
    x.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop)) ⟶ B :=
  fst _ _ ≫ x.hom

/-- The morphisms at an index are the fibre of composition with the structure map. -/
theorem isPullback_mapsAlongForget (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback (mapsAlongForget x y k) (SSet.stdSimplex.isTerminalObj₀.from _)
      (mapSpace.postcomp _ y.hom) (mapPoint (alongBase x k)) := by
  have key : ∀ (l : SimplexCategoryᵒᵖ) (t : (Δ[0] : SSet.{u}).obj l),
      (mapPoint (alongBase x k)).app l t = (levelShapeAssoc x.left k.unop l.unop).hom ≫
        fst _ _ ≫ x.hom := fun l t => by
    refine NatTrans.ext (funext fun j => SSet.hom_ext fun m => ?_)
    ext z
    rfl
  refine isPullback_of_forall_app (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_)
    (fun l f g h _ => Subtype.ext ((cancel_epi (levelShapeAssoc x.left k.unop l.unop).hom).1 h))
    fun l φ t h => ⟨⟨(levelShapeAssoc x.left k.unop l.unop).inv ≫ φ, ?_⟩,
      Iso.hom_inv_id_assoc (levelShapeAssoc x.left k.unop l.unop) φ, point_obj_ext _ _⟩
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) f.2)).trans
      (key l ((SSet.stdSimplex.isTerminalObj₀.from _).app l f)).symm
  · have h' : φ ≫ y.hom = (mapPoint (alongBase x k)).app l t := h
    exact (Category.assoc _ _ _).trans ((congrArg
      ((levelShapeAssoc x.left k.unop l.unop).inv ≫ ·) (h'.trans (key l t))).trans
      (Iso.inv_hom_id_assoc _ _))

/-- The morphisms as a part of the level `(0, k)` of the exponentials. -/
noncomputable def mapsAlongToRow :
    mapsAlongLevels x y ⟶ (NUpleSimplicialSpace.curry (diagramExp x.left y.left)).obj (op ⦋0⦌) where
  app k := mapsAlongForget x y k ≫ (rowIso x.left y.left k).hom
  naturality k k' φ := by
    have h : (mapsAlongLevels x y).map φ ≫ mapsAlongForget x y k' = mapsAlongForget x y k ≫
        mapSpace.precomp (x.left ◁ mapSpace.uliftCorepMap ((zeroFirst n).map φ.unop).op)
          y.left := by
      refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
      refine (congrArg (fun g => (levelShapeAssoc x.left k'.unop l.unop).hom ≫ (x.left ◁ g) ≫ f.1)
        (levelShape_map_left φ.unop l.unop)).trans ?_
      refine NatTrans.ext (funext fun j => SSet.hom_ext fun m => ?_)
      ext z
      rfl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (rowIso x.left y.left k').hom) h).trans
      (((Category.assoc _ _ _).trans (congrArg (mapsAlongForget x y k ≫ ·)
        (rowIso_map x.left y.left φ))).trans (Category.assoc _ _ _).symm))

/-- The projection to the base as a point of the level `(0, k)` of the exponential. -/
noncomputable def mapsAlongPoint :
    (Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶
      (NUpleSimplicialSpace.curry (diagramExp x.left B)).obj (op ⦋0⦌) where
  app k := mapPoint (alongBase x k) ≫ (rowIso x.left B k).hom
  naturality k k' φ := by
    refine (Category.id_comp _).trans (Eq.trans ?_ ((congrArg (mapPoint (alongBase x k) ≫ ·)
      (rowIso_map x.left B φ)).trans (Category.assoc _ _ _).symm))
    rw [← Category.assoc, mapPoint_precomp]
    congr 2

/-- The morphisms to the point. -/
def mapsAlongUnit :
    mapsAlongLevels x y ⟶ (Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{u}) where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Composition with the structure map on the levels `(0, k)` of exponentials. -/
noncomputable def rowPostcomp :
    (NUpleSimplicialSpace.curry (diagramExp x.left y.left)).obj (op ⦋0⦌) ⟶
      (NUpleSimplicialSpace.curry (diagramExp x.left B)).obj (op ⦋0⦌) where
  app k := ((ihom x.left).map y.hom).app (op ((zeroFirst n).obj k.unop))
  naturality _ _ _ := ((ihom x.left).map y.hom).naturality _

/-- The morphisms are the fibre of composition with the structure map on exponentials. -/
theorem isPullback_mapsAlongToRow (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback ((mapsAlongToRow x y).app k) ((mapsAlongUnit x y).app k)
      ((rowPostcomp x y).app k) ((mapsAlongPoint x).app k) :=
  (isPullback_mapsAlongForget x y k).of_iso (Iso.refl _) (rowIso x.left y.left k) (Iso.refl _)
    (rowIso x.left B k) (by simp [mapsAlongToRow]) (by simp [mapsAlongUnit])
    (rowIso_postcomp x.left y.hom k) (Category.id_comp _).symm

variable {x y} (hy : IsInjectiveFibration y.hom) (hB : IsInjectivelyFibrant B)

include hy hB

/-- The morphisms have Kan levels. -/
theorem kanComplex_mapsAlongLevels_obj (k : (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((mapsAlongLevels x y).obj k) :=
  (isNUpleSegal_of_isPullback (isPullback_mapsAlongToRow x y)
    (fun _ => (isInjectiveFibration_ihom_map _ hy x.left).fibration_app _)
    (fun _ => (isInjectivelyFibrant_diagramExp x.left
      (hy.isInjectivelyFibrant hB)).kanComplex_obj _)
    (fun _ => kanComplex_stdSimplex_zero)
    fun _ => (isInjectivelyFibrant_diagramExp x.left hB).kanComplex_obj _).1 k

/-- The morphisms form an n-uple Segal space. -/
theorem isNUpleSegal_mapsAlongLevels (hyS : IsNUpleSegal (n := n + 1) y.left)
    (hBS : IsNUpleSegal (n := n + 1) B) : IsNUpleSegal (mapsAlongLevels x y) := by
  have hrow : ∀ {Z : MultiSimplicialSpace.{u} (n + 1)}, IsInjectivelyFibrant Z →
      IsNUpleSegal (n := n + 1) Z →
      IsNUpleSegal ((NUpleSimplicialSpace.curry (diagramExp x.left Z)).obj (op ⦋0⦌)) :=
    fun {Z} hZ hS i m => by
    rw [NUpleSimplicialSpace.slice_curry_obj]
    exact Bridge.isSegalSpace_of_canon
      (MultiSimplicialSpace.isSegalSpace_direction_diagramExp
        ⟨fun k => hZ.kanComplex_obj k, fun i k => Bridge.canon_isSegalSpace (hS i k)⟩ hZ x.left _ _)
  have := kanComplex_stdSimplex_zero.{u}
  exact (isNUpleSegal_of_isPullback (isPullback_mapsAlongToRow x y)
    (fun _ => (isInjectiveFibration_ihom_map _ hy x.left).fibration_app _)
    (fun _ => (isInjectivelyFibrant_diagramExp x.left
      (hy.isInjectivelyFibrant hB)).kanComplex_obj _)
    (fun _ => kanComplex_stdSimplex_zero)
    fun _ => (isInjectivelyFibrant_diagramExp x.left hB).kanComplex_obj _).2
      (hrow (hy.isInjectivelyFibrant hB) hyS) (fun _ _ => isSegalSpace_const (Δ[0] : SSet.{u}))
      (hrow hB hBS)

end HigherFusion.Condensation
