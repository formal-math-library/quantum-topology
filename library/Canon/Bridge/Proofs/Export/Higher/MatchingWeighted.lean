import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Canon.HigherCat.NUple
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

/-!
# Reedy fibrancy and restriction along monomorphisms of discrete simplicial spaces

The space of maps out of a discrete simplicial space is the weighted limit with that simplicial set
as weight, so restriction to the boundary of a simplex is the matching map. Hence a discretely
fibrant simplicial space is Reedy fibrant for the Kan fibrations. Everything here is over the
universe-polymorphic copy of the older part of the library, which cannot be imported together with the files
beneath `Canon.Bridge.Proofs.Export.Higher.ReedyFibrant`.

## Main results

* `Export.MatchingWeighted.isReedyFibrantFor`
* `Export.MatchingWeighted.isReedyFibrantFor_slice`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Export.MatchingWeighted

variable {X : SimplicialObject SSet.{u}} {W : SimplexCategoryᵒᵖ ⥤ Type} {K : SSet.{u}}
  (e : ∀ j, W.obj j ≃ K.obj j)
  (he : ∀ ⦃i j⦄ (f : i ⟶ j) (x : W.obj i), e j (W.map f x) = K.map f (e i x))

/-- Evaluation of a mapping space out of a discrete simplicial space at a simplex. -/
noncomputable def evalAt (X : SimplicialObject SSet.{u}) {j : SimplexCategoryᵒᵖ} (x : K.obj j) :
    Canon.mapSpace (Canon.discreteSpace K) X ⟶ X.obj j where
  app l := ↾fun α ↦ (α.app j).app l (x, Canon.mapSpace.idSimplex l)
  naturality l l' a := by
    ext α
    refine Eq.trans ?_ (NatTrans.naturality_apply (α.app j) a _)
    exact congrArg (fun t ↦ (α.app j).app l' (x, t))
      (SSet.stdSimplex.objEquiv.injective
        ((Category.id_comp a.unop).trans (Category.comp_id a.unop).symm))

/-- Evaluation commutes with the simplicial operators. -/
theorem evalAt_map (X : SimplicialObject SSet.{u}) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j)
    (x : K.obj i) : evalAt X x ≫ X.map f = evalAt X (K.map f x) := by
  apply SSet.hom_ext
  intro l
  ext α
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) l)
    ((x, Canon.mapSpace.idSimplex l) : ((Canon.discreteSpace K).obj i).obj l × _)).symm

/-- The mapping space out of a discrete simplicial space as a weighted cone. -/
noncomputable def cone : WeightedCone W X :=
  WeightedCone.mk (Canon.mapSpace (Canon.discreteSpace K) X) (fun j x ↦ evalAt X (e j x))
    (fun i _ x f ↦ (evalAt_map X f (e i x)).trans (congrArg (evalAt X) (he f x).symm))

/-- The natural family of maps given by a weighted cone. -/
noncomputable def family (s : WeightedCone W X) :
    Canon.discreteSpace K ⋙ tensorRight s.pt ⟶ X where
  app _ :=
    { app := fun l ↦ ↾fun p ↦ (s.π ((e _).symm p.1)).app l p.2
      naturality := fun l l' a ↦ by
        ext ⟨x, t⟩
        exact NatTrans.naturality_apply (s.π ((e _).symm x)) a t }
  naturality i j f := by
    apply SSet.hom_ext
    intro l
    ext ⟨x, t⟩
    have h : (e j).symm (K.map f x) = W.map f ((e i).symm x) :=
      (e j).injective (by rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    refine (congrArg (fun y ↦ (WeightedCone.π s y).app l t) h).trans ?_
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (s.w ((e i).symm x) f) l) t).symm

/-- A map into the mapping space is determined by its evaluations. -/
theorem hom_ext {T : SSet.{u}} {a b : T ⟶ Canon.mapSpace (Canon.discreteSpace K) X}
    (h : ∀ j (x : K.obj j), a ≫ evalAt X x = b ≫ evalAt X x) : a = b := by
  refine Canon.mapSpace.homEquiv.injective (NatTrans.ext (funext fun j ↦ ?_))
  apply SSet.hom_ext
  intro l
  ext ⟨x, t⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j x) l) t

/-- The mapping space out of a discrete simplicial space is the weighted limit. -/
noncomputable def isLimit : (cone (X := X) e he).IsLimit where
  lift s := Canon.mapSpace.homEquiv.symm (family e he s)
  fac s p := by
    apply SSet.hom_ext
    intro l
    ext t
    refine (congrArg (fun y ↦ (WeightedCone.π s y).app l _) ((e p.fst).symm_apply_apply p.snd)).trans ?_
    exact congrArg ((WeightedCone.π s p.snd).app l) ((SSet.yonedaEquiv (n := l.unop)).apply_symm_apply t)
  uniq s m hm := by
    refine hom_ext fun j x ↦ ?_
    obtain ⟨y, rfl⟩ := (e j).surjective x
    refine (hm (Functor.elementsMk _ _ y)).trans ?_
    apply SSet.hom_ext
    intro l
    ext t
    refine Eq.symm ((congrArg (fun z ↦ (WeightedCone.π s z).app l _) ((e j).symm_apply_apply y)).trans ?_)
    exact congrArg ((WeightedCone.π s y).app l) ((SSet.yonedaEquiv (n := l.unop)).apply_symm_apply t)

/-- The comparison of the boundary of a simplex in two universes. -/
noncomputable def boundaryEquiv (a : ℕ) (j : SimplexCategoryᵒᵖ) :
    (∂Δ[a] : SSet.{0}).obj j ≃ (∂Δ[a] : SSet.{u}).obj j :=
  Equiv.subtypeEquiv (SSet.stdSimplex.objEquiv.trans SSet.stdSimplex.objEquiv.symm)
    fun _ ↦ Iff.rfl

/-- For a discretely fibrant simplicial space a map from a level to the limit weighted by the
boundary that restricts to the simplicial operators is a Kan fibration. -/
theorem fibration_of_restricts {X : SimplicialObject SSet.{u}}
    (hX : Canon.SimplicialSpace.IsDiscretelyFibrant X) (a : ℕ)
    [HasWeightedLimit (∂Δ[a] : SSet.{0}) X]
    (m : X.obj (op ⦋a⦌) ⟶ Functor.weightedLimObjObj (∂Δ[a] : SSet.{0}) X)
    (hm : ∀ ⦃j⦄ (σ : (∂Δ[a] : SSet.{0}).obj j),
      m ≫ Functor.weightedLimObjObjπ _ X σ = X.map (SSet.stdSimplex.objEquiv σ.val).op) :
    Fibration m := by
  let H := isLimit (X := X) (boundaryEquiv.{u} a) (fun _ _ _ _ ↦ rfl)
  let H' := Functor.isLimitWeightedLimCone (∂Δ[a] : SSet.{0}) X
  let i := H.conePointUniqueUpToIso H'
  have hf := hX (∂Δ[a] : SSet.Subcomplex Δ[a]).ι inferInstance
  rw [SSet.modelCategoryQuillen.fibration_iff] at hf ⊢
  refine (J.rlp.arrow_mk_iso_iff
    (Arrow.isoMk (Canon.SimplicialSpace.evalStd ⦋a⦌ X) i ?_)).1 hf
  refine Functor.weightedLimObjObj.hom_ext fun {j} σ ↦ ?_
  refine (Category.assoc _ _ _).trans ((congrArg _ (hm σ)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg _
    (IsLimit.conePointUniqueUpToIso_hom_comp H H' (Functor.elementsMk _ _ σ)).symm)
  apply SSet.hom_ext
  intro l
  ext α
  have h := Canon.SimplicialSpace.evalStd_naturality (SSet.stdSimplex.objEquiv σ.val) X
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h l) α).symm.trans ?_
  exact congrArg (fun t ↦ (α.app j).app l (t, Canon.mapSpace.idSimplex l))
    (SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv σ.val)))

/-- A discretely fibrant simplicial space is Reedy fibrant for the Kan fibrations: restriction
from the limit weighted by a simplex to the limit weighted by its boundary is a fibration. -/
theorem isReedyFibrantFor {Z : SimplicialObject SSet.{u}}
    (hX : Canon.SimplicialSpace.IsDiscretelyFibrant Z) :
    Z.IsReedyFibrantFor J.{u}.rlp := by
  intro A B i hi
  obtain ⟨a⟩ := hi
  refine ⟨inferInstance, inferInstance, ?_⟩
  let L := Functor.weightedLimObjObj (Δ[a] : SSet.{0}) Z
  let idσ : (Δ[a] : SSet.{0}).obj (op ⦋a⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let lev : Z.obj (op ⦋a⦌) ⟶ L :=
    (Functor.isLimitWeightedLimCone (Δ[a] : SSet.{0}) Z).lift
      (fun _ σ ↦ Z.map (SSet.stdSimplex.objEquiv σ).op) fun _ _ _ _ ↦ (Z.map_comp _ _).symm
  have hlev : ∀ ⦃j⦄ (σ : (Δ[a] : SSet.{0}).obj j),
      lev ≫ Functor.weightedLimObjObjπ _ Z σ = Z.map (SSet.stdSimplex.objEquiv σ).op :=
    fun _ σ ↦ (Functor.isLimitWeightedLimCone (Δ[a] : SSet.{0}) Z).fac _ _ σ
  let e : L ≅ Z.obj (op ⦋a⦌) :=
    { hom := Functor.weightedLimObjObjπ _ Z idσ
      inv := lev
      hom_inv_id := Functor.weightedLimObjObj.hom_ext fun {j} σ ↦ by
        rw [Category.assoc, hlev, Category.id_comp]
        refine ((Functor.weightedLimCone (Δ[a] : SSet.{0}) Z).w idσ
          (SSet.stdSimplex.objEquiv σ).op).trans ?_
        exact congrArg (fun τ ↦ Functor.weightedLimObjObjπ _ Z τ)
          (SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv σ)))
      inv_hom_id := (hlev idσ).trans ((congrArg Z.map rfl).trans (Z.map_id _)) }
  let flip : L ⟶ _ := Functor.weightedLimFlipObjMap (∂Δ[a] : SSet.Subcomplex (Δ[a] : SSet.{0})).ι Z
  have hf : Fibration (lev ≫ flip) := fibration_of_restricts hX a _ fun j σ ↦ by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (lev ≫ ·) (Functor.weightedLimObjObjMap_π _ Z σ)).trans ?_
    exact hlev σ.val
  rw [SSet.modelCategoryQuillen.fibration_iff] at hf
  exact (J.rlp.arrow_mk_iso_iff (Arrow.isoMk e.symm (Iso.refl _) (by
    exact (Category.comp_id _).symm))).1 hf

/-- The directions of an injectively fibrant multisimplicial space are Reedy fibrant. -/
theorem isReedyFibrantFor_slice {n : ℕ} {Y : HigherCat.NUpleSimplicialSpace.{u} n}
    (hY : Canon.IsInjectivelyFibrant Y) (i : Fin n) (k : Fin n → SimplexCategory) :
    (Y.slice i k).IsReedyFibrantFor J.{u}.rlp :=
  isReedyFibrantFor (Canon.MultiSimplicialSpace.isDiscretelyFibrant_direction hY i k)

end Export.MatchingWeighted
