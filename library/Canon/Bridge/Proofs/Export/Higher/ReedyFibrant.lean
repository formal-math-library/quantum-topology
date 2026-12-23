import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

/-!
# Reedy fibrancy and restriction along monomorphisms of discrete simplicial spaces

The space of maps out of a discrete simplicial space is the weighted limit with that simplicial set
as weight, so restriction to the boundary of a simplex is the matching map. Hence a simplicial
space whose matching maps are Kan fibrations is discretely fibrant in the older part of the library.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Export.ReedyFibrant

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
    refine (congrArg (fun y ↦ (WeightedCone.π s y).app l _)
      ((e p.fst).symm_apply_apply p.snd)).trans ?_
    exact congrArg ((WeightedCone.π s p.snd).app l)
      ((SSet.yonedaEquiv (n := l.unop)).apply_symm_apply t)
  uniq s m hm := by
    refine hom_ext fun j x ↦ ?_
    obtain ⟨y, rfl⟩ := (e j).surjective x
    refine (hm (Functor.elementsMk _ _ y)).trans ?_
    apply SSet.hom_ext
    intro l
    ext t
    refine Eq.symm ((congrArg (fun z ↦ (WeightedCone.π s z).app l _)
      ((e j).symm_apply_apply y)).trans ?_)
    exact congrArg ((WeightedCone.π s y).app l)
      ((SSet.yonedaEquiv (n := l.unop)).apply_symm_apply t)

/-- The comparison of the boundary of a simplex in two universes. -/
noncomputable def boundaryEquiv (a : ℕ) (j : SimplexCategoryᵒᵖ) :
    (∂Δ[a] : SSet.{0}).obj j ≃ (∂Δ[a] : SSet.{u}).obj j :=
  Equiv.subtypeEquiv (SSet.stdSimplex.objEquiv.trans SSet.stdSimplex.objEquiv.symm)
    fun _ ↦ Iff.rfl

/-- A simplicial space whose matching maps are Kan fibrations is discretely fibrant: it suffices
that for every `a` some map from the level `a` to the limit weighted by the boundary restricts to
the simplicial operators and is a Kan fibration. -/
theorem isDiscretelyFibrant (X : SimplicialObject SSet.{u})
    (h : ∀ a : ℕ, ∃ (_ : HasWeightedLimit (∂Δ[a] : SSet.{0}) X)
      (m : X.obj (op ⦋a⦌) ⟶ Functor.weightedLimObjObj (∂Δ[a] : SSet.{0}) X),
      (∀ ⦃j⦄ (σ : (∂Δ[a] : SSet.{0}).obj j),
        m ≫ Functor.weightedLimObjObjπ _ X σ = X.map (SSet.stdSimplex.objEquiv σ.val).op) ∧
      Fibration m) :
    Canon.SimplicialSpace.IsDiscretelyFibrant X := by
  refine Canon.SimplicialSpace.isDiscretelyFibrant_of_boundary fun a ↦ ?_
  obtain ⟨_, m, hm, hf⟩ := h a
  let H := isLimit (X := X) (boundaryEquiv.{u} a) (fun _ _ _ _ ↦ rfl)
  let H' := Functor.isLimitWeightedLimCone (∂Δ[a] : SSet.{0}) X
  let i := H.conePointUniqueUpToIso H'
  rw [SSet.modelCategoryQuillen.fibration_iff] at hf ⊢
  refine (J.rlp.arrow_mk_iso_iff
    (Arrow.isoMk (Canon.SimplicialSpace.evalStd ⦋a⦌ X) i ?_)).2 hf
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

end Export.ReedyFibrant
