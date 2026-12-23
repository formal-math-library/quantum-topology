import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.HigherCat.Duals
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# The delooping as a restriction of diagrams

The delooping of a `Γ`-object in `d` directions is, as a diagram on `Γ × (Δᵒᵖ)^(d+1)`, the
restriction along the functor `(⟨m⟩, (l, k)) ↦ (⟨l⟩ ∧ ⟨m⟩, k)`.  So maps out of a delooping are
maps into the right Kan extension along this functor, and a map of diagrams is seen as an
equivalence after delooping exactly when a target equivalent to that extension sees it as one.

## Main definitions

* `CobordismSingularities.Looping.deloopIndex d`: the functor of indices.
* `CobordismSingularities.Looping.uncurryDeloopingIso A`: the delooping as a restriction.
* `CobordismSingularities.Looping.loopRan M`: the right Kan extension of a diagram along it.
* `CobordismSingularities.Looping.loopTarget C`: the looped target.

## Main results

* `CobordismSingularities.Looping.isEquivFor_whiskerLeft_deloopIndex_iff`
* `CobordismSingularities.Looping.isEquivFor_whiskerLeft_iff_loopTarget`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Looping

/-- The functor of indices along which delooping restricts: `(⟨m⟩, (l, k))` goes to
`(⟨l⟩ ∧ ⟨m⟩, k)`. -/
def deloopIndex (d : ℕ) : Local.Index (d + 1) ⥤ Local.Index d :=
  let F : (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤
      SimplexCategoryᵒᵖ × (Fin d → SimplexCategory)ᵒᵖ :=
    (unconsFunctor d).op ⋙ (prodOpEquiv SimplexCategory).functor
  ((𝟭 SegalGamma).prod (F ⋙ CategoryTheory.Prod.fst _ _ ⋙ SegalGamma.ofSimplex) ⋙
      Functor.uncurry.obj SegalGamma.smashRight).prod'
    (CategoryTheory.Prod.snd _ _ ⋙ F ⋙ CategoryTheory.Prod.snd _ _)

variable {d : ℕ}

/-- The delooping of a `Γ`-object, as a diagram, is the restriction of its diagram along
`deloopIndex`. -/
def uncurryDeloopingIso (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) :
    Functor.uncurry.obj (delooping A) ≅ deloopIndex d ⋙ Functor.uncurry.obj A :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {x y} f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let l := SegalGamma.ofSimplex.map (f.2.unop 0).op
    let t : op (fun j : Fin d ↦ x.2.unop j.succ) ⟶ op (fun j : Fin d ↦ y.2.unop j.succ) :=
      (show (fun j : Fin d ↦ y.2.unop j.succ) ⟶ fun j : Fin d ↦ x.2.unop j.succ from fun j ↦
        f.2.unop j.succ).op
    let a := (SegalGamma.smashRight.map f.1).app (SegalGamma.ofSimplex.obj (op (x.2.unop 0)))
    let b := (SegalGamma.smashRight.obj y.1).map l
    show (A.map a).app _ ≫ (A.map b).app _ ≫ (A.obj _).map t =
      (A.map (a ≫ b)).app _ ≫ (A.obj _).map t
    rw [A.map_comp, NatTrans.comp_app]
    exact (Category.assoc _ _ _).symm

/-- The right Kan extension of a diagram along `deloopIndex`. -/
def loopRan (M : Local.Diagram (d + 1)) : Local.Diagram d :=
  (deloopIndex d).ran.obj M

/-- The adjunction between restriction along `deloopIndex` and the right Kan extension. -/
def loopRanAdjunction (d : ℕ) :
    (Functor.whiskeringLeft (Local.Index (d + 1)) (Local.Index d) SSet.{0}).obj (deloopIndex d) ⊣
      (deloopIndex d).ran :=
  (deloopIndex d).ranAdjunction SSet.{0}

/-- Restriction commutes with the identification of mapping spaces. -/
theorem precomp_loopRanIso {X Y : Local.Diagram d} (α : X ⟶ Y) (M : Local.Diagram (d + 1)) :
    Canon.mapSpace.precomp α (loopRan M) ≫
        (Canon.mapSpace.adjointIso (loopRanAdjunction d) X M).hom =
      (Canon.mapSpace.adjointIso (loopRanAdjunction d) Y M).hom ≫
        Canon.mapSpace.precomp (Functor.whiskerLeft (deloopIndex d) α) M :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    (loopRanAdjunction d).homEquiv_naturality_left_symm _ φ

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}
  {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} {X Y : Local.Diagram d}

/-- The right Kan extension of the model of a target is injectively fibrant. -/
theorem isInjectivelyFibrant_loopRan_model (hC : Local.IsTarget C) :
    Canon.IsInjectivelyFibrant (loopRan (Local.model C)) :=
  Canon.IsInjectivelyFibrant.of_adjunction (loopRanAdjunction d)
    (Local.isInjectivelyFibrant_model hC)

/-- **Equivalences after delooping.**  If a target `C'` is levelwise weakly equivalent to the
right Kan extension of the model of `C`, then `C` sees the restriction of a map along
`deloopIndex` as an equivalence exactly when `C'` sees the map as one. -/
theorem isEquivFor_whiskerLeft_deloopIndex_iff (hC : Local.IsTarget C) (hC' : Local.IsTarget C')
    (θ : loopRan (Local.model C) ⟶ Functor.uncurry.obj C')
    (hθ : ∀ i, Canon.IsWeakEquivalence (θ.app i)) (α : X ⟶ Y) :
    IsEquivFor C (Functor.whiskerLeft (deloopIndex d) α) ↔ IsEquivFor C' α := by
  let θ' := θ ≫ Canon.InjectiveReplacement.unit (Functor.uncurry.obj C')
  have hθ' : Canon.IsLevelwiseWeakEquivalence θ' := fun i ↦
    (hθ i).comp (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ i)
  have hp : ∀ W, Canon.IsWeakEquivalence (Canon.mapSpace.postcomp W θ') :=
    Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hθ'
      (isInjectivelyFibrant_loopRan_model hC) (Local.isInjectivelyFibrant_model hC')
  have hiso : ∀ W, Canon.IsWeakEquivalence
      (Canon.mapSpace.adjointIso (loopRanAdjunction d) W (Local.model C)).hom :=
    fun W ↦ Canon.IsWeakEquivalence.of_isIso _
  have sq : Canon.mapSpace.postcomp Y θ' ≫ Canon.mapSpace.precomp α (Local.model C') =
      Canon.mapSpace.precomp α (loopRan (Local.model C)) ≫ Canon.mapSpace.postcomp X θ' :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      NatTrans.ext (funext fun _ ↦ (Category.assoc _ _ _).symm)
  let P := Canon.mapSpace.precomp α (loopRan (Local.model C))
  calc IsEquivFor C (Functor.whiskerLeft (deloopIndex d) α)
      ↔ Canon.IsWeakEquivalence ((Canon.mapSpace.adjointIso (loopRanAdjunction d) Y
            (Local.model C)).hom ≫
          Canon.mapSpace.precomp (Functor.whiskerLeft (deloopIndex d) α) (Local.model C)) :=
        (Canon.IsWeakEquivalence.comp_iff_right (hiso Y)).symm
    _ ↔ Canon.IsWeakEquivalence (P ≫ (Canon.mapSpace.adjointIso (loopRanAdjunction d) X
            (Local.model C)).hom) :=
              iff_of_eq (congrArg _ (precomp_loopRanIso α (Local.model C)).symm)
    _ ↔ Canon.IsWeakEquivalence P := Canon.IsWeakEquivalence.comp_iff_left (hiso X)
    _ ↔ Canon.IsWeakEquivalence (P ≫ Canon.mapSpace.postcomp X θ') :=
        (Canon.IsWeakEquivalence.comp_iff_left (hp X)).symm
    _ ↔ Canon.IsWeakEquivalence (Canon.mapSpace.postcomp Y θ' ≫
          Canon.mapSpace.precomp α (Local.model C')) := by rw [sq]
    _ ↔ IsEquivFor C' α := Canon.IsWeakEquivalence.comp_iff_right (hp Y)

variable (C) in
/-- **The looped target**: the right Kan extension of the model of `C` along `deloopIndex`, as a
`Γ`-object in one direction fewer. -/
def loopTarget : SegalGamma ⥤ NUpleSimplicialSpace.{0} d :=
  Functor.curry.obj (loopRan (Local.model C))

variable (C) in
/-- The diagram of the looped target is the right Kan extension. -/
def uncurryLoopTargetIso :
    Functor.uncurry.obj (loopTarget C) ≅ loopRan (Local.model C) :=
  CategoryTheory.Functor.currying.counitIso.app (loopRan (Local.model C))

/-- The levels of the looped target are Kan complexes. -/
theorem kanComplex_uncurry_loopTarget_obj (hC : Local.IsTarget C) (i : Local.Index d) :
    SSet.KanComplex ((Functor.uncurry.obj (loopTarget C)).obj i) :=
  (isInjectivelyFibrant_loopRan_model hC).kanComplex_obj i

/-- **The interface of the step.**  The target sees a map of diagrams restricted along
`deloopIndex` as an equivalence exactly when the looped target sees the map as one. -/
theorem isEquivFor_whiskerLeft_iff_loopTarget (hC : Local.IsTarget C)
    (hC' : Local.IsTarget (loopTarget C)) (α : X ⟶ Y) :
    IsEquivFor C (Functor.whiskerLeft (deloopIndex d) α) ↔ IsEquivFor (loopTarget C) α :=
  isEquivFor_whiskerLeft_deloopIndex_iff hC hC' (uncurryLoopTargetIso C).inv
    (fun _ ↦ Canon.IsWeakEquivalence.of_isIso _) α

end CobordismSingularities.Looping
