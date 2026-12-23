import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.Duality
import Canon.InfinityCat.EquivalenceOver


universe w u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

variable {V : SSet.{u}} {μ : MonoidalData V}

def IsActionCompatible {W M M' : SSet.{u}} {ν : MonoidalData W} (A : ν.LeftAction M)
    (A' : ν.LeftAction M') (F : M ⟶ M') (η : (sHom (W ⊗ M) M') _⦋1⦌) : Prop :=
  (∃ σ : (sHom M M') _⦋2⦌,
    (sHom M M').δ 2 σ = (eHomWhiskerRight SSet (lift (const ν.unit) (𝟙 M)) M').app _ η ∧
      (sHom M M').δ 0 σ = yonedaEquiv (curry (F ▷ Δ[1] ≫ A'.unitor.h)) ∧
      (sHom M M').δ 1 σ = yonedaEquiv (curry (A.unitor.h ≫ F))) ∧
  ∃ (c d : (sHom (W ⊗ (W ⊗ M)) M') _⦋1⦌)
    (σ₁ σ₂ σ₃ : (sHom (W ⊗ (W ⊗ M)) M') _⦋2⦌),
    (sHom (W ⊗ (W ⊗ M)) M').δ 2 σ₁ = yonedaEquiv (curry (A.associator.h ≫ F)) ∧
      (sHom (W ⊗ (W ⊗ M)) M').δ 0 σ₁ = (eHomWhiskerRight SSet (W ◁ A.act) M').app _ η ∧
      (sHom (W ⊗ (W ⊗ M)) M').δ 1 σ₁ = c ∧ (sHom (W ⊗ (W ⊗ M)) M').δ 2 σ₂ = c ∧
      (sHom (W ⊗ (W ⊗ M)) M').δ 0 σ₂ = yonedaEquiv (curry ((α_ W (W ⊗ M) Δ[1]).hom ≫
        W ◁ uncurry (yonedaEquiv.symm η) ≫ A'.act)) ∧
      (sHom (W ⊗ (W ⊗ M)) M').δ 1 σ₂ = d ∧
      (sHom (W ⊗ (W ⊗ M)) M').δ 2 σ₃ =
        (eHomWhiskerRight SSet ((α_ W W M).inv ≫ ν.tensor ▷ M) M').app _ η ∧
      (sHom (W ⊗ (W ⊗ M)) M').δ 0 σ₃ =
        yonedaEquiv (curry ((W ◁ W ◁ F) ▷ Δ[1] ≫ A'.associator.h)) ∧
      (sHom (W ⊗ (W ⊗ M)) M').δ 1 σ₃ = d

noncomputable def DGCat.exFunctors (C D : DGCat.{w} V μ) :
    (oplaxLinearFunctors C.action.act D.action.act).Subcomplex :=
  linearFunctors (fun F => IsExact F ∧ PreservesSmallColimits.{w} F) C.action.act D.action.act ⊓
    fullSubcomplex _ fun x => IsActionCompatible C.action D.action (oplaxLinearFunctors.functor x)
      (oplaxLinearFunctors.comparison x).edge

def DGCat.unit (hP : IsPresentable.{w} V) (hS : IsStable V)
    (hl : ∀ v : V _⦋0⦌, PreservesSmallColimits.{w} (lift (𝟙 V) (const v) ≫ μ.tensor))
    (hr : ∀ v : V _⦋0⦌, PreservesSmallColimits.{w} (lift (const v) (𝟙 V) ≫ μ.tensor)) :
    DGCat.{w} V μ where
  carrier := V
  isPresentable := hP
  isStable := hS
  action := ⟨μ.tensor, μ.associator, μ.leftUnitor, μ.invertible.1, μ.invertible.2.1⟩
  cocontinuous_left := hl
  cocontinuous_right := hr

section

universe w' u'

structure ProCompletion (C : SSet.{u'}) where
  obj : SSet.{u'}
  quasicategory : obj.Quasicategory
  ι : C ⟶ obj
  fullyFaithful (A : SSet.{u'}) : (hoEHomMap A ι).Full ∧ (hoEHomMap A ι).Faithful
  hasCofilteredLimits (K : SSet.{u'}) (_ : ∀ n, Small.{w'} (K.obj n)) (p : K ⟶ obj) :
    IsCardinalFiltered.{w'} Cardinal.aleph0 K.op → ∃ c : (coneSpace p) _⦋0⦌, IsLimitCone c
  isCocompact (c : C _⦋0⦌) :
    IsCardinalCompact.{w'} Cardinal.aleph0 (opObjEquiv.symm (ι.app _ c) : obj.op _⦋0⦌)
  exists_isLimitCone (x : obj _⦋0⦌) : ∃ (K : SSet.{u'}) (_ : ∀ n, Small.{w'} (K.obj n))
    (p : K ⟶ C) (c : (coneSpace (p ≫ ι)) _⦋0⦌),
      IsCardinalFiltered.{w'} Cardinal.aleph0 K.op ∧ IsLimitCone c ∧ coneApex c = x

end

namespace ProCompletion

structure Extension {C E : SSet.{u}} (P : ProCompletion.{w} C) (Φ : C ⟶ E) where
  functor : P.obj ⟶ E
  counit : Δ[1] ⊗ C ⟶ E
  isRightKanExtension : ∃ v : (comma (eHomWhiskerRight SSet P.ι E)
      (curry (fst C Δ[0] ≫ Φ) : Δ[0] ⟶ sHom C E)) _⦋0⦌,
    yonedaEquiv.symm v ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ counit)) ∧
      yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ fst _ _ = curry (fst P.obj Δ[0] ≫ functor) ∧
      IsHomTerminal _ v

abbrev InducedFunctor {C' C'' : SSet.{u}} (P' : ProCompletion.{w} C') (P'' : ProCompletion.{w} C'')
    (F : C' ⟶ C'') : Type u :=
  P'.Extension (F ≫ P''.ι)

/-- A left adjoint of a functor `G : C' ⟶ C''` with values in the pro-completion `P` of `C'`: a
functor `L : C'' ⟶ Pro(C')` with an equivalence, over the pairs of an object `x` of `C''` and an
object `c` of `C'`, from the arrows `x ⟶ G(c)` to the arrows `L(x) ⟶ c`.  So, as a functor of `c`,
the pro-object `L(x)` is `c ↦ Map(L(x), c) ≃ Map(x, G(c))`, naturally in `x` and in `c`.

See more: standard textbooks
Convention: mapping spaces stand for the complexes of maps with values in `Vect`, which they determine for exact functors of DG categories. `G` may be any functor of ∞-categories; if `Map(x, G(-))` is no pro-object for some `x`, then `G` has no left adjoint of this kind. -/
structure LeftAdjoint {C' C'' : SSet.{u}} (P : ProCompletion.{w} C') (G : C' ⟶ C'') where
  /-- The functor `L`. -/
  functor : C'' ⟶ P.obj
  /-- An arrow `x ⟶ G(c)`, read as an arrow `L(x) ⟶ c`. -/
  transpose : comma (𝟙 C'') G ⟶ comma functor P.ι
  /-- Reading the arrows in this way is an equivalence over the pairs of `x` and `c`. -/
  isEquivalenceOver_transpose :
    InfinityCat.IsEquivalenceOver (comma.toProd (𝟙 C'') G) (comma.toProd functor P.ι) transpose

abbrev LeftAdjoint.Extension {C' C'' : SSet.{u}} {P' : ProCompletion.{w} C'} {G : C' ⟶ C''}
    (L : P'.LeftAdjoint G) (P'' : ProCompletion.{w} C'') : Type u :=
  P''.Extension L.functor

end ProCompletion

end SSet
