import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Fibres over discrete algebras from those over ordinary algebras

A left fibration over animated algebras that is a trivial fibration over ordinary algebras has
weakly contractible fibres over all discrete dg algebras.

## Main results

* `DerivedGeometry.isWeakEquivalence_toUnit_algebraFibre_of_ordinary`
* `DerivedGeometry.isWeakEquivalence_toUnit_algebraFibre_of_discrete`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X : Over (animatedAlgebras k : SSet.{u + 1})}

/-- A left fibration with contractible fibres over the ordinary algebras has contractible fibres
over discrete algebras. -/
theorem isWeakEquivalence_toUnit_algebraFibre_of_ordinary (hX : leftFibrations X.hom)
    (h : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (toUnit (pullback X.hom
      (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm R))))))
    {B : CommDGAlgCat.{u} k} (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre X B)) := by
  have hid : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    fun _ _ _ _ => inferInstanceAs (HasLiftingProperty _ (𝟙 _))
  refine (isWeakEquivalence_toUnit_algebraFibre_iff B).2
    (isWeakEquivalence_fibre_resolvedPoint_of_discrete hX hid _ (fun R => ?_) hB)
  let v := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)
  have : IsIso (pullback.snd (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom
      (SSet.const (X := Δ[0]) v)) := inferInstanceAs (IsIso (pullback.snd (𝟙 _) _))
  have : IsIso (toUnit (Δ[0] : SSet.{u + 1})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (pullback.snd
      (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom (SSet.const (X := Δ[0]) v) ≫ toUnit _)) ?_
  exact (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp (h R)

/-- A left fibration contractible over ordinary algebras has contractible fibres over discrete
algebras. -/
theorem isWeakEquivalence_toUnit_algebraFibre_of_discrete (hX : leftFibrations X.hom)
    (h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (pullback.snd X.hom (animatedAlgebras.ofAlgebraFunctor k)))
    {B : CommDGAlgCat.{u} k} (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre X B)) := by
  refine isWeakEquivalence_toUnit_algebraFibre_of_ordinary hX (fun R => ?_) hB
  have hR : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (pullback.snd X.hom (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app
        (op ⦋0⦌) (nerveEquiv.symm R)))) := by
    let l : pullback X.hom (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app
        (op ⦋0⦌) (nerveEquiv.symm R))) ⟶ pullback X.hom (animatedAlgebras.ofAlgebraFunctor k) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const (nerveEquiv.symm R))
        (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) (SSet.const_comp _ _).symm).trans
          (Category.assoc _ _ _).symm))
    have hl : l ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    refine MorphismProperty.of_isPullback (g := pullback.snd X.hom (animatedAlgebras.ofAlgebraFunctor k))
      (f := SSet.const (nerveEquiv.symm R)) (f' := l) ?_ h
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    exact (congrArg₂ (fun a b => IsPullback a (pullback.snd X.hom (SSet.const (X := Δ[0]) _)) X.hom b)
      hl (SSet.const_comp _ _)).mpr (IsPullback.of_hasPullback X.hom _)
  have : IsIso (toUnit (Δ[0] : SSet.{u + 1})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  rw [show toUnit (pullback X.hom _) = pullback.snd _ _ ≫ toUnit _ from toUnit_unique _ _]
  exact (HigherCat.isWeakEquivalence_of_rlp_monomorphisms hR).comp
    (HigherCat.isWeakEquivalence_of_isIso _)

end DerivedGeometry
