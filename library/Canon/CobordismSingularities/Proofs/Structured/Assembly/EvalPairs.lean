import Canon.CobordismSingularities.Proofs.Structured.Assembly.Evaluation
import Canon.CobordismSingularities.Proofs.Structured.Assembly.ForgetInstances
import Canon.CobordismSingularities.Structured.Evaluation

/-!
# Evaluation onto the pairs and forgetting the smoothings

When the square of orbit diagrams given by the products with the links is cocartesian for the
target, evaluation onto the pairs over smoothed frames is a weak homotopy equivalence; when
forgetting the smoothings is one, so are restriction along it and the map of pairs.

## Main results

* `CobordismSingularities.Structured.isWeakEquivalence_evalPairs`
* `CobordismSingularities.Structured.isWeakEquivalence_forgetPairs`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherCat
open CobordismLow (PairOrbit.diagram PairOrbit.desc PairOrbit.map PairOrbit.toEquivariant
  equivariantPostcomp)
open CobordismLow.Local (Diagram IsTarget)

noncomputable section

namespace CobordismSingularities.Structured

/-- **The values along a pairing are restriction along the map out of its orbits.** -/
theorem equivariantValues_eq {N : ℕ} {G : SSet.{0}} [GrpObj G] {S : SSet.{0}} [ModObj G S]
    {P : Diagram N} [∀ d, ModObj G (P.obj d)]
    [∀ (d d' : CobordismLow.Local.Index N) (f : d ⟶ d'), IsModHom G (P.map f)]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (ι : ∀ d, P.obj d ⊗ S ⟶ (A.obj d.1).obj d.2)
    (hι : ∀ d d' (f : d ⟶ d'), P.map f ▷ S ≫ ι d' = ι d ≫ (Functor.uncurry.obj A).map f)
    (hinv : ∀ d c (g : G.obj c) (x : (P.obj d).obj c) (s : S.obj c),
      (ι d).app c (smulApp G (P.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) :
    letI := coherentNat.modObj G P (Functor.uncurry.obj C)
    equivariantValues ι hι hinv C = coreToCoherentNat A C ≫
      coherentNat.precomp (PairOrbit.desc ι hι hinv) (Functor.uncurry.obj C) ≫
        PairOrbit.toEquivariant G P S (Functor.uncurry.obj C) := by
  refine curry_pair_eq (F' := Functor.uncurry.obj A) ι hι hinv (pairingAtPoint ι)
    (pairingAtPoint_natural hι) (symmMonoidalFun.pointCell A) (fun d => ?_) _ _
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  exact Prod.ext rfl (congrArg (fun t => ULift.up (Quot.mk _ t))
    (funext fun _ => Subsingleton.elim _ _))

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The inclusion of the suspended framed bordisms into those with free boundary, on diagrams. -/
abbrev suspendedInclusion :
    framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _ ⟶
      boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _ :=
  Functor.whiskerRight (cubeProductModMap (orthogonalSing (n - (k + 1))) k X.length_eq
    (Functor.uncurry.map (halfIntervalEndModInclusion (n - (k + 1))))) (Mod.forget _)

/-- The inclusion of the suspended bordisms is equivariant at every level. -/
instance isModHom_suspendedInclusion (x) :
    IsModHom (orthogonalSing (n - (k + 1))) ((suspendedInclusion X).app x) :=
  Mod.Hom.isModHom _

/-- The identity of the smoothed frames is equivariant. -/
instance isModHom_id_smoothFrames :
    IsModHom (orthogonalSing (n - (k + 1))) (𝟙 X.smoothFrames) where
  smul_hom := by simp

/-- **Evaluation onto the pairs over smoothed frames is a weak homotopy equivalence**, once the
square of orbit diagrams given by the products with the links is cocartesian for the target. -/
theorem isWeakEquivalence_evalPairs {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsTarget C)
    (hsq : IsCocartesianFor C
      (PairOrbit.desc (F := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.below.bord) X.product.1.app X.product_natural
        X.product_invariant)
      (PairOrbit.map (G := orthogonalSing (n - (k + 1))) (suspendedInclusion X) (𝟙 X.smoothFrames))
      (Functor.uncurry.map X.inclusion)
      (PairOrbit.desc (F := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.bord) X.productBdry X.productBdry_natural
        X.productBdry_invariant)) :
    IsWeakEquivalence (X.evalPairs C) :=
  isWeakEquivalence_lift_values (B := X.below.bord) (A := X.bord) (S := X.smoothFrames)
    (P := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _) (p := X.product.1.app)
    hC (smulApp_smoothFrames_injective X) X.inclusion
    (suspendedInclusion X) X.product_inclusion hsq
    (equivariantValues_eq (P := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
      (S := X.smoothFrames) (A := X.below.bord)
      X.product.1.app X.product_natural X.product_invariant C)
    (equivariantValues_eq (P := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
      X.productBdry X.productBdry_natural X.productBdry_invariant C)
    (X.evalPairs_condition C)

variable {X} [SSet.KanComplex X.smoothFrames] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Restriction of the framed families along forgetting is a weak homotopy equivalence.** -/
theorem isWeakEquivalence_forgetFramed (hw : IsWeakEquivalence X.forgetSmoothing) :
    IsWeakEquivalence (X.forgetFramed C) :=
  have := X.isModHom_forgetSmoothing
  isWeakEquivalence_precomp_forgetSmoothing X hw _

/-- **Restriction of the families with free boundary along forgetting is a weak homotopy
equivalence.** -/
theorem isWeakEquivalence_forgetBoundary (hw : IsWeakEquivalence X.forgetSmoothing) :
    IsWeakEquivalence (X.forgetBoundary C) :=
  have := X.isModHom_forgetSmoothing
  isWeakEquivalence_precomp_forgetSmoothing X hw _

/-- **Forgetting the smoothings on pairs is a weak homotopy equivalence.** -/
theorem isWeakEquivalence_forgetPairs (hC : IsTarget C)
    (hw : IsWeakEquivalence X.forgetSmoothing) : IsWeakEquivalence (X.forgetPairs C) :=
  have := X.isModHom_forgetSmoothing
  have : SSet.KanComplex (symmMonoidalFun X.below.bord C).core :=
    Bridge.kanComplex_coherentNat _ hC.kan
  have : SSet.KanComplex (framedLoopTheories k (n - (k + 1)) X.length_eq C).X :=
    Bridge.kanComplex_coherentNat _ hC.kan
  have : SSet.KanComplex (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X :=
    Bridge.kanComplex_coherentNat _ hC.kan
  isWeakEquivalence_hoPullback_map_forgetSmoothing X hw (r := X.linkValues C)
    (A := (symmMonoidalFun X.below.bord C).core) rfl
    (X.postcomp_precomp_forgetSmoothing C)

end CobordismSingularities.Structured
