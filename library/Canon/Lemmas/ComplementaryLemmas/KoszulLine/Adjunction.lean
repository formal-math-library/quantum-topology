/-
The adjunction of Koszul duality for a polynomial algebra in one variable.
-/
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Completion
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.LocalizedAdjunction

/-!
# Koszul duality for a polynomial algebra in one variable

The functor `- ⊗_S k` from the derived category of `S = k[x]` to that of `Λ = k[y]` has a right
adjoint: the power series in `x` with coefficients in a `Λ`-module.

## Main definitions

All names are in `ComplementaryLemmas.KoszulLine`.

* `homAug k`: the functor from the derived category of `Λ`-modules to that of `S`-modules that takes
  power series.
* `tensorAugAdjunction k`: it is right adjoint to `tensorAug k`.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable (k : Type u) [Field k]

/-- The functor from the derived category of `Λ`-modules to that of `k[x]`-modules that takes power
series. -/
def homAug : Derived (exteriorAlgebra k) ⥤ Derived (polynomialAlgebra k) :=
  Localization.Construction.lift (seriesFunctor k False ⋙ (DGModule.quasiIsomorphisms _).Q)
    fun _ _ _ hf => (DGModule.quasiIsomorphisms _).Q_inverts _
      (quasiIsomorphisms_seriesFunctor_map hf)

instance : Localization.Lifting (DGModule.quasiIsomorphisms (exteriorAlgebra k)).Q
    (DGModule.quasiIsomorphisms _) (seriesFunctor k False ⋙ (DGModule.quasiIsomorphisms _).Q)
    (homAug k) :=
  Localization.liftingConstructionLift _ _

instance : Localization.Lifting (DGModule.quasiIsomorphisms (polynomialAlgebra k)).Q
    (DGModule.quasiIsomorphisms _) (tensorFunctor ⋙ (DGModule.quasiIsomorphisms _).Q)
    (tensorAug k) :=
  Localization.liftingConstructionLift _ _

/-- Taking power series is right adjoint to the tensor product with `k`. -/
def tensorAugAdjunction : tensorAug k ⊣ homAug k :=
  localizedAdjunction (L₁ := (DGModule.quasiIsomorphisms (polynomialAlgebra k)).Q)
    (L₂ := (DGModule.quasiIsomorphisms (exteriorAlgebra k)).Q) (F := tensorFunctor)
    (G := seriesFunctor k False) (evaluation k)
    (Functor.whiskerLeft tensorFunctor polynomialInclusion) (counitInverse k)
    (fun _ => quasiIsomorphisms_evaluation)
    (fun _ => quasiIsomorphisms_tensorFunctor_map_polynomialInclusion)
    (fun N => quasiIsomorphisms_polynomialInclusion N) fun _ => quasiIsomorphisms_counitInverse

end ComplementaryLemmas.KoszulLine
