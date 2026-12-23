/-
Restriction of composites in `Alg₁(Cat_k)` along right exact monoidal functors.
-/
import Canon.Bridge.Proofs.Checks.HigherFusion.RestrictBimodule
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite
import Canon.Other.Proofs.Lemmas.Category.Linear.RestrictLeftLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedRestriction

/-!
# Restricted composites

The balanced functor of a composite of bimodule categories remains one when the tensor categories
are restricted along right exact monoidal functors. It need not be universal any more.

* `HigherFusion.BimodCatC.Composite.restrictFunctor`: this balanced functor.
* `HigherFusion.BimodCatC.Composite.isBimoduleBalanced_restrictFunctor`: it commutes with the outer
  actions.
-/

universe u

open CategoryTheory TensorCat

namespace HigherFusion.BimodCatC.Composite

variable {k : Type u} [Field k] {A B C A' B' C' : TensorCatC k}
  {J : A.carrier ⥤ A'.carrier} [J.Monoidal] (hJ : IsRightExactLinear k J)
  {K : B.carrier ⥤ B'.carrier} [K.Monoidal] (hK : IsRightExactLinear k K)
  {L : C.carrier ⥤ C'.carrier} [L.Monoidal] (hL : IsRightExactLinear k L)
  {M : BimodCatC k A' B'} {N : BimodCatC k B' C'} {P : BimodCatC k A' C'} (c : Composite M N P)

/-- The balanced functor of a composite, with all actions restricted along monoidal functors. -/
def restrictFunctor :
    BalancedFunctor k B.carrier (Checks.BimodCatC.restrict hL hK N).carrier
      (Checks.BimodCatC.restrict hK hJ M).carrier (Checks.BimodCatC.restrict hL hJ P).carrier :=
  letI := Canon.restrictRightAction K N.carrier
  letI := Canon.restrictLeftAction K M.carrier
  show BalancedFunctor k B.carrier N.carrier M.carrier P.carrier from
    BalancedFunctor.ofOther (Canon.BalancedFunctor.restrict K c.functor.toOther)

/-- The restricted balanced functor commutes with the left actions. -/
instance leftLinear_restrictFunctor (m : (Checks.BimodCatC.restrict hK hJ M).carrier) :
    Functor.LeftLinear ((c.restrictFunctor hJ hK hL).functor.flip.obj m) C.carrier :=
  Canon.restrictLeftLinear (M := N.carrier) (M' := P.carrier) L
    (c.functor.functor.flip.obj (show M.carrier from m))

/-- The restricted balanced functor commutes with the right actions. -/
instance rightLinear_restrictFunctor (n : (Checks.BimodCatC.restrict hL hK N).carrier) :
    Functor.RightLinear ((c.restrictFunctor hJ hK hL).functor.obj n) A.carrier :=
  Canon.restrictRightLinear (M := M.carrier) (M' := P.carrier) J
    (c.functor.functor.obj (show N.carrier from n))

/-- The restricted balanced functor is one of bimodule categories. -/
theorem isBimoduleBalanced_restrictFunctor :
    (c.restrictFunctor hJ hK hL).IsBimoduleBalanced C.carrier A.carrier := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := c.isBimoduleBalanced
  exact ⟨fun x n _ _ g => h₁ (L.obj x) n g, fun f m y => h₂ f m (J.obj y),
    fun x n m y => h₃ (L.obj x) n m (J.obj y), fun x n b m => h₄ (L.obj x) n (K.obj b) m,
    fun n b m y => h₅ n (K.obj b) m (J.obj y)⟩

end HigherFusion.BimodCatC.Composite
