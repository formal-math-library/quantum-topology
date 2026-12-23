/-
Horizontal composites of centered bimodule categories with only zero objects.
-/
import Canon.Lemmas.BraidedDualizability.ZeroBraided
import Canon.PrTensor.HComposite

/-!
# Zero horizontal composites

* `BraidedDualizability.hcompositeOfIsZero`: a centered bimodule category with only zero
  objects is the horizontal composite of two of which one has only zero objects, for any
  presentations of the composites of central algebras.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃}

/-- A centered bimodule category with only zero objects is a horizontal composite of two
centered bimodule categories one of which has only zero objects. -/
noncomputable def hcompositeOfIsZero (M : CenteredBimod C₁ D₁) (N : CenteredBimod C₂ D₂)
    (cC : CentralAlg.Composite C₁ C₂ CC) (cD : CentralAlg.Composite D₁ D₂ DD)
    (Q : CenteredBimod CC DD) (z : Q.carrier) (hQ : ∀ q : Q.carrier, IsZero q)
    (h : (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n) :
    CenteredBimod.HComposite M N cC cD Q :=
  have hs : ∀ x y : Q.carrier, Subsingleton (x ⟶ y) :=
    fun x _ => ⟨fun f g => (hQ x).eq_of_src f g⟩
  have _ := Q.toBimodCatB.isLocallyPresentable
  { functor := PrTensorLemmas.constBalancedFunctor hs z
    isRelativeDeligneKellyProduct := isRelativeDeligneKellyProduct_of_isZero _ hQ h
    leftIso := fun _ _ _ _ => (hQ _).iso (hQ _)
    rightIso := fun _ _ _ _ => (hQ _).iso (hQ _)
    leftIso_naturality := fun _ _ _ _ => (hQ _).eq_of_src _ _
    rightIso_naturality := fun _ _ _ _ => (hQ _).eq_of_src _ _
    leftIso_associativity := fun _ _ _ _ _ _ => (hQ _).eq_of_src _ _
    leftIso_unitality := fun _ _ => (hQ _).eq_of_src _ _
    rightIso_associativity := fun _ _ _ _ _ _ => (hQ _).eq_of_src _ _
    rightIso_unitality := fun _ _ => (hQ _).eq_of_src _ _
    middle := fun _ _ _ _ _ _ => (hQ _).eq_of_src _ _
    leftIso_balancing := fun _ _ _ _ _ => (hQ _).eq_of_src _ _
    balancing_leftIso := fun _ _ _ _ _ => (hQ _).eq_of_src _ _
    rightIso_balancing := fun _ _ _ _ _ => (hQ _).eq_of_src _ _
    balancing_rightIso := fun _ _ _ _ _ => (hQ _).eq_of_src _ _
    centering_eq := fun _ _ _ => (hQ _).eq_of_src _ _ }

end BraidedDualizability
