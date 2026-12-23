/-
Finite semisimple 2-categories are 2-categories of module categories: the proof.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory.Statements
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Condensed
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.EssSurj
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Linear

/-!
# Finite semisimple 2-categories are 2-categories of module categories: proof

The pseudofunctor is `b ↦ Hom(a, b)` for an object `a` that every object is a retract of, the
multifusion category being that of the 1-endomorphisms of `a`.
-/

universe w v u w' v' u'

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Bicategory

/-- **Finite semisimple 2-categories are the 2-categories of finite semisimple module categories
of multifusion categories** (Douglas–Reutter, Theorem 1.4.9).

Route: Douglas–Reutter's proof. The object `a` has every simple object as a retract, the
pseudofunctor is `b ↦ Hom(a, b)`, and a module category is reached by splitting the separable
algebra that Ostrik's theorem gives (Corollary 2.6.9 of Douglas, Schommer-Pries and Snyder:
`TensorCat.Ostrik.exists_isSeparableAlgebra_leftMod_equivalence`) and identifying its modules
with 1-morphisms (`IsFiniteSemisimpleTwoCategory.exists_homModule_equivalence`). Departures: the
source reduces the equivalence on 1-morphisms to simple objects because linear 2-functors
preserve direct sums and every object is a sum of simple ones; here every object is shown to be
a retract of `a` (`IsFiniteSemisimpleTwoCategory.exists_forall_retract`, by splitting the simple
summands of its identity 1-morphism as idempotent monads) and the source's argument is run for
retracts (`homModulePseudofunctor_mapFunctor_isEquivalence`). The Eilenberg–Moore property of a
splitting (Appendix A.2) is proved for 1-morphisms out of `a` only
(`SplitAlgebra.homToMod_isEquivalence`). -/
theorem exists_multifusion_equivalence_semisimpleModuleCat_proved (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
    (hB : IsFiniteSemisimpleTwoCategory B k) :
    ∃ (A : Type (max v w')) (_ : Category.{w'} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
      (_ : TensorCat.IsMultifusion k A)
      (F : B ⥤ᵖ SemisimpleModuleCat.{w', max v w'} k A),
      (∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) (c : k),
        (F.map₂ (η + c • θ)).1 = (F.map₂ η).1 + c • (F.map₂ θ).1) ∧
      FurtherTheory.IsLinearEquivalenceToModuleTwoCategory F := by
  obtain ⟨a, ha⟩ := hB.exists_forall_retract
  have := EndCat.monoidalPreadditive (a := a) k
  have := EndCat.monoidalLinear (a := a) k
  have := EndCat.isMultifusion (a := a) hB
  refine ⟨EndCat a, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, homModulePseudofunctor k (hB.isFiniteSemisimple a),
    fun {b c _ _} η θ r => ?_, homModulePseudofunctor_isLinear k _,
    hB.exists_homModule_equivalence a, fun b c => ?_⟩
  · have hF := homModulePseudofunctor_isLinear k (hB.isFiniteSemisimple a)
    have := hF.additive b c
    have := hF.linear b c
    let G := (homModulePseudofunctor k (hB.isFiniteSemisimple a)).mapFunctor b c
    have e : G.map (η + r • θ) = G.map η + r • G.map θ := by
      rw [Functor.map_add, Functor.map_smul]
    exact congrArg Subtype.val e
  obtain ⟨l, r, η, ε, h⟩ := ha b
  exact homModulePseudofunctor_mapFunctor_isEquivalence k _ η ε h
    (hB.isFiniteSemisimple b c).1.toIsIdempotentComplete

end CategoryTheory.Bicategory
