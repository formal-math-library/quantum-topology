import Canon.InfinityCat.CommutativeModules.Sanity
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.ModuleForget
import Canon.InfinityCat.PresentableOperations
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra

/-!
# Tests for the underlying object of a module

In a partial order with finite joins, where the modules over the algebra of `x` are the elements
above `x`, the underlying objects are exactly these elements and each comes from one module; so
forgetting the action is neither the underlying object of the algebra nor constant, and it creates
their meets.  In a symmetric monoidal infinity-category forgetting the action is conservative.
Among
presentable infinity-categories the truth values, as a module over themselves under conjunction,
are sent to the truth values.
-/

namespace InfinityCat.ModuleForgetSanity

open CategoryTheory SSet Simplicial

universe w u

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- Forgetting the action is restriction of the forgetful map of `Mod(C)^⊗`. -/
theorem moduleForget_ι (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    moduleForget q A ≫ (underlying q).ι =
      (underlying (commutativeModulesOver.proj q A)).ι ≫ (commutativeModulesOver q A).ι ≫
        commutativeModules.forget q :=
  rfl

/-- The underlying object of `A` as a module over itself is the value of `A` at `{*, 1}`. -/
theorem moduleForget_regularModule (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    ((moduleForget q A).app _ (regularModule q A)).1 =
      (algebraSection q A).app _ (NFin.pt 1) :=
  CommutativeModulesSanity.forget_regularModule A

/-- **Forgetting the action is conservative.**  In a symmetric monoidal infinity-category a map of
modules over `A` is invertible as soon as the map of underlying objects is. -/
theorem isConservative_moduleForget [IsSymmetricMonoidal q]
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    IsConservative (moduleForget q A) :=
  FurtherTheory.isConservative_moduleForget A

section Join

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- The underlying objects of the modules over the algebra of `x` are the elements above `x`. -/
theorem exists_moduleForget_eq_iff (x y : L) :
    (∃ M, ((moduleForget (JoinFam.proj L) (ModFam.algebraOf x)).app (Opposite.op ⦋0⦌) M).1 =
      ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : JoinFam L)) ↔ x ≤ y :=
  CommutativeModulesSanity.exists_module_iff x y

/-- A module in a partial order is determined by its underlying object. -/
theorem moduleForget_injective
    (A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    Function.Injective ((moduleForget (JoinFam.proj L) A).app (Opposite.op ⦋0⦌)) :=
  fun M N h => CommutativeModulesSanity.eq_of_forget_eq M N (congrArg Subtype.val h)

/-- Every element underlies a module over the unit. -/
theorem exists_moduleForget_bot (y : L) :
    ∃ M, ((moduleForget (JoinFam.proj L) (ModFam.algebraOf (⊥ : L))).app (Opposite.op ⦋0⦌) M).1 =
      ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : JoinFam L) :=
  (exists_moduleForget_eq_iff ⊥ y).2 bot_le

/-- A module in a partial order is determined by its underlying object. -/
theorem existsUnique_moduleForget {x y : L} (h : x ≤ y) :
    ∃! M, ((moduleForget (JoinFam.proj L) (ModFam.algebraOf x)).app (Opposite.op ⦋0⦌) M).1 =
      ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : JoinFam L) := by
  obtain ⟨M, hM⟩ := (exists_moduleForget_eq_iff x y).2 h
  exact ⟨M, hM, fun N hN => moduleForget_injective _ (Subtype.ext (hN.trans hM.symm))⟩

end Join

/-- **Forgetting the action creates meets.**  In a lattice with a least element the meet of the
underlying objects of two modules over the algebra of `x` underlies one module and no other. -/
theorem existsUnique_moduleForget_inf {L : Type u} [Lattice L] [OrderBot L] {x y z : L}
    (hy : ∃ M, ((moduleForget (JoinFam.proj L) (ModFam.algebraOf x)).app (Opposite.op ⦋0⦌) M).1 =
      ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : JoinFam L))
    (hz : ∃ M, ((moduleForget (JoinFam.proj L) (ModFam.algebraOf x)).app (Opposite.op ⦋0⦌) M).1 =
      ComposableArrows.mk₀ (⟨1, fun _ => z⟩ : JoinFam L)) :
    ∃! M, ((moduleForget (JoinFam.proj L) (ModFam.algebraOf x)).app (Opposite.op ⦋0⦌) M).1 =
      ComposableArrows.mk₀ (⟨1, fun _ => y ⊓ z⟩ : JoinFam L) :=
  existsUnique_moduleForget
    (le_inf ((exists_moduleForget_eq_iff x y).1 hy) ((exists_moduleForget_eq_iff x z).1 hz))

/-- No module over the algebra of `true` has underlying object `false`. -/
theorem not_exists_moduleForget_false :
    ¬ ∃ M, ((moduleForget (JoinFam.proj Bool) (ModFam.algebraOf true)).app (Opposite.op ⦋0⦌) M).1 =
      ComposableArrows.mk₀ (⟨1, fun _ => false⟩ : JoinFam Bool) := fun h =>
  Bool.noConfusion (le_antisymm (bot_le : false ≤ true) ((exists_moduleForget_eq_iff _ _).1 h))

/-- **Example.**  Forgetting the action of the conjunction algebra on itself gives, among
presentable infinity-categories, the truth values. -/
theorem moduleForget_regularModule_conjunction :
    ((moduleForget PrLTensor.proj.{w, u} Conjunction.algebra).app _
        (regularModule PrLTensor.proj Conjunction.algebra)).1 =
      (PrLTensor.underlyingObject Conjunction.isPresentable_nerve.{w, u}).1 := by
  rw [moduleForget_regularModule]
  refine (congrArg (fun f : NFin.{u + 1} ⟶ PrLTensor.{w, u} => f.app _ (NFin.pt 1))
    Conjunction.section_algebra).trans ?_
  exact congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _)
    (ComposableArrows.ext₀ rfl)

end InfinityCat.ModuleForgetSanity
