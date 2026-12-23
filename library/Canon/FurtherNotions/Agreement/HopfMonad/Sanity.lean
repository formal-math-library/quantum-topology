/-
Tests for Hopf monads on autonomous categories.
-/
import Canon.Lemmas.Hopf.DoubleCenter.InductionHopf
import Canon.Lemmas.FurtherNotions.Agreement.HopfAlgebraMonad
import Canon.Lemmas.FurtherNotions.Agreement.NegatedIdentity
import Canon.Lemmas.FurtherNotions.Agreement.OneAntipode
import Canon.Lemmas.FurtherNotions.HopfMonadAntipodes
import Canon.FurtherNotions.Agreement.HopfMonad

/-!
# Tests for Hopf monads on autonomous categories

* They are the bimonads whose fusion operators are invertible, and their antipodes are unique.
* Examples are `A ⊗ ?` for a Hopf algebra `A` in a braided autonomous category, the monad of a
  monoidal adjunction between autonomous categories, and `X ↦ B ⊗_A X` on the finite-dimensional
  modules over `A`, for a morphism `A → B` of finite-dimensional Hopf algebras.
* A bimonad with a left antipode and no right antipode is none, nor is its opposite, which has a
  right antipode and no left antipode, nor an opmonoidal monad with both antipodes that is no
  bimonad.
-/

namespace FurtherNotions.AutonomousHopfMonadSanity

universe v₁ v₂ v u₁ u₂ u

open CategoryTheory MonoidalCategory

/-- On an autonomous category, a monad is a Hopf monad exactly when it is a bimonad with invertible
fusion operators. -/
theorem iff_isHopfMonad {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    (T : Monad C) [T.toFunctor.OplaxMonoidal] : IsAutonomousHopfMonad T ↔ T.IsHopfMonad :=
  ⟨fun h => (HopfMonad.isHopfMonad_iff T).2
      ⟨h.isBimonad, h.nonempty_leftAntipode, h.nonempty_rightAntipode⟩,
    fun h => have h' := (HopfMonad.isHopfMonad_iff T).1 h; ⟨h'.1, h'.2.1, h'.2.2⟩⟩

/-- A Hopf monad has exactly one left antipode and exactly one right antipode. -/
theorem nonempty_unique_antipodes {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] {T : Monad C} [T.toFunctor.OplaxMonoidal] (h : IsAutonomousHopfMonad T) :
    Nonempty (Unique T.LeftAntipode) ∧ Nonempty (Unique T.RightAntipode) :=
  ⟨⟨⟨⟨h.nonempty_leftAntipode.some⟩, fun _ => Subsingleton.elim _ _⟩⟩,
    ⟨⟨⟨h.nonempty_rightAntipode.some⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩

open scoped HopfObj in
/-- For a Hopf algebra `A` with invertible antipode in a braided autonomous category, `A ⊗ ?` is a
Hopf monad. -/
theorem of_hopfObj {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] (A : C) [HopfObj A] [IsIso 𝒮[A]] :
    IsAutonomousHopfMonad (Checks.HopfMonad.algebraMonad A) :=
  (iff_isHopfMonad _).2 (HopfAlgebraMonad.isHopfMonad A)

/-- The monad of a monoidal adjunction between autonomous categories is a Hopf monad. -/
theorem of_adjunction {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D] {F : C ⥤ D} {U : D ⥤ C}
    (adj : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [adj.IsMonoidal] :
    letI := adj.toMonadOplaxMonoidal
    IsAutonomousHopfMonad adj.toMonad :=
  letI := adj.toMonadOplaxMonoidal
  (iff_isHopfMonad _).2 adj.isHopfMonad_toMonad

/-- For a morphism `A → B` of finite-dimensional Hopf algebras, `X ↦ B ⊗_A X` is a Hopf monad on
the finite-dimensional modules over `A`. -/
theorem induction {k A B : Type u} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B) :
    letI := Hopf.FDRep.rigidCategory (k := k) (A := A)
    IsAutonomousHopfMonad (Hopf.FDRep.inductionMonad φ) :=
  letI := Hopf.FDRep.rigidCategory (k := k) (A := A)
  (iff_isHopfMonad _).2 (Hopf.FDRep.inductionMonad_isHopfMonad φ)

/-- A bimonad with a left antipode need not be a Hopf monad. -/
theorem not_fixing : ¬ IsAutonomousHopfMonad OneAntipode.fixing := fun h =>
  OneAntipode.isEmpty_rightAntipode.elim h.nonempty_rightAntipode.some

/-- A bimonad with a right antipode need not be a Hopf monad. -/
theorem not_fixing_mop : ¬ IsAutonomousHopfMonad OneAntipode.fixing.mop := fun h =>
  OneAntipode.isEmpty_leftAntipode_mop.elim h.nonempty_leftAntipode.some

/-- An opmonoidal monad with antipodes on both sides need not be a Hopf monad. -/
theorem not_negated : ¬ IsAutonomousHopfMonad NegatedIdentity.negated := fun h =>
  NegatedIdentity.not_isBimonad h.isBimonad

end FurtherNotions.AutonomousHopfMonadSanity
