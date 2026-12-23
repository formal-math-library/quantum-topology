/-
Pairs of objects as families of two objects, and functors of two variables.
-/
import Canon.Lemmas.PrOperad.Multilinear
import Canon.PrTensor.DeligneKelly
import Mathlib.Tactic.FinCases

/-!
# Pairs as families

A functor on the families of two objects is a functor of two variables.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits PrTensor

universe u

namespace BraidedDualizability.TensModel

section Pairs

variable {C : Fin 2 → Type*} [∀ s, Category (C s)]

/-- Pairs as families of two objects. -/
def familyOfPair : C 0 × C 1 ⥤ ∀ s, C s :=
  Functor.pi' fun s => match s with
    | 0 => CategoryTheory.Prod.fst _ _
    | 1 => CategoryTheory.Prod.snd _ _

/-- Families of two objects as pairs. -/
def pairOfFamily : (∀ s, C s) ⥤ C 0 × C 1 :=
  (Pi.eval C 0).prod' (Pi.eval C 1)

/-- A family of two objects is the family of its pair. -/
def familyPairIso : pairOfFamily ⋙ familyOfPair ≅ 𝟭 (∀ s, C s) :=
  NatIso.ofComponents (fun _ => Pi.isoMk fun s => match s with
    | 0 => Iso.refl _
    | 1 => Iso.refl _) fun _ => funext fun s => match s with
    | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
    | 1 => (Category.comp_id _).trans (Category.id_comp _).symm

end Pairs

section Linear

variable {k : Type u} [Field k] {C : Fin 2 → Type (u + 1)} [∀ i, Category.{u} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] {E : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] {G : (∀ i, C i) ⥤ E} (hG : IsCocontinuousMultilinear k G)

include hG

/-- A functor of two variables that is cocontinuous and linear in each of them, with the first
variable fixed. -/
theorem isCocontinuousLinear_curry_obj (X : C 0) [Nonempty (C 1)] :
    IsCocontinuousLinear k ((Functor.curry.obj (familyOfPair ⋙ G)).obj X) := by
  let x : ∀ i, C i := familyOfPair.obj (X, Classical.arbitrary (C 1))
  have h : Prod.sectR X (C 1) ⋙ familyOfPair = single x (1 : Fin 2) :=
    Functor.pi_ext _ _ fun j => by
      fin_cases j
      · exact (single_comp_eval_of_ne x (by decide : (1 : Fin 2) ≠ 0)).symm
      · exact (single_comp_eval_self x (1 : Fin 2)).symm
  obtain ⟨h₁, h₂, h₃⟩ := hG 1 x
  rw [← h] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- A functor of two variables that is cocontinuous and linear in each of them, with the second
variable fixed. -/
theorem isCocontinuousLinear_curry_flip_obj (Y : C 1) [Nonempty (C 0)] :
    IsCocontinuousLinear k ((Functor.curry.obj (familyOfPair ⋙ G)).flip.obj Y) := by
  let x : ∀ i, C i := familyOfPair.obj (Classical.arbitrary (C 0), Y)
  have h : Prod.sectL (C 0) Y ⋙ familyOfPair = single x (0 : Fin 2) :=
    Functor.pi_ext _ _ fun j => by
      fin_cases j
      · exact (single_comp_eval_self x (0 : Fin 2)).symm
      · exact (single_comp_eval_of_ne x (by decide : (0 : Fin 2) ≠ 1)).symm
  obtain ⟨h₁, h₂, h₃⟩ := hG 0 x
  rw [← h] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end Linear

end BraidedDualizability.TensModel
