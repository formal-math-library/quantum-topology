import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Noetherian objects of an abelian category

In an abelian category the noetherian objects are closed under quotients and extensions, so they
form a Serre class.
-/

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Subobject

/-- A morphism factors through a subobject exactly when it vanishes in the quotient. -/
theorem factors_iff_comp_cokernel_π_eq_zero {X T : C} (A : Subobject X) (t : T ⟶ X) :
    A.Factors t ↔ t ≫ cokernel.π A.arrow = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← A.factorThru_arrow t h, Category.assoc, cokernel.condition, comp_zero]
  · rw [← Abelian.monoLift_comp A.arrow t h]
    exact factors_comp_arrow _

/-- Factoring through a subobject can be checked after an epimorphism. -/
theorem factors_epi_comp_iff {X T T' : C} (A : Subobject X) (π : T' ⟶ T) [Epi π] (t : T ⟶ X) :
    A.Factors (π ≫ t) ↔ A.Factors t := by
  rw [factors_iff_comp_cokernel_π_eq_zero, factors_iff_comp_cokernel_π_eq_zero, Category.assoc,
    comp_eq_zero_iff_of_epi π]

end Subobject

instance : (isNoetherianObject (C := C)).IsClosedUnderQuotients where
  prop_of_epi {X Y} p _ (hX : WellFoundedGT (Subobject X)) := by
    refine StrictMono.wellFoundedGT (f := (Subobject.pullback p).obj) fun A B h =>
      lt_of_le_not_ge ((Subobject.pullback p).monotone h.le) fun h' => h.not_ge ?_
    refine Subobject.le_of_factors ?_
    have : A.Factors (pullback.snd p B.arrow ≫ B.arrow) := by
      rw [← pullback.condition, ← pullback_factors_iff]
      refine Subobject.factors_of_le _ h' ?_
      rw [pullback_factors_iff, pullback.condition]
      exact Subobject.factors_comp_arrow _
    exact (A.factors_epi_comp_iff _ _).1 this

instance : (isNoetherianObject (C := C)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS (h₁ : WellFoundedGT (Subobject S.X₁))
      (h₃ : WellFoundedGT (Subobject S.X₃)) := by
    have := hS.mono_f
    refine StrictMono.wellFoundedGT (β := Subobject S.X₁ × Subobject S.X₃)
      (f := fun A => ((Subobject.pullback S.f).obj A, imageSubobject (A.arrow ≫ S.g)))
      fun A B h => lt_of_le_not_ge ⟨(Subobject.pullback S.f).monotone h.le, ?_⟩ fun h' =>
        h.not_ge (Subobject.le_of_factors ?_)
    · dsimp only
      rw [← Subobject.ofLE_arrow h.le, Category.assoc]
      exact imageSubobject_comp_le _ _
    · have h₃ : (imageSubobject (A.arrow ≫ S.g)).Factors (B.arrow ≫ S.g) :=
        Subobject.factors_of_le _ h'.2 (by
          simpa using imageSubobject_factors_comp_self (f := B.arrow ≫ S.g) (𝟙 _))
      obtain ⟨T, π, _, a, ha⟩ := surjective_up_to_refinements_of_epi
        (factorThruImageSubobject (A.arrow ≫ S.g)) (Subobject.factorThru _ _ h₃)
      have hd : (π ≫ B.arrow - a ≫ A.arrow) ≫ S.g = 0 := by
        have := ha =≫ (imageSubobject (A.arrow ≫ S.g)).arrow
        simp only [Category.assoc, Subobject.factorThru_arrow, imageSubobject_arrow_comp] at this
        simp [this]
      have hB : B.Factors (π ≫ B.arrow - a ≫ A.arrow) := by
        rw [sub_eq_add_neg, ← Preadditive.neg_comp]
        exact Subobject.factors_add _ _ (Subobject.factors_comp_arrow _)
          (Subobject.factors_of_le _ h.le (Subobject.factors_comp_arrow _))
      have hA : A.Factors (π ≫ B.arrow - a ≫ A.arrow) := by
        rw [← hS.exact.lift_f _ hd, ← pullback_factors_iff] at hB ⊢
        exact Subobject.factors_of_le _ h'.1 hB
      refine (A.factors_epi_comp_iff π _).1 ?_
      rw [← sub_add_cancel (π ≫ B.arrow) (a ≫ A.arrow)]
      exact Subobject.factors_add _ _ hA (Subobject.factors_comp_arrow _)

/-- The noetherian objects of an abelian category form a Serre class. -/
instance : (isNoetherianObject (C := C)).IsSerreClass where

/-- An epimorphism from a noetherian object to itself is a monomorphism. -/
theorem mono_of_epi_of_isNoetherianObject {X : C} [IsNoetherianObject X] (f : X ⟶ X) [Epi f] :
    Mono f := by
  let φ : End X := f
  have hφ (n : ℕ) : Epi (φ ^ n : End X) := by
    induction n with
    | zero => exact inferInstanceAs (Epi (𝟙 X))
    | succ n _ => rw [pow_succ]; exact epi_comp f (φ ^ n : End X)
  have hle {n m : ℕ} (h : n ≤ m) :
      kernelSubobject (φ ^ n : End X) ≤ kernelSubobject (φ ^ m : End X) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, pow_add]
    exact kernelSubobject_comp_le (φ ^ n : End X) (φ ^ k : End X)
  obtain ⟨n, hn⟩ := monotone_chain_condition_of_isNoetherianObject
    ⟨fun n => kernelSubobject (φ ^ n : End X), fun _ _ => hle⟩
  refine Preadditive.mono_of_cancel_zero _ fun {T} t ht => ?_
  obtain ⟨T', τ, _, s, hs⟩ := surjective_up_to_refinements_of_epi (φ ^ n : End X) t
  refine zero_of_epi_comp τ (hs.trans ?_)
  have h : kernelSubobject (φ ^ n : End X) = kernelSubobject (φ ^ (n + 1) : End X) :=
    hn (n + 1) n.le_succ
  rw [← kernelSubobject_factors_iff, h, kernelSubobject_factors_iff, pow_succ', End.mul_def,
    ← Category.assoc, ← hs, Category.assoc]
  exact (congrArg (τ ≫ ·) ht).trans comp_zero

/-- A noetherian object is not isomorphic to its sum with a nonzero object. -/
theorem isZero_of_iso_biprod {X Y : C} [IsNoetherianObject X] (e : X ≅ X ⊞ Y) : IsZero Y := by
  have := mono_of_epi_of_isNoetherianObject (e.hom ≫ biprod.fst)
  have : (biprod.inr : Y ⟶ X ⊞ Y) ≫ e.inv = 0 := zero_of_comp_mono (e.hom ≫ biprod.fst) (by simp)
  have : (biprod.inr : Y ⟶ X ⊞ Y) = 0 := zero_of_comp_mono e.inv this
  rw [IsZero.iff_id_eq_zero, ← biprod.inr_snd (X := X), this, zero_comp]

end CategoryTheory
