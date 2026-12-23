import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Segal and product conditions along levelwise weak equivalences of families

A natural transformation of families of uple spaces of Kan complexes which is a weak homotopy
equivalence at every level transfers the uple Segal conditions and the conditions that maps to
finite products are weak homotopy equivalences.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_piLift_iff_of_levelwise`
* `HigherCat.Bridge.isNUpleSegal_obj_iff_of_levelwise`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.Bridge

variable {n : ℕ} {J : Type*} [Category J] {Y Y' : J ⥤ NUpleSimplicialSpace.{u} n}
  (θ : Y ⟶ Y') (kY : ∀ j K, SSet.KanComplex ((Y.obj j).obj K))
  (kY' : ∀ j K, SSet.KanComplex ((Y'.obj j).obj K))
  (hθ : ∀ j K, IsWeakEquivalence ((θ.app j).app K))

include kY kY' hθ

/-- The uple Segal conditions of the values go along a levelwise weak equivalence of families. -/
theorem isNUpleSegal_obj_iff_of_levelwise (j : J) :
    IsNUpleSegal (Y.obj j) ↔ IsNUpleSegal (Y'.obj j) :=
  isNUpleSegal_iff_of_levelwise (θ.app j) (kY j) (kY' j) (hθ j)

/-- A map to a finite product of values is a weak equivalence in one family exactly when it is in
the other. -/
theorem isWeakEquivalence_piLift_iff_of_levelwise {ι : Type} [Finite ι] {a : J} {b : ι → J}
    (g : ∀ i, a ⟶ b i) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i => (Y.map (g i)).app K) ↔
      IsWeakEquivalence (Pi.lift fun i => (Y'.map (g i)).app K) := by
  have := fun i => kY (b i) K
  have := fun i => kY' (b i) K
  have hπ : IsWeakEquivalence (Limits.Pi.map fun i => (θ.app (b i)).app K) :=
    isWeakEquivalence_pi_map fun i => hθ (b i) K
  have e : (Pi.lift fun i => (Y.map (g i)).app K) ≫
      (Limits.Pi.map fun i => (θ.app (b i)).app K) =
      (θ.app a).app K ≫ Pi.lift fun i => (Y'.map (g i)).app K :=
    Limits.Pi.hom_ext _ _ fun i => by
      simp [← NatTrans.comp_app, θ.naturality]
  exact ⟨fun h => IsWeakEquivalence.of_comp_left (hθ a K) (e ▸ h.comp hπ),
    fun h => IsWeakEquivalence.of_comp_right hπ (e.symm ▸ (hθ a K).comp h)⟩

end HigherCat.Bridge
