import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.CrystalCorepresents
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.UnderEvaluation
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# The universal class of the crystal of the free connection at the tautological point

The value at the tautological point of the crystal of the free connection receives the unit by a
class that is universal among sections over the points of finite type: restriction to the points
under the tautological point has it, and evaluation there is an equivalence.

## Main results

* `DerivedGeometry.DeRhamLine.exists_universal_unit_crystal`: the universal class.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityFoundations

namespace DerivedGeometry.DeRhamLine

variable (k : Type u)

/-- A universal class stays universal after an equivalence. -/
theorem bijective_map_comp_of_isEquivalence {A B C : SSet.{u + 1}} (F : A ⟶ B) (G : B ⟶ C)
    (hG : IsEquivalence G) {a : A _⦋0⦌} {x : B _⦋0⦌}
    {η : hoObj x ⟶ hoObj (F.app _ a)}
    (hη : ∀ b : A _⦋0⦌, Function.Bijective fun f : hoObj a ⟶ hoObj b =>
      η ≫ (Truncated.mapHomotopyCategory ((truncation 2).map F)).map f)
    {E : A ⟶ C} (hE : F ≫ G = E) {u : C _⦋0⦌} (hu : G.app _ x = u) :
    ∃ η' : hoObj u ⟶ (hoFunctor.map E).toFunctor.obj (hoObj a),
      ∀ b, Function.Bijective fun f : hoObj a ⟶ b => η' ≫ (hoFunctor.map E).toFunctor.map f := by
  subst hE hu
  have := isEquivalence_hoFunctor_map hG
  rw [hoFunctor.map_comp]
  refine ⟨(hoFunctor.map G).toFunctor.map η, fun b => ?_⟩
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  have h := (((hoFunctor.map G).toFunctor.map_injective.comp (hη b).1))
  refine ⟨fun f g e => h ?_, fun g => ?_⟩
  · exact ((hoFunctor.map G).toFunctor.map_comp _ _).trans
      (e.trans ((hoFunctor.map G).toFunctor.map_comp _ _).symm)
  · obtain ⟨g', hg⟩ := (hoFunctor.map G).toFunctor.map_surjective (X := hoObj x)
      (Y := hoObj (F.app _ b)) g
    obtain ⟨f, hf⟩ := (hη b).2 g'
    exact ⟨f, ((hoFunctor.map G).toFunctor.map_comp _ _).symm.trans
      ((congrArg (hoFunctor.map G).toFunctor.map hf).trans hg)⟩

variable [Field k] [CharZero k]

/-- **The crystal of the free connection is free on the unit at the tautological point.** -/
theorem exists_universal_unit_crystal :
    ∃ η : hoObj (unitObject (tautAlgebra k)) ⟶
        (evalTautHo k).obj (hoObj (crystalSection (weylGenerator k))),
      ∀ b, Function.Bijective fun f : hoObj (crystalSection (weylGenerator k)) ⟶ b =>
        η ≫ (evalTautHo k).map f := by
  obtain ⟨ε, hε⟩ := exists_bijective_rankOneToCrystal k
  exact bijective_map_comp_of_isEquivalence (restrictUnder k) (evalUnder k)
    (isEquivalence_evalUnder k) hε (restrictUnder_evalUnder k) (evalUnder_rankOneSection k)

end DerivedGeometry.DeRhamLine
