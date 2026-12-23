/-
An acyclic space that is not simply connected.
-/
import Canon.Lemmas.ComplementaryLemmas.PlusConstruction.AcyclicComplex
import Canon.Lemmas.ComplementaryLemmas.SingularHomology.ChangeOfCategory

/-!
# An acyclic space that is not simply connected

The homology of a space does not see a perfect fundamental group.

* `ComplementaryLemmas.exists_acyclic_not_simplyConnected`: a path connected space whose integral homology
  vanishes in positive degrees, but which is not simply connected.
-/

open CategoryTheory Limits AlgebraicTopology
open scoped commutatorElement

universe u

namespace ComplementaryLemmas

/-- **An acyclic space that is not simply connected.** -/
theorem exists_acyclic_not_simplyConnected : ∃ (B : Type u) (_ : TopologicalSpace B),
    PathConnectedSpace B ∧ ¬ SimplyConnectedSpace B ∧
      ∀ n ≠ 0, IsZero (((singularHomologyFunctor AddCommGrpCat.{u} n).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).obj (TopCat.of B)) := by
  obtain ⟨a, b, g, hg, hg1⟩ := exists_commutators_binaryIcosahedral
  obtain ⟨P⟩ : Nonempty Manifold3.PoincareSphere := inferInstance
  obtain ⟨e⟩ := Manifold3.PoincareSphere.nonempty_fundamentalGroup_mulEquiv P
  let a' : ULift.{u} (Fin 5) → ULift.{u} (Fin 5) := fun i => ⟨a i.down⟩
  let b' : ULift.{u} (Fin 5) → ULift.{u} (Fin 5) := fun i => ⟨b i.down⟩
  refine ⟨CommutatorComplex a' b', inferInstance, CommutatorComplex.pathConnectedSpace,
    fun h => ?_, fun n hn => ?_⟩
  · refine not_subsingleton_iff_nontrivial.2 (CommutatorComplex.nontrivial_fundamentalGroup
      (a := a') (b := b') (i₀ := ⟨0⟩) (fun i => e.symm (g i.down)) (fun i => ?_)
        fun h => hg1 0 ?_) inferInstance
    · rw [hg, map_commutatorElement]
    · exact e.symm.injective (h.trans (map_one _).symm)
  · exact ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).map_isZero
      (CommutatorComplex.isZero_singularHomologyFunctor (a := a') (b := b')
        (ModuleCat.of ℤ (ULift.{u} ℤ)) hn)).of_iso ((singularHomologyAddCommGrpIso n).app _)

end ComplementaryLemmas
