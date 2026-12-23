import Canon.Lemmas.DerivedGeometry.FormsComplexes.Proofs.ModuleEquivalence
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.Proofs.ModuleDiagram
import Canon.Lemmas.FurtherTheory.DerivedGeometry.Proofs.PerfectArtinStack
import Canon.Lemmas.FurtherTheory.DerivedGeometry.Proofs.SheavesAgree

/-!
# Perfect stacks by simplicial algebras and by dg algebras

Over a ring that contains the rational numbers, the sheaves on a prestack that are glued from
modules over dg algebras are equivalent to those glued from modules over simplicial algebras.  So
a prestack is perfect for the one kind of sheaves exactly when it is for the other.

## Main results

* `DerivedGeometry.exists_moduleDiagrams`: one diagram on animated algebras for both kinds;
* `DerivedGeometry.Prestack.exists_isEquivalence_qcoh`: the sheaves are equivalent;
* `DerivedGeometry.Prestack.isPerfectStack_iff_isPerfectQC`: perfect stacks agree;
* `DerivedGeometry.Prestack.isPerfectArtinStack_iff_isPerfectQC`: so do perfect Artin stacks.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

variable (k) in
/-- **One functor on animated algebras gives the modules over simplicial and over dg algebras.** -/
theorem exists_moduleDiagrams :
    ∃ (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1})
      (e : catElements (onSimplicialAlgebras k D) ⟶ _) (e' : catElements (onDGAlgebras k D) ⟶ _),
      IsClassifyingEquivalence (onSimplicialAlgebras k D) (modulesProj k) e ∧
        IsClassifyingEquivalence (onDGAlgebras k D) (dgModulesProj k) e' := by
  have sq := IsPullback.of_hasPullback (dgModulesProj k)
    (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  have sq' := IsPullback.of_hasPullback (modulesProj k) (nerveMap (SemifreePair.cyclesFunctor k))
  obtain ⟨J, hJ⟩ := SemifreePair.exists_isEquivalenceOver sq sq'
  exact exists_commonModuleDiagram k sq sq' hJ

namespace Prestack

/-- **Sheaves over simplicial algebras and over dg algebras are equivalent** on every prestack, and
the dualisable ones are the same. -/
theorem exists_isEquivalence_qcoh (Y : Prestack k) :
    ∃ F : (QC Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}), InfinityCat.IsEquivalence F ∧
      ∀ x, IsDualisable (qcohProj Y) (F.app _ x) ↔ IsDualisable (qcProj Y) x := by
  obtain ⟨D, e, e', h, h'⟩ := exists_moduleDiagrams k
  exact FurtherTheory.exists_isEquivalence_qcoh_of_diagram h h' Y

/-- **A prestack is perfect for sheaves over dg algebras exactly when it is for sheaves over
simplicial algebras.** -/
theorem isPerfectStack_iff_isPerfectQC {Y : Prestack k} : Y.IsPerfectStack ↔ Y.IsPerfectQC := by
  obtain ⟨D, e, e', h, h'⟩ := exists_moduleDiagrams k
  exact FurtherTheory.isPerfectStack_iff_of_diagram h h'

/-- An Artin stack is perfect as one exactly when it is for sheaves over simplicial algebras. -/
theorem isPerfectArtinStack_iff_isPerfectQC {Y : Prestack k} (hY : Y.IsArtinStack) :
    Y.IsPerfectArtinStack ↔ Y.IsPerfectQC :=
  (FurtherTheory.PerfectArtinStack.isPerfectArtinStack_iff_isPerfectStack hY).trans
    isPerfectStack_iff_isPerfectQC

end Prestack

end DerivedGeometry
