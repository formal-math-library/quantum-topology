/-
The seven subfactor standard invariants of index five, identified: statement.
-/
import Canon.FurtherTheorems.IndexFive
import Canon.Subfactor.Extremal
import Canon.Subfactor.StandardInvariantClass
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The seven standard invariants of index five, identified

Standard invariants are counted up to isomorphism; the numbers in `Fin 7` stand for subfactors that
represent them.

* `FurtherTheorems.IndexFive.exists_seven_standardInvariants`: the seven standard invariants of
  irreducible subfactors of index five, other than the Temperley–Lieb–Jones one, are those of five
  group–subgroup subfactors and the duals of two of them.
-/

open Subfactor

namespace FurtherTheorems.IndexFive

universe u

/-- **The seven standard invariants of index five.** There are seven irreducible subfactors of index
`5` whose standard invariants are not Temperley–Lieb–Jones, are pairwise not isomorphic, and exhaust
the standard invariants of this kind. Numbers `0` to `4` are the group–subgroup subfactors of

* the trivial subgroup of `ℤ/5`;
* a subgroup of order two of the dihedral group of order ten;
* `Aut (ℤ/5)`, which is cyclic of order four, in `ℤ/5 ⋊ Aut (ℤ/5)`;
* `A₄` in `A₅`, as the stabiliser of a point;
* `S₄` in `S₅`, as the stabiliser of a point.

The standard invariants of the first three are self-dual. Those of the last two are not, and numbers
`5` and `6` have the duals of them. The standard invariant of a group–subgroup subfactor depends on
the group and the subgroup alone.

Catalogue: qt-thm-w-part-subfactors-index-at-most-5-2 -/
theorem exists_seven_standardInvariants :
    ∃ (H : Fin 7 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) = 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), P.IsIIOneFactor → Q.IsIIOneFactor → IsIrreducible P Q →
        VonNeumannAlgebra.jonesIndex P Q = 5 →
        IsTemperleyLiebJones P Q ∨ ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∧
      IsGroupSubgroupSubfactorOf (N 0) (M 0) (⊥ : Subgroup (Multiplicative (ZMod 5))) ∧
      IsGroupSubgroupSubfactorOf (N 1) (M 1)
        (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 5)) ∧
      IsGroupSubgroupSubfactorOf (N 2) (M 2)
        (SemidirectProduct.inr : MulAut (Multiplicative (ZMod 5)) →*
          Multiplicative (ZMod 5) ⋊[MonoidHom.id _] MulAut (Multiplicative (ZMod 5))).range ∧
      IsGroupSubgroupSubfactorOf (N 3) (M 3)
        (MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)) ∧
      IsGroupSubgroupSubfactorOf (N 4) (M 4)
        (MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) ∧
      (∀ k ≤ 2, HaveDualStandardInvariants (N k) (M k) (N k) (M k)) ∧
      (¬ HaveDualStandardInvariants (N 3) (M 3) (N 3) (M 3) ∧
        HaveDualStandardInvariants (N 3) (M 3) (N 5) (M 5)) ∧
      (¬ HaveDualStandardInvariants (N 4) (M 4) (N 4) (M 4) ∧
        HaveDualStandardInvariants (N 4) (M 4) (N 6) (M 6)) ∧
      ∀ (k : Fin 7) (G : Type) [Group G] (S : Subgroup G),
        IsGroupSubgroupSubfactorOf (N k) (M k) S →
        ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
          (P Q : VonNeumannAlgebra K), IsGroupSubgroupSubfactorOf P Q S →
          HaveIsomorphicStandardInvariants P Q (N k) (M k) :=
  sorry

end FurtherTheorems.IndexFive
