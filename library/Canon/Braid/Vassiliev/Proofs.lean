import Canon.Braid.Vassiliev.Statements
import Canon.Lemmas.Braid.VassilievAugmentation

/-!
# Vassiliev invariants separate braids: proof

The desingularization of a singular braid with `d` double points is a braid times an element of
the `d`-th power of the augmentation ideal of the integral group ring of the pure braid group.
By combing, the pure braid groups are iterated almost direct products of free groups, so each
non-trivial pure braid is told apart from `1` by an integer-valued function that kills a power of
that ideal; transported to a coset of the pure braid group, such a function is a Vassiliev
invariant of the corresponding permutation class.
-/

universe u

open Pointwise GroupAlgebra

namespace Braid

/-- Vassiliev invariants separate braids.

Route: the identification of the Vassiliev invariants of the class `b P_m` with those of the pure
braids under `p ↦ b p` is `Braid.isVassilievOn_toPerm_iff`; the coset description is
`Braid.PureBraidGroup.setOf_toPerm_eq` and `Braid.PureBraidGroup.bijOn_mul_left`. The separation
of pure braids follows the book's chain of §12.3.1–12.3.2: singular braids with `k` double points
lie in the `k`-th power of the augmentation ideal of `ℤ[P_m]` (`Braid.desingularize_mem_cosetFil`,
in the form needed for all permutation classes); combing `P_{n+1} ≅ F_n ⋊ P_n`
(`Braid.combing`); the lemma that this semidirect product is almost direct
(`Braid.pureArtin_conj`, `Braid.single_pureArtin_sub_single_mem_augPow_two`); the description of
the powers of the augmentation ideal of an almost direct product of §12.1.7
(`GroupAlgebra.augPow_le_fil`, `GroupAlgebra.leftRetraction_mem_augPow`); and the corollary of
§12.2.1 that Vassiliev invariants distinguish the elements of a free group
(`GroupAlgebra.dimSeparated_freeGroup`). They are assembled in
`Braid.dimSeparated_pureBraidGroup` and `Braid.exists_isVassilievOn_ne_of_dimSeparated`.
Departure: the book obtains the separation from the injectivity of the Magnus expansion of pure
braids with values in the completed algebra of horizontal chord diagrams; here no power series
are used. Elements of a free group are separated by matrix coefficients of unipotent
representations on integer sequences (`GroupAlgebra.PathRep.rep`), which play the role of the
coefficients of the Magnus expansion, and the induction over the strands uses the linear
retraction of the group ring of `F_n ⋊ P_n` onto that of `F_n` and the projection to `P_n`
(`GroupAlgebra.DimSeparated.semidirectProduct`) instead of the combed Magnus expansion. -/
theorem vassiliev_invariants_separate_braids_proved (m : ℕ) (hm : 1 ≤ m) :
    (∀ b : BraidGroup m,
      {β : BraidGroup m | BraidGroup.toPerm m β = BraidGroup.toPerm m b} =
        b • (PureBraidGroup m : Set (BraidGroup m))) ∧
    (∀ b : BraidGroup m,
      Set.BijOn (fun p : BraidGroup m => b * p) (PureBraidGroup m : Set (BraidGroup m))
        {β : BraidGroup m | BraidGroup.toPerm m β = BraidGroup.toPerm m b}) ∧
    (∀ (b : BraidGroup m) (k : ℕ) (A : Type u) [AddCommGroup A] (v : BraidGroup m → A),
      IsVassilievOn (BraidGroup.toPerm m b) k v ↔
        IsVassilievOn (1 : Equiv.Perm (Fin m)) k fun p : BraidGroup m => v (b * p)) ∧
    (∀ β β' : BraidGroup m, β ≠ β' → BraidGroup.toPerm m β = BraidGroup.toPerm m β' →
      ∃ (k : ℕ) (v : BraidGroup m → ℤ),
        IsVassilievOn (BraidGroup.toPerm m β) k v ∧ v β ≠ v β') ∧
    ∀ p p' : BraidGroup m, p ∈ PureBraidGroup m → p' ∈ PureBraidGroup m → p ≠ p' →
      ∃ (k : ℕ) (v : BraidGroup m → ℤ),
        IsVassilievOn (1 : Equiv.Perm (Fin m)) k v ∧ v p ≠ v p' := by
  have _ := hm
  refine ⟨PureBraidGroup.setOf_toPerm_eq, PureBraidGroup.bijOn_mul_left,
    fun b k A _ v => isVassilievOn_toPerm_iff b k v,
    fun β β' hne hperm =>
      exists_isVassilievOn_ne_of_dimSeparated (dimSeparated_pureBraidGroup m) hne hperm,
    fun p p' hp hp' hne => ?_⟩
  have hperm : BraidGroup.toPerm m p = BraidGroup.toPerm m p' := by
    rw [PureBraidGroup.mem_iff.1 hp, PureBraidGroup.mem_iff.1 hp']
  obtain ⟨k, v, hv, hvne⟩ :=
    exists_isVassilievOn_ne_of_dimSeparated (dimSeparated_pureBraidGroup m) hne hperm
  rw [PureBraidGroup.mem_iff.1 hp] at hv
  exact ⟨k, v, hv, hvne⟩

end Braid
