/-
Finite type invariants and clasper surgery on integral homology 3-spheres: proof.
-/
import Canon.Clasper.YFiltration.Proofs
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.CapTransfer
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.UniversalInvariant
import Canon.FurtherTheorems.FiniteTypeHomologySphere.Statements
import Mathlib.Algebra.Group.Shrink

/-!
# Finite type invariants of integral homology spheres: proof

`FurtherTheorems.yEquivalent_succ_iff_forall_invariant_eq_proved` proves
`FurtherTheorems.yEquivalent_succ_iff_forall_invariant_eq`.
-/

universe u

open FiniteTypeFoundations FurtherTheorems.FiniteTypeHomologySphere

namespace FurtherTheorems

/-- **Integral homology spheres that finite type invariants do not distinguish** are
`Y_{k+1}`-equivalent, and conversely.

Route: as in the source, which refers to its proof for knots, the homology spheres modulo
`Y_{k+1}`-equivalence form an abelian group, and the class in this group is itself an invariant of
degree `k` (`FurtherTheorems.FiniteTypeHomologySphere.exists_invariant`), so it decides.  The other
implication is `Clasper.yEquivalent_invariant_eq_proved`.  Departures: the group is made of homology
cubes, composed as cobordisms, and a homology sphere enters through the complement of a cube
(`exists_isPunctured`, `yEquivalent_of_ykEquivalent`); and that the class vanishes on the brackets
of claspers with `k + 1` nodes (`sum_isCube_eq_zero`) does not come from moves on claspers, but from
the factorisation of surgeries through one standard pair of cobordisms
(`FiniteTypeFoundations.surgeriesFactor_pair`) and a lemma on group rings
(`lift_eq_zero_of_mem_weighted`). -/
theorem yEquivalent_succ_iff_forall_invariant_eq_proved (k : ℕ)
    (M M' : BordismB.ClosedOrientedManifold 3)
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier)
    (hM' : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M'.carrier) :
    ∃ h : Clasper.YEquivalent 1 M M',
      (Clasper.YEquivalent (k + 1) M M' ↔
        ∀ (X : Type u) [AddCommGroup X] (v : FreeAbelianGroup (Clasper.YClass M) →+ X),
          Clasper.IsYInvariantOfDegree M k v →
            v (FreeAbelianGroup.of (Clasper.YClass.mk M M (Relation.EqvGen.refl M))) =
              v (FreeAbelianGroup.of (Clasper.YClass.mk M M' h))) := by
  obtain ⟨C, hC, hCM, hCc⟩ := exists_isPunctured hM
  obtain ⟨C', hC', hCM', hCc'⟩ := exists_isPunctured hM'
  refine ⟨yEquivalent_of_ykEquivalent hCc hCc' (ykEquivalent_one_zero ⟨_, C, rfl, hC⟩
    ⟨_, C', rfl, hC'⟩), fun h X _ v hv => ?_, fun h => ?_⟩
  · exact (Clasper.yEquivalent_invariant_eq_proved (k + 1) (by omega) M M' h).choose_spec k v
      k.lt_succ_self hv
  · obtain ⟨v, hv, hvC⟩ := exists_invariant k hM
    let e := MulEquiv.toAdditive (Shrink.mulEquiv.{u} (α := ClassMod k 0 0))
    have h' := e.symm.injective (h _ (e.symm.toAddMonoidHom.comp v)
      fun x hx => (congrArg e.symm (hv x hx)).trans (map_zero _))
    exact yEquivalent_of_ykEquivalent hCc hCc' (ClassMod.mk_eq_mk.1 (Additive.ofMul.injective
      ((hvC M _ C hC hCM).symm.trans (h'.trans (hvC M' _ C' hC' hCM')))))

end FurtherTheorems
