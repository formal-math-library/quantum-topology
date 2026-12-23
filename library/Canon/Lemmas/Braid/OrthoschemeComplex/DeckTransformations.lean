import Canon.Lemmas.Braid.OrthoschemeComplex.GluedComplex

/-!
# The braid group acts by the deck transformations

* `Braid.OrthoschemeComplex.exists_isCoveringMap_comp_eq_iff`: a map of the orthoscheme complex to
  itself is a deck transformation over the one-vertex complex exactly when it is the action of a
  braid.
-/

open Geometry.OrthoschemeComplex

namespace Braid.OrthoschemeComplex

/-- **The braid group acts by the deck transformations.** The orthoscheme complex of the braid group
covers the one-vertex complex, which is glued from the orthoscheme complex of the noncrossing
partitions. A continuous map `f` lies over the one-vertex complex exactly when it is the action of a
braid, of one only. -/
theorem exists_isCoveringMap_comp_eq_iff (n : ℕ) :
    ∃ p : OrthoschemeComplex n → GluedComplex n, IsCoveringMap p ∧
      (∀ q : NoncrossingComplex n, p (ofNoncrossing q) = .mk _ q) ∧
      ∀ f : OrthoschemeComplex n → OrthoschemeComplex n,
        Continuous f ∧ p ∘ f = p ↔ ∃! g : BraidGroup n, f = instMulAction.smul g := by
  obtain ⟨e, he, hq, -, -⟩ := exists_isometryEquiv_gluedComplex n
  have := contractibleSpace n
  refine ⟨_, he.isCoveringMap, hq, fun f => ⟨fun ⟨hf, hp⟩ => ?_, fun ⟨g, hg, _⟩ => ?_⟩⟩
  · let x : OrthoschemeComplex n := vertex _ _ 1
    obtain ⟨g, hg⟩ := he.apply_eq_iff_mem_orbit.1 (congrFun hp x)
    refine ⟨g, he.isCoveringMap.eq_of_comp_eq hf (isometry_smul g).continuous
      (hp.trans (funext fun y => ?_)) x hg.symm, fun g' hg' => ?_⟩
    · exact congrArg e (mk_smul g y).symm
    · have h : g' • x = g • x := (congrFun hg' x).symm.trans hg.symm
      exact (inv_mul_eq_one.1 (eq_one_of_smul_eq (by rw [mul_smul, h, inv_smul_smul]))).symm
  · subst hg
    exact ⟨(isometry_smul g).continuous, funext fun y => congrArg e (mk_smul g y)⟩

end Braid.OrthoschemeComplex
