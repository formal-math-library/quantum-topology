/-
Moore spaces and integral singular homology with values in abelian groups.
-/
import Canon.Lemmas.ComplementaryLemmas.SingularHomology.ChangeOfCategory
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Topology.MooreSpace
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Moore spaces in terms of singular homology

* `ComplementaryLemmas.singularHomologyAddEquiv`: integral singular homology in abelian groups is that in
  modules over the integers.
* `ComplementaryLemmas.isMooreSpace_iff`: a CW complex is a Moore space `M(G, n)` of positive degree if and
  only if it is path connected, its integral singular homology is `G` in degree `n` and zero in the
  other positive degrees, and it is simply connected for `n > 1`.
-/

open CategoryTheory Limits AlgebraicTopology Topology TopCat

noncomputable section

namespace ComplementaryLemmas

/-- Integral singular homology in abelian groups and in modules over the integers. -/
def singularHomologyAddEquiv (n : ℕ) (X : Type) [TopologicalSpace X] :
    ((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of (ULift.{0} ℤ))).obj
        (TopCat.of X) ≃+
      ((singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  ((singularHomologyAddCommGrpIso n).app (TopCat.of X)).addCommGroupIsoToAddEquiv.trans
    (((singularHomologyFunctor (ModuleCat ℤ) n).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso).app
        (TopCat.of X)).toLinearEquiv.toAddEquiv

/-- **Moore spaces of positive degree** in terms of integral singular homology. -/
theorem isMooreSpace_iff (G : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) (X : Type)
    [TopologicalSpace X] : IsMooreSpace G n X ↔
      (T2Space X ∧ Nonempty (CWComplex (Set.univ : Set X))) ∧ PathConnectedSpace X ∧
        Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} n).obj
          (AddCommGrpCat.of (ULift.{0} ℤ))).obj (TopCat.of X) ≅ G) ∧
        (∀ i, i ≠ 0 → i ≠ n → IsZero (((singularHomologyFunctor AddCommGrpCat.{0} i).obj
          (AddCommGrpCat.of (ULift.{0} ℤ))).obj (TopCat.of X))) ∧
        (1 < n → SimplyConnectedSpace X) := by
  have key {i : ℕ} (hi : i ≠ 0) : Nonempty (reducedSingularHomology ℤ (TopCat.of X) i ≃+
      ((singularHomologyFunctor AddCommGrpCat.{0} i).obj
        (AddCommGrpCat.of (ULift.{0} ℤ))).obj (TopCat.of X)) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact ⟨(reducedSingularHomologySuccLinearEquiv ℤ X i).toAddEquiv.trans
      (singularHomologyAddEquiv (i + 1) X).symm⟩
  obtain ⟨e⟩ := key hn
  constructor
  · rintro ⟨h0, h1, h2, ⟨f⟩, h3, h4⟩
    refine ⟨⟨h1, h2⟩, pathConnectedSpace_of_subsingleton_reducedSingularHomology_zero ℤ X
      (h3 0 hn.symm), ⟨(e.symm.trans f).toAddCommGrpIso⟩, fun i hi hin => ?_, h4⟩
    obtain ⟨g⟩ := key hi
    have := h3 i hin
    have := g.symm.toEquiv.subsingleton
    exact AddCommGrpCat.isZero_of_subsingleton _
  · rintro ⟨⟨h1, h2⟩, h3, ⟨f⟩, h4, h5⟩
    refine ⟨h3.nonempty, h1, h2, ⟨e.trans f.addCommGroupIsoToAddEquiv⟩, fun i hi => ?_, h5⟩
    obtain rfl | hi0 := eq_or_ne i 0
    · exact subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace ℤ X
    · obtain ⟨g⟩ := key hi0
      have := AddCommGrpCat.subsingleton_of_isZero (h4 i hi0 hi)
      exact g.toEquiv.subsingleton

end ComplementaryLemmas
