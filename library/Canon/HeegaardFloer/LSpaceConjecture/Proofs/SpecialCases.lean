/-
Reductions and special cases of the known cases of the L-space conjecture.
-/
import Canon.HeegaardFloer.LSpace
import Canon.Lemmas.FloerAnalysis.LSP.Proofs.HatRank
import Canon.Lemmas.OrderedGroup.Cone
import Canon.OrderedGroup.Orderable
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.HeegaardFloer.LensTorus

/-!
# Steps towards the known cases of the L-space conjecture

The three clauses of the theorem that co-orientable taut foliations obstruct L-spaces come down
to the last one: every closed oriented three-manifold has a hat Floer homology, of dimension at
least `|H₁(Y; ℤ)|`.  For lens spaces the equivalence with left-orderability is proved: they are
L-spaces, and their fundamental groups are finite.

## Main results

* `FloerTheory.LSpaceConjecture.exists_and_forall_lt_and_not_isLSpace`: a rational homology
  sphere that is not an L-space has all three properties of the obstruction theorem.
* `FloerTheory.LSpaceConjecture.not_nontrivial_and_leftOrderable_of_finite`: a finite group is
  not left-orderable in the strict sense.
* `FloerTheory.LSpaceConjecture.not_isLSpace_iff_leftOrderable_of_homeomorph_lensSpace`: lens
  spaces satisfy the equivalence of not being an L-space and left-orderability.
-/

open Topology
open scoped Manifold ContDiff

namespace FloerTheory.LSpaceConjecture

open HeegaardFloer

universe u

/-- **The obstruction theorem comes down to not being an L-space**: a rational homology sphere
that is not an L-space has a hat Floer homology, and each has dimension above `|H₁(Y; ℤ)|`. -/
theorem exists_and_forall_lt_and_not_isLSpace (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hL : ¬ IsLSpace Y) :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology Y V) ∧
      (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V], IsHatHomology Y V →
        Manifold3.firstHomologyOrder Y < Module.finrank (ZMod 2) V) ∧
      ¬ IsLSpace Y := by
  obtain ⟨o⟩ := hor
  have := hY.2.2.1
  have := hY.2.2.2.2.1
  exact ⟨exists_isHatHomology_of_smooth o, (not_isLSpace_iff_forall_lt_finrank o hY).1 hL, hL⟩

/-- A finite group is not both non-trivial and left-orderable. -/
theorem not_nontrivial_and_leftOrderable_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ (Nontrivial G ∧ Group.LeftOrderable G) := by
  rintro ⟨hn, lt, hlt, hl⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (LeftInvariantOrder.eq_one_of_pow_eq_one hl (orderOf_pos g).ne' (pow_orderOf_eq_one g))

/-- **Lens spaces**: for a space homeomorphic to `L(p, q)` with `p ≥ 1` and `q` coprime to `p`,
not being an L-space and having a non-trivial left-orderable fundamental group are equivalent,
both failing. -/
theorem not_isLSpace_iff_leftOrderable_of_homeomorph_lensSpace {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    (e : Manifold3.LensSpace p q ≃ₜ Y) (x : Y) :
    ¬ IsLSpace Y ↔
      Nontrivial (FundamentalGroup Y x) ∧ Group.LeftOrderable (FundamentalGroup Y x) := by
  have hcard : Nat.card (FundamentalGroup Y x) = p :=
    Manifold3.ComplexSphere.card_fundamentalGroup_of_cyclic
      (f := fun z => e (Manifold3.LensSpace.mk p q z))
      (e.isQuotientMap.comp LensTorus.isQuotientMap_mk)
      (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hq
      (fun _ _ => e.injective.eq_iff.trans (LensTorus.mk_eq_iff _ _)) x
  have : Finite (FundamentalGroup Y x) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne')
  exact iff_of_false (not_not_intro (Knot.isLSpace_lensSpace_of_homeomorph hp hq e))
    (not_nontrivial_and_leftOrderable_of_finite _)

end FloerTheory.LSpaceConjecture
