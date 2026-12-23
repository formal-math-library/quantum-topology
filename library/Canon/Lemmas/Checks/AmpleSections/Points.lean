/-
Line bundles whose sections have no common zero and separate points, by their values at the points.
-/
import Canon.AlgebraicGeometry.Analytic.ComplexPoints
import Canon.Lemmas.Checks.AmpleSections.Criterion
import Canon.Lemmas.StatementNotions.AmpleGenerator.AmplePullback
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Ampleness by the values of sections at complex points

A line bundle on a proper complex variety is ample exactly when the sections of all its large powers
have no common zero and separate the complex points. The value of a section at a complex point is
its inverse image along the point.

## Main results

* `Checks.AmpleSections.pullbackSec_eq_zero_iff`: the zeros of a section, by its values.
* `Checks.AmpleSections.isAmple_iff_analyticPoints`: the criterion.
-/

universe u

open CategoryTheory AlgebraicGeometry Scheme.Modules
open StatementNotions

namespace Checks.AmpleSections

/-- The value of a section of a line bundle at a point with values in a field is zero exactly where
the section vanishes. -/
theorem pullbackSec_eq_zero_iff {X : Scheme.{u}} {N : X.Modules} (hN : N.IsInvertible) {K : Type u}
    [Field K] (p : Spec (.of K) ⟶ X) (s : Γ(N, ⊤)) :
    pullbackSec p N ⊤ s = 0 ↔ p (IsLocalRing.closedPoint K) ∉ nonvanishingLocus N s := by
  have h : pullbackSec p N ⊤ s = pullbackSectionHom p N (V := ⊤) le_rfl s := (res_self _).symm
  have hp := nonvanishingLocus_pullback p hN s
  rw [h]
  refine ⟨fun h₀ hx => ?_, fun hx => ?_⟩
  · obtain ⟨U, hU, e, he⟩ := (hN.pullback p).exists_isGenerator (IsLocalRing.closedPoint K)
    rw [h₀] at hp
    have := (mem_nonvanishingLocus_iff he (f := 0) ((map_zero _).trans (zero_smul _ e).symm) hU).1
      (hp.ge hx)
    rwa [Scheme.basicOpen_zero] at this
  · by_contra h₀
    obtain ⟨y, hy⟩ := exists_mem_nonvanishingLocus (hN.pullback p) h₀
    rw [hp] at hy
    exact hx (Subsingleton.elim y (IsLocalRing.closedPoint K) ▸ hy)

/-- **The criterion.** A line bundle `L` on a proper variety over an algebraically closed field is
ample exactly when, for all large `n`, the sections of its `n`-th power have no common zero and of
two different points of the variety some section has its zero at the first and not at the second. -/
theorem isAmple_iff_analyticPoints {K : Type u} [Field K] [TopologicalSpace K] [IsAlgClosed K]
    (X : Over (Spec (CommRingCat.of K))) [IsProper X.hom] {L : X.left.Modules}
    (hL : L.IsInvertible) :
    IsAmple L ↔ ∀ᶠ n in Filter.atTop,
      (∀ p : analyticPoints X, ∃ s : Γ(tensorPower L n, ⊤), pullbackSec p.1 _ ⊤ s ≠ 0) ∧
        ∀ p q : analyticPoints X, p ≠ q → ∃ s : Γ(tensorPower L n, ⊤),
          pullbackSec p.1 _ ⊤ s = 0 ∧ pullbackSec q.1 _ ⊤ s ≠ 0 := by
  let e : analyticPoints X ≃ closedPoints X.left :=
    (Equiv.subtypeEquivRight fun p => by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]).trans
        (pointEquivClosedPoint X.hom)
  have h₀ (n : ℕ) (p : analyticPoints X) (s : Γ(tensorPower L n, ⊤)) :
      pullbackSec p.1 _ ⊤ s = 0 ↔ (e p).1 ∉ nonvanishingLocus _ s :=
    pullbackSec_eq_zero_iff (isInvertible_tensorPower hL n) p.1 s
  rw [isAmple_iff X.hom hL]
  refine Filter.eventually_congr (.of_forall fun n => and_congr ?_ ?_)
  · simp_rw [ne_eq, h₀, not_not]
    exact Subtype.forall.symm.trans (e.forall_congr_right (q := fun x : closedPoints X.left =>
      ∃ s, x.1 ∈ nonvanishingLocus (tensorPower L n) s)).symm
  · simp_rw [ne_eq, h₀, not_not]
    refine ⟨fun h p q hpq => h _ _ (e p).2 (e q).2 fun h' => hpq (e.injective (Subtype.ext h')),
      fun h x y hx hy hxy => ?_⟩
    have := h (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩) fun h' => hxy (congrArg Subtype.val
      (e.symm.injective h'))
    simpa only [Equiv.apply_symm_apply] using this

end Checks.AmpleSections
