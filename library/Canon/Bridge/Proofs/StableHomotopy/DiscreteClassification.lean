import Canon.Bridge.Proofs.StableHomotopy.DiscreteDegree
import Canon.Lemmas.StableHomotopy.DiscreteTorsion
import Canon.Lemmas.StableHomotopy.ShiftCollapse
import Canon.Lemmas.StableHomotopy.TorsionCriterion

/-!
# The deformation classes are the images of the classes of finite order

When the comparison relation is the graph of a map onto the classes of continuous theories, the
deformation classes of discrete theories are the image of the classes of finite order: these give
discrete theories, and a class that gives one is zero on `π_{n+1} MTH`, so that it comes from a
character of `π_n MTH`, a positive power of which has a logarithm.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.image_isOfFinAddOrder_eq_spanDeformationClasses`
-/

noncomputable section

open CategoryTheory

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift) {J : SequentialSpectrum.{0}}

/-- The image of the classes of finite order is the set of deformation classes of discrete
theories. -/
theorem image_isOfFinAddOrder_eq_spanDeformationClasses (hJ : J.IsAndersonDual 0)
    (hincl : GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.incl)
    (hproj : GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.proj)
    (hlog : SequentialSpectrum.CharactersHaveLogarithms
      (T.madsenTillmann.homotopyGroup (((m + 1 + 1 : ℕ) : ℤ) - 1)))
    {c : (SequentialSpectrum.weakEquivalences.Q.obj T.madsenTillmann ⟶
        SequentialSpectrum.weakEquivalences.Q.obj (SequentialSpectrum.suspension^[m + 1 + 1] J)) →
      L.SpanTheoryClasses J}
    (hc : ∀ u x, L.IsSpanComparisonClass u x ↔ c u = x) (hsurj : Function.Surjective c)
    (E : GSpectrum.RealExponentialSequence J (m + 1 + 1)) :
    c '' {u | IsOfFinAddOrder u} = L.SpanDeformationClasses E := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact L.mem_spanDeformationClasses_of_isOfFinAddOrder hincl
      T.weakEquivalences_madsenTillmannShift ((hc u _).2 rfl) hu E
  · obtain ⟨u, rfl⟩ := hsurj x
    exact ⟨u, SequentialSpectrum.IsAndersonDual.isOfFinAddOrder_of_homotopyGroupMap_eq_one hJ
      (m + 1 + 1) T.madsenTillmann u
      (L.homotopyGroupMap_eq_one_of_mem_spanDeformationClasses hproj ((hc u _).2 rfl) hx) hlog, rfl⟩

end SymmetryType.Stabilization.ReflectionLift
