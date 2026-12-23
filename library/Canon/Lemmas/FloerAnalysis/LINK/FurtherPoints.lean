/-
Moving the further points of a numbered diagram inside their regions.
-/
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain

/-!
# Further points moved inside their regions

The multiplicities of a class at two points of one region agree, so moving the further points of
a numbered diagram inside their regions keeps the hat differential and the gradings.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.withZ`: the diagram with other further points.

## Main results

* `FloerAnalysis.Link.LinkPointed.isGrading_withZ`: the gradings.
* `FloerAnalysis.Link.LinkPointed.isRelativeGrading_withZ_comp`: further points exchanged
  within the components keep the relative gradings.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- The numbered diagram with other further points. -/
abbrev withZ (P : LinkPointed k) (z' : Fin k → P.D.Surface) : LinkPointed k :=
  ⟨P.D, P.w, z', P.w_injective, P.range_w⟩

/-- **The gradings do not change** when the further points move inside their regions. -/
theorem isGrading_withZ (P : LinkPointed k)
    (hz : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) {z' : Fin k → P.D.Surface}
    (hz' : ∀ i, z' i ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i))
    {J : P.Path} {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin r → ℚ}
    (h : IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) P.w z' J comp M A) :
    IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z J comp M A := by
  have hn : ∀ {x y : SymmetricProductSpace P.D.Surface P.D.d}
      (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x y) i n,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) (z' i)
          φ n ↔
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
          (P.z i) φ n :=
    fun φ i n => Grid.isClassMultiplicity_iff_of_mem_region P.D (hz i) (hz' i) φ n
  have hhat : hatFloerDifferential SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) P.w z' J =
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z
        J := by
    unfold hatFloerDifferential
    refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _ ?_)
    congr 1
    funext φ
    exact propext (and_congr_right fun _ => forall_congr' fun i => and_congr_right fun _ =>
      forall_congr' fun n => iff_congr (hn φ i n) Iff.rfl)
  obtain ⟨hM, hA, htop, hle, hsymm⟩ := h
  rw [hhat] at hsymm
  exact ⟨hM, fun x y φ j nw nz hw hzz => hA x y φ j nw nz hw fun i hi => (hn φ i _).2 (hzz i hi),
    htop, hle, hsymm⟩

/-- **Further points exchanged within the components** keep the relative gradings. -/
theorem isRelativeGrading_withZ_comp (P : LinkPointed k) (τ : Equiv.Perm (Fin k))
    (hτ : ∀ i, comp (τ i) = comp i) {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin r → ℚ} :
    (P.withZ (P.z ∘ τ)).IsRelativeGrading comp M A ↔ P.IsRelativeGrading comp M A := by
  have hA : ∀ (nw nz : Fin k → ℤ) (j : Fin r),
      alexanderDifference comp nw (nz ∘ τ) j = alexanderDifference comp nw nz j := fun nw nz j => by
    simp only [alexanderDifference, Finset.sum_sub_distrib]
    refine congrArg (· - _) ?_
    simp only [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (Equiv.sum_comp τ fun i => if comp i = j then (nz i : ℚ) else 0)
    simp [hτ]
  refine and_congr Iff.rfl ⟨fun h x y φ j nw nz hw hz => ?_, fun h x y φ j nw nz hw hz => ?_⟩
  · rw [h x y φ j nw (nz ∘ τ) hw fun i hi => hz _ ((hτ i).trans hi), hA]
  · rw [h x y φ j nw (nz ∘ τ.symm) hw fun i hi => by
      simpa using hz (τ.symm i) (((hτ (τ.symm i)).symm.trans (by simp)).trans hi), ← hA]
    simp [Function.comp_def]

end FloerAnalysis.Link.LinkPointed
