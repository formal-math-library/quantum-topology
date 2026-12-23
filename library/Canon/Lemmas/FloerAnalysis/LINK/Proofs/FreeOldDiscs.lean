/-
Representatives of the orbits of index one of a good path.
-/
import Canon.Lemmas.FloerAnalysis.LINK.DiscsOver
import Canon.Lemmas.FloerAnalysis.LINK.FreeModelDiscs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# The old discs of a free setup

At the good path of a free setup on a valid diagram there are finitely many discs of index one
such that every disc of index one is a translate of exactly one of them, by exactly one shift.

## Main results

* `FloerAnalysis.Link.FreeSetup.exists_oldDiscs`: the representatives.
-/

open Set Metric Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path}
  {j₀ : Fin k}

/-- **The representatives.** -/
theorem FreeSetup.exists_oldDiscs (S : FreeSetup P A J j₀) (hP : P.IsValid comp) :
    ∃ (ι : Type) (_ : Finite ι) (x y : ι → P.D.Generator) (g : ι → P.D.Surface → ℤ)
      (w : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)),
      (∀ i, IsOldDisc J (x i) (y i) (g i) (w i)) ∧
      (∀ x' y' g' w', IsOldDisc J x' y' g' w' → ∃ i σ, x i = x' ∧ y i = y' ∧
        (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g i p = g' p) ∧
        translate σ w' = w i) ∧
      ∀ i j σ, translate σ (w i) = w j → i = j ∧ σ = 0 := by
  have : Finite P.D.Generator := P.D.finite_generator
  have : ∀ x y : P.D.Generator, Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ P.D.lower) (range ∘ P.D.upper) J x.1 y.1) := S.good.finite_indexOneDiscs hP
  let ι := Σ (x y : P.D.Generator), MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ P.D.lower) (range ∘ P.D.upper) J x.1 y.1
  have hι : Finite ι := inferInstance
  choose w hw hO using fun i : ι => i.2.2.2.2
  choose g hg using fun i : ι => exists_isDomain i.2.2.1.1
  refine ⟨ι, hι, fun i => i.1, fun i => i.2.1, g, w,
    fun i => ⟨i.2.2.1.1, i.2.2.1.2, hg i, hw i⟩, fun x' y' g' w' h => ?_, fun i j σ h => ?_⟩
  · obtain ⟨ψ, h1, hg', hw'⟩ := h
    let i : ι := ⟨x', y', ⟨ψ, h1⟩, {v | IsTranslate w' v}, w', hw', rfl⟩
    obtain ⟨σ, hσ⟩ := GLUB.exists_translate_eq
      (show IsTranslate w' (w i) from (hO i).symm.subset (IsTranslate.refl (w i)))
    exact ⟨i, σ, rfl, rfl, fun p hp => ((hg' p hp _).1 ((hg i p hp _).2 rfl)), hσ⟩
  · obtain ⟨x, y, ⟨φ, h1⟩, Oi, hOi⟩ := i
    obtain ⟨x', y', ⟨φ', h1'⟩, Oj, hOj⟩ := j
    have hi := hw ⟨x, y, ⟨φ, h1⟩, Oi, hOi⟩
    have hj := hw ⟨x', y', ⟨φ', h1'⟩, Oj, hOj⟩
    have ht := translate_mem_moduliSpace hi σ
    rw [h] at ht
    obtain ⟨-, hWt, hct, -⟩ := ht
    obtain ⟨-, hWj, hcj, -⟩ := hj
    obtain rfl : x = x' := Subtype.ext ((hWt.1 StripPath.bottomPoint rfl).symm.trans
      (hWj.1 StripPath.bottomPoint rfl))
    obtain rfl : y = y' := Subtype.ext ((hWt.2.1 StripPath.topPoint rfl).symm.trans
      (hWj.2.1 StripPath.topPoint rfl))
    obtain rfl : φ = φ' := hct.symm.trans hcj
    obtain rfl : Oi = Oj := by
      refine (hO ⟨x, y, ⟨φ, h1⟩, Oi, hOi⟩).trans
        (Eq.trans ?_ (hO ⟨x, y, ⟨φ, h1'⟩, Oj, hOj⟩).symm)
      rw [← h]
      exact (GLUB.isTranslate_translate σ (w ⟨x, y, ⟨φ, h1⟩, Oi, hOi⟩)).setOf_eq.symm
    refine ⟨rfl, ?_⟩
    obtain ⟨-, hW, hc, -⟩ := hi
    exact translate_free (GLUA.exists_ne_of_isMaslovIndex P.D.isCurveFamily_lower
      P.D.isCurveFamily_upper P.D.crosses x.2 h1 one_ne_zero hW hc) h

end FloerAnalysis.Link

end
