/-
An isotopy of numbered links in space gives an ambient isotopy of periodic links.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Ambient isotopies from isotopies of numbered links

## Main results

* `Export.exists_ambientIsotopy_of_isotopicB`: the ambient isotopy keeps the numbers.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

variable {k : ℕ}

/-- An isotopy of numbered links gives an ambient isotopy that keeps the numbers. -/
theorem exists_ambientIsotopy_of_isotopicB
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : L.IsotopicB L') :
    ∃ ψ : Canon.AmbientIsotopy,
      ∀ i t, ψ.toFun 1 (L.toPeriodOne.curve i t) = L'.toPeriodOne.curve i t := by
  obtain ⟨F, hF, h0, h1⟩ := h
  have hH : ∀ i, ContDiff ℝ ∞ (Function.uncurry fun u t => F u i (2 * Real.pi * t)) := fun i => by
    have hi := hF i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hi
    exact hi.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  obtain ⟨ψ, hψ⟩ := Canon.Link.exists_ambientIsotopy_of_family
    (H := fun i u t => F u i (2 * Real.pi * t)) (a := 0) (b := 1) hH
    (fun u _ => ⟨(F u).toPeriodOne, Equiv.refl _, fun i => rfl⟩)
  subst h0 h1
  exact ⟨ψ, hψ⟩

end Export
