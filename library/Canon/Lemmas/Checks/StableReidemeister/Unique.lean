/-
The link over a diagram on a surface is unique up to isotopy.
-/
import Canon.Lemmas.Checks.StableReidemeister.Draws
import Canon.Lemmas.Diagram.MarkedRealization.Exists
import Canon.Lemmas.Skein.MarkedReidemeister.Carried
import Canon.Lemmas.Skein.MarkedReidemeister.Unique

/-!
# Links with the same diagram

A marked diagram on a surface determines the link over it in the thickened surface up to isotopy.

## Main results

* `Checks.StableReidemeister.joined_of_isMarkedShadow`.
-/

open Diagram Diagram.MarkedDiagram Skein.Fibred
open scoped Manifold ContDiff

namespace Checks.StableReidemeister

/-- **Links with the same diagram are isotopic.**  If a marked diagram on an oriented surface is the
projection of two systems of disjoint embedded closed curves in the thickened surface, then a smooth
family of such systems leads from the first to the second. -/
theorem joined_of_isMarkedShadow {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M) {D : MarkedDiagram I M n}
    {c c' : Fin n → ℝ → M × unitInterval}
    (hc : IsCoreSystem (I.prod (𝓡∂ 1)) fun i s => c i (2 * Real.pi * s))
    (hc' : IsCoreSystem (I.prod (𝓡∂ 1)) fun i s => c' i (2 * Real.pi * s))
    (hD : D.IsMarkedShadow (thick o) Prod.fst c) (hD' : D.IsMarkedShadow (thick o) Prod.fst c') :
    Joined (I.prod (𝓡∂ 1)) c c' := by
  obtain ⟨b, hb, hbc⟩ := hD.exists_isRealizationBand (finrank_thick hE) hE (isIBundle I M)
    hc.contMDiff_of_two_pi hc.periodic_of_two_pi hc.isInteriorPoint_of_two_pi
    fun _ _ _ _ => hc.sameParam_of_eq
  obtain ⟨b', hb', hbc'⟩ := hD'.exists_isRealizationBand (finrank_thick hE) hE (isIBundle I M)
    hc'.contMDiff_of_two_pi hc'.periodic_of_two_pi hc'.isInteriorPoint_of_two_pi
    fun _ _ _ _ => hc'.sameParam_of_eq
  obtain ⟨ε, -, Φ, h1, h0, -, hΦ⟩ := exists_bandCarries_of_isRealizationBand (finrank_thick hE) hE
    (thick o) (isIBundle I M) hb hb'
  refine ⟨fun u i s => (Φ (u, b i (s, 0))).2, (exists_isCoreFamily_of_diffeotopy hb.1 Φ h1).2,
    funext fun i => funext fun s => (congrArg Prod.snd (h0 (b i (s, 0)))).trans (hbc i s),
    funext fun i => funext fun s => ?_⟩
  exact (congrArg Prod.snd (hΦ (i, s, 0) (by simp [strips]))).trans
    ((congrArg (fun t => b' i (s, t)) (mul_zero (ε i))).trans (hbc' i s))

end Checks.StableReidemeister
