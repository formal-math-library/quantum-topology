import Canon.Export.Skein.ExistsFramedLinkCurve.Statements
import Canon.Bridge.Proofs.Export.Skein.CurveLink
import Canon.Lemmas.Skein.Cores

/-!
# Framings of smooth links: proof

A field nowhere tangent to the curves comes from the older part of the library; in the interior its
thickening gives thin bands with the curves as centre lines.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Export

-- the instance path of the statement, which the larger imports would replace
attribute [local instance 2000] NormedField.toNormedSpace

/-- Every smooth link in a three-manifold has a normal field, and in the interior a framed link
around it with the same centre lines.

Route: the older part of the library's existence of framed links along smooth curves
(`Canon.Skein.exists_framedLink_curve`) gives the field; thinning a band family with this germ
(`Skein.OtherBridge.exists_pos_forall_isBandFamily`) gives bands with the curves as centre
lines, whose union is the framed link. -/
theorem exists_framedLink_curve_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (c i)) (hper : ∀ i, Periodic (c i) 1)
    (hvel : ∀ i t, mfderiv 𝓘(ℝ) I (c i) t (1 : ℝ) ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k) :
    (∀ i, ∃ ν : ℝ → TangentBundle I M, IsNormalField I (c i) ν ∧ Periodic ν 1) ∧
    ((∀ i t, I.IsInteriorPoint (c i t)) →
      ∃ (L : Skein.FramedLink I M) (C : Fin n → C(Circle, M)),
        L.HasCores C ∧ ∀ i s, C i (Circle.exp (2 * Real.pi * s)) = c i s) := by
  obtain ⟨v, hv, hvper, hproj, hind⟩ := exists_normalField hE hc hper hvel hinj
  refine ⟨fun i => ⟨v i, ⟨hv i, hproj i, hind i⟩, hvper i⟩, fun hint => ?_⟩
  obtain ⟨b, hb, hbc⟩ := exists_bandFamily hE hc hper hvel hinj hint
  exact ⟨⟨Skein.bandSet b, n, b, hb, rfl⟩, fun i => hb.coreLoop i,
    Skein.FramedLink.hasCores_coreLoop hb rfl, fun i s => (hb.coreLoop_exp i s).trans (hbc i s)⟩

end Export
