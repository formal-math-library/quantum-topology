/-
A thickened link in the interior is recovered from its cores and widths.
-/
import Canon.Bridge.Proofs.Skein.ClassEquiv

/-!
# The class of a link in the interior

A curve with a vector field in the interior of a three-manifold is thickened to bands, and bands
have cores and widths.  One after the other, the two maps give back the class of the link.

## Main results

* `Skein.OtherBridge.otherClass_linkClass_of_isInterior`: a link in the interior is recovered.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On the class of a thickened interior link, cores and widths give back the link. -/
theorem otherClass_linkClass_of_isInterior (o : Canon.ManifoldOrientation I M)
    (hE : Module.finrank ℝ E = 3) {L : Canon.FramedLink I M} (hL : IsInterior L) :
    otherClass o hE (linkClass L) = Canon.LinkClass.mk L := by
  obtain ⟨b, hb⟩ := exists_isGermOf hL
  rw [linkClass_eq_germClass hb, otherClass_germClass o hE hb.1]
  exact Quotient.sound (.rel _ _ (Canon.FramedLink.IsotopyStep.of_band_eq (Equiv.refl _)
    (fun _ => false) fun i t => (hb.2 i t).symm))

end Skein.OtherBridge

end
