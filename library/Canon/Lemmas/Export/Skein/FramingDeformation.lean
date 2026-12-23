import Canon.Export.Skein.ShadowDiagram
import Canon.Lemmas.Skein.Fibred.FlippedFamily
import Canon.Lemmas.Skein.Fibred.JoinBands

/-!
# Deformations of framings by annuli and Möbius bands

A family of band germs is a deformation of framings, and a deformation of framings which starts
with annuli is a family of band germs.

## Main results

* `Export.isFramingDeformation_of_isGermFamily`
* `Export.IsFramingDeformation.isGermFamily`
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}

/-- A family of band germs is a deformation of framings. -/
theorem isFramingDeformation_of_isGermFamily (hG : Skein.Fibred.IsGermFamily I G) :
    IsFramingDeformation I G :=
  ⟨hG.1, fun u hu => ⟨(hG.2 u hu).isCoreSystem, (hG.2 u hu).2.2.1,
    fun i => Or.inl ((hG.2 u hu).2.1 i)⟩⟩

/-- A deformation of framings which starts with annuli is a family of band germs. -/
theorem IsFramingDeformation.isGermFamily [T2Space M] (hG : IsFramingDeformation I G)
    (h0 : ∀ i s t, G 0 i (s + 1, t) = G 0 i (s, t)) : Skein.Fibred.IsGermFamily I G :=
  Skein.Fibred.isGermFamily_of_periodic_start hG.1 hG.2 h0

end Export
