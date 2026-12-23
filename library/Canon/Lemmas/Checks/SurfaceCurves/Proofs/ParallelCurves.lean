/-
Disjoint essential curves are isotopic when they cobound an annulus, and only then.
-/
import Canon.Bridge.Proofs.Export.TQFT.PantsDiagram
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Checks.SurfaceCurves.Straightening

/-!
# Isotopic curves and annuli

## Main statements

* `Checks.ambientIsotopic_iff_coboundAnnulus`: disjoint essential simple closed curves of a closed
  oriented surface are ambient isotopic exactly when they cobound an annulus.
-/

open Set Function Topology Surface
open scoped Manifold ContDiff

noncomputable section

namespace Checks

/-- **Isotopic curves are parallel.**  Disjoint simple closed curves of a closed oriented surface,
the first of them essential, are ambient isotopic exactly when they cobound an annulus. -/
theorem ambientIsotopic_iff_coboundAnnulus {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) {a b : Set F} (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) (hd : Disjoint a b) (hac : ¬ IsContractibleCurve a) :
    Knot.AmbientIsotopic a b ↔ CoboundAnnulus a b := by
  obtain ⟨h, L, hL⟩ := exists_homeomorph_link o (c := ![a, b]) (Fin.forall_fin_two.2 ⟨ha, hb⟩)
    fun i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact hd
        | exact hd.symm
  have hr : ∀ i, (Export.componentCurve L i).range = h '' (![a, b] i) := fun i =>
    (Export.range_componentCurve L i).trans (hL i)
  have hdisc : ∀ i, ¬ IsContractibleCurve (![a, b] i) →
      ¬ BoundsDisk (Export.componentCurve L i).range := fun i hi hD =>
    hi ((boundsDisk_image_homeomorph h _).1 (hr i ▸ hD)).isContractibleCurve
  have hsymm : ∀ i, h.symm '' (Export.componentCurve L i).range = ![a, b] i := fun i => by
    rw [hr, image_image]
    simp
  constructor
  · intro hab
    have h1 : CoboundAnnulus (Export.componentCurve L 0).range (Export.componentCurve L 1).range :=
      Export.coboundAnnulus_of_ambientIsotopic o.toOther (by
        rw [hr, hr]
        exact (disjoint_image_iff h.injective).2 hd) (hdisc 0 hac) (by
        rw [hr, hr]
        exact hab.image h)
    have h2 := h1.image h.symm.isEmbedding
    rwa [hsymm, hsymm] at h2
  · intro hab
    have h1 := (Export.linkDiagram L (Fin.forall_fin_two.2 ⟨hdisc 0 hac,
      hdisc 1 fun h => hac (hab.isContractibleCurve_iff.2 h)⟩)).ambientIsotopic_of_coboundAnnulus
      o.toOther (i := (0 : Fin 2)) (j := (1 : Fin 2)) (show (0 : Fin 2) ≠ 1 by decide) (by
        show CoboundAnnulus (Export.componentCurve L 0).range (Export.componentCurve L 1).range
        rw [hr, hr]
        exact hab.image h.isEmbedding)
    have h2 := h1.image h.symm
    have h3 : Knot.AmbientIsotopic (h.symm '' (Export.componentCurve L 0).range)
      (h.symm '' (Export.componentCurve L 1).range) := h2
    rwa [hsymm, hsymm] at h3

end Checks
