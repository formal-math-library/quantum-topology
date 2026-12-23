import Canon.Lemmas.Checks.SurfaceCurves.TransverseMinimum
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.MinimalCrossings

/-!
# Curves that realise the geometric intersection number

On a closed surface the geometric intersection number of two simple closed curves is realised by
transverse curves without bigons.  That curves with as few common points as possible are transverse
is shown in `Checks.exists_chart_of_encard_inter_eq`; here it is shown that they have no bigon.
-/

open Set MarkedSurface Surface

namespace Checks.LeastCrossings

variable {S : Type*} [TopologicalSpace S] [T2Space S] {C D : Set S}

/-- A simple closed curve of a surface is flat near each of its points. -/
theorem planarAt (hS : Port.HasPlaneCharts S) (hC : IsSimpleClosedCurve C) :
    ∀ p ∈ C, PlanarAt C p {z | z.im = 0} := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  rintro _ ⟨z, rfl⟩
  exact planarAt_range_circle hS hγ.continuous hγ.injective z

/-- Two simple closed curves with as few common points as their isotopy classes allow are
transverse. -/
theorem transverse (hS : Port.HasPlaneCharts S) (hC : IsSimpleClosedCurve C)
    (hD : IsSimpleClosedCurve D) (h : (C ∩ D).encard = geometricIntersection C D) :
    Transverse ∅ C D :=
  ⟨fun _ hp _ => exists_chart_of_encard_inter_eq hC.isCompact (planarAt hS hC) hD.isCompact
    (planarAt hS hD) h hp, fun p _ hp => absurd hp (notMem_empty p)⟩

variable [CompactSpace S] [SecondCountableTopology S]

/-- Two simple closed curves with as few common points as their isotopy classes allow have no
bigon. -/
theorem not_hasBigon (hS : Port.HasPlaneCharts S) (hC : IsSimpleClosedCurve C)
    (hD : IsSimpleClosedCurve D) (h : (C ∩ D).encard = geometricIntersection C D) :
    ¬ HasBigon univ C D := by
  intro hb
  have hfin : (C ∩ D).Finite := encard_ne_top_iff.1 <| h ▸ geometricIntersection_ne_top
    hC.isCompact (planarAt hS hC) hD.isCompact (planarAt hS hD)
  have htr := transverse hS hD hC (by rw [inter_comm, h, geometricIntersection_comm])
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨δ, hδ, rfl⟩ := hD
  obtain ⟨H, hH, h0, x, hx, hsub⟩ := exists_fewer_of_hasBigon hS hγ.continuous hγ.injective
    hδ.continuous hδ.injective htr hb
  refine (((encard_mono hsub).trans_lt (hfin.sdiff.encard_lt_encard
    (sdiff_singleton_ssubset.2 hx))).not_ge ?_)
  exact h ▸ geometricIntersection_le_encard_inter
    (.of_family H hH h0 isCompact_univ (fun _ x hx => absurd (mem_univ x) hx) _) (.refl _)

/-- **Realisation.** The geometric intersection number of two simple closed curves of a closed
surface is the number of common points of two isotopic curves that are transverse and have no
bigon. -/
theorem exists_transverse_encard_eq (hS : Port.HasPlaneCharts S)
    (hC : IsSimpleClosedCurve C) (hD : IsSimpleClosedCurve D) :
    ∃ C' D', IsotopicWithCompactSupport C C' ∧ IsotopicWithCompactSupport D D' ∧
      (C' ∩ D').encard = geometricIntersection C D ∧ Transverse ∅ C' D' ∧
      ¬ HasBigon univ C' D' := by
  obtain ⟨C', D', hCC, hDD, h⟩ := exists_encard_inter_eq_geometricIntersection C D
  have hC' : IsSimpleClosedCurve C' := by
    obtain ⟨f, rfl⟩ := hCC.exists_homeomorph
    exact hC.image f.isEmbedding
  have hD' : IsSimpleClosedCurve D' := by
    obtain ⟨f, rfl⟩ := hDD.exists_homeomorph
    exact hD.image f.isEmbedding
  have h' : (C' ∩ D').encard = geometricIntersection C' D' := by
    rw [h, geometricIntersection_congr_left hCC, geometricIntersection_congr_right _ hDD]
  exact ⟨C', D', hCC, hDD, h, transverse hS hC' hD' h', not_hasBigon hS hC' hD' h'⟩

end Checks.LeastCrossings
