/-
The standard pair of pants as a model of a pair of pants of a marked surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceTransfer
import Canon.Lemmas.Surface.PantsModel

/-!
# The standard pair of pants as a model

A chart of a pair of pants of a marking, restricted to the standard pair of pants, is a model of the
piece.

## Main results

* `AdditionalLemmas.Lego.isInnerModel_of_pantsChart`.
-/

open scoped Manifold ContDiff
open Set Metric Filter
open Surface Surface.Planar Surface.PantsModel BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {φ : ℂ → S}

/-- No curve of a marking lies inside a piece cut off by all of them. -/
theorem outer_eq_curves {P : Set S} (hP : IsCutComponent I M.curves P) : outer M P = M.curves :=
  Set.ext fun c => ⟨fun hc => hc.1, fun hc => ⟨hc, fun hcP => by
    obtain ⟨p, hp⟩ := curve_nonempty M hc
    exact (mem_region.1 (subset_region hP (hcP hp))).2 c hc hp⟩⟩

/-- **A chart of a pair of pants is a model of it.** -/
theorem isInnerModel_of_pantsChart
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) :
    IsInnerModel PantsModel.eSurface M (φ '' openHoledDisc 2 pantsHoles) fun p : Pants => φ p := by
  have hout := outer_eq_curves (M := M) hφ.2.2.1
  obtain ⟨hc, hi, hcut, ho, hC, hV⟩ := hφ
  have hsub : openHoledDisc 2 pantsHoles ⊆ pants.carrier := inner_eq ▸ pants.inner_subset_carrier
  have hint : ((𝓡∂ 2).boundary Pants)ᶜ = Subtype.val ⁻¹' openHoledDisc 2 pantsHoles := by
    rw [boundary_eq, inner_eq]
    ext p
    simp
  have himg : (fun p : Pants => φ p) '' ((𝓡∂ 2).boundary Pants)ᶜ =
      φ '' openHoledDisc 2 pantsHoles := by
    rw [hint, ← image_image φ Subtype.val, Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  -- the boundary circles
  have hcirc : ∀ d : Set Pants, IsBoundaryCircle (𝓡∂ 2) d →
      ∃ k, d = Subtype.val ⁻¹' sphere (pants.centre k) (pants.radius k) := by
    rintro d ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := pants.mem_boundary.1 hp
    exact ⟨k, pants.connectedComponentIn_boundary hk⟩
  have hmem : ∀ k, sphere (pants.centre k) (pants.radius k) ∈ circles 2 pantsHoles :=
    fun k => circles_eq.symm.subset (mem_range_self k)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, himg⟩
  · exact (carrier_eq.symm ▸ hc).comp_continuous continuous_subtype_val fun p => p.2
  · rw [hint]
    exact fun p hp q hq h => Subtype.ext (hi hp hq h)
  · rwa [himg, hout]
  · intro y hy
    have hy' : (y : ℂ) ∈ openHoledDisc 2 pantsHoles := hint.subset hy
    have hval : EqOn ((fun p : Pants => φ p) ∘ lift) φ (openHoledDisc 2 pantsHoles) :=
      fun z hz => congrArg φ (val_lift (hsub hz))
    have hopen : IsOpen (openHoledDisc 2 pantsHoles) := inner_eq ▸ pants.isOpen_inner
    exact ⟨lift, y, _, hopen, hy', continuousOn_lift.mono hsub, injOn_lift.mono hsub, lift_val y,
      preservesOrientationAt_lift (inner_eq.symm.subset hy'),
      (ho _ hy').congr (eventuallyEq_of_mem (hopen.mem_nhds hy') hval).symm⟩
  · exact (finite_range _).subset fun d hd => (hcirc d hd).imp fun k hk => hk.symm
  · intro d hd
    obtain ⟨k, rfl⟩ := hcirc d hd
    obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_sphere _ (pants.radius_pos k)
    have hm : ∀ u, γ u ∈ pants.carrier := fun u =>
      pants.sphere_subset_carrier k (hr.subset (mem_range_self u))
    refine ⟨codRestrict γ _ hm, hγ.codRestrict _ hm, ?_⟩
    ext p
    simp [← hr]
  · intro d hd p hp q hq h
    obtain ⟨k, rfl⟩ := hcirc d hd
    exact Subtype.ext ((hC _ (hmem k)).1 hp hq h)
  · intro d hd
    obtain ⟨k, rfl⟩ := hcirc d hd
    rw [← image_image φ Subtype.val, Subtype.image_preimage_coe,
      inter_eq_right.2 (pants.sphere_subset_carrier k), hout]
    exact (hC _ (hmem k)).2
  · exact fun p hp => hV hp

end AdditionalLemmas.Lego
