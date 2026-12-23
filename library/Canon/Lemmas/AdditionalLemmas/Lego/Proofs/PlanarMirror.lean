/-
The mirrors of planar surfaces.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.InsideWalks
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsComplex
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Transfer
import Canon.Surface.LegoGraph.Witnesses.MirrorMarking

/-!
# Mirrors of planar surfaces

The mirror in the imaginary axis is an orientation-reversing homeomorphism of the standard pair of
pants and permutes the marked points.  So all surfaces of type `(0, 3)` have a simply connected
complex of moves, since this one has.

## Main results

* `AdditionalLemmas.Lego.isSimplyConnectedType_zero_three`: the complexes of moves.
-/

open scoped Manifold ContDiff
open BordismPresentation.Markings (preservesOrientationAt_comp_iff)
open Set Function Surface Surface.Planar Surface.FusionWitness Surface.MirrorWitness

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A homeomorphism which is the mirror in a chart around a point of the axis reverses orientation.
-/
theorem preservesInside_of_mirror (X : ESurface I S) (hc : IsPreconnected (I.boundary S)ᶜ)
    {r : S ≃ₜ S} {φ : ℂ → S} {U : Set ℂ} (hU : IsOpen U) (hφ : ContinuousOn φ U) (hi : InjOn φ U)
    {z : ℂ} (hz : z ∈ U) (h0 : mirror z = z) (ho : PreservesOrientationAt X.orientation φ z)
    (hb : φ z ∉ I.boundary S)
    (hr : ∀ w ∈ U, r (φ w) = φ (mirror w)) : PreservesInside X.orientation (-X.orientation) r := by
  refine (preservesInside_or_neg X.finrank_eq_two X.finrank_eq_two (-X.orientation) X.orientation
    r.continuous r.injective.injOn hc).resolve_right fun h => ?_
  obtain ⟨f, u, N, hN, hu, hf, hfi, hfu, h₁, h₂⟩ := h _ hb
  have hm : Continuous mirror := mirrorHomeo.continuous
  have hU' : IsOpen (mirror ⁻¹' U) := hU.preimage hm
  have hz' : z ∈ mirror ⁻¹' U := by rwa [mem_preimage, h0]
  have key := (preservesOrientationAt_comp_iff X.finrank_eq_two hN hf hfi hu h₁ h₂ hU'
    (hφ.comp hm.continuousOn fun _ h => h) (hi.comp mirrorHomeo.injective.injOn fun _ h => h) hz'
    (by rw [hfu, comp_apply, h0])).2 (preservesOrientationAt_mirror (h0.symm ▸ ho))
  refine not_preservesOrientationAt_neg ho (key.congr ?_)
  filter_upwards [hU'.mem_nhds hz'] with w hw
  exact (hr _ hw).trans (congrArg φ (mirror_mirror w))

section Pants

open PantsModel

/-- The mirror of the pair of pants. -/
def pantsMirror : Pants ≃ₜ Pants :=
  mirrorHomeo.subtype fun z => by
    have h : ∀ {z}, z ∈ pants.carrier → mirror z ∈ pants.carrier := by
      rw [PantsModel.carrier_eq]
      exact mirror_mem_holedDisc mirror_mem_pantsHoles
    exact ⟨h, fun hz => mirror_mirror z ▸ h hz⟩

/-- The mirror permutes the marked points. -/
theorem pantsMirror_markedPoints :
    pantsMirror '' PantsModel.eSurface.markedPoints = PantsModel.eSurface.markedPoints := by
  have h (p : Pants) (hp : p ∈ PantsModel.eSurface.markedPoints) :
      pantsMirror p ∈ PantsModel.eSurface.markedPoints :=
    mirror_mem_vertices mirror_mem_pantsHoles hp
  exact Subset.antisymm (image_subset_iff.2 h) fun p hp =>
    ⟨pantsMirror p, h p hp, Subtype.ext (mirror_mirror _)⟩

/-- **Pairs of pants** have simply connected complexes of moves. -/
theorem isSimplyConnectedType_zero_three : IsSimplyConnectedType 0 3 := fun _ hY => by
  have h0 : (0 : ℂ) ∈ pants.inner := by
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  refine isSimplyConnectedWith_of_mirror isOfType_pantsSurface hY (by norm_num) (r := pantsMirror)
    (preservesInside_of_mirror PantsModel.eSurface ?_ pants.isOpen_inner
      (PantsModel.continuousOn_lift.mono pants.inner_subset_carrier)
      (PantsModel.injOn_lift.mono pants.inner_subset_carrier) h0 (by simp [mirror])
      (PantsModel.preservesOrientationAt_lift h0) ?_ fun w hw => ?_) ?_ isSimplyConnectedWith_pants
  · rw [ModelWithCorners.compl_boundary]
    exact isConnected_interior_pants.isPreconnected
  · rw [PantsModel.boundary_eq]
    exact fun h => h.2 ((PantsModel.val_lift (pants.inner_subset_carrier h0)).symm ▸ h0)
  · refine (PantsModel.lift_val (pantsMirror (PantsModel.lift w))).symm.trans
      (congrArg PantsModel.lift ?_)
    exact congrArg mirror (PantsModel.val_lift (pants.inner_subset_carrier hw))
  · exact pantsMirror_markedPoints

end Pants

end AdditionalLemmas.Lego
