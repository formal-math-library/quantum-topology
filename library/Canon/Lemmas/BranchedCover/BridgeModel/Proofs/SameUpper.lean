/-
Coverings of two data with the same upper arcs agree over the equator.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Complements
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Splitting

/-!
# The surface over the equator depends on one side only

Two double coverings of the 3-sphere branched along data with the same upper arcs and points are
both the model over the upper hemisphere, so their surfaces over the equator correspond over the
sphere.

## Main results

* `BranchedCover.BridgeModel.BridgeData.exists_equatorMap`: the correspondence.
-/

open Set Metric Topology Manifold Manifold3

noncomputable section

namespace BranchedCover.BridgeModel.BridgeData

/-- **The surfaces over the equator.**  The covers branched along data with the same upper arcs
have a map between them over the equator, which is one-to-one and onto there and keeps the
projection. -/
theorem exists_equatorMap {g : ℕ} {D D' : BridgeData (g + 1)} (hu : D'.upper = D.upper)
    (hp : D'.points = D.points) {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Y']
    [T2Space Y'] [Nonempty Y'] {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {π' : Y' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hπ : IsDoubleBranchedCover π D.carrier)
    (hπ' : IsDoubleBranchedCover π' D'.carrier) :
    ∃ T : Y → Y', ContinuousOn T (π ⁻¹' equator) ∧ InjOn T (π ⁻¹' equator) ∧
      T '' (π ⁻¹' equator) = π' ⁻¹' equator ∧ ∀ y ∈ π ⁻¹' equator, π' (T y) = π y := by
  classical
  have : CompactSpace Y := compactSpace_of_isDoubleBranchedCover hπ
  have : CompactSpace Y' := compactSpace_of_isDoubleBranchedCover hπ'
  obtain ⟨F, k, u, -, -, -, b⟩ := D.exists_homeomorph_body_upper
  have hbr : D'.bridges D'.upper = D.bridges D.upper := by rw [bridges, bridges, hu, hp]
  have hax : ∀ x : ClosedBall 3,
      x.val ∈ F '' ({q | q.1 = 0} ∩ body g) ↔ x.val ∈ F '' {q | q.1 = 0} := fun x =>
    ⟨fun ⟨q, hq, e⟩ => ⟨q, hq.1, e⟩,
      fun ⟨q, hq, e⟩ => ⟨q, ⟨hq, by rw [← k, mem_preimage, e]; exact x.2⟩, e⟩⟩
  have ho : IsOpen (ClosedBall.hemisphere (n := 3) 1 '' {x | ‖x.val‖ < 1}) := by
    convert (ClosedBall.isClosedEmbedding_hemisphere (n := 3) (-1)).isClosed_range.isOpen_compl
      using 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩ h
      exact (hx : ‖x.val‖ < 1).ne ((hemisphere_mem_range_iff (by decide) x).1 h)
    · intro hz
      obtain ⟨x, rfl⟩ : z ∈ range (ClosedBall.hemisphere (n := 3) 1) := by
        rcases (ClosedBall.range_hemisphere_union (n := 3)).symm ▸ mem_univ z with h | h
        exacts [h, absurd h hz]
      exact ⟨x, (ClosedBall.norm_val_le x).lt_of_ne fun h => hz
        ((hemisphere_mem_range_iff (by decide) x).2 h), rfl⟩
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_over_closedBall hπ
    (ClosedBall.isClosedEmbedding_hemisphere (n := 3) 1) ho F k u
    fun x => by rw [D.hemisphere_one_mem_carrier_iff x, ← b, hax]
  obtain ⟨Φ', hΦ'⟩ := exists_homeomorph_over_closedBall hπ'
    (ClosedBall.isClosedEmbedding_hemisphere (n := 3) 1) ho F k u
    fun x => by rw [D'.hemisphere_one_mem_carrier_iff x, hbr, ← b, hax]
  set E := Φ.trans Φ'.symm
  have hE : ∀ y, π' (E y) = π y := fun y => by
    obtain ⟨x, hx, e⟩ := hΦ y
    obtain ⟨x', hx', e'⟩ := hΦ' (E y)
    rw [show Φ' (E y) = Φ y from Φ'.apply_symm_apply _, ← hx] at hx'
    rw [← e, ← e', ClosedBall.ext hx']
  have hsub : π ⁻¹' equator ⊆ π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1) := fun y hy => hy.1
  let T : Y → Y' := fun y =>
    if h : y ∈ π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1) then (E ⟨y, h⟩).1
    else Classical.arbitrary Y'
  have hT : ∀ y, ∀ h : y ∈ π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1), T y = (E ⟨y, h⟩).1 :=
    fun y h => dif_pos h
  have hπT : ∀ y ∈ π ⁻¹' equator, π' (T y) = π y := fun y hy => by
    rw [hT y (hsub hy)]
    exact hE _
  refine ⟨T, ?_, ?_, Subset.antisymm ?_ ?_, hπT⟩
  · refine ContinuousOn.mono (continuousOn_iff_continuous_domRestrict.2 ?_) hsub
    exact (continuous_subtype_val.comp E.continuous).congr fun z => (hT z.1 z.2).symm
  · intro y hy z hz e
    rw [hT y (hsub hy), hT z (hsub hz)] at e
    exact congrArg Subtype.val (E.injective (Subtype.ext e))
  · rintro _ ⟨y, hy, rfl⟩
    show π' (T y) ∈ equator
    rw [hπT y hy]
    exact hy
  · intro w hw
    set y := E.symm ⟨w, hw.1⟩
    have hy : π (y : Y) ∈ equator := by
      rw [← hE, E.apply_symm_apply]
      exact hw
    exact ⟨y, hy, by rw [hT _ y.2]; exact congrArg Subtype.val (E.apply_symm_apply ⟨w, hw.1⟩)⟩

end BranchedCover.BridgeModel.BridgeData
