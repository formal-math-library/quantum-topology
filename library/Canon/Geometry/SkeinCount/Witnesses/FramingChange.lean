/-
A framing change on the flat brane.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Lemmas.SkeinCount.CurveFamily
import Canon.Lemmas.SkeinCount.SmoothFamily
import Canon.Lemmas.SkeinCount.Tangency.Piece

/-!
# A framing change

At the time `t` there is the disc with the parameter `t`. At the time zero its boundary is tangent
to the field at the point `1`.
-/

noncomputable section

open Set
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Tangency

/-- Where a path passes zero with a speed, the disc at the time zero is a framing change. -/
theorem isFramingChange (s : ℝ) {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsFramingChange Flat.brane.toBraneFamily (fun _ : ℝ => s) disc (fun t => {t}) γ t₀ 0 := by
  refine ⟨isEmbedded_disc 0, point, point_mem_boundary,
    (isTransverseOff_disc (by simpa using small_pos)).imp_right fun h =>
      ⟨h, Flat.brane.mem_offReturnAt ⟨_, (mapsTo_boundary 0 point_mem_boundary).symm⟩⟩,
    ⟨realCurve 0 (val point).re (val point).im, (mapsTo_boundary 0 point_mem_boundary).symm,
      not_linearIndependent_point _⟩,
    γ, 1, univ, T, γ, fun _ => region, fun t => chart (γ t), hγ.2.2.2.2.1,
    hγ.2.2.1.continuousAt (hγ.1.mem_nhds hγ.2.1), isOpen_univ, .inl rfl, hγ,
    ⟨fun t _ => isAdaptedChart _ s,
      (hγ.1.preimage continuous_fst).inter (isOpen_region.preimage continuous_snd), ?_⟩, ?_,
    fun t _ => ⟨univ_inter _, isModelPiece _⟩⟩
  · exact (continuousOn_family (Φ := chart) isOpen_univ isOpen_region fun q hq =>
      (contDiffAt_chart_joint hq.2).contDiffWithinAt).comp
        ((hγ.2.2.1.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd)
          fun q hq => ⟨mem_univ _, hq.2⟩
  · show tube (formula 0 (val point)) < 1
    rw [mapsTo_boundary 0 point_mem_boundary]
    simp [tube, realCurve, Flat.real_apply, val_point,
      cut_eq_zero (show (7 : ℝ) / 8 ≤ 1 by norm_num)]

/-- The discs have the topology of smooth convergence. -/
theorem hasCurveTopology_disc : HasCurveTopology disc :=
  hasCurveTopology_withMap (disc 0) _
    (continuous_tangentMap_comp (Φ := fun q => formula q.1 q.2) contDiff_formula Disc.contMDiff_val)

end SkeinsOnBranes.Tangency
