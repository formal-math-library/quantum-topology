/-
The complement of a copy of the Borromean rings: its hyperbolic structure and volume.
-/
import Canon.Bridge.Proofs.Hyperbolic.ComplementHomeomorph
import Canon.Knot.BorromeanLink
import Canon.Lemmas.Hyperbolic.Borromean.Orientation
import Canon.Lemmas.Hyperbolic.CatalanSeries
import Canon.Lemmas.Hyperbolic.OctahedronVolume
import Canon.Lemmas.Knot.HyperbolicLinkPieces
import Canon.Lemmas.Knot.UnorientedExterior

/-!
# The complement of the Borromean rings

A copy of the Borromean rings in the 3-sphere is hyperbolic, and the volume of its complement is
`16 Λ(π/4)`, twice the volume of the regular ideal octahedron, `7.3277` to four decimals.

## Main results

* `Knot.Link.IsBorromeanRings.nonempty_homeomorph_complement`
* `Knot.Link.IsBorromeanRings.isHyperbolic`
* `Knot.Link.IsBorromeanRings.volume_complement`
* `Knot.Link.IsBorromeanRings.abs_volume_complement_sub_lt`
* `Knot.Tube.nonempty_homeomorph_exterior_borromeanRings`: all exteriors are homeomorphic.
-/

open scoped Manifold

namespace Knot.Link.IsBorromeanRings

variable {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}

/-- A copy of the Borromean rings has the complement of the standard model. -/
theorem nonempty_homeomorph_complement (hL : L.IsBorromeanRings) :
    Nonempty (↥borromeanRings.complement ≃ₜ ↥L.complement) := by
  obtain ⟨σ, ε, h⟩ := hL
  obtain ⟨e⟩ := h.nonempty_homeomorph_complement
  exact ⟨e.symm.trans (Homeomorph.setCongr (congrArg compl
    (((L.reindex σ).carrier_reorient ε).trans (L.carrier_reindex σ))))⟩

/-- The Borromean rings are hyperbolic. -/
theorem isHyperbolic (hL : L.IsBorromeanRings) : L.IsHyperbolic := by
  obtain ⟨e⟩ := hL.nonempty_homeomorph_complement
  obtain ⟨S, hΓ, hS⟩ := exists_completeStructure_complement_borromeanRings
  exact ⟨⟨S.Γ, S.free, S.properlyDiscontinuous, e.symm.trans S.homeomorph⟩,
    hΓ.trans_le Hyperbolic.Borromean.group_le_orientationPreserving, hS⟩

/-- The volume of the complement is twice that of the regular ideal octahedron. -/
theorem volume_complement (hL : L.IsBorromeanRings) :
    Hyperbolic.volume ↥L.complement =
      ENNReal.ofReal (2 * UpperHalfSpace.volRegularIdealOctahedron) := by
  obtain ⟨e⟩ := hL.nonempty_homeomorph_complement
  rw [← show Hyperbolic.volume ↥borromeanRings.complement = Hyperbolic.volume ↥L.complement from
      Hyperbolic.CompleteStructure.iInf_volume_congr e, volume_complement_borromeanRings,
    UpperHalfSpace.volRegularIdealOctahedron_eq]
  ring_nf

/-- The volume of the complement as a real number. -/
theorem toReal_volume_complement (hL : L.IsBorromeanRings) :
    (Hyperbolic.volume ↥L.complement).toReal = 2 * UpperHalfSpace.volRegularIdealOctahedron := by
  rw [hL.volume_complement, ENNReal.toReal_ofReal]
  exact mul_nonneg zero_le_two ENNReal.toReal_nonneg

/-- The decimals of the volume. -/
theorem abs_volume_complement_sub_lt (hL : L.IsBorromeanRings) :
    |(Hyperbolic.volume ↥L.complement).toReal - 7.3277| < 0.00005 := by
  rw [hL.toReal_volume_complement, UpperHalfSpace.volRegularIdealOctahedron_eq, ← mul_assoc]
  norm_num
  have := Hyperbolic.abs_sixteen_mul_lobachevsky_pi_div_four_sub_lt
  norm_num at this
  exact this

end Knot.Link.IsBorromeanRings

/-- All exteriors of copies of the Borromean rings are homeomorphic. -/
theorem Knot.Tube.nonempty_homeomorph_exterior_borromeanRings
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3} (hL : L.IsBorromeanRings)
    (T : Tube L) (T₀ : Tube borromeanRings) : Nonempty (T.exterior ≃ₜ T₀.exterior) :=
  nonempty_homeomorph_exterior_of_unorientedEquivalent hL T T₀
