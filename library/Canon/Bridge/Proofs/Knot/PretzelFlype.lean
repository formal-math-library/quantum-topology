/-
The pretzel knots `P(1, q, r)` and `P(-1, q + 2, r + 2)`.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Knot.TwoBridgeSufficiency
import Canon.Knot.Pretzel
import Canon.Lemmas.Diagram.CrossinglessDisc
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.PretzelTwoBridge
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry

/-!
# Pretzel knots with a band of one crossing

For odd `q` and `r` the pretzel knots `P(1, q, r)` and `P(-1, q + 2, r + 2)` are the same knot:
both diagrams are closures of rational tangles with the value `(q r + q + r) / (r + 1)`, up to
the sign, so Schubert's sufficiency applies.

## Main results

* `Knot.IsPretzel.one_to_neg_one`: a knot `P(1, q, r)` with `r ≠ -1` is a knot
  `P(-1, q + 2, r + 2)`.
-/

open scoped Manifold
open Metric Set Function

noncomputable section

namespace Knot

/-- The 3-sphere. -/
private abbrev S₃ := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A homeomorphism isotopic to the identity carries a subset to an ambient isotopic one. -/
theorem ambientIsotopic_image_of_isotopicB_refl {g : S₃ ≃ₜ S₃}
    (hg : g.IsotopicB (Homeomorph.refl _)) (S : Set S₃) : AmbientIsotopic S (g '' S) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 hg.symm
  refine ⟨fun t => (hF t).homeomorph _, F.continuous, Homeomorph.ext h0, ?_⟩
  exact image_congr fun x _ => h1 x

/-- The image of a knot of the sphere is connected. -/
theorem Link.isConnected_carrier_sphere (K : Link (𝓡 3) S₃ 1) : IsConnected K.carrier := by
  rw [show K.carrier = range (K 0) by ext x; simp [Link.carrier]]
  exact K.isConnected_range 0

/-- **A pretzel knot with a band of one crossing.**  For odd `q` and `r`, with `r ≠ -1`, a knot
`P(1, q, r)` is a knot `P(-1, q + 2, r + 2)`. -/
theorem IsPretzel.one_to_neg_one {q r : ℤ} {K : Link (𝓡 3) S₃ 1} (h : IsPretzel [1, q, r] K)
    (hq : Odd q) (hr : Odd r) (hr1 : r ≠ -1) : IsPretzel [-1, q + 2, r + 2] K := by
  have hne : ∀ {a : ℤ}, Odd a → a ≠ 0 := fun {a} ha h0 => Int.not_odd_zero (h0 ▸ ha)
  have hq2 : Odd (q + 2) := hq.add_even even_two
  have hr2 : Odd (r + 2) := hr.add_even even_two
  have hp : q * r + q + r ≠ 0 := hne (((hq.mul hr).add_odd hq).add_odd hr)
  -- the knot is drawn by the numerator closure of `[-q, -1, -r]`
  obtain ⟨o₁, ho₁⟩ : IsPretzel [r, 1, q] K := h.of_isRotated ⟨2, rfl⟩
  obtain ⟨o₂, ho₂⟩ := Diagram.PD.IsDiagramOfSphere.exists_of_iso ho₁
    (Diagram.pretzel_iso_turnOver_numerator_rationalTangle (hne hq) rfl (hne hr))
  obtain ⟨o₃, ho₃⟩ : ∃ o : (Diagram.numerator (Diagram.rationalTangle [-q, -1, -r])).Orientation,
      (Diagram.numerator (Diagram.rationalTangle [-q, -1, -r])).IsDiagramOfSphere o K := by
    obtain ⟨L, hKL, hL⟩ := ho₂
    have hL' := hL.turnOver
    rw [← Diagram.PD.turnOver_turnOver (Diagram.numerator _)]
    exact ⟨_, L, hKL, hL'⟩
  -- a link drawn by the other diagram
  have hiso := Diagram.pretzel_iso_turnOver_numerator_rationalTangle (e := -1) (hne hq2) rfl
    (hne hr2)
  obtain ⟨k, L, hL⟩ := (Diagram.numerator
    (Diagram.rationalTangle [-(q + 2), -(-1), -(r + 2)])).exists_isDiagramOf
      (Diagram.PD.nonempty_orientation _).some
  have ho₄ : (Diagram.numerator
      (Diagram.rationalTangle [-(q + 2), -(-1), -(r + 2)])).IsDiagramOfSphere _ L.toSphere :=
    ⟨L, Link.IsotopicB.refl _, hL⟩
  obtain ⟨g, hg, hgi⟩ := TwoBridgeCover.exists_isotopicB_refl_image_carrier
    (p := q * r + q + r) (q := -(r + 1)) (q' := -(r + 1)) (σ := -1) (σ' := 1) hp
    (by omega) (by omega) (by simp [Diagram.fraction]; ring_nf)
    (by simp [Diagram.fraction]; ring_nf; simp) (Or.inl rfl) ho₃ ho₄
  obtain rfl : k = 1 := L.toSphere.eq_one_of_isConnected_carrier
    (hgi ▸ K.isConnected_carrier_sphere.image g g.continuous.continuousOn)
  -- so it is the knot, up to the direction
  obtain ⟨o, ho⟩ : IsPretzel [r + 2, -1, q + 2] L.toSphere := by
    obtain ⟨L', hK', hL'⟩ := ho₄
    exact Diagram.PD.IsDiagramOfSphere.exists_of_iso ⟨L', hK', hL'.turnOver⟩ hiso.symm
  have hK : IsPretzel [r + 2, -1, q + 2] K := by
    rcases Link.isotopicB_or_reverse_of_ambientIsotopic_carrier
      (hgi ▸ ambientIsotopic_image_of_isotopicB_refl hg K.carrier) with h₁ | h₁
    · exact ⟨o, ho.of_isotopic h₁.symm⟩
    · obtain ⟨o', ho'⟩ := o.exists_reverse
      obtain ⟨L', hK', hL'⟩ := ho
      refine ⟨o', L'.reverse, ?_, hL'.reverse ho'⟩
      rw [← Link.reverse_reverse K, Link.toSphere_reverse]
      exact (h₁.trans hK').reverse
  exact hK.of_isRotated ⟨1, rfl⟩

end Knot

end
