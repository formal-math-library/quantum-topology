/-
Half turns of charts side by side.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.TurnCharts
import Canon.Lemmas.Lasagna.GlTwo.Split.Surfaces
import Canon.Lemmas.Lasagna.GlTwo.Split.TrackUnion

/-!
# Half turns of charts side by side

A half turn exchanges two links on the two sides of a plane.  Charts of the two links on their
sides, turned, are charts of the turned links on the other sides, and in a union chart and the
union of the turned charts in the other order the half turn is read as the identity.

## Main results

* `Lasagna.GlTwo.Chart.exists_turned_union`.
-/

open scoped Manifold
open Set

noncomputable section

namespace Lasagna.GlTwo.Chart

variable (so : StateOrders) {L K L' K' : SpaceLink} {hLK : IsSeparated L K}
  {hKL : IsSeparated K' L'} {θ : ℝ → ℝ} {SL : Knot.LinkCobordism L.2 L'.2}
  {SK : Knot.LinkCobordism K.2 K'.2}
  {S : Knot.LinkCobordism (L.join K hLK).2 (K'.join L' hKL).2}

/-- **Two charts side by side and their half turns**: the turned charts lie on the exchanged
sides, they have a union that is a track, and the half turns of the links and of their union are
read as the identity. -/
theorem exists_turned_union (hSL : IsTurnTrack Real.pi θ SL) (hSK : IsTurnTrack Real.pi θ SK)
    (hS : IsTurnTrack Real.pi θ S) (c : Chart L) (d : Chart K) {b : ℝ}
    (hc : ∀ p ∈ c.track.carrier, p.1 0 < b) (hd : ∀ p ∈ d.track.carrier, b < p.1 0)
    {W : BarNatan.OrientedTangleDiagram []} (u : c.record.diagram.Union d.record.diagram W)
    (h : c.record.IsLeftOf d.record)
    {T : Knot.LinkCobordism (L.join K hLK).2 (c.record.beside d.record u h).link}
    (hT : T.IsTrack) (hTu : T.carrier = c.track.carrier ∪ d.track.carrier) :
    ∃ (C : Knot.LinkCobordism L'.2 (c.record.turned Real.pi).link) (hC : C.IsTrack)
      (D : Knot.LinkCobordism K'.2 (d.record.turned Real.pi).link) (hD : D.IsTrack)
      (T' : Knot.LinkCobordism (K'.join L' hKL).2
        ((d.record.turned Real.pi).beside (c.record.turned Real.pi) u.swap h.turned).link)
      (hT' : T'.IsTrack),
      (∀ p ∈ D.carrier, p.1 0 < -b) ∧ (∀ p ∈ C.carrier, -b < p.1 0) ∧
      IsUnionOf (L' := ⟨_, (d.record.turned Real.pi).link⟩)
        (K' := ⟨_, (c.record.turned Real.pi).link⟩)
        (U' := ⟨_, ((d.record.turned Real.pi).beside (c.record.turned Real.pi) u.swap
          h.turned).link⟩) T' D C ∧
      (∀ r, c.value so ⟨c.record.turned Real.pi, C, hC⟩ SL r = LinearMap.id) ∧
      (∀ r, d.value so ⟨d.record.turned Real.pi, D, hD⟩ SK r = LinearMap.id) ∧
      ∀ r, (⟨c.record.beside d.record u h, T, hT⟩ : Chart (L.join K hLK)).value so
        ⟨(d.record.turned Real.pi).beside (c.record.turned Real.pi) u.swap h.turned, T', hT'⟩ S r =
          LinearMap.id := by
  obtain ⟨C, hC, hClev⟩ := c.exists_turned hSL
  obtain ⟨D, hD, hDlev⟩ := d.exists_turned hSK
  have hCs := c.turned_mem_gt hClev hc
  have hDs := d.turned_mem_lt hDlev hd
  obtain ⟨T', hT'u⟩ := exists_isUnionOf (L' := ⟨_, (d.record.turned Real.pi).link⟩)
    (K' := ⟨_, (c.record.turned Real.pi).link⟩) D C hDs hCs hKL
    (isSeparated_ends (L' := ⟨_, (d.record.turned Real.pi).link⟩)
      (K' := ⟨_, (c.record.turned Real.pi).link⟩) hDs hCs).2
  have hT' : T'.IsTrack := hT'u.isTrack hD hC
    (disjoint_left.2 fun p h₁ h₂ => lt_asymm (hDs p h₁) (hCs p h₂))
  refine ⟨C, hC, D, hD, T', hT', hDs, hCs, hT'u, c.value_turnTrack so hSL hC hClev,
    d.value_turnTrack so hSK hD hDlev, value_turn_beside_eq_id so u h hS hT hT' fun t x => ?_⟩
  rw [hT'u.1, hTu]
  constructor
  · rintro (hp | hp)
    · obtain ⟨y, hy, e⟩ := (hDlev t x).1 hp
      exact ⟨y, .inr hy, e⟩
    · obtain ⟨y, hy, e⟩ := (hClev t x).1 hp
      exact ⟨y, .inl hy, e⟩
  · rintro ⟨y, hy | hy, e⟩
    · exact .inr ((hClev t x).2 ⟨y, hy, e⟩)
    · exact .inl ((hDlev t x).2 ⟨y, hy, e⟩)

end Lasagna.GlTwo.Chart

end
