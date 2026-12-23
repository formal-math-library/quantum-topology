/-
Closed connected oriented four-manifolds have presentations by links with dots.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Closing
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Handlebody
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.LowData
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.RegionEnergy
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Tubes

/-!
# Presentations by links with dots exist

A handle order with low regions at both ends, general position of the descending discs of its
saddles of index two, columns over these saddles and the closing piece carried along the orbits
give a presentation of every closed connected oriented four-manifold by a link with dots.

## Main results

* `Kirby.exists_isDottedPresentation`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  [CompactSpace W] [ConnectedSpace W]

/-- Every closed connected oriented four-manifold has a presentation by a link with dots. -/
theorem exists_isDottedPresentation (o : Manifold.Orientation (𝓡 4) W) : ∃ (n : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : E4) 1) n) (d : Set (Fin n)),
    IsDottedPresentation L d W o := by
  obtain ⟨f, X, φ, a, b, k, c, ε, Φ, U, k', c', ε', Φ', U', m, B, δ, ρ, h, hR, hR', hB, hC⟩ :=
    exists_lowData o
  have hr : 0 < δ / 2 := half_pos hC.radius_pos
  have hrδ : δ / 2 * √2 ≤ δ := by
    nlinarith [Real.sqrt_two_lt_three_halves, hC.radius_pos]
  have hle : δ / 2 ≤ δ := half_le_self hC.radius_pos.le
  obtain ⟨eA, hA⟩ : ∃ e, Manifold.IsShiftRegion (𝓡 4) φ (Φ' '' openSqueezedHollow c' ε' 1) e := by
    simpa using hR'.exists_isShiftRegion h.neg.isFlow.contMDiff h.neg.isFlow.map_zero
      h.neg.isFlow.map_add
  obtain ⟨eB, hB'⟩ :=
    hC.exists_isShiftRegion h hR hB hr (half_lt_self hC.radius_pos)
  have hrlt : δ / 2 * √2 < δ := by
    nlinarith [Real.sqrt_two_lt_three_halves, hC.radius_pos]
  obtain ⟨L, T, hdot, hlk, hT⟩ := hC.exists_tubes h hR hB hr hrlt
  set d : Set (Fin (k + m)) := range (Fin.castAdd m) with hd
  set cT : Fin (k + m) → ℂ := Fin.append c fun _ => 0
  set e : Fin m ↪ Fin (k + m) := ⟨Fin.natAdd k, Fin.natAdd_injective m k⟩
  have hcd : cT '' d = range c := by
    rw [hd, ← range_comp]
    exact congrArg range (funext fun i => Fin.append_left c _ i)
  have hed : range e = dᶜ := by
    ext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · refine iff_of_false ?_ fun h' => h' ⟨i, rfl⟩
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp [e] at this
      omega
    · refine iff_of_true ⟨j, rfl⟩ ?_
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp at this
      omega
  have hd1 : ∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : E4) 1 | ‖secondCoord x - cT i‖ ≤ ε} := by
    rintro _ ⟨i, rfl⟩
    rw [show cT (Fin.castAdd m i) = c i from Fin.append_left c _ i]
    exact hdot i
  have hd2 : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i := fun i hi => by
    obtain ⟨j, rfl⟩ : i ∈ range e := hed.symm ▸ hi
    exact hlk j
  have hfoot : ∀ j (x : Circle) (z : closedBall (0 : ℂ) 1),
      Φ (attachingMap T (e j) (x, z) : E4) = boxExtend φ (B j)
        (rayPoint (columnRadius φ Φ c ε (B j) ρ ((x : ℂ), columnDisc (δ / 2) z))
          ((x : ℂ), columnDisc (δ / 2) z)) := fun j x z => by
    have hw : ‖columnDisc (δ / 2) z‖ ≤ δ := (norm_columnDisc_lt hr _).le.trans hrδ
    show Φ (T (Fin.natAdd k j) (Complex.arg (x : ℂ), (z : ℂ)) : E4) = _
    rw [hT, footArg, Circle.exp_arg]
    exact (hC.columnFoot_spec h hR hB j x.coe_ne_zero hw).2.2.2.2
  obtain ⟨ψ, hψ, hψr, hψb, hψball, hψh⟩ := hC.exists_handlebody h hR hB hr hrδ
    (fun j => attachingMap T (e j)) (fun j => continuous_attachingMap T (e j))
    (fun j p => hcd ▸ attachingMap_mem_hollowBall T (fun i hi => (hd1 i hi).2)
      (hed ▸ mem_range_self j : e j ∈ dᶜ) p) hfoot
  obtain ⟨χ, hχ, hχu, hχi, hχb, hχs⟩ :=
    hC.exists_closingPiece h hR hB hr hle hR' hA hB'
  have hU : hollowBall (range c) ε ⊆ U := squeezedHollow_one.symm.subset.trans hR.hollow_subset
  refine ⟨k + m, L, d, IsDottedPresentation.of_closed ⟨T, cT, ε, m, e, range c', ε', ?_⟩⟩
  rw [hcd]
  exact ⟨hR.config, hR'.config, hed, hd1, hd2, ψ, χ, Φ,
    fun j => handleMap φ Φ c ε (B j) ρ (δ / 2), hψ, hχ, by rw [hψr]; exact hχu,
    by rw [hψr, hχi]; exact hψb.symm, by rw [hψr, hχi]; exact hχb.symm, hψball,
    fun p hp => (hR.localDiffeo p (hU hp)).contMDiffAt,
    fun p hp => hR.oriented p (hU hp), hψh,
    fun j q hq => hC.contMDiffAt_handleMap h hB hr hrδ j (mem_closedBall_zero_iff.1 hq.1),
    fun j q hq => hC.bijective_mfderiv_handleMap h hB hr hrδ j (mem_closedBall_zero_iff.1 hq.1),
    hχs⟩

end Kirby

end
