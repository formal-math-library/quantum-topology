/-
The diagram of an alternating link that is no two-strand torus link.
-/
import Canon.Bridge.Proofs.Knot.Menasco.Peripheral
import Canon.Bridge.Proofs.Knot.Menasco.ReducedDiagram
import Canon.Bridge.Proofs.Knot.Menasco.TorusLinkCode
import Canon.Knot.TwoStrandTorusLink
import Canon.Lemmas.Knot.Menasco.NecklaceCode

/-!
# Prime alternating links other than two-strand torus links

A prime non-split alternating link that is no two-strand torus link has a connected reduced prime
alternating code that is no necklace of bigons, so the free abelian subgroups of rank two of the
group of its exterior are peripheral.

## Main results

* `Knot.Link.exists_diagram_not_isNecklace`;
* `Knot.Link.exists_mem_peripheralStructureB_of_isAlternating`.
-/

noncomputable section

open scoped Manifold

namespace Knot.Link

variable {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- A prime non-split alternating link that is no two-strand torus link has a connected reduced
prime alternating code that is no necklace of bigons, and is no trivial knot. -/
theorem exists_diagram_not_isNecklace (hn : 0 < n) (hL : L.IsAlternating) (hs : ¬L.IsSplitLink)
    (hp : L.toSphere.IsPrime) (ht : ¬L.toSphere.IsTwoStrandTorusLink) :
    (n = 1 → ¬L.UnorientedEquivalent (trivialLink n)) ∧
      ∃ (D : Diagram.PD) (o : D.Orientation) (_ : D.IsDiagramOf o L) (hc : D.IsConnected)
        (hr : D.IsReduced) (ha : D.IsAlternating) (hpD : D.IsPrime) (d₀ : D.Dart),
        ¬(Menasco.arcData D hc hr ha hpD d₀).IsNecklace := by
  obtain ⟨D, o, hD, hc, hr, ha, hpD, hx⟩ := L.exists_isReduced_isPrime_diagram hn hL hs hp
  refine ⟨?_, D, o, hD, hc, hr, ha, hpD, (⟨0, zero_lt_one.trans hx⟩, 0), fun hN => ht ?_⟩
  · rintro rfl
    exact hD.not_unorientedEquivalent_trivialLink hc hr ha (zero_lt_one.trans hx)
  · obtain ⟨b, hb⟩ := Menasco.exists_iso_closureDiagram_of_isNecklace hc hr ha hpD hN
    exact hD.isTwoStrandTorusLink_toSphere hb

/-- **Algebraic atoroidality.**  In the exterior of a prime non-split alternating link that is no
two-strand torus link every free abelian subgroup of rank two lies in a subgroup of the peripheral
structure. -/
theorem exists_mem_peripheralStructureB_of_isAlternating (hn : 0 < n) (hL : L.IsAlternating)
    (hs : ¬L.IsSplitLink) (hp : L.toSphere.IsPrime) (ht : ¬L.toSphere.IsTwoStrandTorusLink)
    (T : Tube L.toSphere) (x : T.exterior) (H : Subgroup (FundamentalGroup T.exterior x))
    (hH : Nonempty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ C ∈ FundamentalGroup.peripheralStructureB 3 T.exterior x, ∃ K ∈ C, H ≤ K := by
  obtain ⟨hu, D, o, hD, hc, hr, ha, hpD, d₀, hN⟩ := L.exists_diagram_not_isNecklace hn hL hs hp ht
  exact T.exists_mem_peripheralStructureB_of_isAlternating hn hs hu hD hc hr ha hpD hN x H hH

end Knot.Link

end
