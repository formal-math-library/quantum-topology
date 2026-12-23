/-
Bounded coordinates of the two tori of a split with the fibre as first circle.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideChart
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitLevels
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitPieces

/-!
# Coordinates of a split with the fibre first

If a level with connected frontier is the union of a solid torus and a level whose group is not
commutative, both tori have bounded coordinates whose first circle is the fibre in each of the
three levels: the group of the solid torus goes injectively to that of the level, so a loop of the
torus in the class of the outer fibre is in the class of the inner one.

## Main results

* `LowDimensionalTopology.Tower.IsSolidSplit.injective_map_left`: the solid torus is injective.
* `LowDimensionalTopology.Tower.IsSolidSplit.exists_charts`: the coordinates.

This file contains auxiliary lemmas only.
-/

open Set Topology Function Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace IsSolidSplit

variable {B t : ℕ} {X V C : Set E3} {h : ∀ x : X, FundamentalGroup X x}
  {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}

/-- The group of the solid torus goes injectively to that of the level. -/
theorem injective_map_left (hs : IsSolidSplit B X h V C hV hC) (hX : IsSeifertLevel t X h)
    (hVX : V ⊆ X) (v : V) : Injective (FundamentalGroup.map
      (⟨inclusion hVX, continuous_inclusion hVX⟩ : C(V, X)) v) := by
  obtain ⟨e⟩ := hs.solidTorus
  have : SimplyConnectedSpace Canon.ClosedDisc :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  let f : FundamentalGroup V v ≃* Multiplicative ℤ :=
    (MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph e v)).trans
      (FundamentalGroup.circleProdEquiv (e v).1 (e v).2)
  refine injective_of_cyclic f _ (g := hV v) ?_
  rw [hs.map_left hVX v]
  exact hX.isFibreClass.infinite _

/-- **The coordinates of both tori** with the fibre as first circle. -/
theorem exists_charts (hs : IsSolidSplit B X h V C hV hC) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X))
    (hcomm : ∃ (x : C) (a b : FundamentalGroup C x), ¬ Commute a b) :
    ∃ χ d cV dV, IsTorusChart (iteratedExp 95 (B + 10)) (frontier X) χ d ∧
      IsTorusChart (iteratedExp 95 (B + 10)) (frontier V) cV dV ∧
      (∀ x : C, (x : E3) = χ 0 → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = hC x) ∧
      (∀ x : X, (x : E3) = χ 0 → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = h x) ∧
      (∀ x : V, (x : E3) = cV 0 → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : E3) = cV (s : ℝ)) ∧ fromPath (qmk l) = hV x) ∧
      ∀ x : C, (x : E3) = cV 0 → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : E3) = cV (s : ℝ)) ∧ fromPath (qmk l) = hC x := by
  obtain ⟨eV⟩ := hs.solidTorus
  have hfrV := hs.level_left.isConnected_frontier_of_solidTorus eV
  have hVcl := hs.level_left.polyhedron.isClosed
  have hCcl := hs.level_right.polyhedron.isClosed
  have hdis : Disjoint (frontier X) (frontier V) := disjoint_left.2 fun z hz hzV =>
    hz.2 (hs.subset_interior (hVcl.frontier_subset hzV))
  obtain ⟨a, ha⟩ := hconn.nonempty
  obtain ⟨b, hb⟩ := hfrV.nonempty
  have hcX : connectedComponentIn (frontier C) a = frontier X := by
    rw [hs.frontier_right]
    exact connectedComponentIn_union_eq isClosed_frontier isClosed_frontier hdis
      hconn.isPreconnected ha
  have hcV : connectedComponentIn (frontier C) b = frontier V := by
    rw [hs.frontier_right, union_comm]
    exact connectedComponentIn_union_eq isClosed_frontier isClosed_frontier hdis.symm
      hfrV.isPreconnected hb
  have hne := hs.not_isConnected_frontier hconn
  obtain ⟨χ, d, hχ, hloopX⟩ := hs.level_right.exists_fibreChart_of_two_tori hne hcomm
    (hs.frontier_right.ge (Or.inl ha))
  obtain ⟨cV, dV, hcVc, hloopV⟩ := hs.level_right.exists_fibreChart_of_two_tori hne hcomm
    (hs.frontier_right.ge (Or.inr hb))
  rw [hcX] at hχ
  rw [hcV] at hcVc
  have hC0 : ∀ (c : ℂ → E3), (∀ (z : ℂ) (y : C), (y : E3) = c z → ∃ l : Path y y,
      (∀ s : unitInterval, (l s : E3) = c (z + (s : ℝ))) ∧ fromPath (qmk l) = hC y) →
      ∀ x : C, (x : E3) = c 0 → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : E3) = c (s : ℝ)) ∧ fromPath (qmk l) = hC x :=
    fun c hc x hx => by simpa using hc 0 x hx
  refine ⟨χ, d, cV, dV, hχ, hcVc, hC0 χ hloopX, fun x hx => ?_, fun ⟨x, hxV⟩ hx => ?_,
    hC0 cV hloopV⟩
  · have hmem : χ 0 ∈ C := hCcl.frontier_subset (hs.frontier_right.ge (Or.inl (hχ.apply_mem 0)))
    obtain ⟨l, hl, hlh⟩ := hC0 χ hloopX ⟨χ 0, hmem⟩ rfl
    obtain rfl : inclusion hs.subset_right ⟨χ 0, hmem⟩ = x := Subtype.ext hx.symm
    exact ⟨l.map (continuous_inclusion hs.subset_right), hl,
      by rw [← hs.map_right hs.subset_right, ← hlh]; rfl⟩
  · have hmem : cV 0 ∈ C :=
      hCcl.frontier_subset (hs.frontier_right.ge (Or.inr (hcVc.apply_mem 0)))
    obtain ⟨l, hl, hlh⟩ := hC0 cV hloopV ⟨cV 0, hmem⟩ rfl
    have hlV : ∀ s, (l s : E3) ∈ V := fun s =>
      hVcl.frontier_subset (hl s ▸ hcVc.apply_mem _)
    obtain rfl : cV 0 = x := hx.symm
    refine ⟨⟨⟨fun s => ⟨l s, hlV s⟩, by fun_prop⟩,
      Subtype.ext (congrArg Subtype.val l.source :),
      Subtype.ext (congrArg Subtype.val l.target :)⟩, hl,
      hs.injective_map_left hX hs.subset_left _ ?_⟩
    rw [hs.map_left hs.subset_left]
    show _ = h (inclusion hs.subset_right ⟨cV 0, hmem⟩)
    rw [← hs.map_right hs.subset_right, ← hlh]
    rfl

end IsSolidSplit

end LowDimensionalTopology.Tower
