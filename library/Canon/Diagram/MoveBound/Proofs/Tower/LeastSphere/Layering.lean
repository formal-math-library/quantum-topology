/-
Layerings over the flows of the pattern of a sphere.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.VertexDisc

/-!
# Layerings of the pattern of a sphere

A pattern that meets no edge of the boundary or of another given set and has oddly many points on a
set of edges carries a flow of least support as a closed curve.  Its two lifts are frontiers of
regions which together take oddly many points of the set, and these regions, or they and their
complements, make layers.
This is the closed case of the layerings of patterns of essential discs.

## Main definitions

* `LowDimensionalTopology.Tower.IsOddSphere`: the pattern of spheres with oddly many points on given edges.

## Main results

* `LowDimensionalTopology.Tower.IsOddSphere.exists_layering`
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace LowDimensionalTopology.Tower

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {μ ν : Finset (Finset V)} {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
  {u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}

/-- The pattern of spheres in the interior that avoid given edges, with an odd number of points on a
set of edges: acyclic, without points on the boundary edges and the avoided ones, odd on the set. -/
structure IsOddSphere (P : K.Pattern) (μ ν : Finset (Finset V)) : Prop where
  isAcyclic : P.IsAcyclic
  closed : ∀ e, K.IsBoundaryEdge e → P.count e = 0
  avoids : ∀ e ∈ ν, P.count e = 0
  odd : (P.countOn μ : ZMod 2) = 1

/-- There is a point on the edge of a point. -/
theorem count_ne_zero {x : Finset V × ℤ} (hx : x ∈ P.pts) : P.count x.1 ≠ 0 := by
  refine fun h => Finset.notMem_empty x ?_
  rw [← Finset.card_eq_zero.1 h]
  exact Finset.mem_filter.2 ⟨hx, rfl⟩

/-- Such a pattern has no incidence with a boundary triangle. -/
theorem IsOddSphere.not_isBoundaryTriangle (h : IsOddSphere P μ ν) {F : Finset V}
    {x : Finset V × ℤ} (hi : P.IsIncidence F x) : ¬ K.IsBoundaryTriangle F := fun hb =>
  count_ne_zero hi.2.1 (h.closed x.1 ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hb⟩)

/-- Its gaps lie in the interior. -/
theorem IsOddSphere.not_isBoundaryEdge (h : IsOddSphere P μ ν)
    {g : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.gaps) : ¬ K.IsBoundaryEdge g.1.1 := fun hb =>
  count_ne_zero (gap_spec hg).1 (h.closed g.1.1 hb)

/-- Both lifts are the whole frontiers of their regions. -/
theorem IsOddSphere.frontier_region_eq (h : IsOddSphere P μ ν) (L : P.Layering) (c : ZMod 2) :
    P.frontier (L.region c) = P.pushFlow L.lift c L.flow := by
  have hch := (pushFlow_mem_chains L.isMinimalFlow L.isReduced L.isLift (fun _ _ h => h)
    (fun F g h => L.isMinimalFlow.1.2.1 F g (isStrip_of_ne_zero L.isMinimalFlow.1 h).1) c).1
  funext F x
  by_cases hi : P.IsIncidence F x
  · exact L.frontier_region hi (h.not_isBoundaryTriangle hi)
  · rw [hch F x hi]
    exact (frontier_mem_cycles (L.region_mem (c := c))).1.1 F x hi

/-- On the two lifts of a flow there are regions that together are odd on the edges. -/
theorem IsOddSphere.exists_regions (hK : K.IsPseudoManifold) (hμ : ∀ e ∈ μ, e ∈ K.edges)
    (h : IsOddSphere P μ ν) (hR : P.IsReduced) (hc : P.IsConnected) (hz : P.IsMinimalFlow z)
    (hu : P.IsLift z u) :
    ∃ X ∈ P.regions, ∃ Y ∈ P.regions,
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier X F x = P.pushFlow u 0 z F x) ∧
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier Y F x = P.pushFlow u 1 z F x) ∧
      ∀ t : Finset V → Finset V, (∀ e ∈ μ, t e ∈ K.tetsAt e) →
        ∑ e ∈ μ, P.edgeTotal (X + Y) (t e) e = 1 := by
  classical
  have hzf := hz.1
  have reg : ∀ c, ∃ X ∈ P.regions, ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier X F x = P.pushFlow u c z F x := fun c =>
    exists_region_of_relCycle hK h.isAcyclic hc (pushFlow_mem_chains hz hR hu (fun _ _ h => h)
      (fun F g h => hzf.2.1 F g (isStrip_of_ne_zero hzf h).1) c) fun x _ => by
        rw [boundary_pushFlow]
        refine Finset.sum_eq_zero fun g hg => ?_
        obtain ⟨hg', -⟩ := Finset.mem_filter.1 hg
        exact hzf.2.2 g hg' (h.not_isBoundaryEdge hg')
  obtain ⟨X, hX, hfX⟩ := reg 0
  obtain ⟨Y₀, hY₀, hfY₀⟩ := reg 1
  have hex : ∀ e ∈ μ, ∃ s, s ∈ K.tetsAt e := fun e he =>
    let ⟨s, hs, hes, _⟩ := K.mem_edges.1 (hμ e he)
    ⟨s, Finset.mem_filter.2 ⟨hs, hes⟩⟩
  choose! t₀ ht₀ using hex
  have hfY₁ : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier (Y₀ + P.wholeRegion) F x = P.pushFlow u 1 z F x := fun F x hi hb => by
    simp [hfY₀ F x hi hb, frontier_wholeRegion hK hi, if_neg hb]
  obtain ⟨Y, hY, hfY, hone⟩ : ∃ Y ∈ P.regions, (∀ F x, P.IsIncidence F x →
      ¬ K.IsBoundaryTriangle F → P.frontier Y F x = P.pushFlow u 1 z F x) ∧
      ∑ e ∈ μ, P.edgeTotal (X + Y) (t₀ e) e = 1 := by
    rcases (by decide : ∀ a : ZMod 2, a = 1 ∨ a + 1 = 1)
        (∑ e ∈ μ, P.edgeTotal (X + Y₀) (t₀ e) e) with h' | h'
    · exact ⟨Y₀, hY₀, hfY₀, h'⟩
    refine ⟨_, add_mem hY₀ wholeRegion_mem, hfY₁, ?_⟩
    rw [← add_assoc, Finset.sum_congr rfl fun e he =>
        edgeTotal_add_wholeRegion (X := X + Y₀) (ht₀ e he),
      Finset.sum_add_distrib, ← Nat.cast_sum, ← countOn_eq_sum_count, h.odd]
    exact h'
  refine ⟨X, hX, Y, hY, hfX, hfY, fun t ht => (Finset.sum_congr rfl fun e he => ?_).trans hone⟩
  refine edgeTotal_eq hK (z := z) (fun F x hi hb => ?_) (hμ e he) (ht e he) (ht₀ e he)
  rw [map_add, Pi.add_apply, Pi.add_apply, hfX F x hi hb, hfY F x hi hb, ← sides_eq_add]

open Classical in
/-- **Layers over a flow.**  There is a layering with regions odd on the edges, and either the
complementary regions make one too or the two regions are disjoint. -/
theorem IsOddSphere.exists_layering (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (hex : K.IsExact) (hμ : ∀ e ∈ μ, e ∈ K.edges) (h : IsOddSphere P μ ν)
    (hR : P.IsReduced) (hc : P.IsConnected) (hz : P.IsMinimalFlow z) :
    ∃ L : P.Layering, L.flow = z ∧ L.IsComplementary {μ} ∧
      ((∃ L' : P.Layering, L'.flow = z ∧ L'.lift = L.lift ∧ L'.IsComplementary {μ} ∧
          ∀ c, L'.region c = L.region c + P.wholeRegion) ∨
        ∀ s x, L.region 0 s x = 0 ∨ L.region 1 s x = 0) := by
  obtain ⟨t, ht⟩ := exists_coorientation h.isAcyclic
  obtain ⟨u, hu⟩ := hz.exists_lift hK hε hex h.isAcyclic hR ht
  obtain ⟨X, hX, Y, hY, hfX, hfY, hodd⟩ := h.exists_regions hK hμ hR hc hz hu
  -- regions shifted by a multiple of everything
  let shift (k : ZMod 2) (Z : Finset V → Finset V × ℤ → ZMod 2) :=
    if k = 0 then Z else Z + P.wholeRegion
  have hshift : ∀ k {Z c}, Z ∈ P.regions → (∀ F x, P.IsIncidence F x →
      ¬ K.IsBoundaryTriangle F → P.frontier Z F x = P.pushFlow u c z F x) →
      shift k Z ∈ P.regions ∧ ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier (shift k Z) F x = P.pushFlow u c z F x := by
    intro k Z c hZ hfr
    simp only [shift]
    split_ifs
    · exact ⟨hZ, hfr⟩
    · exact ⟨add_mem hZ wholeRegion_mem, fun F x hi hb => by
        simp [hfr F x hi hb, frontier_wholeRegion hK hi, if_neg hb]⟩
  let layer (k η : ZMod 2)
      (h₁ : ∀ g ∈ P.nodes z, facing t u 0 g = η ∨ ∀ s, shift k Y s (liftPoint u 0 g) = 0)
      (h₂ : ∀ g ∈ P.nodes z, facing t u 1 g = η + 1 ∨ ∀ s, shift k X s (liftPoint u 1 g) = 0) :
      P.Layering :=
    { flow := z, lift := u, coor := t, fst := shift k X, snd := shift k Y, push := η
      isPseudoManifold := hK, isReduced := hR, isMinimalFlow := hz, isLift := hu
      isCoorientation := ht, fst_mem := (hshift k hX hfX).1, snd_mem := (hshift k hY hfY).1
      frontier_fst := (hshift k hX hfX).2, frontier_snd := (hshift k hY hfY).2
      nearest_fst := h₁, nearest_snd := h₂ }
  have hcompl : ∀ k η h₁ h₂, (layer k η h₁ h₂).IsComplementary {μ} := by
    intro k η h₁ h₂ ν hν τ hτ
    obtain rfl := Finset.mem_singleton.1 hν
    rw [show (layer k η h₁ h₂).region 0 + (layer k η h₁ h₂).region 1 = X + Y from ?_]
    · exact hodd τ hτ
    simp only [Layering.region, if_true, one_ne_zero, if_false, layer, shift]
    split_ifs
    exacts [rfl, NormalSurfaces.Haken.add_wholeRegion_add_add_wholeRegion X Y]
  have both : ∀ η₀ η₁ a b c d, ∃ L : P.Layering, L.flow = z ∧ L.IsComplementary {μ} ∧
      ((∃ L' : P.Layering, L'.flow = z ∧ L'.lift = L.lift ∧ L'.IsComplementary {μ} ∧
          ∀ c, L'.region c = L.region c + P.wholeRegion) ∨
        ∀ s x, L.region 0 s x = 0 ∨ L.region 1 s x = 0) := fun η₀ η₁ a b c d =>
    ⟨layer 0 η₀ a b, rfl, hcompl _ _ _ _, Or.inl ⟨layer 1 η₁ c d, rfl, rfl, hcompl _ _ _ _,
      fun e => by
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) e with rfl | rfl <;>
          simp [Layering.region, layer, shift]⟩⟩
  obtain ⟨g₀, hg₀⟩ := hz.nodes_nonempty
  have face : ∀ c, ∀ g ∈ P.nodes z, facing t u c g = facing t u c g₀ := fun c g hg =>
    facing_eq hz hR ht hu c hg hg₀
  set η := facing t u 0 g₀
  have left : ∀ g ∈ P.nodes z, facing t u 0 g = η := face 0
  by_cases hτ : facing t u 1 g₀ = η + 1
  · exact both η η (fun g hg => .inl (left g hg)) (fun g hg => .inl ((face 1 g hg).trans hτ))
      (fun g hg => .inl (left g hg)) (fun g hg => .inl ((face 1 g hg).trans hτ))
  -- otherwise no point lies on both lifts
  have hsame : facing t u 1 g₀ = η := (by decide : ∀ a b : ZMod 2, a ≠ b + 1 → a = b) _ _ hτ
  have hsep := NormalSurfaces.Haken.liftPoint_ne (u := u) ht hR hz fun F g hne => by
    have hg := (mem_nodes hz.1).2 ⟨F, hne⟩
    exact NormalSurfaces.Haken.coor_add_eq_one_of_facing_eq
      ((face 1 g hg).trans (hsame.trans (left g hg).symm))
  obtain ⟨a, ha⟩ := eq_on_lift hK hz hu (hsep 0 1 (by decide)) hX hfX
  obtain ⟨b, hb⟩ := eq_on_lift hK hz hu (hsep 1 0 (by decide)) hY hfY
  have zeroX : ∀ k, a + k = 0 → ∀ g ∈ P.nodes z, ∀ s, shift k X s (liftPoint u 1 g) = 0 :=
    fun k hk g hg s => NormalSurfaces.Haken.apply_liftPoint_eq_zero hX ha hk hg s
  have zeroY : ∀ k, b + k = 0 → ∀ g ∈ P.nodes z, ∀ s, shift k Y s (liftPoint u 0 g) = 0 :=
    fun k hk g hg s => NormalSurfaces.Haken.apply_liftPoint_eq_zero hY hb hk hg s
  have flip : ∀ g ∈ P.nodes z, facing t u 1 g = η + 1 + 1 := fun g hg =>
    ((face 1 g hg).trans hsame).trans ((by decide : ∀ x : ZMod 2, x = x + 1 + 1) η)
  rcases (by decide : ∀ a b : ZMod 2, a + 0 = 0 ∧ b + 1 = 0 ∨ b + 0 = 0 ∧ a + 1 = 0 ∨ a = b) a b
    with ⟨ha₀, hb₁⟩ | ⟨hb₀, ha₁⟩ | hab
  · exact both η (η + 1) (fun g hg => .inl (left g hg)) (fun g hg => .inr (zeroX 0 ha₀ g hg))
      (fun g hg => .inr (zeroY 1 hb₁ g hg)) (fun g hg => .inl (flip g hg))
  · exact both (η + 1) η (fun g hg => .inr (zeroY 0 hb₀ g hg)) (fun g hg => .inl (flip g hg))
      (fun g hg => .inl (left g hg)) (fun g hg => .inr (zeroX 1 ha₁ g hg))
  · have hk : a + a = 0 := CharTwo.add_self_eq_zero a
    refine ⟨layer a η (fun g hg => .inl (left g hg)) (fun g hg => .inr (zeroX a hk g hg)), rfl,
      hcompl _ _ _ _, Or.inr fun s x => ?_⟩
    simp only [Layering.region, if_true, one_ne_zero, if_false, layer]
    exact disjoint_of_eq_zero_on_lift hK hc hz (hshift a hX hfX).1 (hshift a hY hfY).1
      (hshift a hX hfX).2 (hshift a hY hfY).2 (fun g hg s _ => zeroX a hk g hg s)
      (fun g hg s _ => zeroY a (hab ▸ hk) g hg s) s x

end LowDimensionalTopology.Tower
