/-
A diagram with free ends restricted to some of its pieces.
-/
import Canon.Bridge.Proofs.CGP.State.ValueRestrict

/-!
# Some pieces of a diagram

A set of space that contains or misses every ribbon and every square of a diagram cuts out a
diagram between any boundaries made of the points of the faces at which its ribbons end.

## Main definitions

* `SkeinStructure.GraphBasis.partDiagram`: the diagram of the pieces in the set.

## Main results

* `SkeinStructure.GraphBasis.figure_partDiagram`,
  `SkeinStructure.GraphBasis.support_partDiagram_subset`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {D : Diagram A B} {K : Set (ℝ × ℝ × ℝ)}

/-- A base of a kept ribbon is free among the kept pieces when it is free. -/
theorem isFree_restrict_iff (hK : D.Separates K)
    (b : Fin (Fintype.card {r // r ∉ D.ribbonsOutside K}) × Bool) :
    (RibbonGraphB.restrict hK.mem_couponsOutside).IsFree b ↔
      D.graph.IsFree (D.graph.keptBase (D.ribbonsOutside K) b) := by
  refine ⟨fun hb => ⟨hb.1, fun c top hm => ?_⟩,
    fun hb => ⟨hb.1, fun c top hm => hb.2 _ top ((mem_restrictLegs hK.mem_couponsOutside).1 hm)⟩⟩
  have hc : c ∉ D.couponsOutside K := notMem_couponsOutside.2
    ((hK.leg_iff hm).1 (notMem_ribbonsOutside.1 (D.graph.keptRibbon (D.ribbonsOutside K) b.1).2))
  refine hb.2 ((D.graph.keptCoupon (D.couponsOutside K)).symm ⟨c, hc⟩) top
    ((mem_restrictLegs hK.mem_couponsOutside).2 ?_)
  show _ ∈ D.graph.legs ((D.graph.keptCoupon (D.couponsOutside K)) _).1 top
  rw [Equiv.apply_symm_apply]
  exact hm

/-- The points of `A'` and `B'` are the points of `A` and `B` at which ribbons in `K` end. -/
def IsEndsIn (D : Diagram A B) (K : Set (ℝ × ℝ × ℝ)) (A' B' : Boundary C) : Prop :=
  (∀ top, ∀ a ∈ (if top then B' else A').pts, ∃ b : Fin D.graph.ribbons × Bool,
    D.graph.IsFree b ∧ D.strand b.1 0 ∈ K ∧ D.strand b.1 (level b.2) = (a.1.1, a.1.2, level top)) ∧
  ∀ b, D.graph.IsFree b → D.strand b.1 0 ∈ K → ∀ top, ∀ a ∈ (if top then B else A).pts,
    D.strand b.1 (level b.2) = (a.1.1, a.1.2, level top) → a ∈ (if top then B' else A').pts

/-- **The diagram of the pieces in `K`**, between the points at which they end. -/
def partDiagram (D : Diagram A B) (hK : D.Separates K) (hends : IsEndsIn D K A' B') :
    Diagram A' B' where
  graph := RibbonGraphB.restrict hK.mem_couponsOutside
  colouring := D.colouring.restrict hK.mem_couponsOutside
  strand i := D.strand (D.graph.keptRibbon (D.ribbonsOutside K) i)
  framing i := D.framing (D.graph.keptRibbon (D.ribbonsOutside K) i)
  plaque c := D.plaque (D.graph.keptCoupon (D.couponsOutside K) c)
  boundary_covered top a ha := by
    obtain ⟨b, hb, hbK, h⟩ := hends.1 top a ha
    refine ⟨((D.graph.keptRibbon (D.ribbonsOutside K)).symm
      ⟨b.1, notMem_ribbonsOutside.2 hbK⟩, b.2), (isFree_restrict_iff hK _).2 ?_, ?_⟩
    · simpa [keptBase] using hb
    · simpa using h
  plaque_upward _ := D.plaque_upward _
  strand_contDiff _ := D.strand_contDiff _
  framing_contDiff _ := D.framing_contDiff _
  plaque_contDiff _ := D.plaque_contDiff _
  framing_independent _ := D.framing_independent _
  plaque_immersion _ := D.plaque_immersion _
  annular_periodic _ := D.annular_periodic _
  strand_injective i j s s' hs hs' h :=
    (D.strand_injective _ _ s s' hs hs' h).imp
      (fun e => (D.graph.keptRibbon (D.ribbonsOutside K)).injective (Subtype.ext e)) id
  plaque_injective c c' q q' hq hq' h :=
    (D.plaque_injective _ _ q q' hq hq' h).imp
      (fun e => (D.graph.keptCoupon (D.couponsOutside K)).injective (Subtype.ext e)) id
  strand_plaque i c s q hs hq h := by
    obtain ⟨e, top, hl, h'⟩ := D.strand_plaque _ _ s q hs hq h
    exact ⟨e, top, (mem_restrictLegs hK.mem_couponsOutside).2 hl, h'⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached (D.graph.keptCoupon (D.couponsOutside K) c) top
    refine ⟨xs, h1, h2, ?_⟩
    rw [← map_restrictLegs hK.mem_couponsOutside c top, List.forall₂_map_left_iff] at h3
    exact h3
  strand_mem_openCube i s hs h :=
    D.strand_mem_openCube _ s hs fun e he => h e ((isFree_restrict_iff hK (i, e)).2 he)
  plaque_mem_openCube _ := D.plaque_mem_openCube _
  free_end b hb := by
    have hb' := (isFree_restrict_iff hK b).1 hb
    obtain ⟨top, a, ha, hcol, hup, hv⟩ := D.free_end _ hb'
    exact ⟨top, a, hends.2 _ hb' (notMem_ribbonsOutside.1
      (D.graph.keptRibbon (D.ribbonsOutside K) b.1).2) top a ha hv.1, hcol, hup, hv⟩

/-- The points of the part lie in the diagram and in the set. -/
theorem support_partDiagram_subset (hK : D.Separates K) (hends : IsEndsIn D K A' B') :
    (partDiagram D hK hends).support ⊆ D.support ∩ K := by
  rintro p (hp | hp) <;> obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
  · exact ⟨Or.inl (mem_iUnion.2 ⟨_, s, hs, rfl⟩),
      (hK.1 _ s hs).2 (notMem_ribbonsOutside.1 (D.graph.keptRibbon (D.ribbonsOutside K) i).2)⟩
  · exact ⟨Or.inr (mem_iUnion.2 ⟨_, s, hs, rfl⟩),
      (hK.2 _ s hs).2 (notMem_couponsOutside.1 (D.graph.keptCoupon (D.couponsOutside K) i).2)⟩

/-- **The figure of the part.** -/
theorem figure_partDiagram (hK : D.Separates K) (hends : IsEndsIn D K A' B') :
    (partDiagram D hK hends).figure =
      ({z ∈ D.figure.1 | z.1 ∈ K}, {w ∈ D.figure.2 | ∀ q, w.1 q ∈ K}) := by
  have hcoupon : ∀ i, Arrow.mk ((partDiagram D hK hends).colouring.coupon i) =
      Arrow.mk (D.colouring.coupon (D.graph.keptCoupon (D.couponsOutside K) i)) := fun i =>
    arrowMk_eqToHom_comp _ _ _
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨_, s, hs, a, ha, b, hb, c, rfl⟩,
      (hK.1 _ s hs).2 (notMem_ribbonsOutside.1 (D.graph.keptRibbon (D.ribbonsOutside K) i).2)⟩
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hzK⟩
    obtain ⟨i, hi⟩ := (D.graph.keptRibbon (D.ribbonsOutside K)).surjective
      ⟨r, notMem_ribbonsOutside.2 ((hK.1 r s hs).1 hzK)⟩
    obtain rfl : r = (D.graph.keptRibbon (D.ribbonsOutside K) i).1 :=
      (congrArg Subtype.val hi).symm
    exact ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨_, Prod.ext rfl (hcoupon i).symm⟩, fun q => (hK.2 _ _ q.2).2
      (notMem_couponsOutside.1 (D.graph.keptCoupon (D.couponsOutside K) i).2)⟩
  · rintro ⟨⟨c, rfl⟩, hwK⟩
    obtain ⟨i, hi⟩ := (D.graph.keptCoupon (D.couponsOutside K)).surjective
      ⟨c, notMem_couponsOutside.2
        (hwK ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)⟩
    obtain rfl : c = (D.graph.keptCoupon (D.couponsOutside K) i).1 :=
      (congrArg Subtype.val hi).symm
    exact ⟨i, Prod.ext rfl (hcoupon i)⟩

end SkeinStructure.GraphBasis

end
