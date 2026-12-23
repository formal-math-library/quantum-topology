/-
The components of a handle and the feet of the handle of a slab.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Standardise
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabPiece

/-!
# Components of a handle of index one

An open and closed part of the incoming surface which contains both feet or neither cuts off an
open and closed part of the handle; both feet lie in the component of the belt circle; an upper
circle of a function lies in the component of its point.

## Main results

* `BordismPresentation.Surgery.IsBeltAt.exists_isClopen_inEnd_mem_iff`,
  `BordismPresentation.Surgery.IsBeltAt.mem_of_mem_connectedComponent`.
* `BordismPresentation.Surgery.IsBeltAt.inEnd_foot_mem_connectedComponent`.
* `BordismPresentation.Surgery.IsUpperCircle.exists_mem_connectedComponent`.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Filter Metric CategoryTheory BordismB
open BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {γ : C(Circle, M.carrier)}

namespace IsBeltAt

/-- An open and closed set of the incoming surface with both feet or neither cuts off an open and
closed set of the handle. -/
theorem exists_isClopen_inEnd_mem_iff (hW : IsBeltAt W d γ) {S : Set L.carrier} (hS : IsClopen S)
    (hfeet : d false 0 ∈ S ↔ d true 0 ∈ S) :
    ∃ K : Set W.carrier, IsClopen K ∧ ∀ y, W.inEnd y ∈ K ↔ y ∈ S := by
  suffices key : ∀ {S : Set L.carrier}, IsClopen S → d false 0 ∈ S → d true 0 ∈ S →
      ∃ K : Set W.carrier, IsClopen K ∧ ∀ y, W.inEnd y ∈ K ↔ y ∈ S by
    by_cases hf : d false 0 ∈ S
    · exact key hS hf (hfeet.1 hf)
    · obtain ⟨K, hK, hKS⟩ := key hS.compl hf fun h => hf (hfeet.2 h)
      exact ⟨Kᶜ, hK.compl, fun y => (not_congr (hKS y)).trans not_not⟩
  clear hfeet hS S
  intro S hS hf hft
  obtain ⟨hd, c, h, hc, hh, -, hu, h0, h1, hm, -⟩ := hW
  have hdisc : ∀ i z, d i z ∈ S := fun i z => by
    have hsub := (isPreconnected_range (hd.isLocalDiffeomorph i).contMDiff.continuous)
      |>.subset_isClopen hS ⟨d i 0, mem_range_self 0,
        by cases i; exacts [hf, hft]⟩
    exact hsub (mem_range_self z)
  -- the part of the cylinder over the complement is clopen
  set K' := c '' (Sᶜ ×ˢ (univ : Set I))
  set K := c '' (S ×ˢ (univ : Set I)) ∪ range h
  have hdisj : Disjoint K' K := by
    rw [disjoint_left]
    rintro _ ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩ (⟨⟨z', t'⟩, ⟨hz', -⟩, e⟩ | ⟨⟨s, v⟩, e⟩)
    · exact hz ((congrArg Prod.fst (hc.injective e)) ▸ hz')
    · rcases hm (s, v) ⟨(z, t), e.symm⟩ with hs | hs <;> simp only at hs <;> subst hs
      · rw [h0] at e
        exact hz (congrArg Prod.fst (hc.injective e) ▸ hdisc false v)
      · rw [h1] at e
        exact hz (congrArg Prod.fst (hc.injective e) ▸ hdisc true v)
  have hclosed : IsClosed K :=
    (((hS.isClosed.prod isClosed_univ).isCompact.image hc.continuous).union
      (isCompact_range hh)).isClosed
  have hclosed' : IsClosed K' :=
    ((hS.compl.isClosed.prod isClosed_univ).isCompact.image hc.continuous).isClosed
  have heq : K = K'ᶜ := by
    refine Subset.antisymm (fun w hw hw' => disjoint_left.1 hdisj hw' hw) fun w hw => ?_
    rcases (hu ▸ mem_univ w : w ∈ range c ∪ range h) with ⟨⟨z, t⟩, rfl⟩ | hr
    · by_cases hz : z ∈ S
      · exact Or.inl ⟨(z, t), ⟨hz, mem_univ t⟩, rfl⟩
      · exact absurd ⟨(z, t), ⟨hz, mem_univ t⟩, rfl⟩ hw
    · exact Or.inr hr
  have hclopen : IsClopen K := ⟨hclosed, heq ▸ hclosed'.isOpen_compl⟩
  refine ⟨K, hclopen, fun y => ⟨fun hyK => ?_,
    fun hy => Or.inl ⟨(y, 0), ⟨hy, mem_univ _⟩, hc.apply_zero y⟩⟩⟩
  by_contra hy
  exact disjoint_left.1 hdisj ⟨(y, 0), ⟨hy, mem_univ _⟩, hc.apply_zero y⟩ hyK

/-- An open and closed set of the incoming surface with both feet or neither does not meet two
sides of one component of the handle. -/
theorem mem_of_mem_connectedComponent (hW : IsBeltAt W d γ) {S : Set L.carrier}
    (hS : IsClopen S) (hfeet : d false 0 ∈ S ↔ d true 0 ∈ S) {x y : L.carrier}
    (hxy : W.inEnd y ∈ connectedComponent (W.inEnd x)) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨K, hK, hKS⟩ := exists_isClopen_inEnd_mem_iff hW hS hfeet
  exact (hKS y).1 (hK.connectedComponent_subset ((hKS x).2 hx) hxy)

/-- Both feet lie in the component of the belt. -/
theorem inEnd_foot_mem_connectedComponent (hW : IsBeltAt W d γ) (i : Bool) (u : Circle) :
    W.inEnd (d i 0) ∈ connectedComponent (W.outEnd (γ u)) := by
  obtain ⟨-, c, h, hc, hh, -, -, h0, h1, -, hγ⟩ := hW
  have hz : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨s, hs⟩ : ∃ s : I, h (s, ⟨0, hz⟩) = c (d i 0, 1) := by
    cases i
    · exact ⟨0, h0 ⟨0, hz⟩⟩
    · exact ⟨1, h1 ⟨0, hz⟩⟩
  have hdisc : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  have hbox : c (d i 0, 1) ∈ connectedComponent (W.outEnd (γ u)) :=
    (isPreconnected_range hh).subset_connectedComponent ⟨_, (hγ u).symm⟩ ⟨_, hs⟩
  rw [← connectedComponent_eq_iff_mem] at hbox ⊢
  rw [← hbox, ← hc.apply_zero]
  exact connectedComponent_eq_iff_mem.2 ((isPreconnected_range (hc.continuous.comp
    (continuous_const.prodMk continuous_id) : Continuous fun t : I => c (d i 0, t)))
      |>.subset_connectedComponent ⟨1, rfl⟩ ⟨0, rfl⟩)

end IsBeltAt

section Upper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {f : X → ℝ} {p : X}

/-- An upper circle meets the component of its point. -/
theorem IsUpperCircle.exists_mem_connectedComponent {τ : C(Circle, X)}
    (h : IsUpperCircle J f p τ) : ∃ u, τ u ∈ connectedComponent p := by
  obtain ⟨δ, hδ, hev⟩ := h
  obtain ⟨R, hR, hball⟩ := eventually_nhds_iff_ball.1 hδ.eventually_continuousAt
  obtain ⟨r, ⟨a, ha, a', τ', ha', hτ', hs⟩, hr⟩ :=
    (hev.and (Ioo_mem_nhdsGT hR)).exists
  have hseg : a 1 ∈ connectedComponent p := by
    have hn : ∀ t : I, (t : ℝ) • r • (discBoundary 1 : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 R :=
      fun t => by
        rw [mem_ball_zero_iff, norm_smul, norm_smul, norm_discBoundary, mul_one,
          Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg hr.1.le]
        exact (mul_le_of_le_one_left hr.1.le t.2.2).trans_lt hr.2
    refine (isPreconnected_range (f := fun t : I =>
      δ ((t : ℝ) • r • (discBoundary 1 : EuclideanSpace ℝ (Fin 2))))
      (continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := δ) (hball _ (hn t))
        (by fun_prop))).subset_connectedComponent ⟨0, ?_⟩ ⟨1, ?_⟩
    · simp [hδ.apply_zero]
    · simp [ha]
  obtain ⟨u, hu⟩ : ∃ u, τ u ∈ connectedComponent (a 1) := by
    have key : ∀ {w : Circle} (G : C(I × Circle, X)), G (0, 1) = a 1 → G (1, 1) = τ w →
        τ w ∈ connectedComponent (a 1) := fun {w} G e₀ e₁ =>
      (isPreconnected_range (f := fun t : I => G (t, 1)) (G.continuous.comp (by fun_prop)))
        |>.subset_connectedComponent ⟨0, e₀⟩ ⟨1, e₁⟩
    rcases hs with ⟨⟨G⟩⟩ | ⟨⟨G⟩⟩
    · exact ⟨1, key ⟨fun q => (G q : X), continuous_subtype_val.comp G.continuous⟩
        ((congrArg Subtype.val (G.apply_zero 1)).trans (ha' 1))
        ((congrArg Subtype.val (G.apply_one 1)).trans (hτ' 1))⟩
    · exact ⟨1⁻¹, key ⟨fun q => (G q : X), continuous_subtype_val.comp G.continuous⟩
        ((congrArg Subtype.val (G.apply_zero 1)).trans (ha' 1))
        ((congrArg Subtype.val (G.apply_one 1)).trans (hτ' 1⁻¹))⟩
  exact ⟨u, connectedComponent_eq hseg ▸ hu⟩

end Upper

end BordismPresentation.Surgery
