import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# The colour of one arc in a drawing

A colour that one arc alone has is connected in a drawing, and a property of some coupon label of
a graph is that of some slice of a drawing of an isotopic graph.

## Main results

* `Canon.Skein.isPreconnected_colourSet_edge`
* `Canon.Skein.IsDrawing.exists_couponLabel`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open SlicedTangle RibbonPicture

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A colour that one arc alone has fills a connected set, and no point of another ribbon lies
on it. -/
theorem isPreconnected_colourSet_edge
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {δ : κ}
    (i : Fin T.numEdges) (hi : T.edgeColour i = δ)
    (huniq : ∀ e, T.strandColour e = δ → e = Sum.inr i) :
    IsPreconnected (colourSet (ofGraph T) {δ}) ∧
      ∀ p ∈ (ofGraph T).ribbons, ∀ p' ∈ (ofGraph T).ribbons,
        p.framed.proj = p'.framed.proj → p.colour = δ → p'.colour = δ := by
  have e : colourSet (ofGraph T) {δ} = T.curve (Sum.inr i) '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨e, t, ht, r, -, rfl⟩, hc⟩, rfl⟩
      obtain rfl := huniq e hc
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(T.band (Sum.inr i) t, ⟨T.curve (Sum.inr i) t, (1 : ℝ) • T.velocity (Sum.inr i) t⟩,
        T.strandColour (Sum.inr i)), ⟨⟨Sum.inr i, t, ht, 1, one_pos, rfl⟩, hi⟩, rfl⟩
  refine ⟨e ▸ isPreconnected_Icc.image _ ?_, ?_⟩
  · exact (FiberBundle.continuous_proj _ _).comp_continuousOn (T.smooth_edge i).continuousOn
  · rintro _ ⟨e₁, t₁, ht₁, r₁, -, rfl⟩ _ ⟨e₂, t₂, ht₂, r₂, -, rfl⟩ heq hc
    obtain rfl := huniq e₁ hc
    rcases e₂ with j | j
    · exact absurd heq.symm (T.loop_ne_edge j i t₂ t₁ ht₁)
    · obtain rfl : i = j :=
        congrArg Prod.fst (T.injOn_edge (x₁ := (i, t₁)) (x₂ := (j, t₂)) ht₁ ht₂ heq)
      exact hi

/-- A property of some label of a graph is that of some coupon slice of a drawing. -/
theorem IsDrawing.exists_couponLabel
    {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hiso : T.IsIsotopic T') {d : SlicedTangle κ Coupon [] []}
    (hd : IsDrawing (ofGraph T'.1) d) (p : CouponLabel κ Coupon → Prop) {j : Fin T.1.numCoupons}
    (h : p (T.1.label j)) :
    ∃ x ∈ d.slices, ∃ (s t : List (TangleEnd κ)) (box : Coupon s t),
      x.gen = .coupon box ∧ p ⟨s, t, box⟩ := by
  classical
  let f : CouponLabel κ Coupon → ℕ := fun a => if p a then 0 else 1
  have hzero : ∏ c, f (T'.1.label c) = 0 := by
    rw [← prod_coupons_isotopic f hiso]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_pos h)
  obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.1 hzero
  obtain ⟨S, hS, -, hprod⟩ := exists_coupons_of_isWordPicture f hd.2.1
  have hmem : ((fun q : Icc (0 : ℝ × ℝ) 1 => T'.1.coupon c q), T'.1.label c) ∈ S := by
    refine (hS _).2 ⟨⟨c, rfl⟩, ⟨0, by simp⟩, abs_le.1 (hd.1 _ (.inr ?_)).2.1⟩
    exact mem_iUnion₂.2 ⟨_, ⟨c, rfl⟩, mem_range_self _⟩
  have h0 : (d.slices.map (sliceFactor f)).prod = 0 :=
    hprod.symm.trans (Finset.prod_eq_zero hmem hc)
  obtain ⟨x, hx, hx0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨l, g, r⟩ := x
  cases g with
  | @coupon s t box =>
    refine ⟨_, hx, s, t, box, rfl, ?_⟩
    by_contra hp
    simp [sliceFactor, f, hp] at hx0
  | _ => simp [sliceFactor] at hx0

end Canon.Skein

end
