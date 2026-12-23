import Canon.Bridge.Proofs.BarNatan.SaddlePieces
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Pieces
import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Sides

/-!
# Connected sets without crossings lie on one place

A preconnected set of points of a drawn link without double points lies on one edge or free
circle, and that place is unique.

## Main results

* `Canon.LinkDiagram.Drawing.exists_liesOn_of_isPreconnected`;
* `Canon.LinkDiagram.Drawing.samePlace_of_liesOn`.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- A parameter of an edge is inside the edge at the slot by which it leaves. -/
theorem exists_isEdge_of_liesOn {c : Fin D.numCrossings} {b : Bool}
    {p : Fin L.numComponents × ℝ} (hp : V.LiesOn (.inl (c, D.outSlot c b)) p) :
    ∃ z' s t, V.IsEdge (c, b) z' p.1 s t ∧ p.2 ∈ Ioo s t := by
  obtain ⟨hp₁, δ, hδ, ⟨k, hk⟩, hclear⟩ := V.liesOn_outSlot.1 hp
  obtain ⟨z', t, hE⟩ := V.exists_isEdge (c, b)
  have hlt : (V.strand (c, b)).2 + δ < t := by
    refine lt_of_not_ge fun hge => ?_
    refine hclear (t - (V.strand (c, b)).2) ⟨sub_pos.2 hE.lt, by linarith⟩ ?_
    rw [hp₁, show (V.strand (c, b)).2 + (t - (V.strand (c, b)).2) = t by ring]
    exact V.isDoublePoint_of_curve_eq hE.finish
  refine ⟨z', (V.strand (c, b)).2 + k, t + k, ⟨by linarith [hE.lt], by linarith [hE.le], ?_, ?_,
    fun u hu hd => ?_, hE.edge_eq⟩, by rw [hk]; constructor <;> linarith⟩
  · rw [L.curve_add_int, hp₁]
  · rw [L.curve_add_int, hp₁]
    exact hE.finish
  · refine hE.clear (u - k) ⟨by linarith [hu.1], by linarith [hu.2]⟩ ?_
    rw [hp₁] at hd
    exact (L.isDoublePoint_iff_of_eq_add_int _ _ k).1 (by rwa [sub_add_cancel])

/-- A slot is the slot by which some branch leaves, or the far end of such an edge. -/
theorem exists_outSlot_samePlace (y : Fin D.numCrossings × Fin 4) :
    ∃ c b, D.SamePlace (.inl y) (.inl (c, D.outSlot c b)) := by
  by_cases h : D.isOutgoing y = true
  · obtain ⟨c, s⟩ := y
    exact ⟨c, _, .inl (congrArg Sum.inl (eq_outSlot_of_isOutgoing h))⟩
  · have h' : D.isOutgoing (D.edge y) = true := by
      rw [D.isOutgoing_edge, Bool.eq_false_of_not_eq_true h]
      rfl
    refine ⟨(D.edge y).1, isUpper (D.edge y), .inr ⟨D.edge y, ?_, congrArg Sum.inl
        (D.edge_edge y).symm⟩⟩
    exact congrArg Sum.inl (eq_outSlot_of_isOutgoing h').symm

/-- A parameter that is no double point lies on one place only. -/
theorem samePlace_of_liesOn {r r' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    {p : Fin L.numComponents × ℝ} (h : V.LiesOn r p) (h' : V.LiesOn r' p) :
    D.SamePlace r r' := by
  rcases r with y | k <;> rcases r' with y' | k'
  · obtain ⟨c, b, hy⟩ := exists_outSlot_samePlace (D := D) y
    obtain ⟨c', b', hy'⟩ := exists_outSlot_samePlace (D := D) y'
    obtain ⟨z, s, t, hE, hu⟩ := V.exists_isEdge_of_liesOn (V.liesOn_samePlace hy h)
    obtain ⟨z', s', t', hE', hu'⟩ := V.exists_isEdge_of_liesOn (V.liesOn_samePlace hy' h')
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (hE.strand_eq hE' hu hu' rfl).1
    subst e₁ e₂
    exact hy.trans hy'.symm
  · exact absurd (h'.symm.trans h.1) ((V.freeCircle k').2 _ ∘ Eq.symm)
  · exact absurd (h.symm.trans h'.1) ((V.freeCircle k).2 _ ∘ Eq.symm)
  · exact .inl (congrArg Sum.inr (V.freeCircle.injective (Subtype.ext (h.symm.trans h'))))

/-- A preconnected set without double points lies on one edge or free circle. -/
theorem exists_liesOn_of_isPreconnected {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPreconnected S) (hne : S.Nonempty) (hsub : S ⊆ L.image)
    (hnd : ∀ i u, L.curve i u ∈ S → ¬ L.IsDoublePoint (i, u)) :
    ∃ r, ∀ i u, L.curve i u ∈ S → V.LiesOn r (i, u) := by
  classical
  choose z' t hE using V.exists_isEdge
  let C : (Fin D.numCrossings × Bool) ⊕ Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (fun z => L.curve (V.strand z).1 '' Icc (V.strand z).2 (t z))
      fun k => range (L.curve (V.freeCircle k).1)
  let place : (Fin D.numCrossings × Bool) ⊕ Fin D.numFreeCircles →
      (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles :=
    Sum.elim (fun z => .inl (z.1, D.outSlot z.1 z.2)) .inr
  have hclosed : ∀ j, IsClosed (C j) := by
    rintro (z | k)
    · exact (isCompact_Icc.image (L.smooth _).continuous).isClosed
    · simp only [C, Sum.elim_inr]
      rw [← (L.periodic _).image_Icc one_pos 0]
      exact (isCompact_Icc.image (L.smooth _).continuous).isClosed
  have hon : ∀ j i u, L.curve i u ∈ C j → ¬ L.IsDoublePoint (i, u) → V.LiesOn (place j) (i, u) := by
    rintro (z | k) i u hu hd
    · obtain ⟨v, hv, he⟩ := hu
      obtain ⟨rfl, m, rfl⟩ := L.eq_imp _ _ _ _ he
      have hv' : v ∈ Ioo (V.strand z).2 (t z) := by
        refine ⟨hv.1.lt_of_ne fun e => hd ?_, hv.2.lt_of_ne fun e => hd ?_⟩
        · exact (L.isDoublePoint_iff_of_eq_add_int _ _ m).2
            (V.isDoublePoint_of_curve_eq (z := z) (by rw [← e]))
        · exact (L.isDoublePoint_iff_of_eq_add_int _ _ m).2
            (V.isDoublePoint_of_curve_eq (z := z' z) (by rw [e, (hE z).finish]))
      have hk : V.IsEdge z (z' z) (V.strand z).1 ((V.strand z).2 + m) (t z + m) :=
        ⟨by linarith [(hE z).lt], by linarith [(hE z).le], by rw [L.curve_add_int],
          by rw [L.curve_add_int]; exact (hE z).finish,
          fun w hw hwd => (hE z).clear (w - m) ⟨by linarith [hw.1], by linarith [hw.2]⟩
            ((L.isDoublePoint_iff_of_eq_add_int _ _ m).1 (by rwa [sub_add_cancel])), (hE z).edge_eq⟩
      exact hk.liesOn ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
    · obtain ⟨v, hv⟩ := hu
      exact (L.eq_imp _ _ _ _ hv).1.symm
  have hcover : ∀ i u, L.curve i u ∈ S → ∃ j, L.curve i u ∈ C j := by
    intro i u hu
    rcases V.exists_piece (hnd i u hu) with ⟨z, y, s, e, hZ, hu'⟩ | ⟨k, hk⟩
    · obtain ⟨e₁, e₂, m, hm, hm'⟩ := (hE z).exists_shift hZ
      refine ⟨.inl z, u - m, ⟨?_, ?_⟩, ?_⟩
      · linarith [hu'.1]
      · linarith [hu'.2]
      · subst e₁
        conv_rhs => rw [← sub_add_cancel u (m : ℝ), L.curve_add_int]
    · exact ⟨.inr k, hk ▸ mem_range_self u⟩
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨i₀, u₀, rfl⟩ := mem_iUnion.1 (hsub hy₀)
  obtain ⟨j₀, hj₀⟩ := hcover i₀ u₀ hy₀
  refine ⟨place j₀, fun i u hu => ?_⟩
  set B := ⋃ j ∈ {j | ¬ D.SamePlace (place j₀) (place j)}, C j
  have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun j _ => hclosed j
  set A := ⋃ j ∈ {j | D.SamePlace (place j₀) (place j)}, C j
  have hA : IsClosed A := (Set.toFinite _).isClosed_biUnion fun j _ => hclosed j
  have hAB : S ⊆ A ∪ B := by
    intro y hy
    obtain ⟨i', u', rfl⟩ := mem_iUnion.1 (hsub hy)
    obtain ⟨j, hj⟩ := hcover i' u' hy
    by_cases h : D.SamePlace (place j₀) (place j)
    · exact .inl (mem_iUnion₂.2 ⟨j, h, hj⟩)
    · exact .inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  obtain ⟨j, hj⟩ := hcover i u hu
  refine V.liesOn_samePlace (SamePlace.symm ?_) (hon j i u hj (hnd i u hu))
  by_contra hne'
  obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.1 hS A B hA hB hAB
    ⟨_, hy₀, mem_iUnion₂.2 ⟨j₀, .inl rfl, hj₀⟩⟩ ⟨_, hu, mem_iUnion₂.2 ⟨j, hne', hj⟩⟩
  obtain ⟨i', u', rfl⟩ := mem_iUnion.1 (hsub hy)
  obtain ⟨j₁, h₁, hj₁⟩ := mem_iUnion₂.1 hyA
  obtain ⟨j₂, h₂, hj₂⟩ := mem_iUnion₂.1 hyB
  exact h₂ (SamePlace.trans h₁ (V.samePlace_of_liesOn (hon j₁ i' u' hj₁ (hnd i' u' hy))
    (hon j₂ i' u' hj₂ (hnd i' u' hy))))

end Canon.LinkDiagram.Drawing

end
