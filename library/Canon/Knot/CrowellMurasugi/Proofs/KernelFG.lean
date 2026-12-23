/-
The kernel of the total linking number of an alternating link with monic Alexander polynomial.
-/
import Canon.Bridge.Proofs.Knot.WirtingerLabels
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.CircleTree
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.StateKernel

/-!
# The total linking number of an alternating link with monic Alexander polynomial

For a link with a connected alternating code and a monic `det (V - t Vᵀ)` the sum of the linking
numbers with all components is a homomorphism of the group of the link with finitely generated
kernel (`Knot.CrowellMurasugi.exists_fg_ker_linking_of_isMonic`): the Seifert circles form a tree,
and the Wirtinger labels of the edges satisfy the hypotheses of
`Knot.CrowellMurasugi.fg_ker_of_isAcyclic`.
-/

open Diagram
open scoped Manifold LaurentPolynomial

noncomputable section

namespace Knot.CrowellMurasugi

variable {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PD} {o : D.Orientation}
  {V : Matrix (Fin r) (Fin r) ℤ}

/-- The total linking number is the product of the linking numbers with the components. -/
private theorem prod_componentLinkingHom_apply (u : L.complement)
    (g : FundamentalGroup L.complement u) :
    (∏ i, L.componentLinkingHom i u : FundamentalGroup L.complement u →* Multiplicative ℤ) g =
      ∏ i, L.componentLinkingHom i u g :=
  MonoidHom.finsetProd_apply _ _ _

/-- **The kernel of the total linking number is finitely generated.**  For a link with a connected
alternating code and a monic `det (V - t Vᵀ)` this holds at some base point. -/
theorem exists_fg_ker_linking_of_isMonic (hn : 0 < n) (hD : D.IsDiagramOf o L)
    (halt : D.IsAlternating) (hconn : D.IsConnected) (hV : IsSeifertMatrix L V)
    (hmon : LaurentPolynomial.IsMonic V.seifertAlexander) :
    ∃ u : L.complement,
      (∏ i, L.componentLinkingHom i u :
          FundamentalGroup L.complement u →* Multiplicative ℤ).ker.FG := by
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
  · obtain ⟨u, h, hgen, hh⟩ := exists_closure_singleton_eq_top_of_isConnected hD hconn h0
    refine ⟨u, ?_⟩
    convert Subgroup.FG.bot
    refine eq_bot_iff.2 fun g hg => ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.1 (hgen ▸ Subgroup.mem_top g)
    rw [MonoidHom.mem_ker, map_zpow, prod_componentLinkingHom_apply, hh, ← ofAdd_zsmul] at hg
    obtain rfl : k = 0 := by simpa using hg
    exact Subgroup.mem_bot.2 (zpow_zero h)
  · obtain ⟨u, g, hup, hlow, hgen, hφ⟩ := exists_wirtingerLabels_of_isConnected hD hconn hpos
    refine ⟨u, fg_ker_of_isAcyclic (o := upperNorth o) (upper_succPerm_iff o halt)
      (isFlat_succPerm o D.isPlanar) (eqvGen_succPerm o hconn hpos) ?_ g hup (fun x => ?_) hgen _
      fun v => (prod_componentLinkingHom_apply u (g v)).trans (hφ v)⟩
    · have htree := isTree_circleAdj_of_isMonic hn hV hmon hD halt hconn hpos
      convert htree.isAcyclic using 1
      ext a b
      simp only [circleGraph, SimpleGraph.fromRel_adj, OutTree.CircleAdj]
      constructor
      · rintro ⟨hne, ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩⟩
        · exact ⟨hne, Or.inl ⟨x, false, h1, h2⟩⟩
        · exact ⟨hne, Or.inr ⟨x, false, h1, h2⟩⟩
      · rintro ⟨hne, ⟨x, c, h1, h2⟩ | ⟨x, c, h1, h2⟩⟩ <;> cases c
        · exact ⟨hne, Or.inl ⟨x, h1, h2⟩⟩
        · exact ⟨hne, Or.inr ⟨x, h2, h1⟩⟩
        · exact ⟨hne, Or.inr ⟨x, h1, h2⟩⟩
        · exact ⟨hne, Or.inl ⟨x, h2, h1⟩⟩
    · -- the relation of Wirtinger balances the labels
      have h1 := hup x
      have h2 := hlow x
      cases hox : upperNorth o x
      · simp only [crossingSign, hox, Bool.not_false, Bool.false_eq_true, if_false, zpow_one,
          zpow_neg] at h1 h2
        rw [h1, h2, inv_mul_cancel_right]
      · simp only [crossingSign, hox, Bool.not_true, if_true, zpow_one, zpow_neg, inv_inv]
          at h1 h2
        rw [h1, h2]
        group

end Knot.CrowellMurasugi
