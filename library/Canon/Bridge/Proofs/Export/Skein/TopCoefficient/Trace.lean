import Canon.Bridge.Proofs.Export.Skein.TopCoefficient.PlaceOrder
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.Trace

/-!
# The top coefficient of the trace of a normal link

When no boundary side of a normal diagram with positive signs has two ends, the trace has the
coefficient one at the sums of the colouring along the edges: each triangle gives the power of the
parameter counted by the orders of the ends on its sides by places and by heights, and the two
sides on an inner edge have opposite orders of places.

## Main results

* `Canon.IdealTriangulation.IsQuantumTrace.repr_edgeSum_eq_one_of_plus`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {T : IdealTriangulation S} {K : Type*} [CommRing K] {ω : Kˣ}

/-- The trace of a normal diagram with positive signs and colour `c` without two ends on one
boundary side has the coefficient one at the sums of `c` along the edges. -/
theorem IsQuantumTrace.repr_edgeSum_eq_one_of_plus
    {g : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[K] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
    (hhom : ∀ (P : MarkedSurface), P.IsIdealTriangle → ∀ (T' : IdealTriangulation P)
      (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[K]
        (T'.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ),
      (T'.HasCornerValues ω fun α =>
        unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α))) →
      ∀ γ : StatedTangle P.punctured, ∃ c : K,
        unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ γ)) =
          c • monomial ω T'.gluing.skewAdjacency (signSum (T'.endEdge γ.toTangle) γ.state))
    (hg : T.IsQuantumTrace ω g) {α : StatedTangle S.punctured} (hα : α.IsPlus)
    {c : Fin T.numFaces × Fin 3 → ℕ} (hc : T.IsNormalWithColour α.toTangle c)
    (hbd : ∀ l, T.gluing.IsBoundarySide l → TriangleGluing.sideCount c l ≤ 1) :
    (basis ω T.gluing.skewAdjacency).repr
      ((unop (g (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
        T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω)
      (T.gluing.edgeSum fun k => (c k : ℤ)) = 1 := by
  classical
  obtain ⟨G, Tp, π, gp, htri, hG, hcorner, hsum⟩ := hg
  obtain ⟨G₁, Tp₁, π₁, β₁, htri₁, hG₁, hn₁⟩ := hc.exists_isNormal
  obtain ⟨β, hn⟩ := hn₁.exists_isNormal_of_isCompatible htri₁ hG₁ htri hG
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates htri hG hc
  -- the power of the parameter in each piece
  let z : Fin G.numPieces → ℤ := fun k => endOrderSum ((Tp k).endEdge (β k))
    (fun p => ((β k).endPoint p).height) fun p => P.placeIndex ⟨k, p⟩
  have hz : ∀ k,
      unop (gp k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, fun _ => 1⟩)) =
        ((ω ^ z k : Kˣ) : K) • monomial ω (Tp k).gluing.skewAdjacency
          (signSum ((Tp k).endEdge (β k)) fun _ => 1) := fun k =>
    value_plus_eq_zpow_smul_monomial (htri k) (Tp k) ω (gp k) (hcorner k) (β k)
      (hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram k) (hn.numLoops_eq k) (hn.endEdge_ne k)
      (fun p => P.placeIndex ⟨k, p⟩) (fun _ _ he h => P.placeIndex_lt htri he h)
      (P.sum_sign_eq_form htri k)
  choose d hd using fun k (s : (β k).End → ℤˣ) =>
    hhom _ (htri k) (Tp k) (gp k) (hcorner k) ⟨β k, s⟩
  let d' : ∀ k, ((β k).End → ℤˣ) → K := fun k =>
    Function.update (d k) (fun _ => 1) ((ω ^ z k : Kˣ) : K)
  have hd' : ∀ k s,
      unop (gp k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s⟩)) =
        d' k s • monomial ω (Tp k).gluing.skewAdjacency (signSum ((Tp k).endEdge (β k)) s) :=
    fun k s => by
    rcases eq_or_ne s (fun _ => 1) with rfl | h
    · simpa [d'] using hz k
    · simpa [d', h] using hd k s
  have hm : ∀ k e, T.gluing.edgeSum (fun k => (c k : ℤ)) (π k e) =
      ((Finset.univ.filter fun p => (Tp k).endEdge (β k) p = e).card : ℤ) := fun k e => by
    rw [← hn.crossingCount_eq_card
      (fun k e => (Tp k).isBoundary_of_isIdealTriangle (htri k) e) hG k e]
    obtain ⟨h, hh⟩ := T.gluing.exists_side_eq (π k e)
    rw [← hh, TriangleGluing.edgeSum_side hc.isCornerData h, hc.crossingCount_side h]
    rfl
  obtain ⟨h₁, -⟩ := repr_eq_prod_and_le_of_sum (u := ω) π hG.2.1 (G.compatibleStates α β)
    (fun s k => unop (gp k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    (hsum α β hn.isPreimage) (fun s k => d' k (s k))
    (fun s k => signSum ((Tp k).endEdge (β k)) (s k)) (fun s _ k => hd' k (s k)) _
    (fun s _ _ k e => (signSum_le_card _ _ _).trans (hm k e).ge) (s₀ := fun k _ => 1)
    (by
      simp only [SurfaceGluing.compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ _ _ _ _ => rfl, fun _ _ q _ => (hα q).symm⟩)
    (fun k e => by rw [hm]; exact (signSum_eq_card_iff _ _).2 (fun _ => rfl) e)
    fun s _ _ h => funext fun k =>
      funext ((signSum_eq_card_iff _ _).1 fun e => (h k e).trans (hm k e))
  refine h₁.trans ?_
  have hzero : ∑ k, z k = 0 := P.sum_endOrderSum_eq_zero hn hc hbd
  simp only [d', Function.update_self]
  rw [← Units.coe_prod]
  have hprod : ∀ A : Finset (Fin G.numPieces), ∏ k ∈ A, ω ^ z k = ω ^ ∑ k ∈ A, z k := fun A => by
    induction A using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
  rw [hprod, hzero, zpow_zero, Units.val_one]

end Canon.IdealTriangulation

end
