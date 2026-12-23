/-
Networks nice in a disc with the same linking give the same vector.
-/
import Canon.DefectTQFT.Proofs.FRS.Cube.Squares
import Canon.DefectTQFT.Proofs.FRS.Half.Strips
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripShape
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Sliced
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Rim

/-!
# The disc move

Two networks which are nice in a disc, agree outside it and link the points of the circle alike
give the same vector: in a column chart they show planar networks with the same linking, hence
with one value, and drawings with one value give one vector.

## Main results

* `DefectTQFT.FRS.fillingVector_eq_of_columnPart`: networks in one column chart.
* `DefectTQFT.FRS.fillingVector_eq_of_disc`: networks in one disc.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter Function DGGPR Manifold
open RibbonGraphB (Boundary Diagram unitSquare openSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
  (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {X : WorldSheet k A} {D : Double X}

include hθ hd hs hμΔ in
/-- **Networks with upright column parts in one chart.** -/
theorem fillingVector_eq_of_columnPart {Γ : ColumnChart X} {N N' : Network X} {n : ℕ}
    {a : Fin n → ℝ} (h : IsColumnPart Γ N a) (hup : IsUprightIn Γ N) (h' : IsColumnPart Γ N' a)
    (hup' : IsUprightIn Γ N') (hagree : Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ)
    (hlink : ∀ i j,
      ((a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1) ↔
        (a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N'.trace ∩ unitSquare) (a i, 1)))
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M)
    (hM' : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  obtain ⟨cola, εa, colb, εb, ht, hb, ht', hb'⟩ := exists_isEdgeHeading h.isStripPart hagree
  refine fillingVector_eq_of_stripPart Z hθ hd h.isStripPart hup h'.isStripPart hup' ht hb ht' hb'
    hagree (fun T T' hT hT' => ?_) hM hM'
  have hedge : ∀ i, ∃ j, FrobeniusNetwork.edgePoints
      (placeBoundary h.strictMono.injective h.mem_Ioo cola εa) true j = (a i, 1) := fun i => by
    have hlen : (placeBoundary h.strictMono.injective h.mem_Ioo cola εa).colWord.length = n := by
      rw [colWord_placeBoundary _ _ _ _ h.strictMono, List.length_ofFn]
    obtain ⟨_, e⟩ := edgePoints_placeBoundary h.strictMono.injective h.mem_Ioo cola εa h.strictMono
      true (i.cast hlen.symm)
    exact ⟨_, e⟩
  refine FrobeniusNetwork.presentedVal_eq_of_same_linking hθ.1.2 hs hμΔ
    (hT.isPlanarNetwork h) (hT'.isPlanarNetwork h') _ _
    (by rw [colWord_placeBoundary _ _ _ _ h.isStripPart.strictMono_bottom, List.length_ofFn]) ?_ ?_
    ?_
  · intro x hx
    rw [hT.trace_eq] at hx ⊢
    obtain ⟨i, hi⟩ := h.linked x hx
    obtain ⟨j, hj⟩ := hedge i
    exact ⟨j, hj ▸ hi⟩
  · intro x hx
    rw [hT'.trace_eq] at hx ⊢
    obtain ⟨i, hi⟩ := h'.linked x hx
    obtain ⟨j, hj⟩ := hedge i
    exact ⟨j, hj ▸ hi⟩
  · intro i j
    obtain ⟨_, hi⟩ := edgePoints_placeBoundary h.strictMono.injective h.mem_Ioo cola εa
      h.strictMono true i
    obtain ⟨_, hj⟩ := edgePoints_placeBoundary h.strictMono.injective h.mem_Ioo cola εa
      h.strictMono true j
    rw [hT.trace_eq, hT'.trace_eq, hi, hj]
    exact hlink _ _

include hθ hd hs hμΔ in
/-- **The disc move.**  Networks nice in a disc of the interior that agree outside it and link
the points of its circle alike give the same vector. -/
theorem fillingVector_eq_of_disc (W : Net.Disc X.carrier)
    (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) {N N' : Network X} (h : IsDiscPart N W)
    (h' : IsDiscPart N' W) (hagree : Network.AgreeOn D.height N N' W.openPartᶜ)
    (hiff : ∀ p ∈ N.trace ∩ W.rim, ∀ p' ∈ N.trace ∩ W.rim,
      Net.Linked N.trace W p p' ↔ Net.Linked N'.trace W p p')
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M)
    (hM' : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  obtain ⟨Γ, n, a, hc, hc', hag, hlink⟩ := exists_columnChart hW h h' hagree hiff
  obtain ⟨N₁, hc₁, hup₁, hag₁, hv₁, hl₁⟩ := exists_upright Z (D := D) hc
  obtain ⟨N₁', hc₁', hup₁', hag₁', hv₁', hl₁'⟩ := exists_upright Z (D := D) hc'
  obtain ⟨M₁, hM₁⟩ := hv₁.carried_iff.1 ⟨M, hM⟩
  obtain ⟨M₁', hM₁'⟩ := hv₁'.carried_iff.1 ⟨M', hM'⟩
  rw [hv₁.vector_eq M M₁ hM hM₁, hv₁'.vector_eq M' M₁' hM' hM₁']
  exact fillingVector_eq_of_columnPart Z hθ hd hs hμΔ hc₁ hup₁ hc₁' hup₁'
    ((hag₁.symm.trans hag).trans hag₁') (fun i j => (hl₁ i j).trans ((hlink i j).trans
      (hl₁' i j).symm)) hM₁ hM₁'

end DefectTQFT.FRS

end
