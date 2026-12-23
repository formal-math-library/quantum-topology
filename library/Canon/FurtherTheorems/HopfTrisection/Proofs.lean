/-
Invariance of the trisection invariant of a Hopf triplet: proof.
-/
import Canon.Lemmas.FurtherTheorems.TrisectionInvariant.Proofs.Invariance
import Canon.FurtherTheorems.HopfTrisection.Statements

/-!
# The trisection invariant with a chosen cube root: proof

* `FurtherTheorems.HopfTrisection.exists_trisectionInvariant_proved`
-/

open HandleCalculus Trisection
open scoped Manifold ContDiff

namespace FurtherTheorems.HopfTrisection

universe u

/-- **Invariance of the trisection invariant** (Chaidez–Cotler–Cui), proved.

Route: a diagram has a marking by `HandleCalculus.exists_isCode`, and two markings give one bracket
(`HandleCalculus.contraction_eq_of_isIsotopic`).  The cited properties of the bracket are
`HandleCalculus.contraction_eq_of_isDiffeomorphic` and `HandleCalculus.contraction_eq_of_isIsotopic`
for isotopies and the moves of two and three points,
`HandleCalculus.contraction_eq_of_isHandleSlide` for handle slides, and
`HandleCalculus.contraction_eq_mul_of_isStabilisation` with
`HandleCalculus.contraction_eq_stabilising` for connected sums with the stabilising diagram; the
genus under moves is `HandleCalculus.DiagramMoves.genus_eq_of_isStabilisation` and its companions.
The existence and stable uniqueness of trisections of Gay and Kirby are
`HandleCalculus.exists_isTrisection_and_stably_unique_proved`, in terms of diagrams
`HandleCalculus.exists_balanced_diagram` and `HandleCalculus.eqvGen_of_isDiagramOf`.  The
characteristic of the field is not used: that the dimensions of the three algebras are not zero in
the field follows from the bracket of the stabilising diagram
(`FurtherTheorems.TrisectionInvariant.finrank_ne_zero_of_stabilising_bracket_ne_zero`). -/
theorem exists_trisectionInvariant_proved {k : Type u} [Field k] [CharZero k] (H : Hopf.Triplet k)
    (hA : Hopf.IsInvolutory k H.algA) (hB : Hopf.IsInvolutory k H.algB)
    (hC : Hopf.IsInvolutory k H.algC) (ξ : kˣ)
    (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket H.pairAB H.pairBC H.pairCA) :
    (∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 →
      ∃! z : k, IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z) ∧
    (∀ T T' : Diagram, IsDiffeomorphic T T' ∨ IsIsotopic T T' ∨ IsMove T T' →
      ∀ z z' : k, IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z →
        IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T' z' → z = z') ∧
    ∃ τ : Manifold.OrientedManifold.{0} (𝓡 4) → k,
      (∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
        ConnectedSpace X.carrier →
          (∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X ∧
            IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T (τ X)) ∧
          ∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 → IsDiagramOf T X →
            ∀ z : k, IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z → z = τ X) ∧
      ∀ X X' : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
        ConnectedSpace X.carrier →
        (∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier, X.orientation.Preserves X'.orientation ψ) →
          τ X = τ X' := by
  have hex : ∀ T : Diagram, ∃ z : k, IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z := by
    intro T
    obtain ⟨D, hD⟩ := HandleCalculus.exists_isCode T
    exact ⟨((ξ : k) ^ T.genus)⁻¹ * D.bracket H.pairAB H.pairBC H.pairCA,
      H.isTriplet, hξ, D, hD, rfl⟩
  have hmove : ∀ T T' : Diagram, IsDiffeomorphic T T' ∨ IsIsotopic T T' ∨ IsMove T T' →
      ∀ z z' : k, IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z →
        IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T' z' → z = z' :=
    fun T T' h z z' => TrisectionInvariant.invariantValueAt_eq_of_isMove hA hB hC h
  have hk : ∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 → ∀ i j, T.k i = T.k j := by
    intro T h₀ h₁ i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁]
  have key : ∀ X X' : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
      ConnectedSpace X.carrier → ∀ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier,
        X.orientation.Preserves X'.orientation ψ → ∀ T T' : Diagram, T.k 0 = T.k 1 →
          T.k 1 = T.k 2 → IsDiagramOf T X → T'.k 0 = T'.k 1 → T'.k 1 = T'.k 2 →
            IsDiagramOf T' X' → ∀ z z' : k,
              IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z →
                IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T' z' → z = z' :=
    fun X X' _ _ ψ hψ T T' h h' hT i i' hT' z z' =>
      TrisectionInvariant.invariantValueAt_eq_of_isDiagramOf hA hB hC ψ hψ hT hT' (hk T h h')
        (hk T' i i')
  refine ⟨fun T _ _ => ?_, hmove, ?_⟩
  · obtain ⟨z, hz⟩ := hex T
    exact ⟨z, hz, fun w hw =>
      hmove T T (Or.inr (Or.inl (DiagramMoves.isIsotopic_refl T))) w z hw hz⟩
  · classical
    have hdiag : ∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
        ConnectedSpace X.carrier → ∃ (z : k) (T : Diagram), T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧
          IsDiagramOf T X ∧ IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z := fun X _ _ => by
      obtain ⟨T, h₀, h₁, hT⟩ := exists_balanced_diagram X
      obtain ⟨z, hz⟩ := hex T
      exact ⟨z, T, h₀, h₁, hT, hz⟩
    choose v S h₀ h₁ hS hv using hdiag
    refine ⟨fun X => if h : CompactSpace X.carrier ∧ ConnectedSpace X.carrier then
      v X h.1 h.2 else 0, fun X hc hx => ?_, fun X X' hc hx ⟨ψ, hψ⟩ => ?_⟩
    · beta_reduce
      rw [dif_pos ⟨hc, hx⟩]
      exact ⟨⟨S X hc hx, h₀ X hc hx, h₁ X hc hx, hS X hc hx, hv X hc hx⟩, fun T h h' hT z hz =>
        key X X hc hx (Diffeomorph.refl _ _ _) X.orientation.preserves_diffeomorph_refl T _ h h' hT
          (h₀ X hc hx) (h₁ X hc hx) (hS X hc hx) z _ hz (hv X hc hx)⟩
    · have hc' : CompactSpace X'.carrier := ψ.toHomeomorph.compactSpace
      have hx' : ConnectedSpace X'.carrier := ψ.surjective.connectedSpace ψ.continuous
      beta_reduce
      rw [dif_pos ⟨hc, hx⟩, dif_pos ⟨hc', hx'⟩]
      exact key X X' hc hx ψ hψ _ _ (h₀ X hc hx) (h₁ X hc hx) (hS X hc hx) (h₀ X' hc' hx')
        (h₁ X' hc' hx') (hS X' hc' hx') _ _ (hv X hc hx) (hv X' hc' hx')

end FurtherTheorems.HopfTrisection
