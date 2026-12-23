/-
The relative intersection number in another trivialisation.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Deform
import Canon.Lemmas.EmbeddedContact.Twisting.Push

/-!
# The change of the trivialisation in the relative intersection number

By homotopies the ends of both surfaces become standard.  There the change can be counted.

## Main results

* `EmbeddedContact.HasRelativeIntersection.change_frame`: the formula.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M} {q q' : ℤ}

/-- **The change of the trivialisation in the relative intersection number**: for two ends at one
orbit and of one sign the number changes by the turns of the second frame with respect to the first
one, counted with the multiplicities of both ends. -/
theorem HasRelativeIntersection.change_frame [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (h : HasRelativeIntersection α ψ u v q)
    (h' : HasRelativeIntersection α ψ' u v q') {σ : u.Domain → ℤˣ} {C : u.Domain → Set M}
    {m : u.Domain → ℕ} {τ : v.Domain → ℤˣ} {D : v.Domain → Set M} {n : v.Domain → ℕ}
    {w : Set M → ℤ} (hu : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (m p))
    (hv : ∀ r ∈ v.punctures, v.IsEnd α r (τ r) (D r) (n r))
    (hw : ∀ p ∈ u.punctures, HasFrameTurns α ψ ψ' (C p) (w (C p))) :
    q' = q + ∑ r ∈ u.punctures ×ˢ v.punctures with σ r.1 = τ r.2 ∧ C r.1 = D r.2,
      (σ r.1 : ℤ) * (m r.1 * n r.2 * w (C r.1)) := by
  obtain ⟨hu', hv', -⟩ := id h
  obtain ⟨-, hv'', -⟩ := id h'
  obtain ⟨U, hU, hU0, hU1⟩ := hu'.exists_homotopy_standard hα
  obtain ⟨V, hV, hV0, hV1⟩ := hv'.exists_homotopy_standard hα
  have h1 := (((h.of_homotopy hα hU hU0 fun p hp σ C m he => (hU1 p hp σ C m he).2).symm hα
    ).of_homotopy hα hV hV0 fun p hp σ C m he => (hV1 p hp σ C m he).2).symm hα
  have h1' := (((h'.of_homotopy hα hU hU0 fun p hp σ C m he => (hU1 p hp σ C m he).2).symm hα
    ).of_homotopy hα hV hV0 fun p hp σ C m he => (hV1 p hp σ C m he).2).symm hα
  have hW : ∀ r ∈ v.punctures, ∃ W, HasFrameTurns α ψ ψ' (D r) W := fun r hr => by
    obtain ⟨τ₁, D₁, n₁, h2, h3, h4⟩ := hv'.2.2.2.2 r hr
    obtain ⟨τ₂, D₂, n₂, h5, h6, h7⟩ := hv''.2.2.2.2 r hr
    obtain rfl := (h2.unique (hv r hr)).2.1
    obtain rfl := (h5.unique h2).2.1
    obtain ⟨-, γ, T, -, hγ, hC, -⟩ := h2
    exact exists_hasFrameTurns hα ⟨γ, T, hγ, hC⟩ h3 h6 (fun y hy => (h4 y hy).continuousWithinAt)
      fun y hy => (h7 y hy).continuousWithinAt
  choose! W hW using hW
  have key : q' = q + ∑ r ∈ v.punctures, (τ r : ℤ) * (n r * W r) *
      (∑ p ∈ u.punctures with σ p = τ r ∧ C p = D r, m p : ℕ) :=
    h1.change_frame_of_isStandardEnd hα h1' (fun p hp => (hU1 p hp _ _ _ (hu p hp)).1)
      (fun r hr => (hV1 r hr _ _ _ (hv r hr)).1) hW
  rw [key, Finset.sum_filter, Finset.sum_product_right]
  refine congrArg (q + ·) (Finset.sum_congr rfl fun r hr => ?_)
  rw [← Finset.sum_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp, hσ, hC⟩ := Finset.mem_filter.1 hp
  have h2 : w (C p) = W r := (hw p hp).unique hα (hC.symm ▸ hW r hr)
  dsimp only at hσ ⊢
  rw [h2, hσ]
  ring

end EmbeddedContact
