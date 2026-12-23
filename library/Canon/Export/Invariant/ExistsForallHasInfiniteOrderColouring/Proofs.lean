import Canon.Export.Invariant.ExistsForallHasInfiniteOrderColouring.Statements
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.PseudoAnosov

/-!
# Pseudo-Anosov classes of the four-punctured sphere have infinite order: proof
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

/-- At large levels a pseudo-Anosov class of the sphere with four marked points has infinite order
at some colouring from a set with a colour that acts as the colour one does.

Route: no book is at hand; the classical argument. A pseudo-Anosov class is neither periodic nor
reducible (`Export.SphereFour.isPeriodic_of_other_isOfFinOrder`,
`Export.SphereFour.isReducible_of_image_circle`), so a power reads in a plane chart as a product of
the two twists that is not parabolic (`Export.SphereFour.exists_word_or_keeps`), and the twist
functional sends such a power to a matrix of infinite order at large levels
(`Canon.FourPuncturedSphere.exists_forall_hasInfiniteOrderColouring_of_word`, carried over by
`Export.SphereFour.exists_forall_not_isOfFinOrder_rep`). Departure: the twist functional is
constructed (`Canon.FourPuncturedSphere.exists_isTwistFunctional`), not supposed; the colouring is
constant at the given colour. -/
theorem exists_forall_infiniteOrder_colouring_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : Manifold.Orientation (𝓡 2) M) (hM : Surface.IsOfType M 0 0 0) (P : Finset M)
    (hP : P.card = 4) (φ : Surface.Mod o (P : Set M)) (hφ : Surface.Mod.IsPseudoAnosov φ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A ^ 4) r → ∀ S : Finset ℕ,
      ∀ c ∈ S, c ∈ QuantumRep.colours r →
        QuantumRep.peripheralValue (A : ℂ) c = QuantumRep.peripheralValue (A : ℂ) 1 →
          ∃ (d : M → ℕ) (h : ∀ f : Surface.diffeoGroup o (P : Set M),
              (QuotientGroup.mk f : Surface.Mod o (P : Set M)) = φ →
                ∀ p ∈ (P : Set M), d ((↑f : M ≃ₜ M) p) = d p),
            (∀ p ∈ P, d p ∈ S ∧ d p ∈ QuantumRep.colours r) ∧
              ¬ IsOfFinOrder (QuantumRep.rep o (P : Set M) A 0 d φ h) := by
  obtain ⟨r₀, hr₀⟩ :=
    SphereFour.exists_forall_not_isOfFinOrder_rep_of_isPseudoAnosov o hM hP hφ
  exact ⟨r₀, fun r hr A hA S c hcS hc hev => ⟨fun _ => c, fun _ _ _ _ => rfl,
    fun _ _ => ⟨hcS, hc⟩, hr₀ r hr A hA c hc hev _⟩⟩

end Export

end
