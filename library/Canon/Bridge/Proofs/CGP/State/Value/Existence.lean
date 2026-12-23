/-
Surgery values of triples with a class that is not integral.
-/
import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Bridge.Proofs.CGP.State.Value.Presentation
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.TripleDiffeomorphism

/-!
# Existence of values with a class that is not integral

A connected compatible triple with a class that is not integral on some closed curve has a value
of the surgery invariant, and so has every triple diffeomorphic to it: in particular it has a
value of the invariant of admissible triples.

## Main results

* `CGP.exists_isSurgeryValue_of_notIntegral`
* `CGP.IsTripleDiffeomorphism.exists_isSurgeryValue_of_notIntegral`
* `CGP.IsTripleDiffeomorphism.exists_isTripleValue_of_notIntegral`
-/

open AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace CGP

universe u

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- A connected compatible triple with a class that is not integral has a value. -/
theorem exists_isSurgeryValue_of_notIntegral (h4 : ¬ 4 ∣ r) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r T w)
    (hw : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ x, IsSurgeryValue r T w x := by
  obtain ⟨n, L, Tb, φ, Λ, κ, g, h⟩ := exists_isComputablePresentation hc hw
  choose α hα using fun i => QuotientAddGroup.mk_surjective (g (κ i))
  obtain ⟨v, hv⟩ :=
    exists_isRenormalizedValue (wordsAreDrawn r) (Nat.AtLeastTwo.one_lt (n := r)) h α hα
  exact ⟨_, h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, h, hα, hv, rfl⟩

/-- A compatible triple diffeomorphic to a connected closed one with a class that is not
integral has a value of the surgery invariant. -/
theorem IsTripleDiffeomorphism.exists_isSurgeryValue_of_notIntegral (h4 : ¬ 4 ∣ r) {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    [IsManifold (𝓡∂ (2 + 1)) ∞ X] {oX : Manifold.Orientation (𝓡∂ (2 + 1)) X}
    {U : RibbonGraphB.InManifold (WeightModuleB r) oX}
    {u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {f : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M} (h : IsTripleDiffeomorphism f U u T w)
    (hc : IsCompatible r U u)
    (hu : ∃ γ : C(Circle, ↥(U.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) u ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ x, IsSurgeryValue r U u x := by
  obtain ⟨γ, hγ⟩ := hu
  let γ' : C(Circle, ↥(T.support)ᶜ) :=
    ⟨fun z => ⟨f (γ z), h.2.2.choose (γ z).2⟩,
      (f.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  obtain ⟨x, hx⟩ := CGP.exists_isSurgeryValue_of_notIntegral h4 (h.isCompatible_iff.2 hc)
    ⟨γ', fun k => by rw [h.evalLoop_eq γ γ' fun _ => rfl]; exact hγ k⟩
  exact ⟨x, (h.isSurgeryValue_iff x).1 hx⟩

/-- A compatible triple diffeomorphic to a connected closed one with a class that is not
integral has a value of the invariant of admissible triples. -/
theorem IsTripleDiffeomorphism.exists_isTripleValue_of_notIntegral (h4 : ¬ 4 ∣ r) {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    [IsManifold (𝓡∂ (2 + 1)) ∞ X] {oX : Manifold.Orientation (𝓡∂ (2 + 1)) X}
    {U : RibbonGraphB.InManifold (WeightModuleB r) oX}
    {u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {f : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M} (h : IsTripleDiffeomorphism f U u T w)
    (hc : IsCompatible r U u)
    (hu : ∃ γ : C(Circle, ↥(U.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) u ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ x, IsTripleValue U u x :=
  (h.exists_isSurgeryValue_of_notIntegral h4 hc hu).imp fun _ => Or.inl

end CGP

end
