import Canon.AlgebraicGeometry.Adic.AdicSpace.Meet

/-!
# The stalk valuations of `Spa(A, A⁺)` on the germs of elements of `A`

The map `A → 𝒪_X(W)` of an adic spectrum `X = Spa(A, A⁺)` is continuous, and the comparison
`|a(x)| ≤ |b(x)|` of the germs at `x` of two elements `a, b ∈ A` is the comparison `|a| ≤ |b|` in
the valuation `x` itself.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

namespace Spa

/-- The map `A → A⟨T/s⟩` is continuous. -/
theorem RationalPresentation.continuous_toCompletedRing (p : RationalPresentation A) :
    Continuous p.toCompletedRing :=
  (UniformSpace.Completion.continuous_coe _).comp (StalkValuation.H_topology_mem_holds p).2.1

/-- The map `A → 𝒪_X(W)`, `a ↦ (a)_{(T,s)}`, is continuous. -/
theorem continuous_toStructureSections (P : HuberPair A) (W : Set (Spa P)) :
    Continuous (toStructureSections P W) :=
  continuous_induced_rng.2 (continuous_pi fun q => q.1.continuous_toCompletedRing)

end Spa

namespace StalkValuation

open Spa

/-- On the germs at `x` of elements of `A`, the comparison `|a(x)| ≤ |b(x)|` of the stalk is the
comparison `|a| ≤ |b|` of the valuation `x`. -/
theorem stalkRel_germ_toStructureSections_iff {P : HuberPair A} (x : Spa P) (a b : A) :
    stalkRel x (germ ⊤ x trivial (toStructureSections P _ a))
        (germ ⊤ x trivial (toStructureSections P _ b)) ↔ x.1.vle a b := by
  have hx := mem_rationalOpen_top x
  have hs := H_isUnit_s_holds x topPresentation hx
  have hψ := H_psi_continuous_holds x topPresentation hx hs
  exact ((road P).stalkRel_iff x ⊤ trivial (toStructureSections P _ a)
    (toStructureSections P _ b) topPresentation (fun _ _ => trivial) hx hs hψ).trans
    (vK_psiHat_le_iff x topPresentation hs hψ a b)

end StalkValuation
