/-
Goldman's form on the first cohomology of a closed surface group.
-/
import Canon.CharacterVariety.GoldmanBracket.Pointwise
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.CupForm

/-!
# Goldman's form on the first cohomology

On a closed oriented surface of positive genus an invariant symmetric nondegenerate form on the
coefficients gives exactly one Goldman form on the first cohomology, and it is a symplectic form.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_isGoldmanForm`: existence, uniqueness and nondegeneracy.
-/

open Goldman groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]

/-- **Goldman's form.**  On a closed oriented surface of positive genus exactly one form on the
first cohomology is Goldman's for a given invariant symmetric nondegenerate form on the
coefficients.  Every fundamental cycle gives its values, and it is alternating and nondegenerate. -/
theorem exists_isGoldmanForm [CharZero k] [FiniteDimensional k V] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (σ : Representation k (FundamentalGroup S x) V) {B : LinearMap.BilinForm k V}
    (hB : ∀ γ X Y, B (σ γ X) (σ γ Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X) (hn : B.Nondegenerate) :
    FiniteDimensional k (H1 (Rep.of σ)) ∧
    ∃ Ω : LinearMap.BilinForm k (H1 (Rep.of σ)),
      (∀ Ω', IsGoldmanForm o x (A := Rep.of σ) B Ω' ↔ Ω' = Ω) ∧ Ω.IsAlt ∧ Ω.Nondegenerate ∧
      ∀ z, IsFundamentalGroupCycle o x z → ∀ u v : cocycles₁ (Rep.of σ),
        Ω (H1π _ u) (H1π _ v) =
          z.sum fun ab n => n • B (u ab.1.unop⁻¹) (σ ab.1.unop⁻¹ (v ab.2.unop⁻¹)) := by
  obtain ⟨hfin, Ω, halt, hnd, hval⟩ := exists_cupForm_inv o (x := x) hS hg σ hB hs hn
  refine ⟨hfin, Ω, fun Ω' => ⟨?_, ?_⟩, halt, hnd, hval⟩
  · rintro ⟨-, -, -, z, hz, h⟩
    exact LinearMap.ext fun a => LinearMap.ext fun b => H1_induction_on a fun u =>
      H1_induction_on b fun v => (h u v).trans (hval z hz u v).symm
  · rintro rfl
    obtain ⟨z, hz⟩ := exists_isFundamentalGroupCycle o (x := x) hS
    exact ⟨hB, ⟨hs⟩, hn, z, hz, hval z hz⟩

end ComparisonTheorems.GoldmanBracket
