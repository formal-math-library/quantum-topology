/-
Framed links in the two copies of the first handlebody of a Heegaard splitting in its double.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.DoubleCopies
import Canon.Lemmas.FurtherNotions.QuantumAction.ClosedSurface
import Canon.Lemmas.FurtherNotions.QuantumAction.HandlebodyBordism

/-!
# Links in the double of a handlebody

The double `H ∪_Σ -H` of a handlebody contains two disjoint copies of the open handlebody.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_handlebodyDouble`: a double exists.
* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.exists_framedLink`: two framed links in the
  handlebody, one in each copy, are a framed link in the double.
-/

open scoped Manifold ContDiff
open Function Metric Set Skein WRT

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {N : BordismB.ClosedOrientedManifold 3}
  {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}

variable (s) in
/-- The first handlebody of a splitting has a double. -/
theorem exists_handlebodyDouble : ∃ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂ := by
  obtain ⟨S, e, he⟩ := s.exists_closedOrientedManifold
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, -⟩ := FurtherNotions.QuantumAction.exists_handlebody s S he
  have hj' : FurtherNotions.IsFirstHandlebody s e H j := ⟨he, hj, hji, hjo, hjr, hjb⟩
  obtain ⟨N, i₁, i₂, h⟩ := exists_isDouble_comp hj'
  exact ⟨N, i₁, i₂, S, e, H, j, hj', h⟩

/-- **Links in the two copies** of the handlebody together are a framed link in the double. -/
theorem IsHandlebodyDouble.exists_framedLink (h : IsHandlebodyDouble s N i₁ i₂)
    (L₁ L₂ : FramedLink (𝓡 3) s.lower) :
    ∃ K : FramedLink (𝓡 3) N.carrier, (K : Set N.carrier) =
      i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪ i₂ '' (Subtype.val '' (L₂ : Set s.lower)) := by
  obtain ⟨⟨h₁, h₁', h₁o⟩, ⟨h₂, h₂', h₂o⟩, hd⟩ := h.comp_val
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image h₁ h₁' h₁o h₂ h₂' h₂o hd L₁ L₂
  exact ⟨K, by simpa only [image_comp] using hK⟩

end ComparisonTheorems.SkeinHermitianForm
