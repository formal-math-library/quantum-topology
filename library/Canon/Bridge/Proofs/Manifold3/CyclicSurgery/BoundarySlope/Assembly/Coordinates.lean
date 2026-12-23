/-
Fillings of a torus in the coordinates of a split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.SlopeClass
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.InFilling

/-!
# Fillings in the coordinates of a split

Let the torus of a split be a torus in other coordinates whose first circle has a given slope up
to sign.  Then a filling along that slope is one along the first circle, and a filling along
another slope is one along a straight circle whose second exponent is, up to sign, the distance
of the two slopes.

## Main results

* `Manifold3.CyclicSurgery.exists_fillings_of_coordinates`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CyclicSurgery

variable {M : Type} [TopologicalSpace M]

/-- **The fillings in the coordinates of a split.** -/
theorem exists_fillings_of_coordinates (P : _root_.CyclicSurgery.Split M)
    {τ : Circle × Circle → M} {Ψ : Circle × Circle ≃ₜ Circle × Circle}
    (htorus : ∀ q, P.torus q = τ (Ψ q)) {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2)
    (h₂ : IsCoprime r₂.1 r₂.2)
    (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ r₁.1, z ^ r₁.2), by fun_prop⟩ ∨
        ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ (-r₁.1), z ^ (-r₁.2)), by fun_prop⟩)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range τ)
      (fun _ u => τ (u ^ r₁.1, u ^ r₁.2)) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range τ)
      (fun _ u => τ (u ^ r₂.1, u ^ r₂.2)) W₂) :
    ∃ a b : ℤ, IsCoprime a b ∧ b.natAbs = slopeDistance r₁ r₂ ∧
      IsDehnFilling M (fun _ : Unit => range P.torus) (fun _ u => P.torus (u, 1)) W₁ ∧
      IsDehnFilling M (fun _ : Unit => range P.torus)
        (fun _ u => P.torus (u ^ a, u ^ b)) W₂ := by
  have hrng : range P.torus = range τ := by
    rw [show (P.torus : Circle × Circle → M) = τ ∘ Ψ from funext htorus,
      Ψ.surjective.range_comp]
  have hemb : IsEmbedding P.torus :=
    P.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have transfer : ∀ (s : ℤ × ℤ) {W : Type} [TopologicalSpace W],
      IsDehnFilling M (fun _ : Unit => range τ) (fun _ u => τ (u ^ s.1, u ^ s.2)) W →
      IsDehnFilling M (fun _ : Unit => range P.torus) (fun _ u => P.torus
        (((Ψ.symm : C(Circle × Circle, Circle × Circle)).comp
          ⟨fun u : Circle => (u ^ s.1, u ^ s.2), by fun_prop⟩) u)) W := fun s W _ hW => by
    rw [hrng]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, htorus,
      Homeomorph.apply_symm_apply]
    exact hW
  obtain ⟨a, b, hab, hb, hδ⟩ := _root_.CyclicSurgery.exists_slope_coordinates Ψ hΨ h₂
  obtain ⟨a₁, b₁, hab₁, hb₁, hδ₁⟩ := _root_.CyclicSurgery.exists_slope_coordinates Ψ hΨ h₁
  obtain rfl : b₁ = 0 := by
    rw [← Int.natAbs_eq_zero, hb₁]
    simp [slopeDistance, mul_comm]
  have ha₁ : a₁ = 1 ∨ a₁ = -1 := Int.isUnit_iff.1 (isCoprime_zero_right.1 hab₁)
  refine ⟨a, b, hab, hb, ?_,
    IsDehnFilling.monomial_of_homotopic hemb hab (Or.inl hδ) (transfer r₂ hW₂)⟩
  have h := IsDehnFilling.monomial_of_homotopic hemb (isCoprime_one_left (x := 0)) ?_
    (transfer r₁ hW₁)
  · simpa using h
  · rcases ha₁ with rfl | rfl
    · exact Or.inl hδ₁
    · exact Or.inr (by simpa using hδ₁)

end Manifold3.CyclicSurgery

end
