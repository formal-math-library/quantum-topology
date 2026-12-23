/-
Gauss sums of two presentations with isometric pairings on torsion.
-/
import Canon.Bridge.Proofs.GaussSum.LinkingForm
import Canon.Lemmas.AbelianInvariant.Root
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Gauss sums and pairings with values in `ℚ/ℤ`

The criterion `Matrix.normalisedGaussSum_eq_of_linkingPairing` for pairings given as bi-additive
maps on the torsion subgroups with values in `ℚ/ℤ`.

## Main result

* `MurakamiOhtsukiOkada.normalisedGaussSum_eq_of_presentedPairing`.
-/

open scoped Matrix

namespace MurakamiOhtsukiOkada

/-- If symmetric integer matrices present two groups, bi-additive maps on their torsion subgroups
take the values `-(x · w) / k`, and an isomorphism of the groups carries one map to the other,
then the normalised Gauss sums of the matrices are equal. -/
theorem normalisedGaussSum_eq_of_presentedPairing {N : ℕ} [NeZero N] {q : ℂ}
    (h₂ : q ^ (2 * N) = 1) (hN : q ^ (N * N) = 1)
    (hp : gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (hn : gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0) {ι ι' H H' : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [AddCommGroup H] [AddCommGroup H']
    {A : Matrix ι ι ℤ} {A' : Matrix ι' ι' ℤ} (hA : A.IsSymm) (hA' : A'.IsSymm)
    {φ : (ι → ℤ) →+ H} {φ' : (ι' → ℤ) →+ H'} (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) (hφ' : Function.Surjective φ')
    (hker' : ∀ x, φ' x = 0 ↔ ∃ u, A' *ᵥ u = x)
    {l : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ)}
    {l' : AddCommGroup.torsion H' →+ AddCommGroup.torsion H' →+ AddCircle (1 : ℚ)}
    (hl : ∀ (a b : AddCommGroup.torsion H) (x y w : ι → ℤ) (k : ℤ), φ x = a → φ y = b → k ≠ 0 →
      A *ᵥ w = k • y → l a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)))
    (hl' : ∀ (a b : AddCommGroup.torsion H') (x y w : ι' → ℤ) (k : ℤ), φ' x = a → φ' y = b →
      k ≠ 0 → A' *ᵥ w = k • y → l' a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)))
    (Φ : H ≃+ H') (hΦ : ∀ (a b : AddCommGroup.torsion H) (a' b' : AddCommGroup.torsion H'),
      Φ a = a' → Φ b = b' → l' a' b' = l a b) :
    normalisedGaussSum N q A = normalisedGaussSum N q A' := by
  refine Matrix.normalisedGaussSum_eq_of_linkingPairing h₂ hN hp hn hA hA' hφ hker hφ' hker' Φ
    fun x v y w c k x' y' w' k' hc hk hk' hv hw hw' hx' hy' => ?_
  have htor : ∀ (c : ℤ) (v z : ι → ℤ), c ≠ 0 → A *ᵥ v = c • z →
      IsOfFinAddOrder (φ z) := fun c v z hc hv =>
    isOfFinAddOrder_iff_zsmul_eq_zero.2
      ⟨c, hc, by rw [← map_zsmul]; exact (hker _).2 ⟨v, hv⟩⟩
  have hx : IsOfFinAddOrder (φ x) := htor c v x hc hv
  have hy : IsOfFinAddOrder (φ y) := htor k w y hk hw
  have h := hΦ ⟨_, hx⟩ ⟨_, hy⟩ ⟨φ' x', hx' ▸ Φ.toAddMonoidHom.isOfFinAddOrder hx⟩
    ⟨φ' y', hy' ▸ Φ.toAddMonoidHom.isOfFinAddOrder hy⟩ hx'.symm hy'.symm
  rw [hl _ _ x y w k rfl rfl hk hw, hl' _ _ x' y' w' k' rfl rfl hk' hw', ← sub_eq_zero,
    ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [zsmul_one] at hz
  rw [hz]
  ring

end MurakamiOhtsukiOkada
