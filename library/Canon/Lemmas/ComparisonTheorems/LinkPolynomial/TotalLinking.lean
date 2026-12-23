/-
The homomorphism from the group of a link to the integers that counts the meridians.
-/
import Canon.Lemmas.Alexander.LinkAbelianization

/-!
# The total linking number

The group of an oriented link in the 3-sphere has exactly one homomorphism to the integers that
sends every positively oriented meridian, of any component, to `1`: it counts how often a loop
winds around the link, the components taken together.

## Main results

* `ComparisonTheorems.LinkPolynomial.monoidHom_ext_isMeridian`: a homomorphism from the group of a link
  to a commutative group is determined by its values on the meridians.
* `ComparisonTheorems.LinkPolynomial.existsUnique_monoidHom_isMeridian`: exactly one homomorphism from
  the group of a link to the integers sends every meridian to `1`.
* `ComparisonTheorems.LinkPolynomial.surjective_of_isMeridian`: it is surjective, for a link with at
  least one component.
-/

open scoped Manifold
open Metric FundamentalGroup Knot

namespace ComparisonTheorems.LinkPolynomial

variable {μ : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ}

/-- Every component of a link in the 3-sphere has a meridian at every base point. -/
theorem exists_isMeridian (i : Fin μ) (x : L.complement) :
    ∃ g : FundamentalGroup L.complement x, L.IsMeridian i g := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  exact ⟨_, T, ho, PathConnectedSpace.somePath _ _, rfl⟩

/-- **Meridians generate the abelianised group of a link.**  A homomorphism from the group of a
link in the 3-sphere to a commutative group is determined by its values on the meridians. -/
theorem monoidHom_ext_isMeridian {A : Type*} [CommGroup A] {x : L.complement}
    {χ χ' : FundamentalGroup L.complement x →* A}
    (h : ∀ i g, L.IsMeridian i g → χ g = χ' g) : χ = χ' := by
  obtain ⟨ψ, -, hker, hmer⟩ := L.exists_monoidHom_meridian x
  choose m hm using fun i => exists_isMeridian (L := L) i x
  ext1 g
  set p : FundamentalGroup L.complement x := (List.ofFn fun i => m i ^ (ψ g).toAdd i).prod with hp
  have h1 : ψ p = ψ g := by
    apply Multiplicative.toAdd.injective
    rw [hp, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
    ext j
    simp only [Function.comp_apply, map_zpow, hmer _ _ (hm _), toAdd_zpow, toAdd_ofAdd,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : p⁻¹ * g ∈ commutator (FundamentalGroup L.complement x) := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
  have h3 : χ p = χ' p := by
    simp only [hp, map_list_prod, List.map_ofFn, Function.comp_def, map_zpow, h _ _ (hm _)]
  have h4 := Abelianization.commutator_subset_ker χ h2
  have h5 := Abelianization.commutator_subset_ker χ' h2
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h4 h5
  rw [← h4, ← h5, h3]

/-- **The total linking number.**  The group of a link in the 3-sphere has exactly one
homomorphism to the integers that sends every positively oriented meridian, of any component,
to `1`. -/
theorem existsUnique_monoidHom_isMeridian
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) (x : L.complement) :
    ∃! φ : FundamentalGroup L.complement x →* Multiplicative ℤ,
      ∀ i g, L.IsMeridian i g → φ g = Multiplicative.ofAdd 1 := by
  obtain ⟨ψ, -, -, hmer⟩ := L.exists_monoidHom_meridian x
  have key : ∀ i g, L.IsMeridian i g → (AddMonoidHom.toMultiplicative
      (∑ i, Pi.evalAddMonoidHom (fun _ : Fin μ => ℤ) i)).comp ψ g = Multiplicative.ofAdd 1 := by
    intro i g hg
    rw [MonoidHom.comp_apply, hmer i g hg]
    show Multiplicative.ofAdd ((∑ j, Pi.evalAddMonoidHom (fun _ : Fin μ => ℤ) j)
      (Pi.single i 1)) = _
    rw [AddMonoidHom.finsetSum_apply]
    simp [Pi.single_apply]
  exact ⟨_, key, fun φ hφ =>
    monoidHom_ext_isMeridian fun i g hg => (hφ i g hg).trans (key i g hg).symm⟩

/-- A homomorphism from the group of a link with at least one component to the integers that
sends every meridian to `1` is surjective. -/
theorem surjective_of_isMeridian (hμ : μ ≠ 0) {x : L.complement}
    {φ : FundamentalGroup L.complement x →* Multiplicative ℤ}
    (hφ : ∀ i g, L.IsMeridian i g → φ g = Multiplicative.ofAdd 1) : Function.Surjective φ := by
  obtain ⟨g, hg⟩ := exists_isMeridian (L := L) ⟨0, Nat.pos_of_ne_zero hμ⟩ x
  refine fun a => ⟨g ^ a.toAdd, ?_⟩
  rw [map_zpow, hφ _ g hg, ← ofAdd_zsmul]
  simp

end ComparisonTheorems.LinkPolynomial
