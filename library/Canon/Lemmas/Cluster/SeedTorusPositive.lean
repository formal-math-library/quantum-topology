import Canon.Cluster.SeedTorusMutation
import Canon.Skein.Cluster.FockGoncharov.ElementaryMap

/-!
# Positive birational isomorphisms of the split torus with the character lattice `ℤ^I`

The mutation maps of the seed tori of a seed with the set of vertices `I` are positive
birational isomorphisms of the split torus with the character lattice `ℤ^I`.  Each of them is
a monomial isomorphism followed by the multiplication of the characters by powers of a
binomial; this file has the torus, its coordinates and characters as rational functions, and
the positive birational isomorphisms of this form.
-/

noncomputable section

open AlgebraicGeometry

namespace Cluster

namespace CoordinateSeed

variable {I : Type} [Fintype I]

variable (I) in
/-- The split torus with the character lattice `ℤ^I`, as a torus with its positive rational
functions. -/
abbrev positiveTorus : PositiveTorus :=
  { Λ := I → ℤ }

/-- The character of the vector `v` of the lattice `ℤ^I`, as a rational function on the split
torus over the rationals. -/
def rationalMonomial (v : I → ℤ) : (torusScheme ℚ (I → ℤ)).functionField :=
  algebraMap (AddMonoidAlgebra ℚ (I → ℤ)) (torusScheme ℚ (I → ℤ)).functionField
    (AddMonoidAlgebra.single v 1)

/-- The coordinate at `i` of the split torus with the character lattice `ℤ^I` over the
rationals, as a rational function: the character of the basis vector `e_i`. -/
def rationalCoordinate [DecidableEq I] (i : I) : (torusScheme ℚ (I → ℤ)).functionField :=
  rationalMonomial (Pi.single i 1)

theorem rationalMonomial_zero : rationalMonomial (0 : I → ℤ) = 1 := by
  rw [rationalMonomial, ← AddMonoidAlgebra.one_def, map_one]

theorem rationalMonomial_add (v w : I → ℤ) :
    rationalMonomial (v + w) = rationalMonomial v * rationalMonomial w := by
  rw [rationalMonomial, rationalMonomial, rationalMonomial, ← map_mul,
    AddMonoidAlgebra.single_mul_single, one_mul]

theorem rationalMonomial_ne_zero (v : I → ℤ) : rationalMonomial v ≠ 0 := fun h => by
  have h1 := rationalMonomial_add v (-v)
  rw [add_neg_cancel, rationalMonomial_zero, h, zero_mul] at h1
  exact one_ne_zero h1

theorem rationalMonomial_neg (v : I → ℤ) :
    rationalMonomial (-v) = (rationalMonomial v)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rationalMonomial_add, neg_add_cancel, rationalMonomial_zero]

theorem rationalMonomial_zsmul (n : ℤ) (v : I → ℤ) :
    rationalMonomial (n • v) = rationalMonomial v ^ n := by
  induction n with
  | zero => rw [zero_smul, zpow_zero, rationalMonomial_zero]
  | succ n ih =>
    rw [add_smul, one_smul, rationalMonomial_add, ih, zpow_add_one₀ (rationalMonomial_ne_zero v)]
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, rationalMonomial_add, ih, rationalMonomial_neg,
      zpow_sub_one₀ (rationalMonomial_ne_zero v)]

/-- A character is the product of the powers of the coordinates. -/
theorem rationalMonomial_eq_prod [DecidableEq I] (v : I → ℤ) :
    rationalMonomial v = ∏ j, rationalCoordinate j ^ v j := by
  have hsum (S : Finset I) (f : I → I → ℤ) :
      rationalMonomial (∑ j ∈ S, f j) = ∏ j ∈ S, rationalMonomial (f j) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, rationalMonomial_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rationalMonomial_add, ih]
  have hv : v = ∑ j, v j • Pi.single j (1 : ℤ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [hsum]
  exact Finset.prod_congr rfl fun j _ => rationalMonomial_zsmul _ _

/-- A monomial isomorphism followed by the multiplication of the characters by powers of a
binomial is a positive birational isomorphism of the split torus: for an automorphism `e` of
the lattice `ℤ^I`, a vector `m` and an additive map `n` to the integers with `n m = 0`, the
character of `v` is pulled back to the character of `e v` times the power of `1 + X^m` with
the exponent `n (e v)`. -/
theorem exists_positiveBirationalIso_monomial_mul (e : (I → ℤ) ≃+ (I → ℤ)) (m : I → ℤ)
    (n : (I → ℤ) →+ ℤ) (h : n m = 0) :
    ∃ E : PositiveBirationalIso (positiveTorus I) (positiveTorus I), ∀ v : I → ℤ,
      E.pullback (rationalMonomial v) =
        rationalMonomial (e v) * (1 + rationalMonomial m) ^ n (e v) := by
  let M : PositiveBirationalIso (positiveTorus I) (positiveTorus I) :=
    PositiveTorus.monomialIso (H₁ := positiveTorus I) (H₂ := positiveTorus I) e
  let L : PositiveBirationalIso (positiveTorus I) (positiveTorus I) :=
    PositiveTorus.elementaryIso (positiveTorus I) (m := m) (n := n) h
  refine ⟨⟨M.pullback.trans L.pullback, fun _ hx => L.mapsTo_pullback (M.mapsTo_pullback hx),
    fun _ hx => M.mapsTo_pullback_symm (L.mapsTo_pullback_symm hx)⟩, fun v => ?_⟩
  show L.pullback (M.pullback (rationalMonomial v)) = _
  have hM : M.pullback (rationalMonomial v) = rationalMonomial (e v) := by
    show latticeTorus.monomialPullback e _ = _
    rw [rationalMonomial, latticeTorus.monomialPullback_algebraMap]
    congr 1
    simp [AddMonoidAlgebra.domCongr]
  rw [hM]
  show latticeTorus.elementaryPullback h _ = _
  rw [rationalMonomial, (latticeTorus.elementaryPullback_algebraMap h _).1,
    latticeTorus.algebraMap_elementaryLocHom]
  simp only [rationalMonomial, map_add, map_one]

end CoordinateSeed

end Cluster
