/-
The torsions of a knot exterior with coefficients in the rational functions, on triangulations.
-/
import Canon.Lemmas.Alexander.SimplicialTorsion
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.ExteriorTriangulation
import Canon.Lemmas.Triangulation.TorsionMoves

/-!
# The torsions of a knot exterior over `ℚ(t)`

Let `X` be the exterior of a tube of a knot `K` in the 3-sphere and `a` a homomorphism from the
fundamental group of `X` onto the infinite cyclic group.  The character `g ↦ t ^ a(g)` with
values in the field `ℚ(t)` of rational functions is a representation of rank one, and the
torsions of `X` for it that are computed on finite triangulations are exactly the rational
functions `u Δ / (t - 1)`, for the units `u` of `ℤ[t, t⁻¹]`, where `Δ` is any Alexander
polynomial of `K`; in particular they are not zero.

## Main results

* `Alexander.isSimplicialTorsion_exterior_ratFunc`: every torsion is `u Δ / (t - 1)` for a unit
  `u`, and is not zero.
* `Alexander.isSimplicialTorsion_exterior_of_unit`: each of these rational functions is a
  torsion.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

namespace Alexander

/-- A homomorphism `a` from a group to the infinite cyclic group gives a representation of rank
one over `ℚ(t)` whose matrix at `g` has the entry `t ^ a(g)`. -/
theorem exists_rankOne_ratFunc {G : Type*} [Group G] (a : G →* Multiplicative ℤ) :
    ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin 1) (RatFunc ℚ),
      ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0 =
        RatFunc.X ^ Multiplicative.toAdd (a g) := by
  refine ⟨(Units.map (Matrix.scalar (Fin 1) : RatFunc ℚ →+* _).toMonoidHom).comp
    ((zpowersHom (RatFunc ℚ)ˣ (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).comp a), fun g => ?_⟩
  change (Matrix.scalar (Fin 1) ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
    Multiplicative.toAdd (a g) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) 0 0 = _
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The rational function `t - 1` is the image of the Laurent polynomial `t - 1`. -/
theorem laurentToRatFunc_T_one_sub_one : laurentToRatFunc (T 1 - 1) = RatFunc.X - 1 := by
  rw [map_sub, map_one, laurentToRatFunc_T, zpow_one]

/-- The rational function `t - 1` is not zero. -/
theorem ratFunc_X_sub_one_ne_zero : (RatFunc.X - 1 : RatFunc ℚ) ≠ 0 := by
  rw [← laurentToRatFunc_T_one_sub_one]
  exact fun h => TwistedAlexanderB.T_one_sub_one_ne_zero
    (laurentToRatFunc_injective (h.trans (map_zero _).symm))

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  (N : Knot.Tube K) {x₀ : ↥N.exterior}

/-- **The torsions of a knot exterior over `ℚ(t)`.**  Let `a` be a homomorphism from the
fundamental group of the exterior of a tube `N` of a knot `K` in the 3-sphere onto the infinite
cyclic group, `ρ` the representation of rank one over `ℚ(t)` with `ρ g = t ^ a(g)`, and `Δ₀` an
Alexander polynomial of `K`.  Every torsion of the exterior for `ρ`, computed on a finite
triangulation, is not zero and equals `u Δ₀ / (t - 1)` for a unit `u` of `ℤ[t, t⁻¹]`. -/
theorem isSimplicialTorsion_exterior_ratFunc
    (a : FundamentalGroup ↥N.exterior x₀ →* Multiplicative ℤ) (ha : Function.Surjective a)
    (ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) (RatFunc ℚ))
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0 =
      RatFunc.X ^ Multiplicative.toAdd (a g))
    {Δ₀ : ℤ[T;T⁻¹]} (hΔ₀ : IsAlexanderPolynomial ↥K.complement Δ₀) {σ : RatFunc ℚ}
    (hσ : TriangulationB.IsSimplicialTorsion x₀ ρ σ) :
    σ ≠ 0 ∧ ∃ u : ℤ[T;T⁻¹]ˣ, σ = laurentToRatFunc (u * Δ₀) / (RatFunc.X - 1) := by
  obtain ⟨𝒯, γ, M, e, rfl⟩ := hσ
  have hι : laurentToRatFunc (T 1 - 1) ≠ 0 := by
    rw [laurentToRatFunc_T_one_sub_one]
    exact ratFunc_X_sub_one_ne_zero
  have hΔι : laurentToRatFunc Δ₀ ≠ 0 := fun h =>
    hΔ₀.ne_zero_of_knot (laurentToRatFunc_injective (h.trans (map_zero _).symm))
  obtain ⟨u, hu⟩ := (twistedTorsion_exterior_eq K N 𝒯 γ a ha laurentToRatFunc hι ρ
    (fun g => by rw [hρ, laurentToRatFunc_T]) Δ₀ hΔ₀ hΔι).2 e
  rw [laurentToRatFunc_T_one_sub_one] at hu
  refine ⟨?_, u, by rw [hu, map_mul]⟩
  rw [hu]
  exact div_ne_zero (mul_ne_zero (u.isUnit.map _).ne_zero hΔι) ratFunc_X_sub_one_ne_zero

/-- The exterior of a tube of a knot in the 3-sphere has a torsion computed on a finite
triangulation, for every representation of its fundamental group over a field: it has a finite
triangulation and it is path connected, which gives the lifts. -/
theorem exists_isSimplicialTorsion_exterior (x₀ : ↥N.exterior) {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.GeneralLinearGroup (Fin k) F) :
    ∃ σ, TriangulationB.IsSimplicialTorsion x₀ ρ σ := by
  obtain ⟨𝒯⟩ := N.nonempty_triangulation_exterior
  have := K.pathConnectedSpace_complement_knot
  have := N.pathConnectedSpace_exterior
  exact ⟨_, 𝒯, fun x => ⟦PathConnectedSpace.somePath x₀ x⟧,
    fun n => Fintype.card (𝒯.Simplex n × Fin k), fun n => Fintype.equivFin _, rfl⟩

/-- **Every unit occurs.**  With `a`, `ρ` and `Δ₀` as in
`Alexander.isSimplicialTorsion_exterior_ratFunc`, the rational function `u Δ₀ / (t - 1)` is a
torsion of the exterior for every unit `u` of `ℤ[t, t⁻¹]`: a torsion exists, another choice of
the lift of a vertex multiplies it by any given power of `t`, and another order of the basis
changes its sign. -/
theorem isSimplicialTorsion_exterior_of_unit
    (a : FundamentalGroup ↥N.exterior x₀ →* Multiplicative ℤ) (ha : Function.Surjective a)
    (ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) (RatFunc ℚ))
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0 =
      RatFunc.X ^ Multiplicative.toAdd (a g))
    {Δ₀ : ℤ[T;T⁻¹]} (hΔ₀ : IsAlexanderPolynomial ↥K.complement Δ₀) (u : ℤ[T;T⁻¹]ˣ) :
    TriangulationB.IsSimplicialTorsion x₀ ρ (laurentToRatFunc (u * Δ₀) / (RatFunc.X - 1)) := by
  have : Nonempty ↥N.exterior := ⟨x₀⟩
  obtain ⟨σ, hσ⟩ := exists_isSimplicialTorsion_exterior K N x₀ ρ
  obtain ⟨-, u₁, hu₁⟩ := isSimplicialTorsion_exterior_ratFunc K N a ha ρ hρ hΔ₀ hσ
  -- the quotient of the two units is a signed power of `t`
  obtain ⟨m, hm⟩ := LaurentPolynomial.int_isUnit_iff.1 (u * u₁⁻¹).isUnit
  obtain ⟨g, hg⟩ := ha (Multiplicative.ofAdd m)
  have hdet : (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)).det = RatFunc.X ^ m := by
    rw [Matrix.det_fin_one, hρ, hg, toAdd_ofAdd]
  have h1 := hσ.det_mul g
  rw [hdet] at h1
  have hu : (u : ℤ[T;T⁻¹]) = (u * u₁⁻¹ : ℤ[T;T⁻¹]ˣ) * u₁ := by
    rw [← Units.val_mul, inv_mul_cancel_right]
  rcases hm with hm | hm
  · have h2 : laurentToRatFunc (u * Δ₀) / (RatFunc.X - 1) = RatFunc.X ^ m * σ := by
      rw [hu₁, hu, hm]
      simp only [map_mul, laurentToRatFunc_T]
      ring
    rw [h2]
    exact h1
  · have h2 : laurentToRatFunc (u * Δ₀) / (RatFunc.X - 1) = -(RatFunc.X ^ m * σ) := by
      rw [hu₁, hu, hm]
      simp only [map_mul, map_neg, laurentToRatFunc_T]
      ring
    rw [h2]
    exact h1.neg

end Alexander
