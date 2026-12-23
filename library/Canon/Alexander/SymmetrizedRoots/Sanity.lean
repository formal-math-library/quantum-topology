/-
Tests for the symmetrised multivariable Alexander polynomial written in the square roots of the
variables.
-/
import Canon.Alexander.SymmetrizedRoots
import Canon.Alexander.Multivariable.Sanity
import Canon.Lemmas.Alexander.SymmetrizedRoots

/-!
# Tests for `Knot.Link.IsSymmetrizedAlexanderPolynomialInRoots`

The polynomials `D` of the notion are the products `s^a Δ₀(s₁², …, sₙ²)` of a monomial with a
multivariable Alexander polynomial in the squares of the variables that the inversion of all
variables changes by a sign at most.  Halving the exponents gives every symmetrised polynomial
with rational exponents back, and each of them once.  The negative of such a polynomial is one, a
nonzero one is determined by the link up to sign, and isotopic links, a link and its reverse, a
link and its mirror image have the same ones.

Values: `1` and `-1` for the unknot and for the Hopf link; `s² - 1 + s⁻²`, that is
`t - 1 + t⁻¹`, and its negative for the trefoil, and not `s - 1 + s⁻¹`; `s₀ - s₀⁻¹`, that is
`t₀^{1/2} - t₀^{-1/2}`, and its negative for the chain of three circles, where the exponents of
`s₀` are odd, so that the square roots are needed; `0` for the unlink of two components.
-/

namespace Knot.Link.RootsSanity

open scoped Manifold ContDiff
open Metric

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-! ### The form of the polynomials -/

/-- Property. The polynomials of the notion in the words of the source: `D` is a symmetrised
multivariable Alexander polynomial of `L` in the square roots of the variables exactly when it
is the product `s^a Δ₀(s₁², …, sₙ²)` of a monomial with integral exponents `a` and a
multivariable Alexander polynomial `Δ₀` of `L` read in the squares of the variables, and the
inversion of all variables changes `D` by a sign at most.  In the variables `tᵢ = sᵢ²` the
monomial is `t^{a/2}`: its exponents are half-integers. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_iff_exists
    (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsSymmetrizedAlexanderPolynomialInRoots D ↔
      ∃ (Δ₀ : AddMonoidAlgebra ℤ (Fin n → ℤ)) (a : Fin n → ℤ),
        L.IsMultivariableAlexanderPolynomial Δ₀ ∧
          D = AddMonoidAlgebra.single a (1 : ℤ) *
            AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => 2 • u) Δ₀ ∧
          (AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => -u) D = D ∨
            AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => -u) D = -D) :=
  isSymmetrizedAlexanderPolynomial_mapDomain_half_iff D

/-- Link. The notion gives `Knot.Link.IsSymmetrizedAlexanderPolynomial` back, and nothing is
lost in the square roots: a Laurent polynomial `Δ` with rational exponents is a symmetrised
multivariable Alexander polynomial of `L` exactly when it is `D(t₁^{1/2}, …, tₙ^{1/2})` for a
symmetrised polynomial `D` in the square roots, and this `D` is unique. -/
theorem isSymmetrizedAlexanderPolynomial_iff_existsUnique_inRoots
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔
      ∃! D : AddMonoidAlgebra ℤ (Fin n → ℤ),
        AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) D = Δ ∧
          L.IsSymmetrizedAlexanderPolynomialInRoots D := by
  constructor
  · intro h
    obtain ⟨Δ₀, a, -, hΔ⟩ := h.exists_int
    have hD : AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2)
        (AddMonoidAlgebra.single a (1 : ℤ) *
          AddMonoidAlgebra.mapDomain (fun u : Fin n → ℤ => 2 • u) Δ₀) = Δ := by
      rw [hΔ, mapDomain_half_mul, mapDomain_half_mapDomain_two_smul,
        AddMonoidAlgebra.mapDomain_single]
    refine ⟨_, ⟨hD, ?_⟩, fun D' hD' => mapDomain_half_injective (hD'.1.trans hD.symm)⟩
    show L.IsSymmetrizedAlexanderPolynomial _
    rw [hD]
    exact h
  · rintro ⟨D, ⟨rfl, hD⟩, -⟩
    exact hD

/-- Property. The negative of a symmetrised polynomial in the square roots is one: no sign is
chosen. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_neg {D : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (h : L.IsSymmetrizedAlexanderPolynomialInRoots D) :
    L.IsSymmetrizedAlexanderPolynomialInRoots (-D) := by
  show L.IsSymmetrizedAlexanderPolynomial _
  rw [AddMonoidAlgebra.mapDomain_neg']
  exact IsSymmetrizedAlexanderPolynomial.neg h

/-- Property. A symmetrised polynomial in the square roots that is not zero is determined by the
link up to sign. -/
theorem eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomialInRoots
    {D D' : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : L.IsSymmetrizedAlexanderPolynomialInRoots D)
    (h' : L.IsSymmetrizedAlexanderPolynomialInRoots D') (h0 : D ≠ 0) : D' = D ∨ D' = -D := by
  have := L.pathConnectedSpace_complement_sphere
  have h1 : AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ) / 2) D ≠
      0 := fun h2 => h0 (mapDomain_half_injective (h2.trans (AddMonoidAlgebra.mapDomain_zero _).symm))
  rcases IsSymmetrizedAlexanderPolynomial.eq_or_eq_neg h h' h1 with h2 | h2
  · exact Or.inl (mapDomain_half_injective h2)
  · refine Or.inr (mapDomain_half_injective ?_)
    rw [h2, AddMonoidAlgebra.mapDomain_neg']

/-! ### Invariance -/

/-- Property. Isotopic links in the 3-sphere have the same symmetrised polynomials in the square
roots. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_iff_of_isotopic
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsSymmetrizedAlexanderPolynomialInRoots D ↔ L'.IsSymmetrizedAlexanderPolynomialInRoots D :=
  MultiSanity.isSymmetrizedAlexanderPolynomial_iff_of_isotopic h _

/-- Property. A link and its reverse, in which the direction of every component is reversed,
have the same symmetrised polynomials in the square roots: the orientation matters only through
the relative directions of the components. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_reverse_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.reverse.IsSymmetrizedAlexanderPolynomialInRoots D ↔
      L.IsSymmetrizedAlexanderPolynomialInRoots D :=
  MultiSanity.isSymmetrizedAlexanderPolynomial_reverse_iff L _

/-- Property. A link and its image under a diffeomorphism of the 3-sphere, a mirror image
included, have the same symmetrised polynomials in the square roots. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_mapDiffeo_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    (L.mapDiffeo Φ).IsSymmetrizedAlexanderPolynomialInRoots D ↔
      L.IsSymmetrizedAlexanderPolynomialInRoots D :=
  MultiSanity.isSymmetrizedAlexanderPolynomial_mapDiffeo_iff L Φ _

/-! ### Values -/

/-- Value. The symmetrised multivariable Alexander polynomials of the unknot, the great circle
`t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, are `1` and `-1`, in the square roots too. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_unknot_iff
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (D : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    K.IsSymmetrizedAlexanderPolynomialInRoots D ↔ D = 1 ∨ D = -1 := by
  show K.IsSymmetrizedAlexanderPolynomial _ ↔ _
  rw [MultiSanity.isSymmetrizedAlexanderPolynomial_unknot_iff K hK, ← mapDomain_half_one,
    ← AddMonoidAlgebra.mapDomain_neg', mapDomain_half_injective.eq_iff,
    mapDomain_half_injective.eq_iff]

/-- Non-example. Neither `s₀ - s₀⁻¹ = t₀^{1/2} - t₀^{-1/2}` nor the monomial `s₀ = t₀^{1/2}` is
a symmetrised multivariable Alexander polynomial of the unknot. -/
theorem not_isSymmetrizedAlexanderPolynomialInRoots_unknot
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) :
    ¬ K.IsSymmetrizedAlexanderPolynomialInRoots
        (AddMonoidAlgebra.single (fun _ => 1) 1 - AddMonoidAlgebra.single (fun _ => -1) 1) ∧
      ¬ K.IsSymmetrizedAlexanderPolynomialInRoots (AddMonoidAlgebra.single (fun _ => 1) 1) := by
  rw [isSymmetrizedAlexanderPolynomialInRoots_unknot_iff K hK,
    isSymmetrizedAlexanderPolynomialInRoots_unknot_iff K hK]
  have key : ∀ a b : ℤ, ((fun _ : Fin 1 => a) = fun _ => b) ↔ a = b :=
    fun a b => ⟨fun e => congrFun e 0, fun e => by rw [e]⟩
  have z1 : ¬ ((0 : Fin 1 → ℤ) = fun _ => 1) := fun e => by simpa using congrFun e 0
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals
    rcases h with h | h
    all_goals
      have hc := congrArg (fun f : AddMonoidAlgebra ℤ (Fin 1 → ℤ) => f.coeff (fun _ => 1)) h
      simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.coe_sub,
        Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, Finsupp.single_apply, key, z1] at hc
      revert hc
      decide

/-- Value. The symmetrised multivariable Alexander polynomials of the Hopf link, the two linked
great circles `t ↦ (cos t, sin t, 0, 0)` and `t ↦ (0, 0, cos t, sin t)` of the 3-sphere, are `1`
and `-1`: two variables, and no monomial factor is left. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_hopf_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (D : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    L.IsSymmetrizedAlexanderPolynomialInRoots D ↔ D = 1 ∨ D = -1 := by
  show L.IsSymmetrizedAlexanderPolynomial _ ↔ _
  rw [MultiSanity.isSymmetrizedAlexanderPolynomial_hopf_iff L h₀ h₁, ← mapDomain_half_one,
    ← AddMonoidAlgebra.mapDomain_neg', mapDomain_half_injective.eq_iff,
    mapDomain_half_injective.eq_iff]

/-- Value. The polynomial `s² - 1 + s⁻²`, that is `t - 1 + t⁻¹` for `t = s²`, is a symmetrised
multivariable Alexander polynomial of the trefoil, the torus knot `T(2, 3)`, in the square root
`s` of the variable: the exponents of `s` are twice those of `t`. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_trefoil (h : Int.gcd 2 3 = 1) :
    (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomialInRoots
      (AddMonoidAlgebra.single (fun _ => 2) 1 - 1 + AddMonoidAlgebra.single (fun _ => -2) 1) := by
  show (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomial _
  rw [mapDomain_half_trefoil]
  exact (MultiSanity.isSymmetrizedAlexanderPolynomial_trefoil_iff h _).2 (Or.inl rfl)

/-- Value. The symmetrised multivariable Alexander polynomials of the trefoil in the square root
of the variable are `s² - 1 + s⁻²` and its negative. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_trefoil_iff (h : Int.gcd 2 3 = 1)
    (D : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomialInRoots D ↔
      D = AddMonoidAlgebra.single (fun _ => 2) 1 - 1 + AddMonoidAlgebra.single (fun _ => -2) 1 ∨
      D = -(AddMonoidAlgebra.single (fun _ => 2) 1 - 1 +
        AddMonoidAlgebra.single (fun _ => -2) 1) := by
  show (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomial _ ↔ _
  rw [MultiSanity.isSymmetrizedAlexanderPolynomial_trefoil_iff h, ← mapDomain_half_trefoil,
    ← AddMonoidAlgebra.mapDomain_neg', mapDomain_half_injective.eq_iff,
    mapDomain_half_injective.eq_iff]

/-- Non-example. Neither `s - 1 + s⁻¹`, the polynomial `t - 1 + t⁻¹` with `s` put for `t`, nor
`1`, the polynomial of the unknot, is a symmetrised multivariable Alexander polynomial of the
trefoil in the square root of the variable. -/
theorem not_isSymmetrizedAlexanderPolynomialInRoots_trefoil (h : Int.gcd 2 3 = 1) :
    ¬ (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomialInRoots
        (AddMonoidAlgebra.single (fun _ => 1) 1 - 1 + AddMonoidAlgebra.single (fun _ => -1) 1) ∧
      ¬ (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomialInRoots 1 := by
  rw [isSymmetrizedAlexanderPolynomialInRoots_trefoil_iff h,
    isSymmetrizedAlexanderPolynomialInRoots_trefoil_iff h]
  have key : ∀ a b : ℤ, ((fun _ : Fin 1 => a) = fun _ => b) ↔ a = b :=
    fun a b => ⟨fun e => congrFun e 0, fun e => by rw [e]⟩
  have z2 : ¬ ((0 : Fin 1 → ℤ) = fun _ => 2) := fun e => by simpa using congrFun e 0
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals
    rcases h with h | h
    all_goals
      have hc := congrArg (fun f : AddMonoidAlgebra ℤ (Fin 1 → ℤ) => f.coeff (fun _ => 2)) h
      simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply,
        Pi.neg_apply, Finsupp.single_apply, key, z2] at hc
      revert hc
      decide

/-- Halving the exponents of `s₀ - s₀⁻¹` in three variables gives `t₀^{1/2} - t₀^{-1/2}`. -/
theorem mapDomain_half_chain :
    AddMonoidAlgebra.mapDomain (fun (u : Fin 3 → ℤ) (i : Fin 3) => (u i : ℚ) / 2)
        (AddMonoidAlgebra.single (Pi.single 0 1) 1 -
          AddMonoidAlgebra.single (Pi.single 0 (-1)) 1 : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) =
      (AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 -
        AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) 1 : AddMonoidAlgebra ℤ (Fin 3 → ℚ)) := by
  have e1 : (fun i : Fin 3 => (((Pi.single 0 1 : Fin 3 → ℤ) i : ℤ) : ℚ) / 2) =
      Pi.single 0 (1 / 2) := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]
  have e2 : (fun i : Fin 3 => (((Pi.single 0 (-1) : Fin 3 → ℤ) i : ℤ) : ℚ) / 2) =
      Pi.single 0 (-1 / 2) := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]
  rw [AddMonoidAlgebra.mapDomain_sub', AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomain_single, e1, e2]

/-- Value. The symmetrised multivariable Alexander polynomials of the chain of three circles,
the great circle `w = 0` and the two parallel circles `z = 0` and `z = 1 / √2` of the 3-sphere,
are `s₀ - s₀⁻¹` and its negative, where `s₀` is the square root of the variable of the middle
circle.  The exponents of `s₀` are odd: the polynomial `t₀^{1/2} - t₀^{-1/2}` is no Laurent
polynomial in the variables `tᵢ` themselves, and the square roots are needed. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_chain_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    (D : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) :
    L.IsSymmetrizedAlexanderPolynomialInRoots D ↔
      D = AddMonoidAlgebra.single (Pi.single 0 1) 1 -
        AddMonoidAlgebra.single (Pi.single 0 (-1)) 1 ∨
      D = -(AddMonoidAlgebra.single (Pi.single 0 1) 1 -
        AddMonoidAlgebra.single (Pi.single 0 (-1)) 1) := by
  show L.IsSymmetrizedAlexanderPolynomial _ ↔ _
  rw [MultiSanity.isSymmetrizedAlexanderPolynomial_chain_iff L h₀ h₁ h₂, ← mapDomain_half_chain,
    ← AddMonoidAlgebra.mapDomain_neg', mapDomain_half_injective.eq_iff,
    mapDomain_half_injective.eq_iff]

/-- Value. The only symmetrised multivariable Alexander polynomial of the unlink of two
components, the parallel circles `z = 0` and `z = 1 / √2` of the 3-sphere, is `0`. -/
theorem isSymmetrizedAlexanderPolynomialInRoots_unlink_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    (D : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    L.IsSymmetrizedAlexanderPolynomialInRoots D ↔ D = 0 := by
  show L.IsSymmetrizedAlexanderPolynomial _ ↔ _
  rw [MultiSanity.isSymmetrizedAlexanderPolynomial_unlink_iff L h₀ h₁,
    ← AddMonoidAlgebra.mapDomain_zero (R := ℤ)
      (fun (u : Fin 2 → ℤ) (i : Fin 2) => (u i : ℚ) / 2),
    mapDomain_half_injective.eq_iff]

end Knot.Link.RootsSanity
