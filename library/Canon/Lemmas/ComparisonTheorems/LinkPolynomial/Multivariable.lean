/-
The one-variable and the multivariable Alexander polynomial of a link with several components.
-/
import Canon.Lemmas.Alexander.TorresReduction
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.AlexanderPolynomial

/-!
# The multivariable Alexander polynomial with all variables equal

The Alexander polynomial of a link with at least two components is, up to a unit, `t - 1` times its
multivariable Alexander polynomial with one variable `t` in place of all variables.

* `ComparisonTheorems.LinkPolynomial.associated_alexanderQuotient_of_isMultivariable`: for the quotient
  `Burau.alexanderQuotient` of a closed braid.
* `ComparisonTheorems.LinkPolynomial.isAlexanderPolynomial_iff_of_isMultivariable`: for every link.
-/

open scoped Manifold
open LaurentPolynomial Metric Burau

namespace ComparisonTheorems.LinkPolynomial

/-- The sum of the exponents of a monomial in several variables, as a homomorphism. -/
def exponentTotal (μ : ℕ) : (Fin μ → ℤ) →+ ℤ where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

/-- The sum of the exponents of a power of one variable. -/
theorem exponentTotal_single {μ : ℕ} (i : Fin μ) (k : ℤ) : exponentTotal μ (Pi.single i k) = k := by
  simp [exponentTotal]

/-- For a closed braid with at least two components, the quotient `Burau.alexanderQuotient` is, up
to a unit, `t - 1` times the multivariable Alexander polynomial with all variables equal to `t`. -/
theorem associated_alexanderQuotient_of_isMultivariable {n N : ℕ} (hn : 0 < n) (hN : 2 ≤ N)
    {w : List (Fin (N - 1) × Bool)} {f : Fin (n + 1) → Fin N}
    {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} (hC : Braid.IsClosedBraidFrom w f C)
    {D : AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ)}
    (hD : C.toSphere.IsMultivariableAlexanderPolynomial D) :
    Associated (alexanderQuotient (Braid.BraidGroup.mk N (FreeGroup.mk w)))
      ((T 1 - 1) * AddMonoidAlgebra.mapDomain (exponentTotal (n + 1)) D : ℤ[T;T⁻¹]) := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have := C.toSphere.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty C.toSphere.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := C.toSphere.exists_monoidHom_meridian x
  obtain ⟨E, hE⟩ := hC.exists_mulEquiv_presentedGroup_isMeridian_of_two_le hN x
  have := AddMonoidAlgebra.isGCDMonoid_int_pi (n + 1)
  have := AddMonoidAlgebra.isNoetherianRing_int_pi (n + 1)
  have hord : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ))
      (Alexander.MultiModule ψ hψ) D := by
    obtain ⟨D₁, hD₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ))
      (M := Alexander.MultiModule ψ hψ)
    exact hD₁.of_associated (hD.associated_sphere ⟨x, ψ, hψ, hker, hmer, hD₁⟩).symm
  -- the colours of the strands
  have hcol : ∀ c k, (Braid.strandPerm w).SameCycle (f c) k →
      ψ (E (PresentedGroup.of k)) = Multiplicative.ofAdd (-Pi.single c (1 : ℤ)) := fun c k hc => by
    have h := hmer _ _ (hE c k hc)
    rw [map_inv, inv_eq_iff_eq_inv] at h
    exact h
  obtain ⟨c₀, hc₀, -⟩ := hC.1 0
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨c₁, hc₁⟩ := exists_ne c₀
  have h₀ := hcol c₀ 0 hc₀
  have hadj := associated_adjugate_one_sub_foxMatrix w E ψ hψ hord 0 (f c₁) (by
    rw [h₀, hcol c₁ _ (Equiv.Perm.SameCycle.refl _ _), toAdd_ofAdd, toAdd_ofAdd]
    exact AddMonoidAlgebra.isRelPrime_single_neg_sub_one hc₁.symm)
  -- all variables set to one
  have hχ : (AddMonoidHom.toMultiplicative (exponentTotal (n + 1))).comp
      (ψ.comp (E.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w))))) =
        FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ) := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    obtain ⟨c, hc, -⟩ := hC.1 k
    rw [FreeGroup.lift_apply_of]
    change Multiplicative.ofAdd (exponentTotal (n + 1) (ψ (E (PresentedGroup.of k))).toAdd) = _
    rw [hcol c k hc, toAdd_ofAdd, map_neg, exponentTotal_single]
  have hrep : ((rep (tUnit ^ (-1 : ℤ)) 1 (N + 1) (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w)) :
      (Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ[T;T⁻¹])ˣ) : Matrix (Fin (N + 1)) (Fin (N + 1))
        ℤ[T;T⁻¹]) = (AddMonoidAlgebra.mapDomainRingHom ℤ (exponentTotal (n + 1))).mapMatrix
      (foxMatrix w (ψ.comp (E.toMonoidHom.comp
        (PresentedGroup.mk (Set.range (Braid.artinRelator w)))))) := by
    rw [← foxMatrix_comp, hχ, ← laurentMatrix_artinWordEquiv]
    rfl
  have hleft : AddMonoidAlgebra.mapDomainRingHom ℤ (exponentTotal (n + 1))
      ((1 - foxMatrix w (ψ.comp (E.toMonoidHom.comp
        (PresentedGroup.mk (Set.range (Braid.artinRelator w)))))).adjugate 0 0) =
      alex (tUnit ^ (-1 : ℤ)) 1 (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w)) := by
    rw [alex_eq_adjugate, hrep,
      ← map_one (AddMonoidAlgebra.mapDomainRingHom ℤ (exponentTotal (n + 1))).mapMatrix, ← map_sub,
      ← RingHom.map_adjugate]
    rfl
  have hinv : alex (tUnit ^ (-1 : ℤ)) 1 (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w)) =
      invert (alex tUnit 1 (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w))) := by
    have h := alex_map ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] _) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) tUnit 1
      (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w))
    have hu : Units.map (((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] _) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) :
        ℤ[T;T⁻¹] →* _) tUnit = tUnit ^ (-1 : ℤ) := by
      apply Units.ext
      rw [Units.coe_map, tUnit_zpow_val]
      exact invert_T 1
    rw [hu, map_one] at h
    exact h.symm
  have hmap := hadj.map (AddMonoidAlgebra.mapDomainRingHom ℤ (exponentTotal (n + 1)))
  rw [hleft, hinv, invert_alex, map_mul, map_sub, map_one, h₀, toAdd_ofAdd,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_neg,
    exponentTotal_single] at hmap
  have h1 : Associated ((T (-1) - 1 : ℤ[T;T⁻¹])) (T 1 - 1) := by
    refine ⟨-tUnit, ?_⟩
    rw [Units.val_neg, tUnit_val, mul_neg, sub_mul, ← T_add, one_mul, neg_sub]
    simp
  rw [alexanderQuotient_eq]
  exact (associated_unit_mul_left _ _ ((isUnit_one.neg).pow _)).trans
    ((associated_unit_mul_left _ _ (Units.isUnit _)).symm.trans (hmap.trans (h1.mul_right _)))

/-- The Alexander polynomials of a link are those that differ from a given one by a unit. -/
theorem isAlexanderPolynomial_iff_associated {μ : ℕ} (hμ : μ ≠ 0)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ} {Δ₀ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial L Δ₀) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔ Associated Δ Δ₀ := by
  obtain ⟨x, m, k, r, e, he, hE⟩ := h
  rw [isAlexanderPolynomial_iff hμ e he, ← Ideal.span_singleton_eq_span_singleton]
  change (Alexander.laurentMatrix r _).elementaryIdeal 1 = _ at hE
  rw [hE]
  exact eq_comm

/-- **The multivariable Alexander polynomial with all variables equal.** The Alexander polynomials
of a link with at least two components are, up to units, `t - 1` times its multivariable Alexander
polynomial with all variables equal to `t`. -/
theorem isAlexanderPolynomial_iff_of_isMultivariable {n : ℕ} (hn : 0 < n)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    {D : AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ)} (hD : L.IsMultivariableAlexanderPolynomial D)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔
      Associated Δ ((T 1 - 1) * AddMonoidAlgebra.mapDomain (exponentTotal (n + 1)) D) := by
  obtain ⟨N, w, f, C, hN, hC, hL⟩ := Knot.Link.exists_isClosedBraidFrom_isotopic_toSphere hn L
  have hβ : Braid.IsClosure (Braid.BraidGroup.mk N (FreeGroup.mk w)) C :=
    ⟨w, C, rfl, ⟨f, hC⟩, .refl _⟩
  have h := associated_alexanderQuotient_of_isMultivariable hn hN hC
    ((hL.isMultivariableAlexanderPolynomial_iff D).1 hD)
  rw [isAlexanderPolynomial_iff_associated (Nat.succ_ne_zero n)
    (isAlexanderPolynomial_of_isClosure hL hβ)]
  exact ⟨fun hΔ => hΔ.trans h, fun hΔ => hΔ.trans h.symm⟩

end ComparisonTheorems.LinkPolynomial
