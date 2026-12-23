/-
Rational descent for relations among chord diagrams.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.StrandChord.RationalPart

/-!
# Rational descent for relations among chord diagrams

The relations among chord diagrams, the four-term relations and the one-term relations, have
integer coefficients. Hence a combination of chord diagrams with rational coefficients that is a
relation over the complex numbers is already a relation over the rational numbers: a
`ℚ`-linear form on `ℂ` with the value `1` at `1`, applied coefficient by coefficient, carries
the complex relations to rational ones and fixes the combination.

## Main statements

* `ChordDiagram.sum_smul_mem_of_reducedSpace_eq_zero`: a function `f` on the chord diagrams with
  values in a rational vector space, whose four-term combinations and whose values at the
  diagrams with an isolated chord lie in a subspace `N`, sends every rational combination of
  diagrams that vanishes in the space of unframed chord diagrams over `ℂ` into `N`.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {n : ℕ}

/-- The class of a complex multiple of a diagram, in the space of unframed chord diagrams over
the complex numbers. -/
theorem ReducedSpace.mk_single (D : OnCircles n) (z : ℂ) :
    (Submodule.Quotient.mk (single D z) : ReducedSpace ℂ n) = z • ReducedSpace.of ℂ D := by
  have h : (single D z : OnCircles n →₀ ℂ) = z • single D 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h]
  rfl

/-- Rational descent for relations among chord diagrams. Let `f` be a function on the chord
diagrams on `n` circles with values in a rational vector space `M`, and `N` a subspace of `M`
that contains the four-term combinations of the values of `f` and the values of `f` at the
diagrams with an isolated chord. If a combination of chord diagrams with rational coefficients
is zero in the space of unframed chord diagrams over the complex numbers, then the same
combination of the values of `f` lies in `N`. -/
theorem sum_smul_mem_of_reducedSpace_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : OnCircles n → M) (N : Submodule ℚ M)
    (h4 : ∀ (w : Fin n → List ℕ) (a b : ℕ) (c₁ c₂ : Fin n) (i₁ i₂ : ℕ)
      (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
      (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b)),
      (w c₁)[i₁]? = some a → (w c₂)[i₂]? = some a → (c₁, i₁) ≠ (c₂, i₂) →
        f (OnCircles.mk _ h₁) - f (OnCircles.mk _ h₂) + f (OnCircles.mk _ h₃)
          - f (OnCircles.mk _ h₄) ∈ N)
    (h1 : ∀ D : OnCircles n, D.HasIsolatedChord → f D ∈ N)
    (c : OnCircles n →₀ ℚ)
    (hc : (c.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) = 0) :
    (c.sum fun D q => q • f D) ∈ N := by
  obtain ⟨ρ, hρ⟩ := StrandChord.exists_rat_linear_form_complex
  -- the rational linear map that sends a complex multiple `z • D` of a diagram to `ρ z • f D`
  let G : (OnCircles n →₀ ℂ) →ₗ[ℚ] M :=
    Finsupp.lsum ℚ fun D => (LinearMap.toSpanSingleton ℚ M (f D)).comp ρ
  have hG : ∀ (D : OnCircles n) (z : ℂ), G (single D z) = ρ z • f D := fun D z => by
    simp only [G, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
  -- it sends the complex multiples of the relations into `N`
  have hrel : ∀ y ∈ fourTerm ℂ n ⊔ oneTerm ℂ n, ∀ z : ℂ, G (z • y) ∈ N := by
    intro y hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
    intro z
    have h4' : ∀ z : ℂ, G (z • y₁) ∈ N := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy₁
      · rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩ z
        simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub,
          map_add, hG]
        rw [← smul_sub, ← smul_add, ← smul_sub]
        exact N.smul_mem _ (h4 w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne)
      · intro z
        rw [smul_zero, map_zero]
        exact N.zero_mem
      · intro u v _ _ hu hv z
        rw [smul_add, map_add]
        exact N.add_mem (hu z) (hv z)
      · intro d u _ hu z
        rw [smul_smul]
        exact hu (z * d)
    have h1' : ∀ z : ℂ, G (z • y₂) ∈ N := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy₂
      · rintro _ ⟨D, hD, rfl⟩ z
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, hG]
        exact N.smul_mem _ (h1 D hD)
      · intro z
        rw [smul_zero, map_zero]
        exact N.zero_mem
      · intro u v _ _ hu hv z
        rw [smul_add, map_add]
        exact N.add_mem (hu z) (hv z)
      · intro d u _ hu z
        rw [smul_smul]
        exact hu (z * d)
    rw [smul_add, map_add]
    exact N.add_mem (h4' z) (h1' z)
  -- the combination, with its coefficients in `ℂ`, is a relation
  have hx : (∑ D ∈ c.support, single D (algebraMap ℚ ℂ (c D)) : OnCircles n →₀ ℂ) ∈
      fourTerm ℂ n ⊔ oneTerm ℂ n := by
    refine (Submodule.Quotient.mk_eq_zero _).1 ?_
    have h := map_sum (Submodule.mkQ (fourTerm ℂ n ⊔ oneTerm ℂ n))
      (fun D => single D (algebraMap ℚ ℂ (c D))) c.support
    exact (h.trans (Finset.sum_congr rfl fun D _ => ReducedSpace.mk_single D _)).trans hc
  have hGx := hrel _ hx 1
  rw [one_smul, map_sum] at hGx
  rw [Finsupp.sum]
  convert hGx using 1
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [hG, Algebra.algebraMap_eq_smul_one, map_smul, hρ, smul_eq_mul, mul_one]

end ChordDiagram

end
