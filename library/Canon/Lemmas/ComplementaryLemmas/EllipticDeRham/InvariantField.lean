import Canon.Lemmas.ComplementaryLemmas.EllipticDeRham.Charts
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The invariant vector field of a Weierstrass curve

On the chart where the `j`-th homogeneous coordinate is one, the cross product of the gradient of
the equation and of the `j`-th unit vector is a vector field. On an elliptic curve it does not
vanish: the one-forms on the chart are the multiples of the form on which its value is one.

## Main definitions

* `ComplementaryLemmas.EllipticDeRham.field`: the vector field, as a derivation.

## Main results

* `ComplementaryLemmas.EllipticDeRham.bijective_liftKaehlerDifferential`: the one-forms on a chart.
-/

open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme MvPolynomial
open scoped WeierstrassCurve.Projective Matrix

universe u

noncomputable section

namespace ComplementaryLemmas.EllipticDeRham

variable {R : Type u} [CommRing R] (W : Projective R) (j : Fin 3)

/-- The vector field on the space of homogeneous coordinates. -/
private def ambient (k : Fin 3) : MvPolynomial (Fin 3) R :=
  ((fun i => pderiv i W.polynomial) ⨯₃ Pi.single j 1) k

private theorem sum_ambient : ∑ k, ambient W j k * pderiv k W.polynomial = 0 :=
  (dotProduct_comm _ _).trans (dot_self_cross (fun i => pderiv i W.polynomial) _)

private theorem ambient_self : ambient W j j = 0 :=
  (single_one_dotProduct j _).symm.trans (dot_cross_self (fun i => pderiv i W.polynomial) _)

/-- The derivation along the vector field on the space of homogeneous coordinates. -/
private def ambientField : Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R) :=
  ∑ k, ambient W j k • pderiv k

private theorem ambientField_apply (p : MvPolynomial (Fin 3) R) :
    ambientField W j p = ∑ k, ambient W j k * pderiv k p := by
  simp only [ambientField, Fin.sum_univ_three, Derivation.add_apply, Derivation.smul_apply,
    smul_eq_mul]

private theorem ambientField_mem {x : MvPolynomial (Fin 3) R}
    (hx : x ∈ Ideal.span (Set.range (chartRelation W j))) :
    ambientField W j x ∈ Ideal.span (Set.range (chartRelation W j)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact (ambientField_apply W j _).trans (sum_ambient W j) ▸ Submodule.zero_mem _
    · have h : ambientField W j (X j - 1) = 0 := by
        rw [map_sub, Derivation.map_one_eq_zero, sub_zero, ambientField_apply,
          Finset.sum_eq_single j (fun k _ hk => by rw [pderiv_X_of_ne hk.symm, mul_zero]) (by simp),
          ambient_self, zero_mul]
      exact h ▸ Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x hx hx' =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a hx') (Ideal.mul_mem_right _ _ hx)

private theorem mk_ambientField (x : MvPolynomial (Fin 3) R)
    (hx : Ideal.Quotient.mkₐ R (Ideal.span (Set.range (chartRelation W j))) x = 0) :
    Ideal.Quotient.mkₐ R (Ideal.span (Set.range (chartRelation W j))) (ambientField W j x) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (ambientField_mem W j (Ideal.Quotient.eq_zero_iff_mem.1 hx))

/-- The invariant vector field of a Weierstrass curve on a chart. -/
def field : Derivation R (ChartRing W j) (ChartRing W j) :=
  (ambientField W j).liftOfSurjective (Ideal.Quotient.mkₐ_surjective R _) (mk_ambientField W j)

/-- The partial derivatives of the equation on a chart. -/
def gradient (k : Fin 3) : ChartRing W j := aeval (chartCoord W j) (pderiv k W.polynomial)

/-- The values of the vector field on the coordinates. -/
theorem field_chartCoord (k : Fin 3) :
    field W j (chartCoord W j k) = (gradient W j ⨯₃ Pi.single j 1) k := by
  refine ((ambientField W j).liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective R _)
    (mk_ambientField W j) (X k)).trans ?_
  rw [ambientField_apply, Finset.sum_eq_single k
    (fun i _ hi => by rw [pderiv_X_of_ne hi.symm, mul_zero]) (by simp), pderiv_X_self, mul_one]
  refine (mk_eq_aeval W j _).trans ?_
  have h (i : Fin 3) : aeval (chartCoord W j) ((Pi.single j 1 : Fin 3 → MvPolynomial (Fin 3) R) i) =
      (Pi.single j 1 : Fin 3 → ChartRing W j) i := by
    by_cases hi : i = j
    · rw [hi, Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
  simp only [ambient, cross_apply, gradient]
  fin_cases k <;> simp [h]

private theorem chain_rule {A M : Type*} [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
    [Module R M] (D : Derivation R A M) (P : Fin 3 → A) (p : MvPolynomial (Fin 3) R) :
    D (aeval P p) = ∑ k, aeval P (pderiv k p) • D (P k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h (k : Fin 3) : aeval P (pderiv k (p * X i)) • D (P k) =
        (aeval P p * if k = i then 1 else 0) • D (P k) + P i • aeval P (pderiv k p) • D (P k) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X,
        add_smul, mul_smul (P i), pderiv_X, Pi.single_apply, apply_ite (aeval P), map_one, map_zero]
      simp only [eq_comm]
    have hs : ∑ k, (aeval P p * if k = i then 1 else 0) • D (P k) = aeval P p • D (P i) := by
      simp
    simp only [h, Finset.sum_add_distrib]
    rw [map_mul, aeval_X, D.leibniz, hp, Finset.smul_sum, hs]

section Elliptic

private theorem eq_or (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

private theorem cross_smul_sum {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {j : Fin 3} {g α : Fin 3 → A} {d : Fin 3 → M} (hα : α j = 0) (h : ∑ k, α k * g k = 1)
    (hj : d j = 0) (hg : ∑ k, g k • d k = 0) (k : Fin 3) :
    (g ⨯₃ Pi.single j 1) k • ∑ i, (α ⨯₃ Pi.single j 1) i • d i = d k := by
  simp only [Fin.sum_univ_three, cross_apply] at h hg ⊢
  obtain rfl | rfl | rfl := eq_or j <;> obtain rfl | rfl | rfl := eq_or k <;>
    simp only [hα, hj, zero_mul, zero_add, add_zero, smul_zero] at h hg <;>
      simp [hj]
  · linear_combination (norm := module) h • d 1 - α 1 • hg
  · linear_combination (norm := module) h • d 2 - α 2 • hg
  · linear_combination (norm := module) h • d 0 - α 0 • hg
  · linear_combination (norm := module) h • d 2 - α 2 • hg
  · linear_combination (norm := module) h • d 0 - α 0 • hg
  · linear_combination (norm := module) h • d 1 - α 1 • hg

private theorem adjoin_chartCoord :
    Algebra.adjoin R (Set.range (chartCoord W j)) = (⊤ : Subalgebra R (ChartRing W j)) := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨p, (mk_eq_aeval W j p).symm⟩

variable [W.IsElliptic]

/-- On a chart of an elliptic curve the partial derivatives of the equation in the other coordinates
have no common zero. -/
theorem exists_combination :
    ∃ α : Fin 3 → ChartRing W j, α j = 0 ∧ ∑ k, α k * gradient W j k = 1 := by
  suffices ∀ a ∈ Ideal.span (gradient W j '' {k | k ≠ j}),
      ∃ α : Fin 3 → ChartRing W j, α j = 0 ∧ ∑ k, α k * gradient W j k = a from
    this 1 ((span_pderiv_eq_top W j : Ideal.span (gradient W j '' {k | k ≠ j}) = ⊤) ▸ trivial)
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨Pi.single k 1, Pi.single_eq_of_ne hk.symm _, by simp [Pi.single_apply]⟩
  | zero => exact ⟨0, rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨α, hα, rfl⟩ := hx
    obtain ⟨β, hβ, rfl⟩ := hy
    exact ⟨α + β, by rw [Pi.add_apply, hα, hβ, add_zero], by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    exact ⟨a • α, by rw [Pi.smul_apply, hα, smul_zero], by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]⟩

/-- **The one-forms on a chart of an elliptic curve** are determined by their values on the
invariant vector field, which can be all functions. -/
theorem bijective_liftKaehlerDifferential :
    Function.Bijective (field W j).liftKaehlerDifferential := by
  obtain ⟨α, hα, h⟩ := exists_combination W j
  let d (k : Fin 3) := KaehlerDifferential.D R (ChartRing W j) (chartCoord W j k)
  let ω := ∑ k, (α ⨯₃ Pi.single j 1) k • d k
  have hω : (field W j).liftKaehlerDifferential ω = 1 := by
    simp only [ω, d, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
      field_chartCoord]
    refine (cross_dot_cross α _ (gradient W j) _).trans ?_
    rw [dotProduct_single_one, dotProduct_single_one, hα, zero_mul, sub_zero, Pi.single_eq_same,
      mul_one]
    exact h
  have hj : d j = 0 := by
    simp only [d, chartCoord_self, Derivation.map_one_eq_zero]
  have hg : ∑ k, gradient W j k • d k = 0 := by
    refine (chain_rule _ _ W.polynomial).symm.trans ?_
    rw [(equation_iff_aeval W _).1 (equation_chartCoord W j), map_zero]
  have key : (LinearMap.toSpanSingleton (ChartRing W j) _ ω) ∘ₗ
      (field W j).liftKaehlerDifferential = .id := by
    refine Derivation.liftKaehlerDifferential_unique _ _
      (Derivation.ext_of_adjoin_eq_top _ (adjoin_chartCoord W j) ?_)
    rintro _ ⟨k, rfl⟩
    change (field W j).liftKaehlerDifferential (KaehlerDifferential.D _ _ _) • ω = d k
    rw [Derivation.liftKaehlerDifferential_comp_D, field_chartCoord]
    exact cross_smul_sum hα h hj hg k
  refine ⟨fun x y hxy => ?_, fun a => ⟨a • ω, by rw [map_smul, hω, smul_eq_mul, mul_one]⟩⟩
  rw [← LinearMap.id_apply (R := ChartRing W j) x, ← LinearMap.id_apply (R := ChartRing W j) y,
    ← key, LinearMap.comp_apply, LinearMap.comp_apply, hxy]

end Elliptic

end ComplementaryLemmas.EllipticDeRham
