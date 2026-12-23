/-
Period vectors of the exponent of a fibre integral.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Periods
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExpansion

/-!
# The fibre integral keeps period vectors

Write a period vector of a quadratic solution as a vector of the image, a vector of the Lagrangian
and a combination of the representing vectors of the derivatives along the Lagrangian.  The last do
not pair with closed fields and residual vectors, and the second is the shift of the fibre
integral, so the first is a period vector of the exponent of the fibre integral.

## Main results

* `BVBFV.IsPeriodVector.exists_fibreExponent`
-/

open scoped Manifold ContDiff
open Module Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {n : ℕ} {P : PolarisedManifold n}
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
  {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g} {v : GradedBasis V}

/-- The boundary derivative of a closed field of `∂₂M` pairs to zero. -/
theorem sum_apply_boundaryDerivative_of_closed (hS : S ∈ formalFunctionals _ ℂ) {p : ℕ}
    (ψ : formsOn P P.bPart p) (hψ : Manifold.extDeriv (𝓡 n) ψ.1 = 0)
    (x : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    (((boundaryDerivative (V := V) P).apply ⟨Sum.inr (Sum.inr p), ψ⟩).map
      fun z => S [x, z]).sum = 0 := by
  have h0 : formsOnDeriv P P.bPart P.isClopen_aPart.compl p ψ = 0 := Subtype.ext hψ
  simp only [GradedMap.apply, boundaryDerivative, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have h' : (((((n : ℤ) - 1 - p).negOnePow : ℤˣ) : ℤ) •
      formsOnDeriv P P.bPart P.isClopen_aPart.compl p) ψ = 0 := by
    rw [LinearMap.smul_apply, h0, smul_zero]
  refine (congrArg (fun a : formsOn P P.bPart (p + 1) =>
    S [x, ⟨Sum.inr (Sum.inr (p + 1)), a⟩]) h').trans ?_
  let z : formsOn P P.bPart (p + 1) := 0
  have h : S [x, ⟨Sum.inr (Sum.inr (p + 1)), z + z⟩] = S [x, ⟨Sum.inr (Sum.inr (p + 1)), z⟩] +
      S [x, ⟨Sum.inr (Sum.inr (p + 1)), z⟩] := hS.1 [x] [] (Sum.inr (Sum.inr (p + 1))) z z
  rw [show z + z = z from add_zero (0 : formsOn P P.bPart (p + 1))] at h
  show S [x, ⟨Sum.inr (Sum.inr (p + 1)), z⟩] = 0
  linear_combination -h

/-- **The fibre integral keeps period vectors.**  On the part of the image in the kernel of the
residual part the new vector has the pairings of the old one. -/
theorem IsPeriodVector.exists_fibreExponent (hb : IsOddSymplectic b)
    (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g))) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S) (had : IsAdapted b Φ L u e f v)
    (hres : ∀ g k (x : V g) (y : V k),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
        Complex.I / ħ * (Q g k x y : ℂ))
    {q : Matrix (Fin m) (Fin m) ℝ} (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2)
    {d : ℕ} {φ : formsOn P P.aPart d}
    {ξ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin d]→L[ℝ] ℝ} {w : V (1 - (d : ℤ))}
    (hw : IsPeriodVector ħ S φ ξ w) :
    ∃ w₀ : V₀ (1 - (d : ℤ)),
      IsPeriodVector ħ (fibreExponent S Φ e q ħ) φ ξ w₀ ∧
      ∀ (g : ℤ) (y : V₀ g), (∀ k (z : V k),
          S [leftPoint (boundaryFields P) (Φ g y), leftPoint (boundaryFields P) z] = 0) →
        b g (1 - (d : ℤ)) (Φ g y) w = b g (1 - (d : ℤ)) (Φ g y) (Φ _ w₀) := by
  classical
  have hqS : ∀ r s, S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) (e s).2] =
      Complex.I / ħ * (q r s : ℂ) := fun r s => by rw [hq, hres]
  choose U hU using fun r => hb.exists_representing h.degree hres (e r).2
  obtain ⟨w₀, α, hexp⟩ := had.exists_expansion hb hL hħ h.degree hdet hqS U hU w
  -- the representing vectors do not pair with closed entries
  have hzero : ∀ (r : Fin m) (y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point),
      (((boundaryDerivative P).apply y).map
        fun z => S [leftPoint (boundaryFields P) (e r).2, z]).sum = 0 →
      S [y, leftPoint (boundaryFields P) (U r)] = 0 := fun r y hy => by
    rw [h.sum_derivative_eq hb hħ (hU r) y] at hy
    rw [show S [y, leftPoint (boundaryFields P) (U r)] = _ from h.mem.2.2 [] [] _ _,
      show S ([] ++ [leftPoint (boundaryFields P) (U r), y]) = 0 from
        (mul_eq_zero.1 hy).resolve_left (pow_ne_zero _ (by norm_num)), mul_zero]
  have hres0 : ∀ (r : Fin m) (g : ℤ) (z : V g),
      S [leftPoint (boundaryFields P) z, leftPoint (boundaryFields P) (U r)] = 0 :=
    fun r g z => hzero r _ rfl
  -- the expansion read by a derivative
  have key : ∀ (y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point),
      (∀ r, S [y, leftPoint (boundaryFields P) (U r)] = 0) →
      S [y, leftPoint (boundaryFields P) w] = S [y, leftPoint (boundaryFields P) (Φ _ w₀)] +
        ∑ r, (α r : ℂ) * S [y, leftPoint (boundaryFields P) (e r).2] := fun y hy => by
    refine (hexp fun j => entryRight h.mem y j).trans ?_
    rw [Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
      (show entryRight h.mem y _ (U r) = 0 from hy r), add_zero]
    rfl
  -- the shift of the two points is the Lagrangian part
  set φ₀ : ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point := ⟨Sum.inr (Sum.inl d), φ⟩
  set p₀ := leftPoint (boundaryFields P) w₀
  have hcrit : ∀ s, S [leftPoint (boundaryFields P) (e s).2, fibrePoint Φ φ₀] +
      S [leftPoint (boundaryFields P) (e s).2, fibrePoint Φ p₀] =
        -∑ r, (α r : ℂ) * (Complex.I / ħ * (q s r : ℂ)) := fun s => by
    have h1 := hw.1 _ (e s).2
    rw [key _ fun r => hres0 r _ _] at h1
    simp only [hqS] at h1
    rw [eq_neg_iff_add_eq_zero, ← h1, add_assoc]
    rfl
  have hα : ∀ r, liftCoeff S Φ e q ħ φ₀ r + liftCoeff S Φ e q ħ p₀ r = α r := fun r => by
    have hc : Complex.I * (ħ : ℂ) * (Complex.I / ħ) = -1 := by
      field_simp [Complex.ofReal_ne_zero.2 hħ]
      exact Complex.I_sq
    have h1 : ∀ j, ∑ s, (q⁻¹ r s : ℂ) * (q s j : ℂ) = if r = j then 1 else 0 := fun j => by
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul q (Ne.isUnit hdet)) r) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      split_ifs at h ⊢ <;> exact_mod_cast h
    simp only [liftCoeff, ← mul_add, ← Finset.sum_add_distrib, hcrit, Finset.mul_sum,
      mul_neg, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ s, -(Complex.I * ħ * ((q⁻¹ r s : ℂ) * ((α j : ℂ) * (Complex.I / ħ * (q s j : ℂ)))))
        = ∑ j, -(Complex.I * ħ * (Complex.I / ħ)) * (α j : ℂ) *
            ∑ s, (q⁻¹ r s : ℂ) * (q s j : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by simp [h1, hc]
  have hval : ∀ y : ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point,
      (∀ r, S [fibrePoint Φ y, leftPoint (boundaryFields P) (U r)] = 0) →
      fibreExponent S Φ e q ħ [y, φ₀] + fibreExponent S Φ e q ħ [y, p₀] =
        S [fibrePoint Φ y, fibrePoint Φ φ₀] +
          S [fibrePoint Φ y, leftPoint (boundaryFields P) w] := fun y hy => by
    rw [fibreExponent_pair' h.mem h.length h.degree hħ hdet hqS,
      fibreExponent_pair' h.mem h.length h.degree hħ hdet hqS, key _ hy, add_add_add_comm,
      ← Finset.sum_add_distrib, ← add_assoc]
    simp only [← add_mul, hα]
    rfl
  refine ⟨w₀, ⟨fun g z => ?_, fun p hp ψ hψ => ?_⟩, fun g y hy => ?_⟩
  · refine (hval (leftPoint (boundaryFields P) z) fun r => hres0 r _ _).trans ?_
    exact hw.1 g (Φ g z)
  · exact (hval ⟨Sum.inr (Sum.inr p), ψ⟩ fun r => hzero r _
      (sum_apply_boundaryDerivative_of_closed h.mem ψ hψ _)).trans (hw.2 p hp ψ hψ)
  · have hne : Complex.I / (ħ : ℂ) ≠ 0 :=
      div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
    have hyU : ∀ r, b g ((e r).1 - 1) (Φ g y) (U r) = 0 := fun r => by
      have h1 := hU r g (Φ g y)
      rw [show S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) (Φ g y)] = _
        from h.mem.2.2 [] [] _ _] at h1
      exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 (h1.symm.trans
        (mul_eq_zero_of_right _ (hy _ _)))).resolve_left hne)
    have hye : ∀ r, b g (e r).1 (Φ g y) (e r).2 = 0 := fun r => by
      have he := had.mem r
      rw [← (hL _).2] at he
      rw [hb.2.2.2.1]
      exact mem_orthogonal_iff.1 (Submodule.mem_inf.1 he).2 g _ ⟨y, rfl⟩
    have h1 := hexp fun j => (Algebra.linearMap ℝ ℂ).comp (b g j (Φ g y))
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, hyU, hye, map_zero, mul_zero,
      Finset.sum_const_zero, add_zero] at h1
    exact Complex.ofReal_injective h1

end BVBFV
