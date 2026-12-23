/-
Witnesses for the tests of clasp presentations, clasp forms and twist forms: the two bases of the
algebra of functions on ℤ/2 × ℤ/2 read in the whole algebra, the pairing dual to them, a linear
form.
-/
import Canon.Lemmas.Hadic.QuadFun
import Canon.Lemmas.Hadic.QuadSub

/-!
# The two bases of the functions on `ℤ/2 × ℤ/2`, the dual pairing, a linear form

In the algebra `Hadic.QuadFun k` of the functions on the group `ℤ/2 × ℤ/2` with values in
`k⟦X⟧`, with the indicator functions `δ_a` (`Hadic.QuadFun.dirac`) and the characters
`χ_a(b) = (-1)^(a₁ b₂ + a₂ b₁)` (`Hadic.QuadFun.chi`):

* `Hadic.quadDirac k`, `Hadic.quadChi k`: the two families, as elements of the subalgebra `⊤`;
  each is a topological basis (`Hadic.isTopologicalBasis_quadDirac`,
  `Hadic.isTopologicalBasis_quadChi`, the second when `k` is a `ℚ`-algebra);
* `Hadic.quadPairing k`: the bilinear form `⟨x, y⟩ = (1/4) ∑ χ_b(a) x(b) y(a)`, which is
  `∑ x''(a) y(a)` for `x = ∑ x''(a) • χ_a` (`Hadic.quadPairing_apply`), and
  `Hadic.quadClaspForm k`, the same form on the closure of `⊤` and on `⊤`;
* `Hadic.not_isTopologicalBasis_smul_X`: the `h`-multiples of four functions are no topological
  basis;
* `Hadic.quadTwist k`: the linear form `y ↦ (1/2) ∑ (-1)^(a₁ a₂) y(a)`.
-/

open PowerSeries TensorProduct

namespace Hadic

open Quad QuadFun

variable (k : Type*) [CommRing k]

/-- The indicator functions `δ_a`, as elements of the subalgebra `⊤`. -/
noncomputable def quadDirac (a : Quad) : (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) :=
  ⟨Pi.single a 1, Algebra.mem_top⟩

/-- The characters `χ_a`, as elements of the subalgebra `⊤`. -/
noncomputable def quadChi (a : Quad) : (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) :=
  ⟨fun b => (((-1) ^ (a.1.val * b.2.val) * (-1) ^ (b.1.val * a.2.val) : ℤ) : k⟦X⟧),
    Algebra.mem_top⟩

/-- The indicator functions are a topological basis of the algebra of functions. -/
theorem isTopologicalBasis_quadDirac : IsTopologicalBasis k (quadDirac k) := by
  have h := isTopologicalBasis_of_linearEquiv_pi k
    (Subalgebra.topEquiv (R := k⟦X⟧) (A := QuadFun k)).symm.toLinearEquiv
  have e : (fun a : Quad => (Subalgebra.topEquiv (R := k⟦X⟧) (A := QuadFun k)).symm.toLinearEquiv
      (Pi.single a 1)) = quadDirac k := funext fun a => Subtype.ext rfl
  rwa [e] at h

/-- The `h`-multiples of four functions are not a topological basis of the algebra of functions:
their combinations vanish at `h = 0`, and the unit does not. -/
theorem not_isTopologicalBasis_smul_X [Nontrivial k]
    (e : Quad → (⊤ : Subalgebra k⟦X⟧ (QuadFun k))) :
    ¬ IsTopologicalBasis k fun a => (X : k⟦X⟧) • e a := by
  intro h
  have := h.isAdicComplete
  obtain ⟨a, ⟨-, ha⟩, -⟩ := h.existsUnique_coord 1
  have h1 := (hasSum_sum k fun i => a i • (X : k⟦X⟧) • e i).unique k ha
  simp only [smul_comm (a _) (X : k⟦X⟧), ← Finset.smul_sum] at h1
  exact X_smul_ne_one k _ (congrArg Subtype.val h1)

variable [Algebra ℚ k]

/-- The characters are a topological basis of the algebra of functions. -/
theorem isTopologicalBasis_quadChi : IsTopologicalBasis k (quadChi k) := by
  have h := isTopologicalBasis_of_linearEquiv_pi k ((fourierEquiv k).trans
    (Subalgebra.topEquiv (R := k⟦X⟧) (A := QuadFun k)).symm.toLinearEquiv)
  have e : (fun a : Quad => ((fourierEquiv k).trans
      (Subalgebra.topEquiv (R := k⟦X⟧) (A := QuadFun k)).symm.toLinearEquiv)
      (Pi.single a 1)) = quadChi k := funext fun a => Subtype.ext (by
    change fourierEquiv k (dirac k a) = chi k a
    exact fourierEquiv_dirac k a)
  rwa [e] at h

/-- The combination of the characters with coefficients `a` is the Fourier transform of `a`. -/
theorem hasSum_smul_quadChi (a : Quad → k⟦X⟧) :
    HasSum k (fun i => a i • (quadChi k i : QuadFun k)) (fourierEquiv k a) := by
  have h := hasSum_sum k fun i => a i • chi k i
  rwa [← fourier_eq_sum] at h

/-- The bilinear form `⟨x, y⟩ = (1/4) ∑ χ_b(a) x(b) y(a)` on the functions on `ℤ/2 × ℤ/2`: it is
`∑ x''(a) y(a)`, where `x = ∑ x''(a) • χ_a`, the coefficients of `x` in the characters being
those of its inverse Fourier transform. -/
noncomputable def quadPairing : QuadFun k →ₗ[k⟦X⟧] QuadFun k →ₗ[k⟦X⟧] k⟦X⟧ :=
  ∑ a : Quad, ∑ b : Quad, ((C (algebraMap ℚ k 4⁻¹) : k⟦X⟧) *
      (((-1) ^ (a.1.val * b.2.val) * (-1) ^ (b.1.val * a.2.val) : ℤ) : k⟦X⟧)) •
    (LinearMap.mul k⟦X⟧ k⟦X⟧).compl₁₂ (LinearMap.proj b : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)
      (LinearMap.proj a : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)

theorem quadPairing_apply (x y : QuadFun k) :
    quadPairing k x y = ∑ a, (fourierEquiv k).symm x a * y a := by
  have h : ∀ a : Quad, (fourierEquiv k).symm x a =
      (C (algebraMap ℚ k 4⁻¹) : k⟦X⟧) * ∑ b, x b * (chiSgn b a : k⟦X⟧) := fun a => by
    change ((C (algebraMap ℚ k 4⁻¹) : k⟦X⟧) • fourier k x) a = _
    rw [Pi.smul_apply, fourier_apply, smul_eq_mul]
  simp only [quadPairing, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.proj_apply, smul_eq_mul, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : (((-1) ^ (a.1.val * b.2.val) * (-1) ^ (b.1.val * a.2.val) : ℤ) : k⟦X⟧) =
      (chiSgn b a : k⟦X⟧) := congrArg Int.cast (mul_comm _ _)
  rw [e]
  ring

/-- The form `quadPairing`, read on the closure of the subalgebra `⊤` and on `⊤`. -/
noncomputable def quadClaspForm :
    closure k (Subalgebra.toSubmodule (⊤ : Subalgebra k⟦X⟧ (QuadFun k))) →ₗ[k⟦X⟧]
      (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) →ₗ[k⟦X⟧] k⟦X⟧ :=
  (quadPairing k).compl₁₂ (Submodule.subtype _)
    (⊤ : Subalgebra k⟦X⟧ (QuadFun k)).val.toLinearMap

/-- The linear form `y ↦ (1/2) ∑ (-1)^(a₁ a₂) y(a)` on the functions on `ℤ/2 × ℤ/2`. -/
noncomputable def quadTwist : (⊤ : Subalgebra k⟦X⟧ (QuadFun k)) →ₗ[k⟦X⟧] k⟦X⟧ :=
  (∑ a : Quad, ((C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) * (((-1) ^ (a.1.val * a.2.val) : ℤ) : k⟦X⟧)) •
      (LinearMap.proj a : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)) ∘ₗ
    (⊤ : Subalgebra k⟦X⟧ (QuadFun k)).val.toLinearMap

theorem quadTwist_apply (y : (⊤ : Subalgebra k⟦X⟧ (QuadFun k))) :
    quadTwist k y = ∑ a, (C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) * ribbon k a * (y : QuadFun k) a := by
  simp only [quadTwist, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rfl

end Hadic
