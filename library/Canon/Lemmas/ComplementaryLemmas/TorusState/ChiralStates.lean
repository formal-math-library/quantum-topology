/-
The chiral states of the free boson on the square torus.
-/
import Canon.Algebra.Vertex.FreeBoson.HigherGenus
import Canon.Lemmas.ComplementaryLemmas.TorusState.Cycles
import Canon.Lemmas.ComplementaryLemmas.TorusState.State

/-!
# The chiral states of the free boson on the square torus

On the torus `Σ = ℂ / (ℤ + iℤ)` with a puncture `Q` the free boson has chiral states `|Σ; p⟩`: a
current smeared against a function of `H⁰(Σ - Q)` annihilates them, and smeared against a mode of
the cycle `(m, n)` it acts by `m p + n (2πi)⁻¹ ∂/∂p`. The vacuum component is `exp (-π p²)`, so that
the sum over the momentum lattice is the classical partition function of the torus.

## Main results

* `ComplementaryLemmas.TorusState.exists_chiralStates`: the states of the current.
* `ComplementaryLemmas.TorusState.exists_antichiralStates`: those of the antiholomorphic current.
* `ComplementaryLemmas.TorusState.tsum_eq_classicalPartitionFunction`: the sum.
-/

open Complex MvPolynomial VertexOperator ComplementaryLemmas.Gaussian FreeBoson Manifold
open Manifold.SquareTorus (proj)
open scoped Real

noncomputable section

namespace ComplementaryLemmas.TorusState

attribute [local instance] EynardOrantin.Torus.riemannSurface

variable {E : LaurentSeries ℂ} {J : VertexOperator ℂ StateSpace}
  {q : StateSpace →ₗ[ℂ] MvPolynomial ℕ ℂ}

/-- The Gaussian states with the means `κ p`, normalised by `exp (-π p²)`. -/
def familyState (hE : IsOddSimplePole E) (κ : ℂ) (q : StateSpace →ₗ[ℂ] MvPolynomial ℕ ℂ) (p : ℂ) :
    Module.Dual ℂ StateSpace :=
  cexp (-π * p ^ 2) • (poleState hE (κ * p) ∘ₗ q)

/-- The values of the states. -/
theorem familyState_apply (hE : IsOddSimplePole E) (κ p : ℂ) (v : StateSpace) :
    familyState hE κ q p v = cexp (-π * p ^ 2) * poleState hE (κ * p) (q v) := rfl

/-- The dependence on `p`. -/
theorem hasDerivAt_familyState (hE : IsOddSimplePole E) (κ p : ℂ) (v : StateSpace) :
    HasDerivAt (fun p => familyState hE κ q p v) (-(2 * π * p) * familyState hE κ q p v +
      κ * (cexp (-π * p ^ 2) * poleState hE (κ * p) (constDer (Pi.single 0 1) (q v)))) p := by
  have h1 : HasDerivAt (fun p : ℂ => cexp (-π * p ^ 2)) (cexp (-π * p ^ 2) * (-π * (2 * p))) p := by
    simpa using ((hasDerivAt_pow 2 p).const_mul (-π : ℂ)).cexp
  have h2 : HasDerivAt (fun p : ℂ => κ * p) κ p := by
    simpa using (hasDerivAt_id p).const_mul κ
  have h3 := h1.fun_mul ((hasDerivAt_poleState hE (q v) (κ * p)).comp p h2)
  refine h3.congr_deriv ?_
  rw [familyState_apply, Function.comp_apply]
  ring

/-- The action of a smeared current on the family. -/
theorem familyState_smear (hE : IsOddSimplePole E)
    (hq : ∀ (f : LaurentSeries ℂ) (N : ℕ), (∀ i < -(N : ℤ), f.coeff i = 0) → ∀ v, q (smear J f v) =
      -((∑ k ∈ Finset.range N, f.coeff (-(k : ℤ) - 1) • X k) * q v + constDer (lowering f) (q v)))
    {κ a γ : ℂ} (hκ : κ ≠ 0) {G : LaurentSeries ℂ} (hG : IsMode E a γ G) (p : ℂ) (v : StateSpace) :
    familyState hE κ q p (smear J G v) =
      -(a / κ) * deriv (fun p => familyState hE κ q p v) p -
        (2 * π * a / κ + γ * E.coeff (-1) * κ) * p * familyState hE κ q p v := by
  obtain ⟨d, N, b, rfl, rfl⟩ := hG
  rw [(hasDerivAt_familyState hE κ p v).deriv, familyState_apply, poleState_smear hE hq,
    familyState_apply]
  field_simp
  ring

variable {c : BoundaryCoordinates SquareTorus 1} {s : ℂ}

/-- **The chiral states `|Σ; p⟩` of the free boson** on the square torus. The current smeared
against a mode of the cycle `(m, n)` acts on them by `m p + n (2πi)⁻¹ ∂/∂p`. -/
theorem exists_chiralStates (R : ℝ) (hs : s ≠ 0) (h0 : c.point 0 = 0)
    (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) : ∃ S : ℂ → Module.Dual ℂ StateSpace,
      (∀ p, S p (vertexState 0) = cexp (-π * p ^ 2)) ∧ (∀ v, Differentiable ℂ fun p => S p v) ∧
      (∀ p, ∀ f ∈ RiemannSurface.laurentSubspace c, ∀ v, S p (smear (current R) f v) = 0) ∧
      ∀ C, ∀ G ∈ RiemannSurface.integralCycleModes c intersection torusLoop C, ∀ p v,
        S p (smear (current R) G v) =
          C.1 * p * S p v + C.2 * ((2 * π * I)⁻¹ * deriv (fun p => S p v) p) := by
  obtain ⟨E, hE, hE1, hE0, hE2⟩ := exists_hasLaurentSeriesAt_thetaLogDeriv hs
  have hEp : IsOddSimplePole E := ⟨hE1 ▸ inv_ne_zero hs, hE0, hE2⟩
  have hpi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hκ : -(2 * π * I) * s ≠ 0 := mul_ne_zero (neg_ne_zero.2 hpi) hs
  have h1 := fun {a γ : ℂ} {G : LaurentSeries ℂ} => familyState_smear (J := current R)
    (q := leftPart) (a := a) (γ := γ) (G := G) hEp (fun f N hf v => leftPart_smear R f hf v) hκ
  refine ⟨familyState hEp (-(2 * π * I) * s) leftPart, fun p => ?_,
    fun v p => (hasDerivAt_familyState hEp _ p v).differentiableAt, fun p f hf v => ?_,
    fun C G hG p v => ?_⟩
  · rw [familyState_apply, leftPart, part_vertexState_zero, poleState_one, mul_one]
  · have h2 : RiemannSurface.laurentSubspace c ≤ LinearMap.ker
        (familyState hEp (-(2 * π * I) * s) leftPart p ∘ₗ LinearMap.applyₗ v ∘ₗ
          smearₗ (current R)) := by
      refine Submodule.span_le.2 ?_
      rintro F ⟨f, hf, hF⟩
      have h3 := h1 (isMode_of_mem_functionsRegularAway hs h0 hc hE hf hF) p v
      rw [zero_div, neg_zero, zero_mul, mul_zero, zero_div, zero_mul, zero_mul, add_zero, zero_mul,
        zero_mul, sub_zero] at h3
      exact h3
    exact h2 hf
  · rw [h1 (isMode_of_mem_integralCycleModes hs h0 hc hE hG), hE1, period]
    have h2 : C.2 * s / (-(2 * π * I) * s) = -(C.2 * (2 * π * I)⁻¹) := by field_simp
    have h3 : 2 * π * (C.2 * s) / (-(2 * π * I) * s) = C.2 * I := by
      rw [div_eq_iff hκ]
      linear_combination 2 * π * C.2 * s * I_sq
    have h4 : (C.1 + C.2 * I) / (2 * π * I) * s⁻¹ * (-(2 * π * I) * s) = -(C.1 + C.2 * I) := by
      field_simp
    rw [h2, h3, h4]
    ring

/-- The conjugate series has a simple pole and odd powers too. -/
theorem IsOddSimplePole.map_conj (hE : IsOddSimplePole E) :
    IsOddSimplePole (E.map (starRingEnd ℂ)) where
  coeff_neg_one_ne_zero := (map_ne_zero (starRingEnd ℂ)).2 hE.coeff_neg_one_ne_zero
  coeff_of_lt n hn := by rw [HahnSeries.map_coeff, hE.coeff_of_lt n hn, map_zero]
  coeff_of_even n hn := by rw [HahnSeries.map_coeff, hE.coeff_of_even n hn, map_zero]

/-- The conjugate modes are those of the conjugate series. -/
theorem IsMode.map_conj {a γ : ℂ} {G : LaurentSeries ℂ} (h : IsMode E a γ G) :
    IsMode (E.map (starRingEnd ℂ)) (starRingEnd ℂ a) (starRingEnd ℂ γ) (G.map (starRingEnd ℂ)) := by
  obtain ⟨d, N, b, rfl, rfl⟩ := h
  refine ⟨starRingEnd ℂ d, N, fun k => starRingEnd ℂ (b k), rfl, ?_⟩
  have h1 : ∀ (n : ℤ) (x : ℂ), (HahnSeries.single n x).map (starRingEnd ℂ) =
      HahnSeries.single n (starRingEnd ℂ x) := fun n x => by
    ext m
    by_cases hm : m = n
    · subst hm
      rw [HahnSeries.map_coeff, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    · rw [HahnSeries.map_coeff, HahnSeries.coeff_single_of_ne hm, HahnSeries.coeff_single_of_ne hm,
        map_zero]
  rw [← h1, ← h1]
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_add, HahnSeries.coeff_sum, map_add, map_sum,
    HahnSeries.coeff_smul, smul_eq_mul, map_mul, Laurent.coeff_iterate_derivative, map_prod,
    map_one, map_intCast, map_natCast]

/-- **The antiholomorphic chiral states** of the free boson on the square torus. The current smeared
against the conjugate of a mode of the cycle `(m, n)` acts on them by `m p - n (2πi)⁻¹ ∂/∂p`. -/
theorem exists_antichiralStates (R : ℝ) (hs : s ≠ 0) (h0 : c.point 0 = 0)
    (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) : ∃ S : ℂ → Module.Dual ℂ StateSpace,
      (∀ p, S p (vertexState 0) = cexp (-π * p ^ 2)) ∧ (∀ v, Differentiable ℂ fun p => S p v) ∧
      (∀ p, ∀ f ∈ RiemannSurface.laurentSubspace c, ∀ v,
        S p (smear (currentBar R) (f.map (starRingEnd ℂ)) v) = 0) ∧
      ∀ C, ∀ G ∈ RiemannSurface.integralCycleModes c intersection torusLoop C, ∀ p v,
        S p (smear (currentBar R) (G.map (starRingEnd ℂ)) v) =
          C.1 * p * S p v - C.2 * ((2 * π * I)⁻¹ * deriv (fun p => S p v) p) := by
  obtain ⟨E, hE, hE1, hE0, hE2⟩ := exists_hasLaurentSeriesAt_thetaLogDeriv hs
  have hEp : IsOddSimplePole E := ⟨hE1 ▸ inv_ne_zero hs, hE0, hE2⟩
  have hpi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hs' : starRingEnd ℂ s ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hs
  have hκ : 2 * π * I * starRingEnd ℂ s ≠ 0 := mul_ne_zero hpi hs'
  have h1 := fun {a γ : ℂ} {G : LaurentSeries ℂ} => familyState_smear (J := currentBar R)
    (q := rightPart) (a := a) (γ := γ) (G := G) hEp.map_conj (fun f N hf v =>
      rightPart_smear R f hf v) hκ
  refine ⟨familyState hEp.map_conj (2 * π * I * starRingEnd ℂ s) rightPart, fun p => ?_,
    fun v p => (hasDerivAt_familyState hEp.map_conj _ p v).differentiableAt, fun p f hf v => ?_,
    fun C G hG p v => ?_⟩
  · rw [familyState_apply, rightPart, part_vertexState_zero, poleState_one, mul_one]
  · have h2 : ∀ f, smear (currentBar R) f = smearₗ (currentBar R) f := fun f => rfl
    rw [h2]
    induction hf using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨f, hf, hF⟩ := hF
      have h3 := h1 (isMode_of_mem_functionsRegularAway hs h0 hc hE hf hF).map_conj p v
      rw [map_zero, zero_div, neg_zero, zero_mul, mul_zero, zero_div, zero_mul, zero_mul, add_zero,
        zero_mul, zero_mul, sub_zero] at h3
      exact h3
    | zero =>
      have h3 : (0 : LaurentSeries ℂ).map (starRingEnd ℂ) = 0 := by ext n; simp
      rw [h3, map_zero, LinearMap.zero_apply, map_zero]
    | add f g _ _ hf hg =>
      have h3 : (f + g).map (starRingEnd ℂ) = f.map (starRingEnd ℂ) + g.map (starRingEnd ℂ) := by
        ext n; simp
      rw [h3, map_add, LinearMap.add_apply, map_add, hf, hg, add_zero]
    | smul a f _ hf =>
      have h3 : (a • f).map (starRingEnd ℂ) = starRingEnd ℂ a • f.map (starRingEnd ℂ) := by
        ext n; simp
      rw [h3, map_smul, LinearMap.smul_apply, map_smul, hf, smul_zero]
  · rw [h1 (isMode_of_mem_integralCycleModes hs h0 hc hE hG).map_conj, HahnSeries.map_coeff, hE1,
      period]
    simp only [map_mul, map_div₀, map_add, map_inv₀, map_intCast, conj_I, conj_ofReal, map_ofNat]
    have h2 : C.2 * starRingEnd ℂ s / (2 * π * I * starRingEnd ℂ s) = C.2 * (2 * π * I)⁻¹ := by
      field_simp
    have h3 : 2 * π * (C.2 * starRingEnd ℂ s) / (2 * π * I * starRingEnd ℂ s) = -(C.2 * I) := by
      rw [div_eq_iff hκ]
      linear_combination 2 * π * C.2 * starRingEnd ℂ s * I_sq
    have h4 : (C.1 + C.2 * -I) / (2 * π * -I) * (starRingEnd ℂ s)⁻¹ *
        (2 * π * I * starRingEnd ℂ s) = -(C.1 - C.2 * I) := by
      field_simp
      ring
    rw [h2, h3, h4]
    ring

/-- A functional with these properties is a chiral state. -/
theorem mem_chiralStates {V X H : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [AddCommGroup H] {g : ℕ} {J : VertexOperator ℂ V}
    {c : BoundaryCoordinates X 1} {ι : H →+ H →+ ℤ} {loop : H → ℝ → X} {A : Fin g → H}
    {p : Fin g → ℂ} {S : Module.Dual ℂ V}
    (h0 : ∀ f ∈ RiemannSurface.laurentSubspace c, ∀ v, S (smear J f v) = 0)
    (h1 : ∀ i, ∀ G ∈ RiemannSurface.integralCycleModes c ι loop (A i), ∀ v,
      S (smear J G v) = p i * S v) : S ∈ chiralStates J c ι loop A p := by
  simp only [chiralStates, vacuumSpace, annihilatedStates, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
  exact ⟨fun f hf => LinearMap.ext (h0 f hf), fun i G hG => LinearMap.ext (h1 i G hG)⟩

/-- A functional with these properties is an antiholomorphic chiral state. -/
theorem mem_antichiralStates {V X H : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [AddCommGroup H] {g : ℕ} {J : VertexOperator ℂ V}
    {c : BoundaryCoordinates X 1} {ι : H →+ H →+ ℤ} {loop : H → ℝ → X} {A : Fin g → H}
    {p : Fin g → ℂ} {S : Module.Dual ℂ V} (h0 : ∀ f ∈ RiemannSurface.laurentSubspace c, ∀ v,
      S (smear J (f.map (starRingEnd ℂ)) v) = 0)
    (h1 : ∀ i, ∀ G ∈ RiemannSurface.integralCycleModes c ι loop (A i), ∀ v,
      S (smear J (G.map (starRingEnd ℂ)) v) = p i * S v) : S ∈ antichiralStates J c ι loop A p := by
  simp only [antichiralStates, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Module.End.mem_eigenspace_iff]
  exact ⟨fun f hf => LinearMap.ext (h0 f hf), fun i G hG => LinearMap.ext (h1 i G hG)⟩

/-- **The sum over the momentum lattice** of the vacuum components is the classical partition
function of the torus. -/
theorem tsum_eq_classicalPartitionFunction (R : ℝ) {S T : ℂ → Module.Dual ℂ StateSpace}
    (hS : ∀ p, S p (vertexState 0) = cexp (-π * p ^ 2))
    (hT : ∀ p, T p (vertexState 0) = cexp (-π * p ^ 2)) :
    ∑' p : Fin 1 → momentumLattice R,
      S ((p 0 : ℝ × ℝ).1 : ℂ) (vertexState 0) * T ((p 0 : ℝ × ℝ).2 : ℂ) (vertexState 0) =
        classicalPartitionFunction R !![I] := by
  rw [classicalPartitionFunction]
  refine tsum_congr fun p => ?_
  rw [hS, hT, ← Complex.exp_add]
  congr 1
  simp
  linear_combination (-π * ((p 0 : ℝ × ℝ).1 : ℂ) ^ 2 - π * ((p 0 : ℝ × ℝ).2 : ℂ) ^ 2) * I_sq

end ComplementaryLemmas.TorusState

end
