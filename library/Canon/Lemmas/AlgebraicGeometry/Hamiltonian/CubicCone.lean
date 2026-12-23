/-
Cones over smooth plane cubics.
-/
import Canon.Lemmas.Algebra.MvPolynomialFactors
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpaceSurface
import Canon.Lemmas.MasbaumReid.DominantImage
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Casimir
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentAutomorphism
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Cones over smooth plane cubics

Let `f` be a form of degree three in three variables whose partial derivatives have no common zero
off the origin.  The cone `f = 0` is a holomorphic symplectic variety.  An automorphism that
multiplies the bracket by `c` acts at the vertex by a matrix `L`.  In lowest degree this says that
`c ∇f (L x)` is the image of `∇f x` under the matrix of the minors of `L`.  Both sides are quadratic
in `L`, so `c` is bounded, and no action of `ℂ^×` scales the symplectic form with weight `-2`.

## Main results

* `PoissonAlgebra.isHolomorphicSymplecticVariety_cone`: the cone is symplectic.
* `PoissonAlgebra.isEmpty_scaling_cubicCone`: it has no scaling.
-/

noncomputable section

open MvPolynomial

namespace PoissonAlgebra

variable {f : MvPolynomial (Fin 3) ℂ}

/-! ### Smooth cubics are reduced -/

/-- A polynomial in three variables without zeros off the origin is constant. -/
theorem isUnit_of_eval_eq_zero {g : MvPolynomial (Fin 3) ℂ}
    (h : ∀ x : Fin 3 → ℂ, eval x g = 0 → x = 0) : IsUnit g := by
  have hX : ∀ i, ∃ n, g ∣ (X i : MvPolynomial (Fin 3) ℂ) ^ n := fun i ↦ by
    have hi : (X i : MvPolynomial (Fin 3) ℂ) ∈ (Ideal.span {g}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro x hx
      rw [h x (by simpa using hx g (Ideal.mem_span_singleton_self g))]
      simp
    obtain ⟨n, hn⟩ := hi
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  obtain ⟨n, hn⟩ := hX 0
  obtain ⟨k, hk⟩ := hX 1
  have h01 : IsRelPrime (X 0 : MvPolynomial (Fin 3) ℂ) (X 1) :=
    X_prime.irreducible.isRelPrime_iff_not_dvd.mpr (by simp [X_dvd_X])
  exact h01.pow_left.pow_right hn hk

/-- **The cone over a smooth plane curve is a holomorphic symplectic variety.**  The same holds for
any surface in space whose equation has no critical point off the origin. -/
theorem isHolomorphicSymplecticVariety_cone
    (hs : ∀ x : Fin 3 → ℂ, (∀ i, eval x (pderiv i f) = 0) → x = 0) :
    (surface f).IsHolomorphicSymplecticVariety := by
  refine isHolomorphicSymplecticVariety_surface ?_
  rintro g ⟨h, rfl⟩
  exact isUnit_of_eval_eq_zero fun x hx ↦ hs x fun i ↦ by simp [hx]

/-! ### Polynomials on a coordinate axis -/

/-- The terms of degree at most one of a polynomial on a coordinate axis. -/
theorem exists_aeval_single (a : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    ∃ r : Polynomial ℂ, aeval (Pi.single a Polynomial.X) p = Polynomial.C (constantCoeff p) +
      Polynomial.X * (Polynomial.C (constantCoeff (pderiv a p)) + Polynomial.X * r) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r + s, ?_⟩
    simp only [map_add, hr, hs]
    ring
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp
    rcases eq_or_ne a i with rfl | hi
    · refine ⟨Polynomial.C (constantCoeff (pderiv a p)) + Polynomial.X * r, ?_⟩
      rw [map_mul, hr]
      simp
      ring
    · exact ⟨0, by simp [pderiv_X, hi.symm]⟩

/-- A form on a coordinate axis. -/
theorem aeval_single_of_isHomogeneous (a : Fin 3) {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : aeval (Pi.single a (Polynomial.X : Polynomial ℂ)) p =
      Polynomial.C (eval (Pi.single a 1) p) * Polynomial.X ^ n := by
  have hX : Pi.single a (Polynomial.X : Polynomial ℂ) = fun i ↦
      (algebraMap ℂ (Polynomial ℂ) ∘ Pi.single a 1) i * Polynomial.X := funext fun i ↦ by
    rcases eq_or_ne i a with rfl | hi
    · simp
    · simp [hi]
  rw [hX]
  refine (MasbaumReid.aeval_mul_of_isHomogeneous hp _ _).trans ?_
  rw [aeval_algebraMap_apply]
  rfl

/-- Comparison of the terms of degree two. -/
theorem eval_zero_of_mul_X_sq {c w q e : Polynomial ℂ} {F m : Fin 3 → Polynomial ℂ}
    (h : c * (w * Polynomial.X ^ 2) = F 0 * Polynomial.X ^ 2 * m 0 + F 1 * Polynomial.X ^ 2 * m 1 +
      F 2 * Polynomial.X ^ 2 * m 2 + q * (e * Polynomial.X ^ 3)) :
    c.eval 0 * w.eval 0 = ∑ l, (F l).eval 0 * (m l).eval 0 := by
  have h3 : c * w = F 0 * m 0 + F 1 * m 1 + F 2 * m 2 + q * e * Polynomial.X :=
    mul_right_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) (by linear_combination h)
  simpa [Fin.sum_univ_three] using congrArg (Polynomial.eval 0) h3

/-! ### Endomorphisms at the vertex -/

section Endomorphism

variable {φ : SurfaceRing f →ₐ[ℂ] SurfaceRing f} {p : Fin 3 → MvPolynomial (Fin 3) ℂ}
  (hp : ∀ i, Ideal.Quotient.mk _ (p i) = φ (Ideal.Quotient.mk _ (X i)))

include hp

/-- An endomorphism of the surface is given by polynomials. -/
theorem map_mk_eq (g : MvPolynomial (Fin 3) ℂ) :
    φ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (aeval p g) := by
  have h : φ.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})) =
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})).comp (aeval p) :=
    MvPolynomial.algHom_ext fun i ↦ by simpa using (hp i).symm
  exact DFunLike.congr_fun h g

/-- An endomorphism that multiplies the bracket by a nonzero constant fixes the vertex, and there
the minors of its linear part carry the gradient of `f` to a multiple of the gradient. -/
theorem linearPart_of_bracket (hf : f.IsHomogeneous 3)
    (hs : ∀ x : Fin 3 → ℂ, (∀ i, eval x (pderiv i f) = 0) → x = 0) {c : ℂ} (hc : c ≠ 0)
    (hφ : ∀ a b, c • φ ((surface f).bracket a b) = (surface f).bracket (φ a) (φ b)) :
    (∀ i, constantCoeff (p i) = 0) ∧ ∀ i a,
      c * eval (fun j ↦ constantCoeff (pderiv a (p j))) (pderiv i f) =
        ∑ l, eval (Pi.single a 1) (pderiv l f) * constantCoeff
          (pderiv (l + 1) (p (i + 1)) * pderiv (l + 2) (p (i + 2)) -
            pderiv (l + 2) (p (i + 1)) * pderiv (l + 1) (p (i + 2))) := by
  have key : ∀ i, ∃ q, C c * aeval p (pderiv i f) =
      (jacobian f).bracket (p (i + 1)) (p (i + 2)) + q * f := fun i ↦ by
    have h := hφ (Ideal.Quotient.mk _ (X (i + 1))) (Ideal.Quotient.mk _ (X (i + 2)))
    rw [surface_mk, jacobian_X, map_mk_eq hp, ← hp, ← hp, surface_mk] at h
    have h2 : Ideal.Quotient.mk (Ideal.span {f}) (C c * aeval p (pderiv i f)) =
        Ideal.Quotient.mk (Ideal.span {f}) ((jacobian f).bracket (p (i + 1)) (p (i + 2))) := by
      rw [← h, ← smul_eq_C_mul]
      rfl
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h2)
    exact ⟨q, by rw [hq]; ring⟩
  have hp0 : ∀ i, constantCoeff (p i) = 0 := congrFun <| hs _ fun i ↦ by
    obtain ⟨q, hq⟩ := key i
    have hf0 : constantCoeff f = 0 := hf.coeff_eq_zero (by simp)
    have hf1 : ∀ i, constantCoeff (pderiv i f) = 0 := fun i ↦ hf.pderiv.coeff_eq_zero (by simp)
    have h := congrArg (aeval (0 : Fin 3 → ℂ)) hq
    rw [map_mul, comp_aeval_apply] at h
    simpa [jacobian_apply, hf1, hf0, hc, aeval_eq_eval] using h
  refine ⟨hp0, fun i a ↦ ?_⟩
  let θ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ := aeval (Pi.single a Polynomial.X)
  choose r hr using exists_aeval_single a
  obtain ⟨q, hq⟩ := key i
  have h1 := congrArg θ hq
  have hθp : (fun j ↦ θ (p j)) = fun j ↦ (Polynomial.C (constantCoeff (pderiv a (p j))) +
      Polynomial.X * r (p j)) * Polynomial.X := funext fun j ↦ by
    rw [show θ (p j) = _ from hr (p j), hp0]
    simp [mul_comm]
  have h2 : aeval (fun j ↦ (Polynomial.C (constantCoeff (pderiv a (p j))) +
      Polynomial.X * r (p j)) * Polynomial.X) (pderiv i f) = _ * Polynomial.X ^ 2 :=
    MasbaumReid.aeval_mul_of_isHomogeneous hf.pderiv _ _
  have hθF : ∀ l, θ (pderiv l f) = Polynomial.C (eval (Pi.single a 1) (pderiv l f)) *
      Polynomial.X ^ 2 := fun l ↦ aeval_single_of_isHomogeneous a hf.pderiv
  rw [map_mul, comp_aeval_apply, hθp, h2, jacobian_apply] at h1
  simp only [map_add, map_mul, hθF, show θ f = _ from aeval_single_of_isHomogeneous a hf] at h1
  have hθ : ∀ g, (θ g).eval 0 = constantCoeff g := fun g ↦ by
    rw [show θ g = _ from hr g]
    simp
  have h3 := eval_zero_of_mul_X_sq (F := fun l ↦ Polynomial.C (eval (Pi.single a 1) (pderiv l f)))
    (m := fun l ↦ θ (pderiv (l + 1) (p (i + 1)) * pderiv (l + 2) (p (i + 2)) -
      pderiv (l + 2) (p (i + 1)) * pderiv (l + 1) (p (i + 2)))) h1
  rw [hθ, ← Polynomial.coe_aeval_eq_eval, comp_aeval_apply] at h3
  simpa [hθ, aeval_eq_eval] using h3

/-- A surjective endomorphism that fixes the vertex has a nonzero linear part there. -/
theorem exists_constantCoeff_pderiv_ne_zero (hf : f.IsHomogeneous 3) (hφ : Function.Surjective φ)
    (hp0 : ∀ i, constantCoeff (p i) = 0) : ∃ a j, constantCoeff (pderiv a (p j)) ≠ 0 := by
  by_contra! h
  obtain ⟨z, hz⟩ := hφ (Ideal.Quotient.mk _ (X 0))
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [map_mk_eq hp] at hz
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hz)
  have hg : ∀ g : MvPolynomial (Fin 3) ℂ, constantCoeff (pderiv 0 (aeval p g)) = 0 := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add u v hu hv => simp only [map_add, hu, hv, add_zero]
    | mul_X u i hu =>
      simp only [map_mul, aeval_X, pderiv_mul, map_add, h, hp0, mul_zero, add_zero]
  have hf0 : constantCoeff f = 0 := hf.coeff_eq_zero (by simp)
  have hf1 : constantCoeff (pderiv 0 f) = 0 := (hf.pderiv (i := 0)).coeff_eq_zero (by simp)
  have h1 := congrArg (fun u ↦ constantCoeff (pderiv 0 u)) hq
  simp only [map_sub, hg] at h1
  simp [hf0, hf1] at h1

end Endomorphism

/-! ### The bound -/

/-- The constants by which automorphisms of the cone over a smooth plane cubic multiply its bracket
are bounded. -/
theorem exists_norm_le (hf : f.IsHomogeneous 3)
    (hs : ∀ x : Fin 3 → ℂ, (∀ i, eval x (pderiv i f) = 0) → x = 0) :
    ∃ K : ℝ, ∀ (c : ℂ) (φ : SurfaceRing f →ₐ[ℂ] SurfaceRing f), Function.Surjective φ →
      (∀ a b, c • φ ((surface f).bracket a b) = (surface f).bracket (φ a) (φ b)) → ‖c‖ ≤ K := by
  have hF : ∀ i, (pderiv i f).IsHomogeneous 2 := fun i ↦ hf.pderiv
  obtain ⟨G, hG⟩ : ∃ G : (Fin 3 → ℂ) → Fin 3 → ℂ, ∀ v i, G v i = eval v (pderiv i f) :=
    ⟨_, fun _ _ ↦ rfl⟩
  -- the gradient is bounded below
  have hGc : Continuous G := continuous_pi fun i ↦ by
    simp only [hG]
    exact MvPolynomial.continuous_eval _
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin 3 → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hGc.norm.continuousOn
  have hpos : 0 < ‖G u‖ := norm_pos_iff.mpr fun h ↦ by
    have := hs u fun i ↦ (hG u i).symm.trans (congrFun h i)
    simp [this] at hu
  have hlow : ∀ v, ‖G u‖ * ‖v‖ ^ 2 ≤ ‖G v‖ := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv0 : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
    have h1 : G v = (‖v‖ : ℂ) ^ 2 • G ((‖v‖ : ℂ)⁻¹ • v) := funext fun i ↦ by
      rw [Pi.smul_apply, hG, hG, eval_smul_of_isHomogeneous (hF i), smul_eq_mul, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hv0, one_pow, one_mul]
    have h2 : ‖G u‖ ≤ ‖G ((‖v‖ : ℂ)⁻¹ • v)‖ := hmin (by simp [norm_smul, hv])
    rw [h1, norm_smul, mul_comm]
    simpa using mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖v‖)
  -- and bounded above on the axes
  let B : ℝ := ∑ a : Fin 3, ‖G (Pi.single a 1)‖
  have hB : ∀ a l, ‖G (Pi.single a 1) l‖ ≤ B := fun a l ↦
    (norm_le_pi_norm (G (Pi.single a 1)) l).trans (Finset.single_le_sum
      (f := fun a ↦ ‖G (Pi.single a 1)‖) (fun a _ ↦ norm_nonneg _) (Finset.mem_univ a))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  refine ⟨6 * B / ‖G u‖, fun c φ hφ h ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [norm_zero]
    positivity
  choose p hp using fun i ↦ Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk _ (X i)))
  obtain ⟨hp0, hcol⟩ := linearPart_of_bracket hp hf hs hc h
  obtain ⟨a₀, j₀, hne⟩ := exists_constantCoeff_pderiv_ne_zero hp hf hφ hp0
  -- the largest column of the linear part
  obtain ⟨L, hL⟩ : ∃ L : Fin 3 → Fin 3 → ℂ, ∀ a j, L a j = constantCoeff (pderiv a (p j)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a ↦ ‖L a‖
  have hLa : ∀ b j, ‖L b j‖ ≤ ‖L a‖ := fun b j ↦ (norm_le_pi_norm (L b) j).trans (ha b)
  have hM : 0 < ‖L a‖ := (norm_pos_iff.mpr (hL a₀ j₀ ▸ hne)).trans_le (hLa a₀ j₀)
  have hup : ‖c • G (L a)‖ ≤ 6 * B * ‖L a‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have h1 : c * G (L a) i = ∑ l, G (Pi.single a 1) l * (L (l + 1) (i + 1) * L (l + 2) (i + 2) -
        L (l + 2) (i + 1) * L (l + 1) (i + 2)) := by
      have := hcol i a
      simp only [map_sub, map_mul, ← hL, ← hG] at this
      exact this
    have h2 : ∀ l, ‖G (Pi.single a 1) l * (L (l + 1) (i + 1) * L (l + 2) (i + 2) -
        L (l + 2) (i + 1) * L (l + 1) (i + 2))‖ ≤ B * (‖L a‖ * ‖L a‖ + ‖L a‖ * ‖L a‖) := fun l ↦ by
      rw [norm_mul]
      refine mul_le_mul (hB a l) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hB0
      rw [norm_mul, norm_mul]
      gcongr <;> exact hLa _ _
    rw [Pi.smul_apply, smul_eq_mul, h1]
    refine (norm_sum_le_of_le _ fun l _ ↦ h2 l).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have h1 := (mul_le_mul_of_nonneg_left (hlow (L a)) (norm_nonneg c)).trans
    ((norm_smul c _).symm.le.trans hup)
  rw [le_div_iff₀ hpos]
  exact le_of_mul_le_mul_right (by linarith) (pow_pos hM 2)

open FurtherTheorems.MooreTachikawa in
/-- **No action of `ℂ^×` on the cone over a smooth plane cubic scales its symplectic form with
weight `-2`.** -/
theorem isEmpty_scaling_cubicCone (hf : f.IsHomogeneous 3)
    (hs : ∀ x : Fin 3 → ℂ, (∀ i, eval x (pderiv i f) = 0) → x = 0) :
    IsEmpty (Scaling (surface f)) := by
  refine ⟨fun s ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_norm_le hf hs
  obtain ⟨t, ht⟩ := exists_point_T_two (c := (|K| + 1 : ℝ)) (by
    rw [Ne, Complex.ofReal_eq_zero]
    positivity)
  have h := hK _ (s.act t) (s.surjective_act t) (s.act_bracket t)
  rw [ht, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  linarith [le_abs_self K]

end PoissonAlgebra
