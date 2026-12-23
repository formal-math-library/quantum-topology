/-
A function with Walker's surgery formula is twice Casson's invariant on homology spheres.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Casson.Walker
import Canon.Lemmas.Knot.TubeLoops
import Canon.Other.Proofs.Manifold.Casson.Basic.Proofs

/-!
# Walker's surgery formula on integral homology spheres

Let a function of oriented rational homology spheres be unchanged by orientation preserving
diffeomorphisms, vanish on the 3-sphere and obey Walker's surgery formula.  For the slope `1 / ε`
on a zero-framed tube of a knot in an integral homology sphere the formula gives `ε Δ''(1)`, twice
the change of Casson's invariant, and surgeries with `ε = ± 1` on split unit-framed links give all
homology spheres.  So on them the function is twice every Casson invariant.

## Main results

* `Casson.IsWalkerInvariant.extendsCasson_of_surgery`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff LaurentPolynomial

namespace Casson.IsWalkerInvariant

/-- The jump of the slope `1 / n` on a knot whose rational longitude is the parallel is `n Γ`. -/
theorem surgeryJump_one_zero_zero_one (n : ℤ) (Γ : ℚ) :
    surgeryJump (1, 0) (0, 1) (1, n) 1 Γ = (n : ℚ) * Γ := by
  simp [surgeryJump, bracket, signedDedekindSum, dedekindSum]
  ring

/-- For a symmetric Laurent polynomial with value `1` at `1`, the number `Γ` is the second
derivative at `1`. -/
theorem gamma_eq_secondDerivAtOne {Δ : ℤ[T;T⁻¹]} (hsymm : LaurentPolynomial.invert Δ = Δ)
    (hone : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1) :
    gamma Δ = (Canon.secondDerivAtOne Δ : ℚ) := by
  have h0 : (Δ.coeff.sum fun _ c => c) = 1 := by
    rw [← hone]
    clear hsymm hone
    induction Δ using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by simp), hp, hq]
    | C_mul_T n a =>
      rw [← LaurentPolynomial.single_eq_C_mul_T a n, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp), LaurentPolynomial.single_eq_C_mul_T a n]
      simp
  have h1 : (Δ.coeff.sum fun a c => c * a) = 0 := by
    have h := LaurentPolynomial.eval₂_one_derivative_of_invert_eq hsymm
    rw [LaurentPolynomial.eval₂_one_derivative] at h
    simpa [mul_comm] using h
  have h2 : (Δ.coeff.sum fun a c => c * a ^ 2) = Canon.secondDerivAtOne Δ := by
    have h : Canon.secondDerivAtOne Δ =
        (Δ.coeff.sum fun a c => c * a ^ 2) - Δ.coeff.sum fun a c => c * a := by
      unfold Canon.secondDerivAtOne Finsupp.sum
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h, h1, sub_zero]
  have c0 := congrArg (Int.cast : ℤ → ℚ) h0
  have c1 := congrArg (Int.cast : ℤ → ℚ) h1
  have c2 := congrArg (Int.cast : ℤ → ℚ) h2
  simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_zero]
    at c0 c1 c2
  simp only [gamma, Finsupp.sum, c0, c1, c2]
  norm_num

/-- An integral homology sphere is a rational one. -/
theorem isRationalHomologySphere_of_integral {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, inferInstance⟩

/-- An order of the Alexander module of a surjection onto the integers is one of the module over
the group ring of `ℤ`, which is the same module. -/
theorem isOrderB_multiModule {G : Type*} [Group G] {φ : G →* Multiplicative ℤ}
    {hφ : Function.Surjective φ} {Δ : ℤ[T;T⁻¹]}
    (h : Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ) :
    Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ :=
  h

variable {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
  Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ}

/-- **Walker's formula gives twice Casson's invariant.**  A function of oriented rational homology
spheres that is invariant under orientation preserving diffeomorphisms, vanishes on the 3-sphere
and obeys Walker's surgery formula is twice every Casson invariant on integral homology spheres. -/
theorem extendsCasson_of_surgery
    (hinv : ∀ (M N : BordismB.ClosedOrientedManifold 3) (hM hN),
      M.orientation.Diffeomorphic N.orientation → lam M hM = lam N hN)
    (hzero : ∀ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (h),
      lam { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o } h = 0)
    (hsurg : ∀ (M N : BordismB.ClosedOrientedManifold 3) (hM hN)
      (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (b : ℤ × ℤ) (x y : ℤ × ℤ) (δ : ℕ)
      (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ),
      Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2)
          N.orientation →
      IsLongitude (torusClass T) x y δ →
      Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ →
      lam N hN - lam M hM = surgeryJump x y b δ (gamma Δ))
    (lamC : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ)
    (hC : IsCassonInvariant lamC) : ExtendsCasson lam lamC := by
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_cassonInvariant_proved.2
  obtain rfl := hC.eq_toOurs hf
  let val : Canon.OrientedHomologySphere → ℚ := fun P =>
    lam (BordismB.ClosedOrientedManifold.ofOther P.toClosedOrientedManifold)
      (isRationalHomologySphere_of_integral P.isIntegralHomologySphere_ofOther)
  let g : Canon.OrientedHomologySphere → ℚ := fun P => val P - 2 * (f P : ℚ)
  suffices key : ∀ P, g P = 0 by
    intro M hM h
    exact sub_eq_zero.1 (key (Canon.OrientedHomologySphere.ofData M.carrier M.orientation h))
  have hi : ∀ (A B : Canon.OrientedHomologySphere) (φ : A.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.carrier),
      Canon.IsOrientationPreserving A.orientation B.orientation φ → g A = g B := fun A B φ hφ => by
    have h1 : f A = f B := hf.invariant A B φ.toHomeomorph
      (Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
        (φ.mdifferentiable (by simp)) hφ)
    have h2 : val A = val B := hinv _ _ _ _
      ⟨φ, (Manifold.Orientation.preserves_ofOther_iff A.orientation B.orientation φ).2 hφ⟩
    simp only [g, h1, h2]
  have hstep : ∀ (A B : Canon.OrientedHomologySphere) (K : Set A.carrier) (ε : ℤˣ),
      Canon.IsReciprocalSurgery A.orientation B.orientation K ε → g A = g B := by
    rintro A B K ε ⟨τ, σ, ψ, hg⟩
    obtain ⟨Δ, hΔ⟩ := A.exists_isNormalizedAlexanderPolynomialIn K τ hg.tube
    have hc := hf.surgery A B K ε Δ ⟨τ, σ, ψ, hg⟩ hΔ
    have hτ := hg.tube.1
    have h0 : hτ.tube.IsZeroFramed :=
      (hτ.tube.isZeroFramed_iff_isSeifertFramedTube hτ.preservesOrientation_tube).2 fun i => by
        rw [hτ.circleTube_tube, hτ.range_link]
        exact hg.tube
    have hΔ' := isNormalizedAlexanderPolynomial_link hτ hΔ
    obtain ⟨φ, hφ, -, hord⟩ := hΔ'.1.forall_basepoint (hτ.tube.basePoint 0)
    have hlong : IsLongitude (torusClass hτ.tube) (1, 0) (0, 1) 1 := by
      refine ⟨by simp [bracket], one_pos, ?_⟩
      have hpar : Abelianization.of (hτ.tube.parallelClass 0) = 1 :=
        (hτ.tube.isZeroFramed_iff_abelianization_of_eq_one (hτ.tube.torusLoop 0 0 1)
          fun s => by simp [Knot.Tube.torusLoop]).1 h0
      have ht : torusClass hτ.tube (0, 1) = 0 := by simp [torusClass, hpar]
      rw [ht, addOrderOf_zero]
    have hw : val B - val A = surgeryJump (1, 0) (0, 1) (1, (ε : ℤ)) 1 (gamma Δ) := by
      refine
      hsurg (BordismB.ClosedOrientedManifold.ofOther A.toClosedOrientedManifold)
        (BordismB.ClosedOrientedManifold.ofOther B.toClosedOrientedManifold)
        (isRationalHomologySphere_of_integral A.isIntegralHomologySphere_ofOther)
        (isRationalHomologySphere_of_integral B.isIntegralHomologySphere_ofOther)
        hτ.link hτ.tube (1, (ε : ℤ)) (1, 0) (0, 1) 1 φ hφ Δ ?h1 hlong ?h2
      case h1 => exact hg.isOrientedDehnSurgery hτ
      case h2 => exact isOrderB_multiModule hord
    rw [surgeryJump_one_zero_zero_one, gamma_eq_secondDerivAtOne hΔ'.2.1 hΔ'.2.2] at hw
    have hc' := congrArg (Int.cast : ℤ → ℚ) (show 2 * (f B - f A) = _ from hc)
    push_cast at hc'
    simp only [g]
    linear_combination hc' - hw
  intro P
  obtain ⟨d, τ, hl, hP⟩ := P.exists_splitLink_framedSurgery
  have e := eq_of_splitLink_of_diffeomorph hi hstep d _ P τ hl hP
  have hs : f Canon.OrientedHomologySphere.sphere = 0 :=
    hf.sphere _ ⟨Diffeomorph.refl (𝓡 3) Canon.SphereThree ∞⟩
  rw [e]
  simp only [g, hs, Int.cast_zero, mul_zero, sub_zero]
  exact hzero _ _

end Casson.IsWalkerInvariant
