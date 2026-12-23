/-
The two tori of a Heegaard diagram are transverse in the symmetric product of the surface.
-/
import Canon.Lemmas.FurtherTheory.SymmetricProduct.TotallyRealTori
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.Stab.TangentLines

/-!
# Transverse tori in the symmetric product

Two families of `d` circles on a Riemann surface give two tori in its `d`-fold symmetric product.
If the circles of one family meet those of the other transversally, then the tori are transverse:
at a common point of distinct entries their tangent spaces span the tangent space of the symmetric
product.

* `Checks.SymmetricProduct.exists_mfderiv_eq_velocity`: the velocity of a circle is a value of its
  derivative.
* `Checks.SymmetricProduct.exists_hasMFDerivAt_range_sup_range_eq_top`: the tori of two families of
  circles that cross are transverse.
* `Checks.SymmetricProduct.exists_hasMFDerivAt_lower_upper`: the tori of a pointed Heegaard diagram
  are transverse.
-/

open Function Set
open scoped Manifold ContDiff ComplexConjugate

namespace Checks.SymmetricProduct

open SymmetricProductSpace HeegaardFloer FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The velocity of a circle is a value of its derivative. -/
theorem exists_mfderiv_eq_velocity {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (s : Circle) : ∃ v : EuclideanSpace ℝ (Fin 1), mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c s v = velocity c s := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ fun θ : ℝ => s * Circle.exp θ) 0 =
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c (s * Circle.exp 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun θ : ℝ => s * Circle.exp θ) 0) :=
    mfderiv_comp 0 (hc.mdifferentiable (by simp) _)
      ((contMDiff_const.mul (contMDiff_circleExp (m := ∞))).mdifferentiable (by simp) 0)
  rw [Circle.exp_zero, mul_one] at h
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun θ : ℝ => s * Circle.exp θ) 0 (1 : ℝ), ?_⟩
  rw [MOV.velocity_eq_mfderiv (MOV.mdifferentiableAt_angle hc s 0)]
  exact (congrArg (fun L => L (1 : ℝ)) h).symm

/-- Two vectors of the plane that are linearly independent over the reals span it. -/
theorem exists_eq_smul_add_smul {z w : ℂ} (h : (conj z * w).im ≠ 0) (u : ℂ) :
    ∃ x y : ℝ, u = x • z + y • w := by
  have h' : z.re * w.im - z.im * w.re ≠ 0 := by
    simpa [Complex.mul_im, sub_eq_add_neg] using h
  refine ⟨(u.re * w.im - u.im * w.re) / (z.re * w.im - z.im * w.re),
    (z.re * u.im - z.im * u.re) / (z.re * w.im - z.im * w.re), Complex.ext ?_ ?_⟩
  · rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h']
    ring
  · rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h']
    ring

variable [RiemannSurface S] [Nonempty S]

/-- The map from a product of circles to the symmetric product has a derivative, with the images of
the real multiples of the velocities in its range. -/
theorem exists_hasMFDerivAt_mk_circles {c : Fin d → Circle → S}
    (hc : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) (θ : Fin d → Circle) :
    ∃ A : (Fin d → EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin d → ℂ),
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓡 1) 𝓘(ℝ, Fin d → ℂ)
        (fun θ : Fin d → Circle => (mk fun k => c k (θ k) : SymmetricProductSpace S d)) θ A ∧
      ∀ r : Fin d → ℝ, (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) (fun k => c k (θ k))
        (fun k => r k • velocity (c k) (θ k)) : Fin d → ℂ) ∈ A.range := by
  have hmk := (mdifferentiable_mk (S := S) (d := d) fun k => c k (θ k)).hasMFDerivAt
  have hmk' : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) (fun k => c k (θ k))
      ((mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) fun k => c k (θ k) :
          (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ) :=
    ⟨hmk.1, hmk.2.restrictScalars ℝ⟩
  choose x hx using fun k => exists_mfderiv_eq_velocity (hc k) (θ k)
  refine ⟨_, hmk'.comp θ (hasMFDerivAt_pi_circles fun k =>
    ((hc k).mdifferentiable (by simp) (θ k)).hasMFDerivAt), fun r => ⟨fun k => r k • x k, ?_⟩⟩
  refine congrArg (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
    (mk : (Fin d → S) → SymmetricProductSpace S d) fun k => c k (θ k)) (funext fun k => ?_)
  exact (map_smul _ (r k) (x k)).trans (congrArg (r k • ·) (hx k))

/-- **The tori of two families of circles that cross are transverse**: at a common point of the
tori with distinct entries their tangent spaces span the tangent space of the symmetric product. -/
theorem exists_hasMFDerivAt_range_sup_range_eq_top {a b : Fin d → Circle → S}
    (ha : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k)) (hb : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k))
    {θ φ : Fin d → Circle} (hinj : Injective fun k => a k (θ k))
    (hab : (mk fun k => a k (θ k) : SymmetricProductSpace S d) = mk fun k => b k (φ k))
    (ht : ∀ i j, a i (θ i) = b j (φ j) →
      (conj (velocity (a i) (θ i)) * velocity (b j) (φ j)).im ≠ 0) :
    ∃ A B : (Fin d → EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin d → ℂ),
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓡 1) 𝓘(ℝ, Fin d → ℂ)
        (fun θ : Fin d → Circle => (mk fun k => a k (θ k) : SymmetricProductSpace S d)) θ A ∧
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓡 1) 𝓘(ℝ, Fin d → ℂ)
        (fun φ : Fin d → Circle => (mk fun k => b k (φ k) : SymmetricProductSpace S d)) φ B ∧
      A.range ⊔ B.range = ⊤ := by
  obtain ⟨A, hA, hA'⟩ := exists_hasMFDerivAt_mk_circles ha θ
  obtain ⟨B, hB, hB'⟩ := exists_hasMFDerivAt_mk_circles hb φ
  refine ⟨A, B, hA, hB, eq_top_iff.2 fun w _ => ?_⟩
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 hab
  obtain ⟨v, hv⟩ := (bijective_mfderiv_mk hinj).2 w
  choose r s hrs using fun k => exists_eq_smul_add_smul (ht (σ k) k (congrFun hσ k).symm) (v (σ k))
  have h := Stab.mfderiv_mk_comp_perm σ (fun k => a k (θ k)) fun k =>
    s (σ.symm k) • velocity (b (σ.symm k)) (φ (σ.symm k))
  rw [← hσ] at h
  have hs : (fun k => s (σ.symm k) • velocity (b (σ.symm k)) (φ (σ.symm k))) ∘ σ =
      fun k => s k • velocity (b k) (φ k) := funext fun k => by simp
  rw [hs] at h
  let D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) fun k => a k (θ k)
  have hD : D (fun k => r (σ.symm k) • velocity (a k) (θ k)) +
      D (fun k => s (σ.symm k) • velocity (b (σ.symm k)) (φ (σ.symm k))) = D v := by
    rw [← map_add]
    refine congrArg D (funext fun k => ?_)
    simpa using (hrs (σ.symm k)).symm
  exact Submodule.mem_sup.2 ⟨_, hA' (r ∘ σ.symm), _, hB' s,
    (congrArg (D (fun k => r (σ.symm k) • velocity (a k) (θ k)) + ·) h).trans (hD.trans hv)⟩

/-- **The two tori of a pointed Heegaard diagram are transverse.** -/
theorem exists_hasMFDerivAt_lower_upper (D : PointedDiagram) {θ φ : Fin D.d → Circle}
    (h : (mk fun k => D.lower k (θ k) : SymmetricProductSpace D.Surface D.d) =
      mk fun k => D.upper k (φ k)) :
    ∃ A B : (Fin D.d → EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin D.d → ℂ),
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin D.d => 𝓡 1) 𝓘(ℝ, Fin D.d → ℂ)
        (fun θ : Fin D.d → Circle => SymmetricProductSpace.mk fun k => D.lower k (θ k)) θ A ∧
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin D.d => 𝓡 1) 𝓘(ℝ, Fin D.d → ℂ)
        (fun φ : Fin D.d → Circle => SymmetricProductSpace.mk fun k => D.upper k (φ k)) φ B ∧
      A.range ⊔ B.range = ⊤ :=
  exists_hasMFDerivAt_range_sup_range_eq_top (fun k => (D.lower_isSmoothEmbedding k).contMDiff)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff)
    (fun i j hij => by_contra fun hne =>
      disjoint_left.1 (D.lower_disjoint hne) ⟨θ i, rfl⟩ ⟨θ j, hij.symm⟩) h
    fun i j => D.transverse i j (θ i) (φ j)

end Checks.SymmetricProduct
