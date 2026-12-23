/-
Tangent vectors, angles and intersection numbers under a biholomorphism of surfaces.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.RingTheory.Complex

/-!
# Changing the surface under a model of the symmetric product

Let `σ : S → S'` be a biholomorphism and `q' : S'^d → X` a model of the symmetric product that
forgets the order of the entries.  Then `p ↦ q' (σ ∘ p)` is a model for `S`.  A disc in `X` has
the same intersection numbers and the same Maslov index in the two models, when the curves on
`S'` are the images of those on `S` in any order: the derivative of `σ` multiplies tangent
vectors by non-zero complex numbers, which changes no angle between lines, and a change of order
can only change the sign of a determinant whose square is measured.

## Main results

* `FloerAnalysis.Transport.isTangentVector_image`: tangent vectors go to tangent vectors.
* `FloerAnalysis.Transport.hasMultiplicity_of_surface`: multiplicities are kept.
* `FloerAnalysis.Transport.hasMaslovIndex_of_surface`: Maslov indices are kept.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer Set Filter

namespace FloerAnalysis.Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The factor by which the derivative of `σ` at `p` multiplies. -/
noncomputable def derivFactor (σ : S → S') (p : S) : ℂ :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ) σ p (1 : ℂ)

/-- A complex linear map of the tangent lines multiplies by its value at one. -/
theorem mfderiv_eq_mul (σ : S → S') (p : S) (v : ℂ) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) σ p v = derivFactor σ p * v := by
  change (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) σ p) v =
    (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) σ p) 1 * v
  generalize (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) σ p) = L
  rw [mul_comm, ← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]

/-- The derivative of a biholomorphism does not vanish. -/
theorem derivFactor_ne_zero (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') (p : S) : derivFactor σ p ≠ 0 := by
  intro h
  have h1 := (σ.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective (x := p)
    (mem_univ _)
  have h2 : mfderiv 𝓘(ℂ) 𝓘(ℂ) σ p (1 : ℂ) = mfderiv 𝓘(ℂ) 𝓘(ℂ) σ p (0 : ℂ) :=
    h.trans (map_zero _).symm
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (h1 h2)

variable {σ : S → S'} {p : S}

/-- The map read in the charts has the derivative of the map. -/
theorem hasFDerivAt_chart (hσ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ p) :
    HasFDerivAt (fun z => chartAt ℂ (σ p) (σ ((chartAt ℂ p).symm z)))
      (derivFactor σ p • ContinuousLinearMap.id ℂ ℂ) (chartAt ℂ p p) := by
  have e : (mfderiv 𝓘(ℂ) 𝓘(ℂ) σ p : ℂ →L[ℂ] ℂ) = derivFactor σ p • ContinuousLinearMap.id ℂ ℂ :=
    ContinuousLinearMap.ext fun v => mfderiv_eq_mul σ p v
  have h : HasFDerivWithinAt (fun z => chartAt ℂ (σ p) (σ ((chartAt ℂ p).symm z)))
      (derivFactor σ p • ContinuousLinearMap.id ℂ ℂ) (range 𝓘(ℂ)) (chartAt ℂ p p) :=
    e ▸ hσ.hasMFDerivAt.2
  rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h

/-- A map into the surface followed by `σ` has the derivative of the map times that of `σ`. -/
theorem hasFDerivAt_chart_comp (hσ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ p) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {r : Z → S} {z₀ : Z} (hp : r z₀ = p)
    (hr : ContinuousAt r z₀) {L : Z →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun z => chartAt ℂ p (r z)) L z₀) :
    HasFDerivAt (fun z => chartAt ℂ (σ p) (σ (r z)))
      (((derivFactor σ p • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp L) z₀ := by
  subst hp
  refine (((hasFDerivAt_chart hσ).restrictScalars ℝ).comp z₀ hL).congr_of_eventuallyEq ?_
  filter_upwards [hr.preimage_mem_nhds ((chartAt ℂ (r z₀)).open_source.mem_nhds
    (mem_chart_source ℂ (r z₀)))] with z hz
  simp only [Function.comp_apply]
  rw [(chartAt ℂ (r z₀)).left_inv hz]

/-- A differentiable map sends tangent vectors of a set to tangent vectors of its image. -/
theorem isTangentVector_image (hσ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ p) {A : Set S} {τ : ℂ}
    (h : IsTangentVector A p τ) :
    IsTangentVector (σ '' A) (σ p) (derivFactor σ p * τ) := by
  obtain ⟨γ, h0, hA, hc, hd⟩ := h
  refine ⟨σ ∘ γ, congrArg σ h0, fun t => mem_image_of_mem σ (hA t),
    (h0 ▸ hσ.continuousAt : ContinuousAt σ (γ 0)).comp hc, ?_⟩
  have h2 := (hasFDerivAt_chart_comp hσ h0 hc hd.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def] using h2

/-- Multiplying both lines by one non-zero number keeps the angle. -/
theorem lineAngle_mul {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    lineAngle (c * a) (c * b) = lineAngle a b := by
  have h2 : -(c * b) / (c * a) = -b / a := by rw [← mul_neg, mul_div_mul_left _ _ hc]
  rw [lineAngle, lineAngle, mul_div_mul_left _ _ hc]

/-- Multiplication by a complex number has as determinant its squared modulus. -/
theorem det_smul_id_restrictScalars (c : ℂ) :
    (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)).det =
      Complex.normSq c := by
  have h : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ c := LinearMap.ext fun v => rfl
  rw [ContinuousLinearMap.det, h]
  exact (Algebra.norm_apply ℝ c).symm.trans (Algebra.norm_complex_apply c)

variable {q' : (Fin d → S') → X}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The multiplicities of a disc do not change with the surface. -/
theorem hasMultiplicity_of_surface (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') {w : S}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {n : ℤ}
    (h : HasMultiplicity (fun p => q' fun k => σ (p k)) w u n) :
    HasMultiplicity q' (σ w) u n := by
  obtain ⟨Z, ε, hZ, hc, hn⟩ := h
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ⟨(hc z₀ hz₀).1, ?_⟩, hn⟩
  · rw [← hZ z hz]
    constructor
    · rintro ⟨p, hp, k, hk⟩
      exact ⟨fun k => σ.symm (p k), by simpa using hp, k, by simp [hk]⟩
    · rintro ⟨p, hp, k, hk⟩
      exact ⟨fun k => σ (p k), hp, k, by simp [hk]⟩
  · obtain ⟨huniq, r, L, hr, hrc, hev, hL, hε, hpos⟩ := (hc z₀ hz₀).2
    refine ⟨fun p hp => ?_, fun z => σ (r z),
      ((derivFactor σ w • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp L,
      congrArg σ hr, σ.continuous.continuousAt.comp hrc, ?_,
      hasFDerivAt_chart_comp (σ.mdifferentiable (by simp) w) hr hrc hL, hε, ?_⟩
    · obtain ⟨k, hk, hk'⟩ := huniq (fun k => σ.symm (p k)) (by simpa using hp)
      exact ⟨k, (σ.toEquiv.symm_apply_eq.1 hk : p k = σ w),
        fun j hj => hk' j (by simp [hj])⟩
    · filter_upwards [hev] with z hz
      obtain ⟨p, hp, k, hk⟩ := hz
      exact ⟨fun k => σ (p k), hp, k, congrArg σ hk⟩
    · rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, det_smul_id_restrictScalars,
        mul_left_comm]
      exact mul_pos (Complex.normSq_pos.2 (derivFactor_ne_zero σ w)) hpos

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The tuples rearranged and mapped have the derivatives rearranged and multiplied. -/
theorem hasMFDerivAt_rearrange (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') (π : Equiv.Perm (Fin d))
    (P : Fin d → S) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
        (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) (fun (p : Fin d → S) k => σ (p (π k))) P
      (ContinuousLinearMap.pi fun k => derivFactor σ (P (π k)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (π k)) := by
  refine ⟨(continuous_pi fun k => σ.continuous.comp (continuous_apply (π k))).continuousAt, ?_⟩
  have hrange : range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = univ :=
    eq_univ_of_forall fun y => ⟨y, rfl⟩
  rw [hrange]
  suffices h : HasFDerivAt (fun (z : Fin d → ℂ) k =>
      chartAt ℂ (σ (P (π k))) (σ ((chartAt ℂ (P (π k))).symm (z (π k)))))
      (ContinuousLinearMap.pi fun k => derivFactor σ (P (π k)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (π k))
      (fun j => chartAt ℂ (P j) (P j)) from h.hasFDerivWithinAt
  refine hasFDerivAt_pi.2 fun k => ?_
  exact HasFDerivAt.comp (f := fun z : Fin d → ℂ => z (π k))
    (g := fun z => chartAt ℂ (σ (P (π k))) (σ ((chartAt ℂ (P (π k))).symm z)))
    (fun j => chartAt ℂ (P j) (P j))
    (hasFDerivAt_chart (σ.mdifferentiable (by simp) (P (π k))))
    (hasFDerivAt_apply (π k) fun j => chartAt ℂ (P j) (P j))

variable {a b : Fin d → Set S} {a' b' : Fin d → Set S'}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Corner angles do not change with the surface. -/
theorem isCornerAngle_of_surface (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    (hperm : ∀ (p : Fin d → S') (π : Equiv.Perm (Fin d)), q' (p ∘ π) = q' p)
    (π ρ : Equiv.Perm (Fin d)) (ha : ∀ k, a' k = σ '' a (π k))
    (hb : ∀ k, b' k = σ '' b (ρ k)) {x : X} {Θ : ℝ}
    (h : IsCornerAngle (fun p => q' fun k => σ (p k)) a b x Θ) :
    IsCornerAngle q' a' b' x Θ := by
  obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := h
  have hU : (⋃ j, b' j) = σ '' ⋃ j, b j := by
    simp only [hb, image_iUnion]
    exact ρ.iSup_comp (g := fun j => σ '' b j)
  refine ⟨fun k => σ (p (π k)), fun k => derivFactor σ (p (π k)) * ta (π k),
    fun k => derivFactor σ (p (π k)) * tb (π k),
    (hperm (fun k => σ (p k)) π).trans hp, fun k => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hk (π k)
    have hd := σ.mdifferentiable (by simp) (p (π k))
    exact ⟨ha k ▸ mem_image_of_mem σ h1, ha k ▸ isTangentVector_image hd h2,
      mul_ne_zero (derivFactor_ne_zero σ _) h3, hU ▸ isTangentVector_image hd h4,
      mul_ne_zero (derivFactor_ne_zero σ _) h5⟩
  · simp only [lineAngle_mul (derivFactor_ne_zero σ _)]
    rw [hΘ]
    exact (Equiv.sum_comp π fun k => lineAngle (ta k) (tb k)).symm

/-- Boundary angles do not change with the surface. -/
theorem isBoundaryAngle_of_surface (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    (hperm : ∀ (p : Fin d → S') (π : Equiv.Perm (Fin d)), q' (p ∘ π) = q' p)
    (hdiff : MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q')
    (π : Equiv.Perm (Fin d))
    (ha : ∀ k, a' k = σ '' a (π k)) {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (h : IsBoundaryAngle (fun p => q' fun k => σ (p k)) a u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle q' a' u Ψ t₀ t₁ ϑ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  set ε : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ) with hε
  have hε2 : ε * ε = 1 := by
    rw [hε, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hfun : (fun p : Fin d → S => q' fun k => σ (p k)) =
      q' ∘ fun (p : Fin d → S) k => σ (p (π k)) :=
    funext fun p => (hperm (fun k => σ (p k)) π).symm
  refine ⟨hc, fun t k => σ (P t (π k)), fun t k => derivFactor σ (P t (π k)) * τ t (π k),
    fun t => ε * D t, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD t ht
  refine ⟨(hperm (fun k => σ (P t k)) π).trans h1, fun k =>
    ⟨ha k ▸ mem_image_of_mem σ (h2 (π k)).1,
      ha k ▸ isTangentVector_image (σ.mdifferentiable (by simp) _) (h2 (π k)).2⟩, ?_,
    mul_ne_zero (fun h => by simp [h] at hε2) h4, ?_⟩
  · have hchain := ((hdiff _).hasMFDerivAt.comp (P t) (hasMFDerivAt_rearrange σ π (P t))).mfderiv
    rw [← hfun] at hchain
    refine ((congrArg (ε * ·) h3).trans (Matrix.det_permute' π _).symm).trans (congrArg _ ?_)
    ext i k
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id]
    refine congrArg (fun v => Ψ (Complex.exp (t * Complex.I)) v i) ?_
    rw [hchain]
    refine congrArg (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q'
      fun j => σ (P t (π j))) (funext fun j => ?_)
    change derivFactor σ (P t (π j)) •
        (Pi.single (M := fun _ : Fin d => ℂ) (π k) (τ t (π k)) (π j)) =
      Pi.single (M := fun _ : Fin d => ℂ) k (derivFactor σ (P t (π k)) * τ t (π k)) j
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk, π.injective.eq_iff]
  · have hn : ‖ε‖ = 1 := by
      have h := congrArg norm hε2
      rw [norm_mul, norm_one] at h
      nlinarith [norm_nonneg ε]
    rw [norm_mul, hn, one_mul, mul_pow, sq ε, hε2, one_mul, h5]

/-- The Maslov index of a disc does not change with the surface. -/
theorem hasMaslovIndex_of_surface (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    (hperm : ∀ (p : Fin d → S') (π : Equiv.Perm (Fin d)), q' (p ∘ π) = q' p)
    (hdiff : MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q')
    (π ρ : Equiv.Perm (Fin d))
    (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k)) {x y : X}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {μ : ℤ}
    (h : HasMaslovIndex (fun p => q' fun k => σ (p k)) a b x y u μ) :
    HasMaslovIndex q' a' b' x y u μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩ := h
  exact ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, isBoundaryAngle_of_surface σ hperm hdiff π ha hα,
    isBoundaryAngle_of_surface σ hperm hdiff ρ hb hβ,
    isCornerAngle_of_surface σ hperm π ρ ha hb hx,
    isCornerAngle_of_surface σ hperm π ρ ha hb hy, hμ⟩

end FloerAnalysis.Transport
