/-
Positive coordinates near the cylinder over a closed orbit and the signs of intersections.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.TubeFrame
import Canon.Lemmas.EmbeddedContact.Index.Coordinates
import Canon.Lemmas.EmbeddedContact.Index.ModelCount
import Canon.Lemmas.Manifold.CapDomain

/-!
# Signs of intersections near a closed orbit

Height, angle and two normal coordinates are positive coordinates near the cylinder over a closed
orbit.  Two surfaces that are graphs of functions of height and angle meet where the difference of
the functions vanishes, and the signs of the common points are those of its Jacobian determinant.

## Main definitions

* `EmbeddedContact.tubePoint T Ψ σ q`: the point with the coordinates `q`.

## Main results

* `EmbeddedContact.IsFramedTube.isOrbitTube`: the coordinates are positive on the orbit.
* `EmbeddedContact.intersectionSign_eq_sign_det`: the sign of a common point of two graphs.
-/

open Filter Manifold3 Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- An alternating form on the tangent vectors of two graphs. -/
theorem alternating_graphs (f : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ) (P P' A A' : ℂ →L[ℝ] ℂ) :
    f ![(P 1, A (P 1)), (P Complex.I, A (P Complex.I)), (P' 1, A' (P' 1)),
      (P' Complex.I, A' (P' Complex.I))] =
        P.det * P'.det * (A - A').det * f ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] := by
  have h1 (v : Fin 4 → ℂ × ℂ) : f v =
      pairBasis.det v * f ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] := by
    rw [← pairBasis_eq, mul_comm]
    exact congrArg (fun g : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ => g v) (f.eq_smul_basis_det pairBasis)
  have h2 (p q r s : ℂ × ℂ) : pairBasis.toMatrix ![p, q, r, s] =
      !![p.1.re, q.1.re, r.1.re, s.1.re; p.1.im, q.1.im, r.1.im, s.1.im;
        p.2.re, q.2.re, r.2.re, s.2.re; p.2.im, q.2.im, r.2.im, s.2.im] := by
    have e0 : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl 0 := rfl
    have e1 : finSumFinEquiv.symm (1 : Fin (2 + 2)) = Sum.inl 1 := rfl
    have e2 : finSumFinEquiv.symm (2 : Fin (2 + 2)) = Sum.inr 0 := rfl
    have e3 : finSumFinEquiv.symm (3 : Fin (2 + 2)) = Sum.inr 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Basis.toMatrix_apply, pairBasis, e0, e1, e2, e3]
  have h3 (L : ℂ →L[ℝ] ℂ) (v : ℂ) : L v = v.re • L 1 + v.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (Complex.ext (by simp) (by simp))
  rw [h1, Basis.det_apply, h2]
  refine congrArg (· * _) ?_
  rw [h3 A (P 1), h3 A (P Complex.I), h3 A' (P' 1), h3 A' (P' Complex.I)]
  simp only [Manifold.det_eq_complexCross, Manifold.complexCross]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {σ : ℤˣ}

/-- The point near the cylinder over a closed orbit of period `T` with the height and the angle
`q.1` along it and the coordinate `q.2` across it, after the line has been turned about if `σ` is
minus one. -/
def tubePoint (T : ℝ) (Ψ : ℝ × ℂ → M) (σ : ℤˣ) (q : ℂ × ℂ) : ℝ × M :=
  ((σ : ℤ) * (T * q.1.re), Ψ ((σ : ℤ) * q.1.im, q.2))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem tubePoint_sub_mul_I (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (b w : ℂ) (k : ℕ) :
    tubePoint T Ψ σ (b - k * Complex.I, w) = tubePoint T Ψ σ (b, w) := by
  have h1 : Function.Periodic (fun θ => Ψ (θ, w)) 1 := fun θ => hΨ θ w
  refine Prod.ext (by simp [tubePoint]) ?_
  have h2 : (σ : ℤ) * (b - k * Complex.I).im = (σ : ℤ) * b.im - (σ * k : ℤ) * 1 := by
    simp
    ring
  simp only [tubePoint, h2]
  exact h1.sub_int_mul_eq _

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem tubePoint_eq_cylinderPoint (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (b w : ℂ) :
    tubePoint T Ψ σ (b, w) = cylinderPoint Ψ
      (Complex.exp ((σ : ℤ) * (T * b.re + 2 * Real.pi * b.im * Complex.I)), w) := by
  rw [cylinderPoint_exp hΨ]
  refine Prod.ext ?_ (congrArg (fun θ => Ψ (θ, w)) ?_)
  · simp [tubePoint, logPoint]
  · have := Real.pi_ne_zero
    simp
    field_simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem tubePoint_eq_iff (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (hT : 0 < T)
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ}) {b b' w w' : ℂ} (hw : ‖w‖ < ρ)
    (hw' : ‖w'‖ < ρ) : tubePoint T Ψ σ (b, w) = tubePoint T Ψ σ (b', w') ↔
      w = w' ∧ ∃ n : ℤ, b' = b + n * Complex.I := by
  rw [tubePoint_eq_cylinderPoint hΨ, tubePoint_eq_cylinderPoint hΨ,
    hinj.eq_iff ⟨Complex.exp_ne_zero _, hw⟩ ⟨Complex.exp_ne_zero _, hw'⟩, Prod.ext_iff, and_comm]
  refine and_congr_right fun _ => ?_
  have hσ : ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (T * b.re + 2 * Real.pi * b.im * Complex.I : ℂ) =
        T * b'.re + 2 * Real.pi * b'.im * Complex.I + (σ * n : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination (σ : ℤ) * hn - (T * b.re + 2 * Real.pi * b.im * Complex.I -
        T * b'.re - 2 * Real.pi * b'.im * Complex.I) * hσ
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp [hT.ne'] at h2 h3
    refine ⟨-(σ * n), Complex.ext (by simp [h2]) ?_⟩
    have h4 := mul_left_cancel₀ Real.two_pi_pos.ne' (h3.trans (by ring :
      _ = 2 * Real.pi * (b'.im + (σ : ℤ) * n)))
    simp [h4]
  · rintro ⟨n, rfl⟩
    refine ⟨-(σ * n), ?_⟩
    simp
    ring

/-- The derivative of these coordinates. -/
def tubePointDeriv (T : ℝ) (Ψ : ℝ × ℂ → M) (σ : ℤˣ) (q : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  ((((σ : ℤ) * T : ℝ) • Complex.reCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    ((Ends.modelDeriv Ψ ((σ : ℤ) * q.1.im, q.2)).comp
      (((((σ : ℤ) : ℝ) • Complex.imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)))

theorem contMDiff_tubePoint (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (tubePoint T Ψ σ) := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => ((σ : ℤ) * (T * q.1.re) : ℝ) :=
    contDiff_const.mul (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => (((σ : ℤ) * q.1.im, q.2) : ℝ × ℂ) :=
    (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  exact h1.contMDiff.prodMk (hΨ.comp h2.contMDiff)

theorem hasMFDerivAt_tubePoint (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (q : ℂ × ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (tubePoint T Ψ σ) q
      (tubePointDeriv T Ψ σ q) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => ((σ : ℤ) * (T * q.1.re) : ℝ))
      ((((σ : ℤ) * T : ℝ) • Complex.reCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    ((((σ : ℤ) * T : ℝ) • Complex.reCLM).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun q => by simp [mul_assoc])
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => (((σ : ℤ) * q.1.im, q.2) : ℝ × ℂ))
      (((((σ : ℤ) : ℝ) • Complex.imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) q :=
    (((((σ : ℤ) : ℝ) • Complex.imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun q => by simp)
  exact h1.hasMFDerivAt.prodMk ((hΨ.mdifferentiable (by simp) _).hasMFDerivAt.comp q
    h2.hasMFDerivAt)

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- Coordinates near an orbit that fit a section are positive. -/
theorem IsFramedTube.isOrbitTube (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hΨ : IsFramedTube α J ψ γ T Ψ K) : IsOrbitTube α γ T Ψ := by
  refine ⟨hΨ.isTube.contMDiff, hΨ.isTube.map_add_one, hΨ.isTube.map_zero, fun θ => ?_⟩
  let y := Ψ (θ, 0)
  let R : EuclideanSpace ℝ (Fin 3) := FarFloer.Taubes.reebVector α y
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J y
  let v : EuclideanSpace ℝ (Fin 3) := Ends.modelDeriv Ψ (θ, 0) (0, 1)
  obtain ⟨h1, h2, h3⟩ := hΨ.isTube.modelDeriv_eq θ 1
  replace h1 : Ends.modelDeriv Ψ (θ, 0) (1, 0) = T • R := h1
  replace h3 : Ends.modelDeriv Ψ (θ, 0) (0, Complex.I) = L v := by rwa [mul_one] at h3
  have hA (v : EuclideanSpace ℝ (Fin 3)) : α y ![v] = FarFloer.Taubes.contactCovector α y v :=
    (congrArg (α y) (Matrix.vec_single_eq_const v)).trans (Ends.contactCovector_apply y v).symm
  have h4 : v ≠ 0 := fun h => by
    have h5 : Ends.tubeDeriv T Ψ (θ, 0) (0, 0, 1) = 0 := Prod.ext (mul_zero T) h
    simpa using hΨ.isTube.injective_tubeDeriv θ (h5.trans (map_zero _).symm)
  have h5 : α y (fun _ => v) = 0 := (Ends.contactCovector_apply y _).symm.trans h2
  have h6 : α y (fun _ => L v) = 0 := hJ.2.2.1 y v
  have h7 : 0 < Manifold.extDeriv (𝓡 3) α y ![v, L v] := (hJ.2.2.2 y v h5).2 h4
  have h8 : α y ![T • R] = T := by
    rw [hA, map_smul, Ends.contactCovector_apply]
    exact (congrArg (T • ·) (isReebVector_reebVector hα y).1).trans (mul_one T)
  rw [h1, h3, volume_line]
  refine lt_of_lt_of_eq (mul_pos hΨ.isReebOrbit.1 h7) (Eq.trans ?_ (Manifold.wedgeOne_apply_two
    (I := 𝓡 3) (M := M) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) y (T • R)
      v (L v)).symm)
  rw [h8, hA v, hA (L v), Ends.contactCovector_apply, Ends.contactCovector_apply, h5, h6]
  simp

/-- Coordinates near an orbit are positive near it. -/
theorem IsOrbitTube.eventually_volume_pos (hα : IsContactForm o α) (h : IsOrbitTube α γ T Ψ) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ, 0 < volume α (Ψ (θ, w)) ![(1, 0),
      (0, Ends.modelDeriv Ψ (θ, w) (1, 0)), (0, Ends.modelDeriv Ψ (θ, w) (0, 1)),
        (0, Ends.modelDeriv Ψ (θ, w) (0, Complex.I))] := by
  let A : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ α
  let B : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (Manifold.extDeriv (𝓡 3) α)
  have hA : Continuous A :=
    ((Manifold.isSmoothForm_self_iff A).1 (hα.1.pullback h.contMDiff)).continuous
  have hB : Continuous B :=
    ((Manifold.isSmoothForm_self_iff B).1 (hα.1.extDeriv.pullback h.contMDiff)).continuous
  have hv (q : ℝ × ℂ) : volume α (Ψ q) ![(1, 0), (0, Ends.modelDeriv Ψ q (1, 0)),
      (0, Ends.modelDeriv Ψ q (0, 1)), (0, Ends.modelDeriv Ψ q (0, Complex.I))] =
        A q ![(1, 0)] * B q ![(0, 1), (0, Complex.I)] -
          A q ![(0, 1)] * B q ![(1, 0), (0, Complex.I)] +
            A q ![(0, Complex.I)] * B q ![(1, 0), (0, 1)] := by
    have h1 (v : ℝ × ℂ) : A q ![v] = α (Ψ q) ![Ends.modelDeriv Ψ q v] :=
      congrArg (α (Ψ q)) (funext fun i => by fin_cases i; rfl)
    have h2 (v w : ℝ × ℂ) : B q ![v, w] =
        Manifold.extDeriv (𝓡 3) α (Ψ q) ![Ends.modelDeriv Ψ q v, Ends.modelDeriv Ψ q w] :=
      congrArg (Manifold.extDeriv (𝓡 3) α (Ψ q)) (funext fun i => by fin_cases i <;> rfl)
    rw [volume_line, h1, h1, h1, h2, h2, h2]
    exact Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := M) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) (Ψ q) _ _ _
  have hc : Continuous fun q : ℝ × ℂ => volume α (Ψ q) ![(1, 0), (0, Ends.modelDeriv Ψ q (1, 0)),
      (0, Ends.modelDeriv Ψ q (0, 1)), (0, Ends.modelDeriv Ψ q (0, Complex.I))] := by
    have h1 (v : Fin 1 → ℝ × ℂ) : Continuous fun q => A q v :=
      ((ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) ℝ v).continuous).comp hA
    have h2 (v : Fin 2 → ℝ × ℂ) : Continuous fun q => B q v :=
      ((ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) ℝ v).continuous).comp hB
    simp only [hv]
    exact (((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))).add ((h1 _).mul (h2 _))
  refine Ends.eventually_forall_of_periodic (fun θ => ?_) fun w θ => ?_
  · exact Tendsto.eventually_const_lt (h.volume_pos θ) (hc.comp continuous_swap).continuousAt
  · have h1 : Ends.modelDeriv Ψ (θ + 1, w) = Ends.modelDeriv Ψ (θ, w) :=
      ContinuousLinearMap.ext fun v => congrArg Prod.snd
        (DFunLike.congr_fun (Ends.tubeDeriv_add_one (T := T) h.contMDiff h.map_add_one θ w) (0, v))
    beta_reduce
    rw [h1, h.map_add_one]

/-- The coordinates near the cylinder are positive. -/
theorem IsOrbitTube.eventually_volume_tubePointDeriv_pos (hα : IsContactForm o α)
    (h : IsOrbitTube α γ T Ψ) (hT : 0 < T) (σ : ℤˣ) : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ b : ℂ,
      0 < volume α (tubePoint T Ψ σ (b, w)).2 ![tubePointDeriv T Ψ σ (b, w) (1, 0),
        tubePointDeriv T Ψ σ (b, w) (Complex.I, 0), tubePointDeriv T Ψ σ (b, w) (0, 1),
          tubePointDeriv T Ψ σ (b, w) (0, Complex.I)] := by
  filter_upwards [h.eventually_volume_pos hα] with w hw b
  have h1 := hw ((σ : ℤ) * b.im)
  let D := Ends.modelDeriv Ψ ((σ : ℤ) * b.im, w)
  have hL (h k : ℂ) : tubePointDeriv T Ψ σ (b, w) (h, k) =
      ((σ : ℤ) * T * h.re, D ((σ : ℤ) * h.im, k)) := rfl
  have e1 : tubePointDeriv T Ψ σ (b, w) (1, 0) = ((σ : ℤ) * T : ℝ) • (1, 0) := by
    rw [hL]
    exact Prod.ext (by simp) (by simp [Prod.mk_zero_zero])
  have e2 : tubePointDeriv T Ψ σ (b, w) (Complex.I, 0) = ((σ : ℤ) : ℝ) • (0, D (1, 0)) := by
    rw [hL]
    refine Prod.ext (by simp) ((congrArg D ?_).trans (map_smul D ((σ : ℤ) : ℝ) (1, 0)))
    simp
  have e3 (k : ℂ) : tubePointDeriv T Ψ σ (b, w) (0, k) = (0, D (0, k)) := by
    rw [hL]
    simp
  have h2 := (volumeForm α (Ψ ((σ : ℤ) * b.im, w))).toMultilinearMap.map_smul_univ
    ![(σ : ℤ) * T, (σ : ℤ), 1, 1] ![(1, 0), (0, D (1, 0)), (0, D (0, 1)), (0, D (0, Complex.I))]
  have h3 : (fun i => (![(σ : ℤ) * T, (σ : ℤ), 1, 1] : Fin 4 → ℝ) i •
      (![(1, 0), (0, D (1, 0)), (0, D (0, 1)), (0, D (0, Complex.I))] :
        Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) i) =
      ![((σ : ℤ) * T : ℝ) • (1, 0), ((σ : ℤ) : ℝ) • (0, D (1, 0)), (0, D (0, 1)),
        (0, D (0, Complex.I))] := by
    funext i
    fin_cases i <;> simp
  have h4 : ∏ i, (![(σ : ℤ) * T, (σ : ℤ), 1, 1] : Fin 4 → ℝ) i = T := by
    have hσ : (((σ : ℤ) : ℝ)) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    simp [Fin.prod_univ_four]
    linear_combination T * hσ
  have h5 (v : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
      (volumeForm α (Ψ ((σ : ℤ) * b.im, w))).toMultilinearMap v =
        volume α (Ψ ((σ : ℤ) * b.im, w)) v := volumeForm_apply _ v
  rw [h3, h4, h5, h5] at h2
  rw [e1, e2, e3, e3]
  exact (mul_pos hT h1).trans_eq h2.symm

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D']

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a surface that is the graph of a function in some coordinates. -/
theorem pairDeriv_graph {Λ : ℂ × ℂ → ℝ × M} {g : D → ℝ × M} {z : D} {β : D → ℂ} {P : ℂ →L[ℝ] ℂ}
    {f : ℂ → ℂ} {L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hΛ : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Λ (β z, f (β z)) L)
    (hβ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) β z P) (hf : DifferentiableAt ℝ f (β z))
    (hg : g =ᶠ[𝓝 z] fun y => Λ (β y, f (β y))) (v : ℂ) :
    pairDeriv g z v = L (P v, fderiv ℝ f (β z) (P v)) := by
  have h1 := (((hasFDerivAt_id (𝕜 := ℝ) (β z)).prodMk hf.hasFDerivAt).hasMFDerivAt).comp z hβ
  have h2 := (hΛ.comp z h1).congr_of_eventuallyEq hg
  rw [pairDeriv_eq_mfderiv h2.mdifferentiableAt]
  exact DFunLike.congr_fun h2.mfderiv v

/-- **The sign of a common point** of the graphs of two functions in positive coordinates. -/
theorem intersectionSign_eq_sign_det {Λ : ℂ × ℂ → ℝ × M} {g : D → ℝ × M} {g' : D' → ℝ × M} {z : D}
    {w : D'} {β : D → ℂ} {β' : D' → ℂ} {P P' : ℂ →L[ℝ] ℂ} {f f' : ℂ → ℂ} {b : ℂ}
    {L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hΛ : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Λ (b, f b) L)
    (hL : 0 < volume α (Λ (b, f b)).2 ![L (1, 0), L (Complex.I, 0), L (0, 1), L (0, Complex.I)])
    (hβ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) β z P) (hβz : β z = b) (hP : 0 < P.det)
    (hg : g =ᶠ[𝓝 z] fun y => Λ (β y, f (β y))) (hf : DifferentiableAt ℝ f b)
    (hβ' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) β' w P') (hβw : β' w = b) (hP' : 0 < P'.det)
    (hg' : g' =ᶠ[𝓝 w] fun y => Λ (β' y, f' (β' y))) (hf' : DifferentiableAt ℝ f' b)
    (h : f b = f' b) :
    intersectionSign α g g' z w = SignType.sign (fderiv ℝ (fun b => f b - f' b) b).det := by
  have h2 := alternating_graphs ((volumeForm α (Λ (b, f b)).2).toAlternatingMap.compLinearMap
    L.toLinearMap) P P' (fderiv ℝ f b) (fderiv ℝ f' b)
  have h3 (p q r s : ℂ × ℂ) : (volumeForm α (Λ (b, f b)).2).toAlternatingMap.compLinearMap
      L.toLinearMap ![p, q, r, s] = volume α (Λ (b, f b)).2 ![L p, L q, L r, L s] :=
    (volumeForm_apply _ _).trans (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  rw [h3, h3] at h2
  subst hβz
  have h4 : (g z).2 = (Λ (β z, f (β z))).2 := by rw [hg.self_of_nhds]
  have h5 := pairDeriv_graph hΛ hβ hf hg
  rw [h, ← hβw] at hΛ
  have h6 := pairDeriv_graph hΛ hβ' (hβw ▸ hf') hg'
  rw [hβw] at h6
  rw [intersectionSign, h5, h5, h6, h6, h4, h2, fderiv_fun_sub hf hf', sign_mul, sign_mul,
    sign_pos (mul_pos hP hP'), sign_pos hL, one_mul, mul_one]

end EmbeddedContact
