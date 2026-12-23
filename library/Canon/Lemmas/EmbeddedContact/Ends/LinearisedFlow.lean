/-
The linearised Reeb flow along a closed orbit in coordinates.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.EmbeddedContact.Ends.Tube
import Canon.Lemmas.EmbeddedContact.Ends.Variation
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.ReebVector

/-!
# The linearised Reeb flow in coordinates

In coordinates near a closed orbit the linearised Reeb flow along the orbit is the flow of the
equation `h' = i S h`, where `S` is the normal term of the almost complex structure.

## Main results

* `EmbeddedContact.Ends.IsTubeStructure.fderiv_field`: the linearised field and the normal term.
* `EmbeddedContact.Ends.exists_flowDifferential_eq_modelDeriv`: the linearised flow in coordinates.
* `EmbeddedContact.Ends.IsTube.exists_variation_eq`: the linearised flow, for a structure that takes
  the direction of the line to the Reeb field.
* `EmbeddedContact.Ends.IsTube.exists_flowDifferential_eq`: the flow on the contact plane.
-/

open Complex Filter Manifold3 Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The structure turns the direction of the angle back to that of the line. -/
theorem IsTubeStructure.apply_angle (hK : IsTubeStructure K) (θ : ℝ) :
    K (θ, 0) (0, 1, 0) = -(1, 0, 0) := by
  rw [← hK.apply_height, hK.apply_apply]

/-- The structure turns the direction of the line to a field whose linearisation along the orbit is
given by the normal term. -/
theorem IsTubeStructure.fderiv_field (hK : IsTubeStructure K) (θ : ℝ) (q : ℝ × ℂ) :
    (fderiv ℝ (fun p => (K p (1, 0, 0)).2) (θ, 0) q).2 = I * normalTerm K θ q.2 := by
  set D := fderiv ℝ K (θ, 0) with hD
  have hd : HasFDerivAt K D (θ, 0) := (hK.contDiff.differentiable (by simp) _).hasFDerivAt
  have hc (v : ℝ × ℝ × ℂ) : HasFDerivAt (fun p => K p v) (D.flip v) (θ, 0) := by
    simpa using hd.clm_apply (hasFDerivAt_const v (θ, (0 : ℂ)))
  have h1 := (hd.clm_apply (hc (1, 0, 0))).unique
    ((hasFDerivAt_const (-(1, 0, 0) : ℝ × ℝ × ℂ) (θ, (0 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun p => hK.apply_apply p (1, 0, 0)))
  have h2 : D (1, 0) (0, 1, 0) = 0 :=
    ((hc (0, 1, 0)).comp_hasDerivAt θ
      ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℂ)))).unique
      ((hasDerivAt_const θ (-(1, 0, 0) : ℝ × ℝ × ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => hK.apply_angle t))
  have h3 : (D q (0, 1, 0)).2.2 = normalTerm K θ q.2 := by
    have : q = q.1 • (1, 0) + (0, q.2) := by ext <;> simp
    rw [this, map_add, map_smul]
    simp [h2, normalTerm, ← hD]
  have h4 : K (θ, 0) (D q (1, 0, 0)) + D q (0, 1, 0) = 0 := by
    simpa [hK.apply_height] using DFunLike.congr_fun h1 q
  have h5 (u : ℝ × ℝ × ℂ) : (K (θ, 0) u).2.2 = I * u.2.2 := by
    have : u = u.1 • (1, 0, 0) + u.2.1 • (0, 1, 0) + (0, 0, u.2.2) := by ext <;> simp
    rw [this, map_add, map_add, map_smul, map_smul, hK.apply_height, hK.apply_angle,
      hK.apply_normal]
    simp
  have h6 := congrArg (fun u => u.2.2) h4
  simp only [Prod.snd_add, h5, h3, Prod.snd_zero] at h6
  rw [((hc (1, 0, 0)).snd).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_snd']
  linear_combination -I * h6 + (D q (1, 0, 0)).2.2 * I_mul_I

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {γ : ℝ → M} {T : ℝ}
  {Ψ : ℝ × ℂ → M}

theorem tubeDeriv_apply (T : ℝ) (Ψ : ℝ × ℂ → M) (p : ℝ × ℂ) (v : ℝ × ℝ × ℂ) :
    tubeDeriv T Ψ p v = (T * v.1, modelDeriv Ψ p v.2) := rfl

/-- The coordinates are a local diffeomorphism along the orbit. -/
theorem IsTube.bijective_modelDeriv (hK : IsTube X γ T Ψ K) (θ : ℝ) :
    Function.Bijective (modelDeriv Ψ (θ, 0)) := by
  have hi : Function.Injective (modelDeriv Ψ (θ, 0)).toLinearMap := fun v w h =>
    (Prod.ext_iff.1 (hK.injective_tubeDeriv θ (a₁ := (0, v)) (a₂ := (0, w)) (Prod.ext rfl h))).2
  exact ⟨hi, ((modelDeriv Ψ (θ, 0)).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).1 hi⟩

theorem IsTube.period_ne_zero (hK : IsTube X γ T Ψ K) : T ≠ 0 := fun h => by
  have := hK.injective_tubeDeriv 0 (a₁ := (1, 0)) (a₂ := 0) (by
    rw [tubeDeriv_apply, tubeDeriv_apply, h, zero_mul, zero_mul]
    rfl)
  simp at this

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

theorem contactCovector_apply (x : M) (v : EuclideanSpace ℝ (Fin 3)) :
    contactCovector α x v = α x (fun _ => v) :=
  congrArg (α x) (funext fun i => by fin_cases i; rfl)

variable [IsManifold (𝓡 3) ∞ M] {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

theorem isReebVector_reebVector (hα : IsContactForm o α) (x : M) :
    IsReebVector α x (reebVector α x) :=
  Classical.epsilon_spec (p := fun v : EuclideanSpace ℝ (Fin 3) => IsReebVector α x v)
    (Reeb.existsUnique_isReebVector hα x).exists

/-- The structure of the symplectisation takes the direction of the line to the Reeb field. -/
theorem complexStructure_apply_height (x : M) :
    complexStructure α J x (1, 0) = (0, reebVector α x) := by
  have h1 : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J x) 0 = 0 :=
    _root_.map_zero _
  refine Prod.ext (by simp [complexStructure]) (Eq.trans (b := (1 : ℝ) • reebVector α x +
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J x) 0) rfl ?_)
  rw [h1, one_smul, add_zero]

/-- The structure near the orbit in coordinates, by its two components. -/
theorem IsTube.eventually_modelDeriv (hK : IsTube (complexStructure α J) γ T Ψ K) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ (θ : ℝ) (v : ℝ × ℝ × ℂ),
      T * (K (θ, w) v).1 = -contactCovector α (Ψ (θ, w)) (modelDeriv Ψ (θ, w) v.2) ∧
      modelDeriv Ψ (θ, w) (K (θ, w) v).2 = (T * v.1) • reebVector α (Ψ (θ, w)) +
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J (Ψ (θ, w)))
          (modelDeriv Ψ (θ, w) v.2) := by
  filter_upwards [hK.eventually_comp] with w hw θ v
  exact Prod.ext_iff.1 (DFunLike.congr_fun (hw θ) v)

/-- The differential of the coordinates along the orbit: they turn the direction of the angle to the
Reeb field, and the normal plane to the contact plane with its complex structure. -/
theorem IsTube.modelDeriv_eq (hK : IsTube (complexStructure α J) γ T Ψ K) (θ : ℝ) (h : ℂ) :
    modelDeriv Ψ (θ, 0) (1, 0) = T • reebVector α (Ψ (θ, 0)) ∧
      contactCovector α (Ψ (θ, 0)) (modelDeriv Ψ (θ, 0) (0, h)) = 0 ∧
      modelDeriv Ψ (θ, 0) (0, I * h) = J (Ψ (θ, 0)) (modelDeriv Ψ (θ, 0) (0, h)) := by
  have h1 := (hK.eventually_modelDeriv.self_of_nhds θ (1, 0, 0)).2
  have h2 := hK.eventually_modelDeriv.self_of_nhds θ (0, 0, h)
  rw [hK.isTubeStructure.apply_height, mul_one] at h1
  rw [hK.isTubeStructure.apply_normal, mul_zero, zero_smul, zero_add] at h2
  refine ⟨h1.trans ?_, neg_eq_zero.1 h2.1.symm, h2.2⟩
  rw [Prod.mk_zero_zero, _root_.map_zero, _root_.map_zero, add_zero]

/-- The Reeb field preserves the contact form: the value of the form on a variation of trajectories
is constant along them. -/
theorem contactCovector_variation (hα : IsContactForm o α) {F : ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F)
    (hFR : ∀ z, modelDeriv F z (1, 0) = T • reebVector α (F z)) (t : ℝ) :
    contactCovector α (F (t, 0)) (modelDeriv F (t, 0) (0, 1)) =
      contactCovector α (F (0, 0)) (modelDeriv F (0, 0) (0, 1)) := by
  let β : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F α
  have hβ : ContDiff ℝ ∞ β := (Manifold.isSmoothForm_self_iff β).1 (hα.1.pullback hF)
  have hβa (z v : ℝ × ℝ) : β z ![v] = contactCovector α (F z) (modelDeriv F z v) :=
    congrArg (α (F z)) (funext fun i => by fin_cases i; rfl)
  have hd (z : ℝ × ℝ) : fderiv ℝ (fun y => β y ![(0, 1)]) z (1, 0) = 0 := by
    have h := Manifold.extDeriv_oneForm_apply (hβ.differentiable (by simp) z) (1, 0) (0, 1)
    have hc (y : ℝ × ℝ) : β y ![(1, 0)] = T := by
      rw [hβa, hFR, map_smul, contactCovector_apply, (isReebVector_reebVector hα _).1, smul_eq_mul,
        mul_one]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡 3) α (F z)).toContinuousLinearMap ![0, modelDeriv F z (0, 1)] 0
    have hL (v : EuclideanSpace ℝ (Fin 3)) :
        L v = Manifold.extDeriv (𝓡 3) α (F z) ![v, modelDeriv F z (0, 1)] :=
      congrArg (Manifold.extDeriv (𝓡 3) α (F z)) (funext fun i => by fin_cases i <;> rfl)
    have h2 : L (modelDeriv F z (1, 0)) = 0 := by
      rw [hFR, map_smul, hL]
      exact (congrArg (T • ·) ((isReebVector_reebVector hα _).2 _)).trans (smul_zero T)
    have h3 : Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) β z ![(1, 0), (0, 1)] = 0 := by
      rw [Manifold.extDeriv_pullback hα.1 hF]
      refine (congrArg (Manifold.extDeriv (𝓡 3) α (F z)) (funext fun i => ?_)).trans
        ((hL _).symm.trans h2)
      fin_cases i <;> rfl
    rw [funext hc, h3] at h
    simpa using h.symm
  have hc (s : ℝ) : HasDerivAt (fun s => β (s, 0) ![(0, 1)]) 0 s := by
    have hβd : DifferentiableAt ℝ (fun y => β y ![(0, 1)]) (s, 0) :=
      (hβ.differentiable (by simp) _).continuousAlternatingMap_apply_const _
    exact (hβd.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))).congr_deriv (hd _)
  rw [← hβa, ← hβa]
  exact is_const_of_deriv_eq_zero (fun s => (hc s).differentiableAt) (fun s => (hc s).deriv) t 0

/-- If `k` is the Reeb field in coordinates, then the flow moves a vector along a trajectory by the
linearised equation of `k`. The value of the contact form on the vector does not change. -/
theorem exists_flowDifferential_eq_modelDeriv [T2Space M] (hα : IsContactForm o α)
    {φ : ℝ → M → M} (hφ : IsReebFlow α φ) (hγ : IsReebTrajectory α γ)
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (hΨγ : ∀ t, Ψ (t, 0) = γ (T * t))
    (hb : ∀ t, Function.Bijective (modelDeriv Ψ (t, 0))) {k : ℝ × ℂ → ℝ × ℂ}
    (hk : Differentiable ℝ k) (hkΨ : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ,
      modelDeriv Ψ (θ, w) (k (θ, w)) = T • reebVector α (Ψ (θ, w))) (q₀ : ℝ × ℂ) :
    ∃ q : ℝ → ℝ × ℂ, q 0 = q₀ ∧ (∀ t, HasDerivAt q (fderiv ℝ k (t, 0) (q t)) t) ∧ ∀ t,
      flowDifferential φ (T * t) (γ 0) (modelDeriv Ψ (0, 0) q₀) = modelDeriv Ψ (t, 0) (q t) ∧
      contactCovector α (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (q t)) =
        contactCovector α (Ψ (0, 0)) (modelDeriv Ψ (0, 0) q₀) := by
  have hφγ (t : ℝ) : φ t (γ 0) = γ t :=
    congrFun (Reeb.trajectory_eq hα hφ (hφ.2.2 (γ 0)) hγ (t₀ := 0) (hφ.2.1 _)) t
  have hΨ0 : Ψ 0 = γ 0 := (hΨγ 0).trans (by rw [mul_zero])
  let F : ℝ × ℝ → M := fun z => φ (T * z.1) (Ψ (z.2 • q₀))
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F :=
    hφ.1.comp (ContMDiff.prodMk (ContDiff.contMDiff (by fun_prop))
      (hΨ.comp (ContDiff.contMDiff (by fun_prop))))
  have hFΨ (t : ℝ) : F (t, 0) = Ψ (t, 0) := by simp only [F, zero_smul, hΨ0, hφγ, hΨγ]
  have hFR (z : ℝ × ℝ) : modelDeriv F z (1, 0) = T • reebVector α (F z) := by
    have hy := hφ.2.2 (Ψ (z.2 • q₀))
    have hl := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
    have hT := (hasFDerivAt_id (𝕜 := ℝ) z.1).const_mul T
    have hA : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F (t, z.2)) z.1 _ :=
      HasMFDerivAt.comp z.1 ((hF z).mdifferentiableAt (by simp)).hasMFDerivAt hl.hasMFDerivAt
    have hB : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F (t, z.2)) z.1 _ :=
      HasMFDerivAt.comp z.1 (hy.1 (T * z.1)).hasMFDerivAt hT.hasMFDerivAt
    refine ((DFunLike.congr_fun (hasMFDerivAt_unique hA hB) (1 : ℝ)).trans
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => φ t (Ψ (z.2 • q₀))) (T * z.1)).map_smul T (1 : ℝ))).trans
      (congrArg (T • ·) ?_)
    exact (Reeb.existsUnique_isReebVector hα _).unique (hy.2 (T * z.1))
      (isReebVector_reebVector hα _)
  have hFh (t : ℝ) : modelDeriv F (t, 0) (0, 1) =
      flowDifferential φ (T * t) (γ 0) (modelDeriv Ψ (0, 0) q₀) := by
    have h0 : (0 : ℝ) • q₀ = 0 := zero_smul ..
    have hl := hasFDerivAt_prodMk_right (𝕜 := ℝ) t (0 : ℝ)
    have hh := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const q₀
    have hA : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => F (t, s)) 0 _ :=
      HasMFDerivAt.comp 0 ((hF (t, 0)).mdifferentiableAt (by simp)).hasMFDerivAt hl.hasMFDerivAt
    have hΨd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ ((0 : ℝ) • q₀)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ 0) := by
      rw [h0]
      exact ((hΨ _).mdifferentiableAt (by simp)).hasMFDerivAt
    have hφd : HasMFDerivAt (𝓡 3) (𝓡 3) (φ (T * t)) (Ψ ((0 : ℝ) • q₀))
        (mfderiv (𝓡 3) (𝓡 3) (φ (T * t)) (γ 0)) := by
      rw [h0, hΨ0]
      exact ((hφ.1.comp (contMDiff_const.prodMk contMDiff_id) (γ 0)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have hB : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => F (t, s)) 0 _ :=
      HasMFDerivAt.comp 0 hφd (HasMFDerivAt.comp 0 hΨd hh.hasMFDerivAt)
    exact (DFunLike.congr_fun (hasMFDerivAt_unique hA hB) (1 : ℝ)).trans
      (congrArg (fun w => flowDifferential φ (T * t) (γ 0) (modelDeriv Ψ (0, 0) w))
        (one_smul ℝ q₀))
  choose q hq using fun t => (hb t).2 (modelDeriv F (t, 0) (0, 1))
  have hq0 : q 0 = q₀ := (hb 0).1 <| by
    have h0 : φ (T * 0) = id := by
      rw [mul_zero]
      exact funext hφ.2.1
    have h1 := (hq 0).trans (hFh 0)
    rwa [flowDifferential, h0, mfderiv_id] at h1
  refine ⟨q, hq0, fun t => ?_, fun t => ⟨by rw [hq, hFh], ?_⟩⟩
  · exact hasDerivAt_variation (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hΨ) (hb t))
      (X := fun x => T • reebVector α x) (hk _) (((continuous_snd.tendsto' ((t, 0) : ℝ × ℂ) 0
        rfl).eventually hkΨ).mono fun p hp => hp p.1) hF hFR (c := fun t => (t, 0)) (by fun_prop)
      rfl hFΨ hq
  · have h1 := contactCovector_variation hα hF hFR t
    rwa [hFΨ, hFΨ, ← hq, ← hq, hq0] at h1

/-- A structure that takes the direction of the line to the Reeb field, in coordinates. -/
theorem IsTube.eventually_modelDeriv_field (hK : IsTube X γ T Ψ K)
    (hX : ∀ x, X x (1, 0) = (0, reebVector α x)) : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ : ℝ,
      modelDeriv Ψ (θ, w) (K (θ, w) (1, 0, 0)).2 = T • reebVector α (Ψ (θ, w)) := by
  filter_upwards [hK.eventually_comp] with w hw θ
  have h1 := congrArg Prod.snd (DFunLike.congr_fun (hw θ) (1, 0, 0))
  have h2 : tubeDeriv T Ψ (θ, w) (1, 0, 0) = T • (1, 0) := by
    rw [tubeDeriv_apply, Prod.mk_zero_zero, _root_.map_zero]
    simp
  refine h1.trans ?_
  rw [ContinuousLinearMap.comp_apply, h2, map_smul, hX]
  rfl

/-- **The linearised flow in coordinates**, for a structure that takes the direction of the line to
the Reeb field: across the orbit it is the flow of the linear equation given by the normal term. -/
theorem IsTube.exists_variation_eq [T2Space M] (hα : IsContactForm o α) {φ : ℝ → M → M}
    (hφ : IsReebFlow α φ) (hγ : IsReebTrajectory α γ) (hK : IsTube X γ T Ψ K)
    (hX : ∀ x, X x (1, 0) = (0, reebVector α x)) (q₀ : ℝ × ℂ) :
    ∃ q : ℝ → ℝ × ℂ, q 0 = q₀ ∧
      (∀ t, HasDerivAt (fun t => (q t).2) (I * normalTerm K t (q t).2) t) ∧
      ∀ t, flowDifferential φ (T * t) (γ 0) (modelDeriv Ψ (0, 0) q₀) = modelDeriv Ψ (t, 0) (q t) ∧
        contactCovector α (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (q t)) =
          contactCovector α (Ψ (0, 0)) (modelDeriv Ψ (0, 0) q₀) := by
  obtain ⟨q, hq0, hqd, hq⟩ := exists_flowDifferential_eq_modelDeriv hα hφ hγ hK.contMDiff
    hK.map_zero hK.bijective_modelDeriv (k := fun p => (K p (1, 0, 0)).2)
    ((hK.isTubeStructure.contDiff.clm_apply contDiff_const).snd.differentiable (by simp))
    (hK.eventually_modelDeriv_field hX) q₀
  exact ⟨q, hq0, fun t => ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
    (hqd t)).congr_deriv (hK.isTubeStructure.fderiv_field t (q t)), hq⟩

/-- **The linearised flow in coordinates.**  Along a closed orbit the linearised Reeb flow is the
flow of the linear equation given by the normal term. -/
theorem IsTube.exists_flowDifferential_eq [T2Space M] (hα : IsContactForm o α) {φ : ℝ → M → M}
    (hφ : IsReebFlow α φ) (hγ : IsReebTrajectory α γ) (hK : IsTube (complexStructure α J) γ T Ψ K)
    (h₀ : ℂ) :
    ∃ h : ℝ → ℂ, h 0 = h₀ ∧ (∀ t, HasDerivAt h (I * normalTerm K t (h t)) t) ∧
      ∀ t, flowDifferential φ (T * t) (γ 0) (modelDeriv Ψ (0, 0) (0, h₀)) =
        modelDeriv Ψ (t, 0) (0, h t) := by
  obtain ⟨q, hq0, hqd, hq⟩ :=
    hK.exists_variation_eq hα hφ hγ complexStructure_apply_height (0, h₀)
  have hq1 (t : ℝ) : (q t).1 = 0 := by
    have h3 : q t = (q t).1 • (1, 0) + (0, (q t).2) := by ext <;> simp
    have h4 := hK.modelDeriv_eq t (q t).2
    have h5 := (hq t).2
    rw [(hK.modelDeriv_eq 0 h₀).2.1, h3, map_add, map_smul, h4.1, map_add, map_smul, map_smul,
      h4.2.1, contactCovector_apply, (isReebVector_reebVector hα _).1] at h5
    simpa [hK.period_ne_zero] using h5
  refine ⟨fun t => (q t).2, congrArg Prod.snd hq0, hqd, fun t => ?_⟩
  rw [(hq t).1, ← hq1 t]

end EmbeddedContact.Ends
