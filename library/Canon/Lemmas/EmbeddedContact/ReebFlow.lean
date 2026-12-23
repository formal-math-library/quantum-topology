/-
The flow of the Reeb vector field of a contact form.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.Manifold.SmoothCurve
import Canon.Lemmas.Manifold3.ReebField

/-!
# The Reeb flow

The flow of the Reeb vector field is an action of the line that preserves the contact form.

## Main results

* `EmbeddedContact.exists_shift`: closed orbits with one image differ by a shift of the time.
* `EmbeddedContact.flow_add`, `EmbeddedContact.flowDifferential_add`: the flow is an action.
* `EmbeddedContact.apply_flowDifferential`: the flow preserves the contact form.
* `EmbeddedContact.continuous_flowDifferential`: the flow moves vectors continuously.
-/

open Function Manifold3 Manifold3.Reeb Set EmbeddedContact.Ends
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The derivative of a map of two real variables in the direction of the first. -/
theorem modelDeriv_apply_fst {F : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F z) :
    modelDeriv F z (1, 0) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F (t, z.2)) z.1 (1 : ℝ) :=
  (DFunLike.congr_fun (HasMFDerivAt.comp z.1 hF.hasMFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).hasMFDerivAt).mfderiv (1 : ℝ)).symm

/-- The derivative of a map of two real variables in the direction of the second. -/
theorem modelDeriv_apply_snd {F : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F z) :
    modelDeriv F z (0, 1) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => F (z.1, s)) z.2 (1 : ℝ) :=
  (DFunLike.congr_fun (HasMFDerivAt.comp z.2 hF.hasMFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasMFDerivAt).mfderiv (1 : ℝ)).symm

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {φ : ℝ → M → M}

/-- Closed orbits with one image differ by a shift of the time. -/
theorem exists_shift [T2Space M] (hα : IsContactForm o α) {γ γ' : ℝ → M} {T T' : ℝ}
    (hγ : IsReebOrbit α γ T) (hγ' : IsReebOrbit α γ' T') (h : range γ' = range γ) :
    T' = T ∧ ∃ d, ∀ t, γ' t = γ (t + d) := by
  obtain ⟨d, hd⟩ : γ' 0 ∈ range γ := h ▸ mem_range_self 0
  have h1 : γ' = γ ∘ (· + d) := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    ((contMDiff_reebField hα).of_le (by simp)) (isMIntegralCurve_field hα hγ'.2.1)
    ((isMIntegralCurve_field hα hγ.2.1).comp_add d) (by simp [hd])
  have h2 : γ = γ' ∘ (· - d) := by
    rw [h1]
    exact funext fun t => (congrArg γ (sub_add_cancel t d)).symm
  have h3 {γ : ℝ → M} {S S' : ℝ} (hi : InjOn γ (Ico 0 S)) (hp : Periodic γ S') (h0 : 0 < S') :
      S ≤ S' := not_lt.1 fun h => h0.ne' (hi ⟨h0.le, h⟩ ⟨le_rfl, h0.trans h⟩ hp.eq)
  refine ⟨le_antisymm (h3 hγ'.2.2.2 ?_ hγ.1) (h3 hγ.2.2.2 ?_ hγ'.1), d, congrFun h1⟩
  · exact h1 ▸ hγ.2.2.1.add_const d
  · exact h2 ▸ hγ'.2.2.1.sub_const d

/-- The Reeb flow is an action of the line. -/
theorem flow_add [T2Space M] (hα : IsContactForm o α) (hφ : IsReebFlow α φ) (s t : ℝ) (x : M) :
    φ (s + t) x = φ s (φ t x) := by
  have h := (isMIntegralCurve_field hα (hφ.2.2 x)).comp_add t
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    ((contMDiff_reebField hα).of_le (by simp)) h (isMIntegralCurve_field hα (hφ.2.2 (φ t x)))
    (by simp [hφ.2.1])) s

/-- The flow moves the points of a trajectory along it. -/
theorem flow_trajectory [T2Space M] (hα : IsContactForm o α) (hφ : IsReebFlow α φ) {γ : ℝ → M}
    (hγ : IsReebTrajectory α γ) (s t : ℝ) : φ s (γ t) = γ (s + t) := by
  have h (t : ℝ) : φ t (γ 0) = γ t :=
    congrFun (trajectory_eq hα hφ (hφ.2.2 (γ 0)) hγ (t₀ := 0) (hφ.2.1 _)) t
  rw [← h t, ← flow_add hα hφ, h]

theorem mdifferentiableAt_flow (hφ : IsReebFlow α φ) (t : ℝ) (x : M) :
    MDifferentiableAt (𝓡 3) (𝓡 3) (φ t) x :=
  (hφ.1.comp (contMDiff_const.prodMk contMDiff_id) x).mdifferentiableAt (by simp)

theorem flowDifferential_add [T2Space M] (hα : IsContactForm o α) (hφ : IsReebFlow α φ) (s t : ℝ)
    (x : M) (v : EuclideanSpace ℝ (Fin 3)) :
    flowDifferential φ (s + t) x v = flowDifferential φ s (φ t x) (flowDifferential φ t x v) := by
  have h : φ (s + t) = φ s ∘ φ t := funext fun y => flow_add hα hφ s t y
  rw [flowDifferential, h,
    mfderiv_comp x (mdifferentiableAt_flow hφ s _) (mdifferentiableAt_flow hφ t x)]
  rfl

/-- The Reeb flow preserves the contact form. -/
theorem apply_flowDifferential (hα : IsContactForm o α) (hφ : IsReebFlow α φ) (t : ℝ) (x : M)
    (v : EuclideanSpace ℝ (Fin 3)) :
    α (φ t x) (fun _ => flowDifferential φ t x v) = α x (fun _ => v) := by
  obtain ⟨c, hc, rfl, hcv⟩ := Manifold.exists_contMDiff_curve (I := 𝓡 3) x v
  let F : ℝ × ℝ → M := fun z => φ z.1 (c z.2)
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F :=
    hφ.1.comp (ContMDiff.prodMk contDiff_fst.contMDiff (hc.comp contDiff_snd.contMDiff))
  have hd (z) := (hF z).mdifferentiableAt (by simp)
  have hs (t : ℝ) : modelDeriv F (t, 0) (0, 1) = flowDifferential φ t (c 0) v := by
    rw [modelDeriv_apply_snd (hd _)]
    exact (DFunLike.congr_fun (HasMFDerivAt.comp (0 : ℝ)
      (mdifferentiableAt_flow hφ t _).hasMFDerivAt hcv).mfderiv (1 : ℝ)).trans
      (congrArg (flowDifferential φ t (c 0)) (one_smul ℝ v))
  have h0 : flowDifferential φ 0 (c 0) v = v := by
    rw [flowDifferential, show φ 0 = id from funext hφ.2.1, mfderiv_id]
    rfl
  have h := contactCovector_variation (T := 1) hα hF (fun z => ?_) t
  · rw [hs, hs, h0, show F (0, 0) = c 0 from hφ.2.1 (c 0)] at h
    exact (contactCovector_apply _ _).symm.trans (h.trans (contactCovector_apply _ _))
  · rw [modelDeriv_apply_fst (hd _), one_smul]
    exact (existsUnique_isReebVector hα _).unique ((hφ.2.2 (c z.2)).2 z.1)
      (isReebVector_reebVector hα _)

/-- The flow moves a vector continuously. -/
theorem continuous_flowDifferential (hφ : IsReebFlow α φ) (x : M) (v : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun t => (⟨φ t x, flowDifferential φ t x v⟩ : TangentBundle (𝓡 3) M) := by
  have hF : Continuous (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) fun p : ℝ × M => φ p.1 p.2) :=
    (hφ.1.contMDiff_tangentMap (m := 0) (by simp)).continuous
  have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 0
      (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) :=
    Bundle.contMDiff_zeroSection ℝ _
  have hι : Continuous fun t : ℝ => (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) M).symm
      (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) t,
        (⟨x, v⟩ : TangentBundle (𝓡 3) M)) :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (h0.continuous.prodMk continuous_const)
  refine (hF.comp hι).congr fun t => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => φ p.1 p.2) (t, x) :=
    hφ.1.mdifferentiable (by simp) _
  refine (mfderiv_prod_eq_add_apply hd (v := ((0 : ℝ), v))).trans ?_
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

end EmbeddedContact
