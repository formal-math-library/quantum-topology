/-
Diffeomorphisms of space which slide the arch along itself.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.WindowSqueeze
import Canon.DGGPR.Proofs.Spanning.Finger.Band

/-!
# Sliding the arch along itself

A diffeomorphism of space which carries the arch to itself and fixes large heights moves the
parameter of the arch by an increasing diffeomorphism of the line.  If it keeps the direction
across, the band of the arch read through it is the band of the new parameters.

## Main results

* `FieldTheoryResults.DGGPR.det_fderiv_axisCoordinates_pos`.
* `FieldTheoryResults.DGGPR.exists_archReparam`, `FieldTheoryResults.DGGPR.archBand_comp`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open DGGPR DGGPR.Finger

noncomputable section

universe u

namespace FieldTheoryResults.DGGPR

/-- The coordinates in which the arch is an axis keep the orientation of space. -/
theorem det_fderiv_axisCoordinates_pos {T : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3}
    (hT : ∀ q : E3, T q = straighten.trans (vertical rise)
      !₂[q 0, q 1, (1 + q 1 ^ 2) / 2 + q 2]) (p : E3) : 0 < (fderiv ℝ T p).det := by
  have hd : ∀ (f : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (x : E3), DifferentiableAt ℝ f x := fun f x =>
    f.contDiff.differentiable (by simp) x
  have hne : ∀ q, (fderiv ℝ T q).det ≠ 0 := fun q e => by
    have hc := fderiv_comp q (hd T.symm (T q)) (hd T q)
    rw [show (⇑T.symm ∘ ⇑T) = id from funext T.symm_apply_apply, fderiv_id] at hc
    have h1 : (fderiv ℝ T.symm (T q)).det * (fderiv ℝ T q).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans
        ((congrArg (fun L : E3 →L[ℝ] E3 => L.det) hc).symm.trans LinearMap.det_id)
    simp [e] at h1
  -- far up the coordinates are triangular
  set q₀ : E3 := !₂[0, 0, 40] with hq₀
  obtain ⟨K, -, hKh, hK⟩ := exists_support_straighten
  have hev : (T : E3 → E3) =ᶠ[𝓝 q₀] fun q => !₂[q 0, q 1, (1 + q 1 ^ 2) / 2 + q 2] := by
    have hc : Continuous fun q : E3 => (1 + q 1 ^ 2) / 2 + q 2 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds
      (show (30 : ℝ) < (1 + q₀ 1 ^ 2) / 2 + q₀ 2 by simp [hq₀]; norm_num))] with q hq
    have hq' : (30 : ℝ) < (1 + q 1 ^ 2) / 2 + q 2 := hq
    rw [hT]
    show vertical rise (straighten _) = _
    rw [hK _ fun h => by
      have := (hKh _ h).2
      simp at this
      linarith]
    ext i; fin_cases i <;> simp [vertical_apply, rise_of_ge hq'.le]
  have hD : fderiv ℝ T q₀ = ContinuousLinearMap.id ℝ E3 := by
    have hcd : Differentiable ℝ fun q : E3 => (!₂[q 0, q 1, (1 + q 1 ^ 2) / 2 + q 2] : E3) := by
      refine ContDiff.differentiable (n := ∞) (contDiff_euclidean.2 fun i => ?_) (by simp)
      fin_cases i <;> simp <;> fun_prop
    rw [hev.fderiv_eq]
    refine ContinuousLinearMap.ext fun v => ?_
    ext i
    have hi : ∀ j : Fin 3,
        HasDerivAt (fun s : ℝ => (q₀ + s • v : E3) j) (v j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (q₀ j)
    have h1 : HasDerivAt (fun s : ℝ => q₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q₀
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hcd q₀).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp))
    fin_cases i
    · exact h2.unique ((hi 0).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp))
    · exact h2.unique ((hi 1).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp))
    · refine h2.unique ((((((hi 1).pow 2).const_add 1).div_const 2).add
        (hi 2)).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp) |>.congr_deriv ?_)
      simp [hq₀]
  have hq1 : (fderiv ℝ T q₀).det = 1 := by
    rw [hD]
    exact LinearMap.det_id
  have hc : Continuous fun x => (fderiv ℝ T x).det :=
    ContinuousLinearMap.continuous_det.comp (T.contDiff.continuous_fderiv (by simp))
  by_contra! hle
  obtain ⟨x, -, hx⟩ := (isPreconnected_univ (α := E3)).intermediate_value
    (mem_univ p) (mem_univ q₀) hc.continuousOn ⟨hle, hq1.symm ▸ zero_le_one⟩
  exact hne x hx

/-- **The parameter of a slid arch.** -/
theorem exists_archReparam (F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {L : ℝ}
    (harch : ∀ b, ∃ b', F (arch b) = arch b') (hfix : ∀ p : E3, L ≤ p 2 → F p = p) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ b, 0 < deriv k b) ∧ Surjective k ∧
      (∀ b, F (arch b) = arch (k b)) ∧ ∀ b, L ≤ arch b 2 → k b = b := by
  obtain ⟨T, -, hTarch, -⟩ := exists_axisCoordinates
  have hTs : ∀ b, T.symm (arch b) = !₂[0, b, 0] := fun b => by
    rw [← hTarch b, T.symm_apply_apply]
  set k : ℝ → ℝ := fun b => T.symm (F (arch b)) 1 with hkdef
  have hk : ∀ b, F (arch b) = arch (k b) := fun b => by
    obtain ⟨b', hb'⟩ := harch b
    simp [hkdef, hb', hTs]
  have hkfix : ∀ b, L ≤ arch b 2 → k b = b := fun b hb =>
    injective_arch ((hk b).symm.trans (hfix _ hb))
  have hks : ContDiff ℝ ∞ k := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
    ((T.symm.contDiff.comp (F.contDiff.comp contDiff_arch)))
  -- far out nothing moves
  set M := max (max L 30) 0
  have hfar : ∀ b : ℝ, 2 * M + 1 ≤ |b| → k b = b := fun b hb => hkfix b <| by
    have hM0 : (0 : ℝ) ≤ M := le_max_right _ _
    have hM30 : (30 : ℝ) ≤ M := (le_max_right L 30).trans (le_max_left _ _)
    have hML : L ≤ M := (le_max_left L 30).trans (le_max_left _ _)
    have h2 : M ≤ (1 + b ^ 2) / 2 := by nlinarith [sq_abs b, abs_nonneg b]
    rw [arch_apply_two, rise_of_ge (hM30.trans h2)]
    linarith
  have hne : ∀ b, deriv k b ≠ 0 := fun b h0 => by
    have h1 : HasDerivAt (fun b => F (arch b)) (fderiv ℝ F (arch b) (deriv arch b)) b :=
      (F.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b
        (contDiff_arch.differentiable (by simp) b).hasDerivAt
    have h2 : HasDerivAt (fun b => arch (k b)) (deriv k b • deriv arch (k b)) b :=
      (contDiff_arch.differentiable (by simp) _).hasDerivAt.scomp b
        (hks.differentiable (by simp) b).hasDerivAt
    rw [show (fun b => F (arch b)) = fun b => arch (k b) from funext hk] at h1
    have h3 := h1.unique h2
    rw [h0, zero_smul] at h3
    refine deriv_arch_ne_zero b (((F.isLocalDiffeomorph (arch b)).mfderivToContinuousLinearEquiv
      (by simp)).injective.eq_iff.1 ?_)
    show mfderiv (𝓡 3) (𝓡 3) F (arch b) (deriv arch b) = mfderiv (𝓡 3) (𝓡 3) F (arch b) 0
    rw [mfderiv_eq_fderiv]
    exact h3.trans (map_zero _).symm
  have hpos : ∀ b, 0 < deriv k b := by
    have hev : k =ᶠ[𝓝 (2 * M + 2)] id := by
      filter_upwards [Ioi_mem_nhds (show 2 * M + 1 < 2 * M + 2 by linarith)] with b hb
      exact hfar b (le_trans (le_of_lt hb) (le_abs_self b))
    have h1 : deriv k (2 * M + 2) = 1 := by rw [hev.deriv_eq, deriv_id]
    intro b
    by_contra! hle
    obtain ⟨x, -, hx⟩ := (isPreconnected_univ (α := ℝ)).intermediate_value (mem_univ b)
      (mem_univ (2 * M + 2)) (hks.continuous_deriv (by simp)).continuousOn
      ⟨hle, h1.symm ▸ zero_le_one⟩
    exact hne x hx
  refine ⟨k, hks, hpos, hks.continuous.surjective ?_ ?_, hk, hkfix⟩
  · refine SmoothReparam.tendsto_atTop_of_eq_affine (φ := k) (b := 2 * M + 1) one_pos (β := 0)
      fun b hb => ?_
    rw [hfar b (hb.trans (le_abs_self b))]
    ring
  · refine SmoothReparam.tendsto_atBot_of_eq_affine (φ := k) (a := -(2 * M + 1)) one_pos (β := 0)
      fun b hb => ?_
    rw [hfar b ((le_neg.2 hb).trans (neg_le_abs b))]
    ring

variable {C : Type u} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- **The band of a slid arch.** -/
theorem archBand_comp (Ψ : E3 → X) (F : E3 → E3) (k : ℝ → ℝ) (G : C) {I : Set ℝ}
    (hk : ∀ b, F (arch b) = arch (k b)) (hks : Differentiable ℝ k)
    (hkd : ∀ b ∈ I, 0 < deriv k b) (hFd : ∀ b ∈ I, DifferentiableAt ℝ F (arch b))
    (hF : ∀ b ∈ I, fderiv ℝ F (arch b) acrossDir = acrossDir)
    (hΨ : ∀ b ∈ I, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch (k b))) :
    archBand (Ψ ∘ F) G I = archBand Ψ G (k '' I) := by
  have key : ∀ b ∈ I, ∀ v : E3,
      (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (Ψ ∘ F) (arch b) v : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch (k b)) (fderiv ℝ F (arch b) v) := fun b hb v => by
    rw [mfderiv_comp (arch b) (by rw [hk]; exact hΨ b hb) (hFd b hb).mdifferentiableAt,
      mfderiv_eq_fderiv, hk]
    rfl
  have hd : ∀ b ∈ I, fderiv ℝ F (arch b) (deriv arch b) = deriv k b • deriv arch (k b) :=
    fun b hb => by
      have h1 := (hFd b hb).hasFDerivAt.comp_hasDerivAt b
        (contDiff_arch.differentiable (by simp) b).hasDerivAt
      rw [show F ∘ arch = fun b => arch (k b) from funext hk] at h1
      exact h1.unique
        ((contDiff_arch.differentiable (by simp) _).hasDerivAt.scomp b (hks b).hasDerivAt)
  have hpt : ∀ b ∈ I, ∀ α β γ : ℝ,
      (⟨(Ψ ∘ F) (arch b), α • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (Ψ ∘ F) (arch b) (deriv arch b),
        β • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (Ψ ∘ F) (arch b) acrossDir +
          γ • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (Ψ ∘ F) (arch b) (deriv arch b), G⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨Ψ (arch (k b)),
        (α * deriv k b) • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch (k b)) (deriv arch (k b)),
        β • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch (k b)) acrossDir +
          (γ * deriv k b) • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch (k b)) (deriv arch (k b)), G⟩ := by
    intro b hb α β γ
    set L : E3 →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ (arch (k b))
    refine figurePoint_ext (congrArg Ψ (hk b)) ?_ ?_ _
    · show α • (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (Ψ ∘ F) (arch b) (deriv arch b) :
        EuclideanSpace ℝ (Fin (2 + 1))) = (α * deriv k b) • L (deriv arch (k b))
      exact ((congrArg (α • ·) ((key b hb _).trans
        ((congrArg L (hd b hb)).trans (L.map_smul _ _)))).trans (mul_smul _ _ _).symm)
    · show β • (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (Ψ ∘ F) (arch b) acrossDir :
          EuclideanSpace ℝ (Fin (2 + 1))) +
        γ • (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (Ψ ∘ F) (arch b) (deriv arch b) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        β • L acrossDir + (γ * deriv k b) • L (deriv arch (k b))
      exact congrArg₂ (fun u w => β • u + w) ((key b hb _).trans (congrArg L (hF b hb)))
        ((congrArg (γ • ·) ((key b hb _).trans
          ((congrArg L (hd b hb)).trans (L.map_smul _ _)))).trans (mul_smul _ _ _).symm)
  ext z
  constructor
  · rintro ⟨b, hb, α, hα, β, hβ, γ, rfl⟩
    exact ⟨k b, mem_image_of_mem k hb, α * deriv k b, mul_pos hα (hkd b hb), β, hβ, γ * deriv k b,
      hpt b hb α β γ⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, α, hα, β, hβ, γ, rfl⟩
    refine ⟨b, hb, α / deriv k b, div_pos hα (hkd b hb), β, hβ, γ / deriv k b, ?_⟩
    rw [hpt b hb, div_mul_cancel₀ _ (hkd b hb).ne', div_mul_cancel₀ _ (hkd b hb).ne']

end FieldTheoryResults.DGGPR

end
