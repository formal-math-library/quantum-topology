/-
Matching the second branch of a crossing away from a closed set.
-/
import Canon.Lemmas.Diagram.Layout.GermMatch

/-!
# Matching a second branch by a supported isotopy

A curve crossing a branch is carried near the crossing to another one that crosses it in the same
direction, by an isotopy that moves neither that branch near the crossing nor a given closed set
that misses the crossing, at any time.  The isotopy is a shear in a chart, so isotopies are first
conjugated by the ends of other isotopies.

## Main results

* `CompactFamily.IsIsotopy.conjEnd`: an isotopy conjugated by the end of another one.
* `Diagram.Layout.exists_branchMatch_compl`: the second branch.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace CompactFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C C' : Set E} {φ ξ : ℝ → E → E}

/-- An isotopy conjugated by the end of another one is an isotopy, supported in the image of the
support. -/
theorem IsIsotopy.conjEnd (h : IsIsotopy C φ) (hξ : IsIsotopy C' ξ) :
    IsIsotopy (ξ 1 '' C) fun s p => ξ 1 (φ s (invFun (ξ 1) p)) where
  contDiff := (hξ.contDiff_apply 1).comp
    (h.contDiff.comp (contDiff_fst.prodMk ((hξ.inverse.contDiff_apply 1).comp contDiff_snd)))
  zero p := by rw [h.zero, rightInverse_invFun (hξ.bijective 1).2 p]
  isCompact := h.isCompact.image (hξ.contDiff_apply 1).continuous
  eq_self s p hp := by
    rw [h.eq_self s _ fun hm => hp ⟨_, hm, rightInverse_invFun (hξ.bijective 1).2 p⟩,
      rightInverse_invFun (hξ.bijective 1).2 p]
  bijective s := (hξ.bijective 1).comp ((h.bijective s).comp (hξ.inverse.bijective 1))
  det_pos s p := by
    have h1 := (hξ.inverse.contDiff_apply 1).differentiable (by simp) p
    have h2 := (h.contDiff_apply s).differentiable (by simp) (invFun (ξ 1) p)
    have h3 := (hξ.contDiff_apply 1).differentiable (by simp) (φ s (invFun (ξ 1) p))
    have hd := h3.hasFDerivAt.comp p (h2.hasFDerivAt.comp p h1.hasFDerivAt)
    rw [show fderiv ℝ (fun p => ξ 1 (φ s (invFun (ξ 1) p))) p = _ from hd.fderiv,
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp]
    exact mul_pos (hξ.det_pos 1 _) (mul_pos (h.det_pos s _) (hξ.inverse.det_pos 1 p))

end CompactFamily

namespace Diagram.Layout

variable {a b B : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ t₀ : ℝ}

/-- **Matching a second branch off a closed set.**  A curve crossing a branch is carried near the
crossing to another one that crosses it in the same direction by an isotopy that at its end moves no
point of that branch near the crossing, and whose support misses any given closed set that does not
contain the crossing. -/
theorem exists_branchMatch_compl (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hB : ContDiff ℝ ∞ B)
    (hab : a s₀ = b t₀) (haB : a s₀ = B t₀)
    (hdet : 0 < planeDet (deriv a s₀) (deriv b t₀) * planeDet (deriv a s₀) (deriv B t₀)) :
    ∃ δ > 0, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsClosed S → a s₀ ∉ S →
      ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
        (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        CompactFamily.IsIsotopy C φ ∧ C ⊆ Sᶜ ∧
          (∀ s, |s - s₀| < δ → φ 1 (a s) = a s) ∧ ∀ᶠ t in 𝓝 t₀, φ 1 (b t) = B t := by
  set G := crossChart a B s₀ t₀ with hG
  have hGd : (fderiv ℝ G 0).det ≠ 0 := by
    rw [det_fderiv_crossChart ha hB]
    exact (mul_ne_zero_iff.1 hdet.ne').2
  obtain ⟨Cξ, ξ, hξ, -, hξe⟩ := CompactFamily.exists_isIsotopy_straighten
    (contDiff_crossChart (s₀ := s₀) (t₀ := t₀) ha hB) hGd (O := univ) univ_mem
  rw [crossChart_zero haB] at hξe
  set L := (fderiv ℝ G 0).toContinuousLinearEquivOfDetNeZero hGd with hL
  -- the chart and its inverse
  set Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => ξ 1 (a s₀ + L x) with hΦ
  set Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y => L.symm (invFun (ξ 1) y - a s₀) with hΨ
  have hΦG : Φ =ᶠ[𝓝 0] G := hξe.mono fun x hx => by
    rw [sub_zero] at hx
    exact hx
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x => by
    simp [hΨ, hΦ, leftInverse_invFun (hξ.bijective 1).1 (a s₀ + L x)]
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y => by
    simp [hΨ, hΦ, rightInverse_invFun (hξ.bijective 1).2 y]
  have hΨc : ContDiff ℝ ∞ Ψ :=
    L.symm.contDiff.comp ((hξ.inverse.contDiff_apply 1).sub contDiff_const)
  have hΦ0 : Φ 0 = a s₀ := by rw [hΦG.self_of_nhds]; exact crossChart_zero haB
  have hΨ0 : Ψ (a s₀) = 0 := by rw [← hΦ0, hΨΦ]
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ) with he₁
  set ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2) with hℓ
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => Ψ (b (t₀ + t)) with hc
  have hcc : ContDiff ℝ ∞ c := hΨc.comp (hb.comp (contDiff_const.add contDiff_id))
  have hc0 : c 0 = 0 := by simp [hc, ← hab, hΨ0]
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => c t - t • e₁ with hγ
  have hγd : HasDerivAt γ (deriv c 0 - e₁) 0 := by
    have h := (hcc.differentiable (by simp) 0).hasDerivAt.sub
      ((hasDerivAt_id (0 : ℝ)).smul_const e₁)
    rwa [one_smul] at h
  have hpos : 0 < 1 + ℓ (deriv γ 0) := by
    have h1 : HasDerivAt (fun t => b (t₀ + t)) (fderiv ℝ G 0 (deriv c 0)) 0 := by
      have h2 : HasFDerivAt Φ (fderiv ℝ G 0) (c 0) := by
        rw [hc0]
        exact (((contDiff_crossChart ha hB).differentiable (by simp) 0).hasFDerivAt)
          |>.congr_of_eventuallyEq hΦG
      exact (h2.comp_hasDerivAt 0 (hcc.differentiable (by simp) 0).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun t => (hΦΨ (b (t₀ + t))).symm)
    have h3 : deriv b t₀ = fderiv ℝ G 0 (deriv c 0) := by
      rw [← h1.deriv, deriv_comp_const_add, add_zero]
    have h4 : planeDet (deriv a s₀) (deriv b t₀)
        = deriv c 0 1 * planeDet (deriv a s₀) (deriv B t₀) := by
      rw [h3, fderiv_crossChart_apply ha hB]
      simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h4, mul_assoc] at hdet
    have h5 : 0 < deriv c 0 1 := pos_of_mul_pos_left hdet (mul_self_nonneg _)
    rw [hγd.deriv]
    simpa [hℓ, he₁] using h5
  have hax : ∀ᶠ s in 𝓝 s₀, Φ ((s - s₀) • EuclideanSpace.single 0 1) = a s := by
    have ht : Tendsto (fun s : ℝ => (s - s₀) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (𝓝 s₀) (𝓝 0) :=
      ((continuous_id.sub continuous_const).smul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually hΦG] with s hs
    rw [hs, hG, crossChart_first haB, add_sub_cancel]
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 hax
  refine ⟨δ, hδ, fun S hS hNS => ?_⟩
  have hΦc : Continuous Φ :=
    (hξ.contDiff_apply 1).continuous.comp (continuous_const.add L.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hΦc.continuousAt.preimage_mem_nhds (x := 0) (hS.isOpen_compl.mem_nhds (hΦ0 ▸ hNS)))
  obtain ⟨ψ, hψ, hψℓ, hψe⟩ := CompactFamily.exists_isIsotopy_shear ℓ
    (hcc.sub (contDiff_id.smul contDiff_const) : ContDiff ℝ ∞ γ) (by simp [hc0]) hpos hr
  refine ⟨_, _, ((hψ.inverse.conj L).translate (a s₀)).conjEnd hξ, ?_, fun s hs => ?_, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact hball hx
  · have h := hδa (y := s) (by rwa [Real.dist_eq])
    show Φ (invFun (ψ 1) (Ψ (a s))) = a s
    rw [← h, hΨΦ]
    congr 1
    conv_lhs => rw [← hψℓ ((s - s₀) • EuclideanSpace.single 0 1) (by simp [hℓ])]
    exact leftInverse_invFun (hψ.bijective 1).1 _
  · have ht : Tendsto (fun t : ℝ => (t - t₀) • e₁) (𝓝 t₀) (𝓝 0) :=
      ((continuous_id.sub continuous_const).smul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually (hψe.and hΦG)] with t ht'
    show Φ (invFun (ψ 1) (Ψ (b t))) = B t
    have h : ψ 1 ((t - t₀) • e₁) = Ψ (b t) := by
      rw [ht'.1]
      simp [hc, hℓ, he₁]
    rw [← h, leftInverse_invFun (hψ.bijective 1).1, ht'.2, hG, he₁, crossChart_second,
      add_sub_cancel]

end Diagram.Layout
