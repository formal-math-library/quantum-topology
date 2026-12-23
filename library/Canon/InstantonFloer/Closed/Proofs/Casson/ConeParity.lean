/-
The parity of a degree from a path of cones.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.Count
import Canon.InstantonFloer.Closed.Proofs.Casson.GradePath
import Canon.InstantonFloer.Closed.Proofs.Casson.HessianParity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ConeContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ConeEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ConeKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ShiftedEnds

/-!
# The parity of a degree from a path of cones

Along a continuous path of perturbations and connections from the trivial connection to an
irreducible critical point let exact cones, continuous in the time, have the Hessians as their
roll-ups.  For a small shift the bordered operators stay without kernel, and the signs of their
Schur complements at the ends are those of the corner at the point and of the block of the
constants at the trivial connection.  So these signs give the parity of the degree.

## Main results

* `FarTopology.InstantonClosed.Casson.degree_parity_of_conePath`: the parity.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

open Cylinder

/-- An inner split of fields into two factors bounds both norms. -/
theorem norm_le_of_split {S V₀ V₁ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁]
    [InnerProductSpace ℝ V₁] (E : S ≃ₗ[ℝ] V₀ × V₁)
    (hE : ∀ u u', ⟪u, u'⟫ = ⟪(E u).1, (E u').1⟫ + ⟪(E u).2, (E u').2⟫) (u : S) :
    ‖E u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ 2 * ‖E u‖ := by
  have h := hE u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  refine ⟨max_le ?_ ?_, ?_⟩
  · nlinarith [norm_nonneg u, norm_nonneg (E u).1, sq_nonneg ‖(E u).2‖]
  · nlinarith [norm_nonneg u, norm_nonneg (E u).2, sq_nonneg ‖(E u).1‖]
  · nlinarith [norm_nonneg u, norm_nonneg (E u).1, norm_nonneg (E u).2, norm_fst_le (E u),
      norm_snd_le (E u), norm_nonneg (E u)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable {P Q : PerturbationFamily e} {π : P.Element} {π' : Q.Element} [ConnectedSpace M]
  {V₀ V₁ F₀ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]
  [FiniteDimensional ℝ F₀] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  [FiniteDimensional ℝ F₃]

/-- **The parity of a degree from a path of cones.**  The cones begin at the trivial connection,
where the first and last maps of the finite complex vanish and the middle one is injective with
its transpose, and end with an injective corner at the point.  The path may lie in another space,
in which it ends at a perturbation with the gradient of `π`. -/
theorem degree_parity_of_conePath (hπ : IsSmall P π)
    (hPQ : ∀ A : Form M, IsConnection A → Q.gradient π' A = P.gradient π A)
    {p : ℝ → Q.Element} (hp : Continuous p) {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t))
    (hc : ∀ a, Continuous fun q : ℝ × M => B q.1 a q.2) (hp0 : p 0 = 0) (hp1 : p 1 = π')
    (hB0 : B 0 = 0) (A : IrreducibleCriticalPoint P π) (hB1 : B 1 = A.1)
    (E : PairFields e ≃ₗ[ℝ] V₀ × V₁)
    (hE : ∀ u u', ⟪u, u'⟫ = ⟪(E u).1, (E u').1⟫ + ⟪(E u).2, (E u').2⟫)
    (c : ℝ → ConeData V₀ V₁ F₀ F₁ F₂ F₃)
    (hcH : ∀ t u, E (hessianEnd Q (p t) (hB t) u) = (c t).hessian (E u))
    (hex : ∀ t ∈ Icc (0 : ℝ) 1, (c t).IsExact)
    (h₀ : ∀ f, Continuous fun t => (c t).Φ₀ f) (h₁ : ∀ f, Continuous fun t => (c t).Φ₁ f)
    (h₂ : ∀ f, Continuous fun t => (c t).Φ₂ f) (h₃ : ∀ f, Continuous fun t => (c t).Φ₃ f)
    (hJc : ∀ f, Continuous fun t => (c t).J f) (hDc : ∀ f, Continuous fun t => (c t).D f)
    (hRc : ∀ f, Continuous fun t => (c t).R f) (θ : (F₁ × F₃) ≃ₗ[ℝ] F₂ × F₀)
    (hJ : (c 0).J = 0) (hR : (c 0).R = 0) (hDt : Function.Injective (c 0).Dt)
    (hD : Function.Injective (c 0).D)
    {κ : V₀ →ₗ[ℝ] V₀} (hκd : ∀ γ, (c 0).d (κ γ) = 0) (hκ : ∀ γ, (c 0).d γ = 0 → κ γ = γ)
    (hκs : ∀ γ γ', ⟪κ γ, γ'⟫ = ⟪γ, κ γ'⟫)
    (hT : Function.Injective (c 1).corner) (hd : ∀ γ, (c 1).d γ = 0 → γ = 0)
    {i : ZMod 8} (hi : HasDegree (IrreducibleCriticalClass.mk A) i) {σ τ : ℤ}
    (hσ : (SignType.sign (LinearMap.det
      (θ.toLinearMap ∘ₗ (-(c 0).Dt).prodMap ((c 0).Ψ₃ ∘ₗ κ ∘ₗ (c 0).Φ₀))) : ℤ) = -σ)
    (hτ : (SignType.sign (LinearMap.det (θ.toLinearMap ∘ₗ (c 1).corner)) : ℤ) = τ) :
    (-1 : ℤ) ^ (i.val + 1) = σ * τ := by
  set T := fun t => hessianEnd Q (p t) (hB t)
  have hS : ∀ t, SpectralFlow.SolvableOperator (T t) := fun t =>
    solvableOperator_hessianEnd Q (p t) (hB t)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hU, V, N, hV, hN, hVeq, hNeq⟩ :=
    ConeData.exists_continuous_borders E hE θ c h₀ h₁ h₂ h₃ hJc hDc hRc
  let U : ℝ → F₂ × F₀ →ₗ[ℝ] PairFields e := fun t => E.symm.toLinearMap ∘ₗ (c t).border
  -- the kernels at the ends
  have hker1 : ∀ u, T 1 u = 0 → u = 0 := fun u hu => E.injective <| by
    rw [map_zero]
    refine (hex 1 h11).eq_zero_of_hessian_eq_zero hT θ.finrank_eq.symm hd ?_
    rw [← hcH, show hessianEnd Q (p 1) (hB 1) u = 0 from hu, map_zero]
  have hker0 : ∀ u, T 0 u = 0 → (c 0).d (E u).1 = 0 ∧ (E u).2 = 0 := fun u hu => by
    have hy : (c 0).hessian (E u) = 0 := by
      rw [← hcH, show hessianEnd Q (p 0) (hB 0) u = 0 from hu, map_zero]
    rw [ConeData.hessian_apply, Prod.mk_eq_zero] at hy
    have hdγ : (c 0).d (E u).1 = 0 := by
      have h : ⟪(c 0).d (E u).1 + (c 0).P (E u).2, (c 0).d (E u).1⟫ = 0 := by
        rw [hy.2, inner_zero_left]
      rwa [inner_add_left, (c 0).inner_P, (c 0).P_d, inner_zero_right, add_zero,
        inner_self_eq_zero] at h
    obtain ⟨η, f, hb, hf⟩ := (hex 0 h01).middle (E u).2 0 (by simpa [hdγ] using hy.2) (map_zero _)
    obtain rfl : f = 0 := hD (by rw [map_zero]; exact (neg_eq_zero.1 hf.symm))
    rw [map_zero, add_zero] at hb
    refine ⟨hdγ, inner_self_eq_zero (𝕜 := ℝ).1 ?_⟩
    nth_rw 2 [hb]
    rw [← (c 0).inner_δ, hy.1, inner_zero_left]
  -- the shift which keeps the borders without kernel
  have hi1 : Function.Injective (T 1) := (injective_iff_map_eq_zero _).2 hker1
  obtain ⟨D, hDcpt, hDs, hDi, hDT⟩ := exists_completion_inverse (hS 1) hi1
  set L := fun t => (isJetBounded_hessianEnd_sub_element (hB 1) (p 1) (p t) (hB t)).extension
  obtain ⟨ε, hε, hshift⟩ := exists_pos_forall_injective_shift hDcpt hDs hDi hDT hS (L := L)
    (continuous_extension_hessianEnd_sub_element (hB 1) (p 1) hB hc hp)
    (fun t => IsJetBounded.inner_extension _ ((hS t).isSymmetric.sub (hS 1).isSymmetric))
    (fun t u => by
      rw [IsJetBounded.extension_coe, ← Completion.coe_sub]
      rfl)
    (U := U) hU hV hN (α := 0) (β := 1) fun t ht u w h1 h2 => by
      have he : (c t).bordered 1 (E u, w) = 0 := by
        refine Prod.ext ?_ (θ.injective ?_)
        · simpa [ConeData.bordered, T, U, hcH] using congrArg E h1
        · simpa [ConeData.bordered, hVeq, hNeq] using h2
      have hz := Prod.mk_eq_zero.1
        ((hex t ht).injective_bordered one_ne_zero (he.trans (map_zero _).symm))
      exact ⟨E.injective (hz.1.trans (map_zero E).symm), hz.2⟩
  -- solutions at the two ends
  have hbnd := norm_le_of_split E hE
  obtain ⟨⟨C₁, hC₁⟩, ⟨R₁, hR₁⟩, H₁, hH₁⟩ := exists_gap_shiftedSolution_of_injective (hS 1) hi1
  let K : PairFields e →ₗ[ℝ] PairFields e :=
    E.symm.toLinearMap ∘ₗ LinearMap.prod (κ ∘ₗ LinearMap.fst ℝ V₀ V₁) 0 ∘ₗ E.toLinearMap
  have hK : ∀ u, E (K u) = (κ (E u).1, 0) := fun u => by simp [K]
  have hKfix : ∀ u, T 0 u = 0 → K u = u := fun u hu => E.injective <| by
    rw [hK, hκ _ (hker0 u hu).1]
    exact Prod.ext rfl (hker0 u hu).2.symm
  have hKs : ∀ u v, ⟪K u, v⟫ = ⟪u, K v⟫ := fun u v => by simp [hE, hK, hκs]
  have hTK : ∀ u, T 0 (K u) = 0 := fun u => E.injective <| by
    rw [map_zero]
    refine (hcH 0 _).trans ?_
    simp [hK, ConeData.hessian_apply, hκd]
  obtain ⟨⟨C₀, hC₀⟩, ⟨R₀, hR₀⟩, H₀, hH₀⟩ := exists_gap_shiftedSolution (hS 0) hTK hKfix hKs
  have hgap : ∀ (C : ℝ) u t, ‖u‖ ≤ C * ‖T t u‖ → ‖E u‖ ≤ |C| * 2 * ‖E (T t u)‖ := fun C u t h =>
    ((hbnd u).1.trans h).trans <| by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hbnd _).2 (abs_nonneg C))
  -- the signs at the two ends
  have hA₁ : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 <
      LinearMap.det (θ.toLinearMap ∘ₗ (c 1).schur (E.toLinearMap ∘ₗ H₁ δ ∘ₗ U 1) 1) *
        LinearMap.det (θ.toLinearMap ∘ₗ (c 1).corner) := by
    refine (hex 1 h11).eventually_det_schur_mul_pos hT (C := |C₁| * 2) (fun y => ?_)
      (G₀ := E.toLinearMap ∘ₗ R₁ ∘ₗ U 1) (fun x => ?_)
      (G := fun δ => E.toLinearMap ∘ₗ H₁ δ ∘ₗ U 1) ?_ θ
    · obtain ⟨u, rfl⟩ := E.surjective y
      rw [← hcH]
      exact hgap C₁ u 1 (hC₁ u)
    · refine (hcH 1 _).symm.trans ((congrArg E (hR₁ _)).trans ?_)
      simp [U]
    · filter_upwards [hH₁] with δ hδ x
      simpa [U, T, hcH] using congrArg E (hδ.2 (U 1 x))
  have hA₀ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 <
      LinearMap.det (θ.toLinearMap ∘ₗ (c 0).schur (E.toLinearMap ∘ₗ H₀ δ ∘ₗ U 0) 1) *
        LinearMap.det
          (θ.toLinearMap ∘ₗ (-(c 0).Dt).prodMap ((c 0).Ψ₃ ∘ₗ κ ∘ₗ (c 0).Φ₀)) := by
    refine (hex 0 h01).eventually_det_schur_mul_pos_of_kernel hκd hκ hJ hR hDt hκs
      (C := |C₀| * 2) (fun y hy => ?_) (G₀ := E.toLinearMap ∘ₗ R₀ ∘ₗ U 0) (fun x => ?_)
      (fun x => ?_) (G := fun δ => E.toLinearMap ∘ₗ H₀ δ ∘ₗ U 0) ?_ θ
    · obtain ⟨u, rfl⟩ := E.surjective y
      rw [← hcH]
      exact hgap C₀ u 0 (hC₀ u (E.injective (by rw [hK, hy, map_zero, Prod.mk_zero_zero])))
    · refine (hcH 0 _).symm.trans ((congrArg E (hR₀ _).1).trans ?_)
      simp [U, hK, ConeData.border_apply]
    · simpa [hK] using congrArg (fun u => (E u).1) (hR₀ (U 0 x)).2
    · filter_upwards [nhdsWithin_mono _ (fun δ (h : 0 < δ) => h.ne') hH₀] with δ hδ x
      simpa [U, T, hcH] using congrArg E (hδ.2 (U 0 x))
  -- choose the shift
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ ε := nhdsWithin_le_nhds (Iic_mem_nhds hε)
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  have hH₀' := Eventually.filter_mono (nhdsWithin_mono (0 : ℝ) fun δ (h : 0 < δ) => h.ne') hH₀
  obtain ⟨δ, hδA₁, hδA₀, hδs, hδ0, hδ₁, hδ₀', hdeg⟩ :=
    ((hA₁.filter_mono nhdsWithin_le_nhds).and (hA₀.and (hsmall.and (hpos.and
      ((hH₁.filter_mono nhdsWithin_le_nhds).and
        (hH₀'.and (eventually_degree_eq_of_elements P hπ hPQ A))))))).exists
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_elements Q δ zero_le_one hp hB hc
  have key := parity_shiftedHessian_of_borders (U := U) zero_le_one hB hc hp hU hV hN
    (fun t ht u w h1 h2 => hshift t ht δ
      (by rw [abs_of_pos hδ0]; exact hδs) u w h1 h2)
    (fun u v h => hδ₀'.1 (by simpa [shiftedEnd, T] using h))
    (fun u v h => hδ₁.1 (by simpa [shiftedEnd, T] using h))
    (Ga := H₀ δ ∘ₗ U 0) (Gb := H₁ δ ∘ₗ U 1) (fun w => hδ₀'.2 _) (fun w => hδ₁.2 _) hn
  have hdet : ∀ t (G : F₂ × F₀ →ₗ[ℝ] PairFields e),
      (N t : F₂ × F₀ →ₗ[ℝ] F₂ × F₀) - (V t : PairFields e →ₗ[ℝ] F₂ × F₀) ∘ₗ G =
        θ.toLinearMap ∘ₗ (c t).schur (E.toLinearMap ∘ₗ G) 1 := fun t G =>
    LinearMap.ext fun w => by simp [ConeData.schur, hVeq, hNeq]
  rw [hdet, hdet] at key
  have hprod := mul_pos key (mul_pos hδA₀ hδA₁)
  obtain rfl := hdeg hp hB hc hp0 hp1 hB0 hB1 n hn i hi
  refine neg_one_pow_val_succ_eq ?_ hσ hτ
  set a' := LinearMap.det (θ.toLinearMap ∘ₗ (c 0).schur (E.toLinearMap ∘ₗ H₀ δ ∘ₗ U 0) 1)
  set b' := LinearMap.det (θ.toLinearMap ∘ₗ (c 1).schur (E.toLinearMap ∘ₗ H₁ δ ∘ₗ U 1) 1)
  refine pos_of_mul_pos_left (b := (a' * b') ^ 2) ?_ (sq_nonneg _)
  refine lt_of_lt_of_eq hprod ?_
  ring

end FarTopology.InstantonClosed.Casson

end
