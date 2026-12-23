/-
The isometry of standard spaces along a compressed inclusion.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.Compression
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.CornerDouble

/-!
# Standard spaces along a compressed inclusion

When a resolution `R` intertwines `N` with its image in `M` under `ι`, compresses `M` into `N` and
sees the corner of `ι 1`, the standard space of `N` sits isometrically in that of `M`, cone into
cone, intertwining `n` with `ι n`.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isometry_standardForm`: the isometry.
-/

open Filter Topology TomitaTakesaki VonNeumannAlgebra
open scoped InnerProductSpace ENNReal

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {L K κ : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace.SeparableSpace L] [TopologicalSpace.SeparableSpace K]
  {N : VonNeumannAlgebra L} {M : VonNeumannAlgebra K}

/-- The cone of a standard form is the natural cone of a cyclic separating vector in it. -/
theorem cone_eq_natural {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    [CompleteSpace T] {Q : VonNeumannAlgebra T} (S : StandardForm Q) {Ω : S.space}
    (hc : Ω ∈ S.cone) (hΩ : IsCyclicSeparating S.algebra Ω) : S.cone = hΩ.naturalCone := by
  refine hΩ.naturalCone_eq_of_selfDual S.cone_eq fun a ha => ?_
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
  have h := S.mul_right_mem_cone x Ω hc
  rw [S.right_apply, star_star, S.J_of_mem_cone Ω hc] at h
  rwa [← S.J_eq_modular hc hΩ]

/-- **The standard space of a compressed subalgebra sits in the standard space.** -/
theorem exists_isometry_standardForm (S₁ : StandardForm N) (S : StandardForm M)
    {R : κ → (L →L[ℂ] K)} (hR : IsResolution R) (ι : N.toStarSubalgebra → M.toStarSubalgebra)
    (hιs : ∀ n, ι (star n) = star (ι n)) (hι1 : ∀ n, ι n * ι 1 = ι n)
    (hιR : ∀ k (n : N.toStarSubalgebra) v,
      R k ((n : L →L[ℂ] L) v) = (ι n : K →L[ℂ] K) (R k v))
    (hE : ∀ m ∈ M, ∃ y ∈ N, Compresses R m y)
    (hfaith : ∀ m ∈ M, (∀ k v, m (R k v) = 0) → m * (ι 1 : K →L[ℂ] K) = 0) :
    ∃ v : S₁.space →ₗᵢ[ℂ] S.space, (∀ ξ ∈ S₁.cone, v ξ ∈ S.cone) ∧
      ∀ n u, v (S₁.rep n u) = S.rep (ι n) (v u) := by
  classical
  obtain ⟨ξ, hξ⟩ := exists_separating_family L
  obtain ⟨η, hη⟩ := exists_separating_family K
  let q : K →L[ℂ] K := 1 - (ι 1 : K →L[ℂ] K)
  have hRk : ∀ (u : lp (fun _ : ℕ => L) 2), Summable fun a : ℕ × κ => ‖R a.2 (u a.1)‖ ^ 2 :=
    fun u => (summable_prod_of_nonneg fun a => sq_nonneg _).2
      ⟨fun n => (hR.hasSum_norm_sq (u n)).summable, by
        refine Summable.congr (f := fun n => ‖u n‖ ^ 2) ?_ fun n =>
          (hR.hasSum_norm_sq (u n)).tsum_eq.symm
        simpa using (lp.hasSum_norm (by norm_num) u).summable⟩
  have hmem : ∀ (u : lp (fun _ : ℕ => L) 2),
      Memℓp (fun c : (ℕ × κ) ⊕ ℕ => c.elim (fun a => R a.2 (u a.1)) fun _ => (0 : K)) 2 := fun u => by
    refine memℓp_gen (((Equiv.sumComm ℕ (ℕ × κ)).summable_iff).1 ?_)
    refine Summable.sum _ ?_ ?_
    · simp only [Function.comp_def, Equiv.sumComm_apply, Sum.swap_inl, Sum.elim_inr]
      simp
    · simp only [Function.comp_def, Equiv.sumComm_apply, Sum.swap_inr, Sum.elim_inl]
      simpa using hRk u
  let e₀ : lp (fun _ : ℕ => L) 2 →ₗ[ℂ] lp (fun _ : (ℕ × κ) ⊕ ℕ => K) 2 :=
    { toFun := fun u => ⟨_, hmem u⟩
      map_add' := fun u v => lp.ext (funext fun c => by
        rcases c with a | n
        · exact (R a.2).map_add (u a.1) (v a.1)
        · exact (add_zero 0).symm)
      map_smul' := fun c u => lp.ext (funext fun b => by
        rcases b with a | n
        · exact (R a.2).map_smul c (u a.1)
        · exact (smul_zero c).symm) }
  have he₀ : ∀ u (a : ℕ × κ), e₀ u (Sum.inl a) = R a.2 (u a.1) := fun u a => rfl
  have he₀r : ∀ u n, e₀ u (Sum.inr n) = 0 := fun u n => rfl
  have hinner : ∀ u u', ⟪e₀ u, e₀ u'⟫_ℂ = ⟪u, u'⟫_ℂ := fun u u' => by
    have h0 := lp.hasSum_inner (𝕜 := ℂ) (e₀ u) (e₀ u')
    have h1 : HasSum (fun a : ℕ × κ => ⟪R a.2 (u a.1), R a.2 (u' a.1)⟫_ℂ) ⟪e₀ u, e₀ u'⟫_ℂ :=
      (Sum.inl_injective.hasSum_iff fun c hc => by
        rcases c with a | n
        · exact absurd ⟨a, rfl⟩ hc
        · rw [he₀r, inner_zero_left]).2 h0
    exact (h1.prod_fiberwise fun n => hR.hasSum_inner (u' n) (u n)).unique
      (lp.hasSum_inner (𝕜 := ℂ) u u')
  let U : lp (fun _ : ℕ => L) 2 →ₗᵢ[ℂ] lp (fun _ : (ℕ × κ) ⊕ ℕ => K) 2 :=
    e₀.isometryOfInner hinner
  obtain ⟨e₂, he₂, he₂0, -⟩ := exists_embedding_families (α := ℕ) (β := (ℕ × κ) ⊕ ℕ) (g := Sum.inr)
    Sum.inr_injective (LinearIsometry.id : K →ₗᵢ[ℂ] K)
  let ζ := U ξ + e₂ (ampCLM q η)
  have hζl : ∀ a, ζ (Sum.inl a) = R a.2 (ξ a.1) := fun a => by
    show e₀ ξ (Sum.inl a) + e₂ (ampCLM q η) (Sum.inl a) = _
    rw [he₂0 _ _ (by rintro ⟨b, hb⟩; cases hb), add_zero, he₀]
  have hζr : ∀ n, ζ (Sum.inr n) = q (η n) := fun n => by
    show e₀ ξ (Sum.inr n) + e₂ (ampCLM q η) (Sum.inr n) = _
    rw [he₀r, zero_add, he₂]
    rfl
  have hsep : ∀ m ∈ M, (∀ c, m (ζ c) = 0) → m = 0 := fun m hm h => by
    have h1 := hfaith m hm fun k v => DFunLike.congr_fun
      (hξ (m ∘L R k) 0 fun n => by
        show m (R k (ξ n)) = 0
        exact (congrArg m (hζl (n, k))).symm.trans (h _)) v
    have h2 : m * q = 0 := hη (m * q) 0 fun n => by
      show m (q (η n)) = 0
      rw [← hζr, h]
    rw [mul_sub, mul_one, h1, sub_zero] at h2
    exact h2
  obtain ⟨T, vT, Ω, hΩc, hΩ, hvΩ, hvT⟩ := exists_standardForm_orbit M ζ hsep
  obtain ⟨T₁, u₁, Ω₁, hΩ₁c, hΩ₁, hu₁Ω, hu₁⟩ :=
    exists_standardForm_orbit N ξ fun n _ h => hξ n 0 h
  have hblock : ∀ n, vT (T.rep (ι n) Ω) = U (u₁ (T₁.rep n Ω₁)) := fun n =>
    lp.ext (funext fun c => by
      rw [hvΩ]
      rcases c with a | b
      · rw [hζl, ← hιR]
        show _ = R a.2 (u₁ (T₁.rep n Ω₁) a.1)
        rw [hu₁Ω]
      · rw [hζr]
        show _ = (0 : K)
        have := DFunLike.congr_fun (congrArg Subtype.val (hι1 n)) (η b)
        simp only [MulMemClass.coe_mul, mul_apply_eq_comp] at this
        simp only [q, sub_apply, one_apply_eq_self, map_sub, this, sub_self])
  obtain ⟨v, hv⟩ := exists_isometry_factor vT (U.comp u₁) hΩ₁.dense fun a ha => by
    obtain ⟨n, rfl⟩ := IsNormalMap.mem_range.1 ha
    exact ⟨_, hblock n⟩
  have hrep : ∀ n u, v (T₁.rep n u) = T.rep (ι n) (v u) := fun n u =>
    vT.injective (lp.ext (funext fun c => by
      rw [hvT, hv, hv]
      show e₀ (u₁ (T₁.rep n u)) c = (ι n : K →L[ℂ] K) (e₀ (u₁ u) c)
      rcases c with a | b
      · rw [he₀, he₀, hu₁, hιR]
      · rw [he₀r, he₀r, map_zero]))
  have hvΩ' : ∀ n, v (T₁.rep n Ω₁) = T.rep (ι n) Ω := fun n =>
    vT.injective ((hv _).trans (hblock n).symm)
  choose E hEN hE using fun m : M.toStarSubalgebra => hE m m.2
  have hEs : ∀ m, IsSelfAdjoint m → IsSelfAdjoint (⟨E m, hEN m⟩ : N.toStarSubalgebra) :=
    fun m hm => Subtype.ext <| ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun u => by
      rw [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      have h1 := (hE m u w).map (starRingEnd ℂ) Complex.continuous_conj
      rw [inner_conj_symm] at h1
      refine h1.unique ((hE m w u).congr_fun fun k => ?_)
      show starRingEnd ℂ ⟪R k w, (m : K →L[ℂ] K) (R k u)⟫_ℂ = _
      rw [inner_conj_symm]
      exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (congrArg Subtype.val hm : star (m : K →L[ℂ] K) = m)) _ _
  have hinner' : ∀ n m, ⟪v (T₁.rep n Ω₁), T.rep m Ω⟫_ℂ =
      ⟪T₁.rep n Ω₁, T₁.rep ⟨E m, hEN m⟩ Ω₁⟫_ℂ := fun n m => by
    rw [← vT.inner_map_map, hv, ← u₁.inner_map_map (T₁.rep n Ω₁)]
    have h0 := lp.hasSum_inner (𝕜 := ℂ) (U (u₁ (T₁.rep n Ω₁))) (vT (T.rep m Ω))
    have h1 : HasSum (fun a : ℕ × κ => ⟪R a.2 ((n : L →L[ℂ] L) (ξ a.1)),
        (m : K →L[ℂ] K) (R a.2 (ξ a.1))⟫_ℂ) ⟪U (u₁ (T₁.rep n Ω₁)), vT (T.rep m Ω)⟫_ℂ := by
      refine ((Sum.inl_injective.hasSum_iff fun c hc => ?_).2 h0).congr_fun fun a => ?_
      · rcases c with a | b
        · exact absurd ⟨a, rfl⟩ hc
        · show ⟪(0 : K), _⟫_ℂ = 0
          rw [inner_zero_left]
      · show _ = ⟪R a.2 (u₁ (T₁.rep n Ω₁) a.1), vT (T.rep m Ω) (Sum.inl a)⟫_ℂ
        rw [hu₁Ω, hvΩ, hζl]
    refine (h1.prod_fiberwise fun l => hE m (ξ l) ((n : L →L[ℂ] L) (ξ l))).unique ?_
    exact (lp.hasSum_inner (𝕜 := ℂ) (u₁ (T₁.rep n Ω₁))
      (u₁ (T₁.rep ⟨E m, hEN m⟩ Ω₁))).congr_fun fun l => by rw [hu₁Ω, hu₁Ω]
  obtain ⟨hJ, -⟩ := map_right_of_expectation T₁ T hΩ₁c hΩ₁ hΩc hΩ v ι hιs hrep hvΩ'
    (fun m => ⟨E m, hEN m⟩) hEs hinner'
  have hcone : ∀ x ∈ T₁.cone, v x ∈ T.cone := by
    have hc : Convex ℝ {x : T₁.space | v x ∈ T.cone} :=
      (TomitaTakesaki.convex_of_selfDual T.cone_eq).linear_preimage
        (v.toLinearMap.restrictScalars ℝ)
    rw [cone_eq_natural T₁ hΩ₁c hΩ₁]
    refine (T.isClosed_cone.preimage v.continuous).closure_subset_iff.2 (convexHull_min ?_ hc)
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
    show v (T₁.rep x (hΩ₁.subspace.J (T₁.rep x Ω₁))) ∈ T.cone
    rw [← T₁.J_eq_modular hΩ₁c hΩ₁, hrep, hJ, hvΩ']
    have h := T.mul_right_mem_cone (ι x) Ω hΩc
    rwa [T.right_apply, star_star, T.J_of_mem_cone Ω hΩc] at h
  obtain ⟨U₁, hU₁, -, -, hU₁c⟩ := S₁.exists_unitary T₁
  obtain ⟨U₂, hU₂, -, -, hU₂c⟩ := T.exists_unitary S
  refine ⟨U₂.toLinearIsometry.comp (v.comp U₁.toLinearIsometry),
    fun x hx => (hU₂c _).1 (hcone _ ((hU₁c x).1 hx)), fun n u => ?_⟩
  show U₂ (v (U₁ (S₁.rep n u))) = S.rep (ι n) (U₂ (v (U₁ u)))
  rw [hU₁, hrep, hU₂]

end FieldTheoryResults.ConformalNets
