import Canon.Geometry.Manifold.Instances.Grassmannian.Stable.Sanity

open Bundle Module
noncomputable section
open StableSanity

/-- Every point of `BO n = G_n(ℝ^∞)` is
the `n`-plane spanned by an orthonormal `n`-frame of some `ℝ^q ⊂ ℝ^∞`: so the points of `BO n`,
which the code reaches as spans of linearly independent frames (`StiefelManifold.span`), all lie in
the print's `G_n(ℝ^∞) = ⋃_q G_n(ℝ^q)`, each `G_n(ℝ^q)` the image of the print's surjection
`V_n(ℝ^q) → G_n(ℝ^q)` from orthonormal frames. The frame lies in the stage `ℝ^q`
(`RealInfinity.stage q`) and is orthonormal for the standard inner product
`∑_{m < q} x_m y_m` of `ℝ^q`. This ties points only: that the code's quotient topology from
linearly independent frames agrees with the print's quotient topology from orthonormal frames is
not shown here.
See more: May, A concise course in algebraic topology.
Catalogue: ht-def-infinite-grassmannian. -/
theorem BO.exists_orthonormal_frame_span_eq (n : ℕ) (ℓ : BO n) :
    ∃ (q : ℕ) (v : Fin n → RealInfinity) (hv : LinearIndependent ℝ v),
      (∀ i, v i ∈ RealInfinity.stage q) ∧
      (∀ i j, ∑ m ∈ Finset.range q, v i m * v j m = if i = j then 1 else 0) ∧
      StiefelManifold.span ⟨v, hv⟩ = ℓ := by
  classical
  let incl : ∀ q : ℕ, EuclideanSpace ℝ (Fin q) →ₗ[ℝ] RealInfinity := fun q =>
    (Finsupp.lmapDomain ℝ ℝ Fin.val ∘ₗ
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin q)).symm.toLinearMap) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap
  have incl_val : ∀ (q : ℕ) (y : EuclideanSpace ℝ (Fin q)) (i : Fin q),
      incl q y (i : ℕ) = y i := fun q y i => by
    show Finsupp.mapDomain Fin.val _ (i : ℕ) = _
    rw [Finsupp.mapDomain_apply Fin.val_injective]
    rfl
  have incl_le : ∀ (q : ℕ) (y : EuclideanSpace ℝ (Fin q)) {m : ℕ}, q ≤ m → incl q y m = 0 :=
    fun q y m hm => by
      show Finsupp.mapDomain Fin.val _ m = 0
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => by omega
  have incl_inj : ∀ q : ℕ, Function.Injective (incl q) := fun q y z h => by
    ext i
    rw [← incl_val, ← incl_val, h]
  have : Module.Finite ℝ ℓ.1 := Module.finite_of_rank_eq_nat ℓ.2
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := ℓ.1)).1 inferInstance
  set q : ℕ := s.sup fun x => (x : ℕ →₀ ℝ).support.sup id + 1 with hq
  have hle : ℓ.1 ≤ LinearMap.range (incl q) := by
    rw [← hs, Submodule.span_le]
    intro x hx
    refine ⟨WithLp.toLp 2 fun i : Fin q => x i, ?_⟩
    refine Finsupp.ext fun m => ?_
    by_cases hm : m < q
    · exact incl_val q _ ⟨m, hm⟩
    · refine (incl_le q _ (not_lt.1 hm)).trans ?_
      refine (Finsupp.notMem_support_iff.1 fun hmem => hm ?_).symm
      have h1 : m ≤ (x : ℕ →₀ ℝ).support.sup id := Finset.le_sup (f := id) hmem
      have h2 : (x : ℕ →₀ ℝ).support.sup id + 1 ≤ q :=
        Finset.le_sup (f := fun x : RealInfinity => (x : ℕ →₀ ℝ).support.sup id + 1) hx
      omega
  set ℓ' : Submodule ℝ (EuclideanSpace ℝ (Fin q)) := ℓ.1.comap (incl q) with hℓ'
  have hmap : ℓ'.map (incl q) = ℓ.1 := Submodule.map_comap_eq_self hle
  have hrank : finrank ℝ ℓ' = n := by
    have h := rank_map_eq (f := incl q) (incl_inj q) ℓ'
    rw [hmap, ℓ.2] at h
    exact finrank_eq_of_rank_eq h.symm
  let b : OrthonormalBasis (Fin n) ℝ ℓ' := (stdOrthonormalBasis ℝ ℓ').reindex (finCongr hrank)
  let f : ℓ' →ₗ[ℝ] RealInfinity := incl q ∘ₗ ℓ'.subtype
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.2 ((incl_inj q).comp Subtype.val_injective)
  refine ⟨q, fun i => f (b i), b.orthonormal.linearIndependent.map' f hf, fun i m hm =>
    incl_le q _ hm, fun i j => ?_, ?_⟩
  · rw [Finset.sum_range fun m => f (b i) m * f (b j) m]
    rw [← orthonormal_iff_ite.1 b.orthonormal i j]
    show _ = inner ℝ ((b i : ℓ') : EuclideanSpace ℝ (Fin q)) (b j : EuclideanSpace ℝ (Fin q))
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    show incl q _ (m : ℕ) * incl q _ (m : ℕ) = _
    rw [incl_val, incl_val, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  · refine Subtype.ext ?_
    show Submodule.span ℝ (Set.range (f ∘ b)) = ℓ.1
    rw [Set.range_comp, Submodule.span_image, ← OrthonormalBasis.coe_toBasis, b.toBasis.span_eq,
      Submodule.map_top, LinearMap.range_comp, Submodule.range_subtype, hmap]

end
