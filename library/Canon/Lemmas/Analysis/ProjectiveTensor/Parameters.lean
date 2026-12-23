import Canon.Lemmas.Analysis.ProjectiveTensor.Relations

/-!
# Families of linear maps on completed projective tensor products

## Main result

* `CompletedProjectiveTensorProduct.Modulo.continuous_uncurry`: continuous linear maps that depend
  on a parameter are continuous together with the parameter if this holds for pure tensors.
-/

open scoped Topology

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [PolynormableSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [PolynormableSpace ℝ F] [AddCommGroup G]
  [Module ℝ G]

/-- Every neighbourhood of zero contains the open unit ball of a continuous seminorm. -/
theorem PolynormableSpace.exists_seminorm_lt {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ p : Seminorm ℝ E, Continuous p ∧ ∀ x, p x < 1 → x ∈ U := by
  have hE := PolynormableSpace.withSeminorms ℝ E
  obtain ⟨⟨s, ε⟩, hε : 0 < ε, h⟩ := hE.hasBasis_zero_ball.mem_iff.mp hU
  let P : Seminorm ℝ E := s.sup fun p : {p : Seminorm ℝ E // Continuous p} => p.1
  refine ⟨Real.toNNReal ε⁻¹ • P, continuous_const.mul (hE.finset_sups.continuous_seminorm s),
    fun x hx => h (P.mem_ball_zero.2 ?_)⟩
  have hx : ((Real.toNNReal ε⁻¹ : NNReal) : ℝ) * P x < 1 := hx
  rwa [Real.coe_toNNReal _ (inv_nonneg.2 hε.le), inv_mul_lt_iff₀ hε, mul_one] at hx

/-- Bilinear maps that are bounded together near zero are bounded together by a product of two
continuous seminorms. -/
theorem ProjectiveTensorProduct.exists_forall_seminorm_le {ι : Type*}
    {B : ι → E →ₗ[ℝ] F →ₗ[ℝ] G} {r : Seminorm ℝ G} {U : Set E} (hU : U ∈ 𝓝 0) {V : Set F}
    (hV : V ∈ 𝓝 0)
    (h : ∀ i, ∀ x ∈ U, ∀ y ∈ V, r (B i x y) < 1) : ∃ (p : Seminorm ℝ E) (q : Seminorm ℝ F),
      Continuous p ∧ Continuous q ∧ ∀ i x y, r (B i x y) ≤ p x * q y := by
  obtain ⟨p, hp, hpU⟩ := PolynormableSpace.exists_seminorm_lt hU
  obtain ⟨q, hq, hqV⟩ := PolynormableSpace.exists_seminorm_lt hV
  refine ⟨p, q, hp, hq, fun i x y => ProjectiveTensorProduct.le_mul_of_forall_lt (apply_nonneg p x)
    (apply_nonneg q y) fun a b ha hb => ?_⟩
  have ha0 : 0 < a := (apply_nonneg p x).trans_lt ha
  have hb0 : 0 < b := (apply_nonneg q y).trans_lt hb
  have h1 := h i (a⁻¹ • x) (hpU _ ?_) (b⁻¹ • y) (hqV _ ?_)
  · rwa [map_smul (B i _), map_smul (B i), LinearMap.smul_apply, map_smul_eq_mul r,
      map_smul_eq_mul r, Real.norm_of_nonneg (inv_pos.2 ha0).le, Real.norm_of_nonneg
      (inv_pos.2 hb0).le, inv_mul_lt_iff₀ hb0, inv_mul_lt_iff₀ ha0, mul_one] at h1
  · rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.2 ha0).le, inv_mul_lt_iff₀ ha0, mul_one]
  · rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.2 hb0).le, inv_mul_lt_iff₀ hb0, mul_one]

namespace CompletedProjectiveTensorProduct.Modulo

variable {N : Submodule ℝ (ProjectiveTensorProduct ℝ E F)} [TopologicalSpace G]
  [PolynormableSpace ℝ G] {P : Type*} [TopologicalSpace P]

/-- Continuous linear maps that depend on a parameter are continuous together with the parameter if
this holds for pure tensors. -/
theorem continuous_uncurry {L : P → Modulo N →L[ℝ] G}
    (h : Continuous fun z : P × E × F => L z.1 (tmul N z.2.1 z.2.2)) :
    Continuous fun z : P × Modulo N => L z.1 z.2 := by
  have hG := PolynormableSpace.withSeminorms ℝ G
  have := hG.topologicalAddGroup
  have key (p₀ : P) {r : Seminorm ℝ G} (hr : Continuous r) : ∃ K ∈ 𝓝 p₀, ∀ ε > 0,
      ∀ᶠ t in 𝓝 (0 : Modulo N), ∀ p : K, r (L p t) ≤ ε := by
    have h0 : {z : P × E × F | r (L z.1 (tmul N z.2.1 z.2.2)) < 1} ∈ 𝓝 (p₀, 0, 0) := by
      refine (hr.comp h).continuousAt.eventually_lt continuousAt_const ?_
      simp only [Function.comp_apply, ← tmulHom_apply, map_zero, zero_lt_one]
    obtain ⟨K, hK, W, hW, hKW⟩ := mem_nhds_prod_iff.1 h0
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
    obtain ⟨q, q', hq, hq', hb⟩ := ProjectiveTensorProduct.exists_forall_seminorm_le (r := r)
      (B := fun p : K => (tmulHom N).compr₂ (L p).toLinearMap) hU hV fun p x hx y hy =>
        hKW (a := (p.1, x, y)) ⟨p.2, hUV (a := (x, y)) ⟨hx, hy⟩⟩
    exact ⟨K, hK, fun ε hε => eventually_forall_seminorm_le hr hq hq' hb hε⟩
  have hxy (x : E) (y : F) : Continuous fun p => L p (tmul N x y) :=
    h.comp (Continuous.prodMk_left (x, y))
  have hc (p₀ : P) (t : Modulo N) : ContinuousAt (fun p => L p t) p₀ := by
    refine induction_on N (P := fun t => ContinuousAt (fun p => L p t) p₀) t
      (isClosed_of_closure_subset fun t ht => (hG.tendsto_nhds _ _).2 fun r ε hε => ?_)
      (fun x y => (hxy x y).continuousAt) fun t t' h h' => by simp only [map_add]; exact h.add h'
    obtain ⟨K, hK, h'⟩ := key p₀ r.2
    have h0 := h' (ε / 3) (by positivity)
    rw [← sub_self t] at h0
    obtain ⟨t', h1 : ∀ p : K, r.1 (L p (t - t')) ≤ ε / 3, h2⟩ := mem_closure_iff_nhds.1 ht _
      ((continuous_const.sub continuous_id).continuousAt.eventually h0)
    filter_upwards [hK, (hG.tendsto_nhds _ _).1 h2 r (ε / 3) (by positivity)] with p hp h3
    have e : L p t - L p₀ t = L p (t - t') + (L p t' - L p₀ t') - L p₀ (t - t') := by
      rw [map_sub, map_sub]
      abel
    rw [e]
    refine (map_sub_le_add r.1 _ _).trans_lt ?_
    linarith [map_add_le_add r.1 (L p (t - t')) (L p t' - L p₀ t'), h1 ⟨p, hp⟩,
      h1 ⟨p₀, mem_of_mem_nhds hK⟩]
  refine continuous_iff_continuousAt.2 fun ⟨p₀, t₀⟩ => (hG.tendsto_nhds _ _).2 fun r ε hε => ?_
  obtain ⟨K, hK, h'⟩ := key p₀ r.2
  have h0 := h' (ε / 2) (by positivity)
  rw [← sub_self t₀] at h0
  have h1 := (continuous_id.sub continuous_const).continuousAt.eventually h0
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (Filter.inter_mem hK
    ((hG.tendsto_nhds _ _).1 (hc p₀ t₀) r (ε / 2) (by positivity))) h1] with ⟨p, t⟩ ⟨⟨hp, h2⟩, h3⟩
  have h2 : r.1 (L p t₀ - L p₀ t₀) < ε / 2 := h2
  have h3 : ∀ p : K, r.1 (L p (t - t₀)) ≤ ε / 2 := h3
  have e : L p t - L p₀ t₀ = L p (t - t₀) + (L p t₀ - L p₀ t₀) := by rw [map_sub]; abel
  change r.1 (L p t - L p₀ t₀) < ε
  rw [e]
  linarith [map_add_le_add r.1 (L p (t - t₀)) (L p t₀ - L p₀ t₀), h3 ⟨p, hp⟩]

end CompletedProjectiveTensorProduct.Modulo
