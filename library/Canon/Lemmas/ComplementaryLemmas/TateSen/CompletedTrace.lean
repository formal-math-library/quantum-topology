import Canon.Lemmas.ComplementaryLemmas.TateSen.CompletedTower

open Filter Topology UniformSpace

namespace ComplementaryLemmas.TateSen

variable (p : ℕ) [hp : Fact p.Prime]

/-- Tate's normalized trace onto `ℚ_p(μ_{p^{n+1}})`, extended by continuity to the completion of
`ℚ_p(μ_{p^∞})`. -/
noncomputable def completedTrace (n : ℕ) : CompletedTower p → CompletedTower p :=
  Completion.map (normTrace p n)

/-- The normalized traces of `ℚ_p(μ_{p^∞})` are uniformly continuous. -/
theorem uniformContinuous_normTrace (n : ℕ) :
    UniformContinuous (normTrace p n : CyclotomicTower p → CyclotomicTower p) :=
  (AddMonoidHomClass.lipschitz_of_bound (normTrace p n) (p : ℝ)
    (norm_normTrace_le p n)).uniformContinuous

/-- The completed normalized trace extends the normalized trace. -/
theorem completedTrace_coe (n : ℕ) (x : CyclotomicTower p) :
    completedTrace p n x = (normTrace p n x : CyclotomicTower p) :=
  Completion.map_coe (uniformContinuous_normTrace p n) x

/-- The completed normalized traces are continuous. -/
theorem continuous_completedTrace (n : ℕ) : Continuous (completedTrace p n) :=
  Completion.continuous_map

/-- The completed normalized traces are additive. -/
theorem completedTrace_add (n : ℕ) (x y : CompletedTower p) :
    completedTrace p n (x + y) = completedTrace p n x + completedTrace p n y := by
  have hc := continuous_completedTrace p n
  refine Completion.induction_on₂ x y (isClosed_eq (hc.comp continuous_add)
    ((hc.comp continuous_fst).add (hc.comp continuous_snd))) fun a b => ?_
  rw [← Completion.coe_add, completedTrace_coe, completedTrace_coe, completedTrace_coe, map_add,
    Completion.coe_add]

/-- The completed normalized traces as additive maps. -/
noncomputable def completedTraceHom (n : ℕ) : CompletedTower p →+ CompletedTower p :=
  AddMonoidHom.mk' (completedTrace p n) (completedTrace_add p n)

/-- The completed normalized traces preserve differences. -/
theorem completedTrace_sub (n : ℕ) (x y : CompletedTower p) :
    completedTrace p n (x - y) = completedTrace p n x - completedTrace p n y :=
  map_sub (completedTraceHom p n) x y

/-- The completed normalized traces are bounded by `p`. -/
theorem norm_completedTrace_le (n : ℕ) (x : CompletedTower p) :
    ‖completedTrace p n x‖ ≤ p * ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (continuous_completedTrace p n).norm
    (continuous_const.mul continuous_norm)) fun a => ?_
  rw [completedTrace_coe, Completion.norm_coe, Completion.norm_coe]
  exact norm_normTrace_le p n a

/-- The completed normalized traces commute with the Galois group. -/
theorem smul_completedTrace (n : ℕ) (g : Gal(CyclotomicTower p/ℚ_[p])) (x : CompletedTower p) :
    g • completedTrace p n x = completedTrace p n (g • x) := by
  have hc := continuous_completedTrace p n
  refine Completion.induction_on x (isClosed_eq ((continuous_const_smul g).comp hc)
    (hc.comp (continuous_const_smul g))) fun a => ?_
  rw [completedTrace_coe, smul_coe, smul_coe, completedTrace_coe, apply_normTrace]

/-- The layer `ℚ_p(μ_{p^{n+1}})` inside the completion, as a `ℤ_p`-algebra. -/
noncomputable def completedLayer (n : ℕ) : Subalgebra ℤ_[p] (CompletedTower p) where
  carrier := {x | ∃ a ∈ layer p (CyclotomicTower p) n, (a : CompletedTower p) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, Completion.coe_mul a b⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, Completion.coe_add a b⟩
  algebraMap_mem' r := ⟨_, IntermediateField.algebraMap_mem _ _, (algebraMap_eq_coe p r).symm⟩

/-- The layers are closed in the completion. -/
theorem isClosed_completedLayer (n : ℕ) :
    IsClosed (completedLayer p n : Set (CompletedTower p)) := by
  have hfin : FiniteDimensional ℚ_[p] (layer p (CyclotomicTower p) n) := by
    have : Finite {ζ : CyclotomicTower p | ζ ^ p ^ (n + 1) = 1} := by
      refine Set.Finite.subset (Polynomial.nthRootsFinset (p ^ (n + 1))
        (1 : CyclotomicTower p)).finite_toSet fun ζ hζ => ?_
      exact (Polynomial.mem_nthRootsFinset (pow_pos hp.out.pos _) _).2 hζ
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let M : Submodule ℚ_[p] (CompletedTower p) := (Subalgebra.toSubmodule
    (layer p (CyclotomicTower p) n).toSubalgebra).map
      (Completion.toComplₗᵢ : CyclotomicTower p →ₗᵢ[ℚ_[p]] CompletedTower p).toLinearMap
  have : FiniteDimensional ℚ_[p] M := by
    have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule
      (layer p (CyclotomicTower p) n).toSubalgebra) := hfin
    infer_instance
  exact M.closed_of_finiteDimensional

/-- The values of the completed normalized trace lie in the layer. -/
theorem completedTrace_mem (n : ℕ) (x : CompletedTower p) :
    completedTrace p n x ∈ completedLayer p n := by
  refine Completion.induction_on x ((isClosed_completedLayer p n).preimage
    (continuous_completedTrace p n)) fun a => ?_
  exact ⟨_, normTrace_mem p n a, (completedTrace_coe p n a).symm⟩

/-- The completed normalized trace is the identity on the layer. -/
theorem completedTrace_of_mem {n : ℕ} {x : CompletedTower p} (hx : x ∈ completedLayer p n) :
    completedTrace p n x = x := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [completedTrace_coe, normTrace_of_mem p ha]

/-- The completed normalized trace is linear over the layer. -/
theorem completedTrace_mul {n : ℕ} {a : CompletedTower p} (ha : a ∈ completedLayer p n)
    (x : CompletedTower p) : completedTrace p n (a * x) = a * completedTrace p n x := by
  obtain ⟨a, ha, rfl⟩ := ha
  have hc := continuous_completedTrace p n
  refine Completion.induction_on x (isClosed_eq (hc.comp (continuous_const.mul continuous_id))
    (continuous_const.mul hc)) fun b => ?_
  rw [← Completion.coe_mul, completedTrace_coe, completedTrace_coe, normTrace_mul p ha,
    Completion.coe_mul]

/-- Every element of the completion is the limit of its normalized traces. -/
theorem exists_norm_completedTrace_sub_le (x : CompletedTower p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖completedTrace p n x - x‖ ≤ ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x (div_pos hε hp0)
  rw [dist_eq_norm, lt_div_iff₀' hp0] at hy
  obtain ⟨N, hN⟩ := exists_mem_adjoin p y
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot p (CyclotomicTower p) (n + 1)
  have hyl : y ∈ layer p (CyclotomicTower p) n :=
    Algebra.adjoin_le (S := (layer p (CyclotomicTower p) n).toSubalgebra)
      (Set.singleton_subset_iff.2 (mem_layer p hζ.pow_eq_one)) (hN (n + 1) (by omega) ζ hζ)
  have e : completedTrace p n x - x = completedTrace p n (x - y) + -(x - y) := by
    rw [completedTrace_sub, completedTrace_of_mem p ⟨y, hyl, rfl⟩]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_completedTrace_le p n _).trans hy.le
  · rw [norm_neg]
    exact (le_mul_of_one_le_left (norm_nonneg _) hp1.le).trans hy.le

variable {p} {n : ℕ} {γ : Gal(CyclotomicTower p/ℚ_[p])}

/-- For `γ` transversal to the `n`-th layer `‖x‖ ≤ p² ‖γ x - x‖` on the kernel of the completed
normalized trace. -/
theorem IsTransversal.norm_le_completed (hγ : IsTransversal p n γ) {x : CompletedTower p}
    (hx : completedTrace p n x = 0) : ‖x‖ ≤ p * p * ‖γ • x - x‖ := by
  have h : ∀ x : CompletedTower p, ‖x - completedTrace p n x‖ ≤
      p * p * ‖γ • (x - completedTrace p n x) - (x - completedTrace p n x)‖ := by
    intro x
    have hc : Continuous fun x => x - completedTrace p n x :=
      continuous_id.sub (continuous_completedTrace p n)
    refine Completion.induction_on x (isClosed_le hc.norm (continuous_const.mul
      (((continuous_const_smul γ).comp hc).sub hc).norm)) fun a => ?_
    rw [completedTrace_coe, ← Completion.coe_sub, smul_coe, ← Completion.coe_sub,
      Completion.norm_coe, Completion.norm_coe]
    exact hγ.norm_le (by rw [map_sub, normTrace_of_mem p (normTrace_mem p n a), sub_self])
  simpa only [hx, sub_zero] using h x

/-- For `γ` transversal to the `n`-th layer `γ - 1` is onto the kernel of the completed normalized
trace. -/
theorem IsTransversal.exists_smul_sub_eq (hγ : IsTransversal p n γ) {y : CompletedTower p}
    (hy : completedTrace p n y = 0) :
    ∃ x : CompletedTower p, completedTrace p n x = 0 ∧ γ • x - x = y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  choose f hf using fun x : CyclotomicTower p => (hγ.exists_eq x).imp fun _ h => h.1
  have hlip : ∀ x x' : CyclotomicTower p, ‖f x - f x'‖ ≤ p * p * (p * ‖x - x'‖) := by
    intro x x'
    refine (hγ.norm_le (by rw [map_sub, (hf x).1, (hf x').1, sub_zero])).trans ?_
    have e : γ (f x - f x') - (f x - f x') = x - x' + -normTrace p n (x - x') := by
      rw [map_sub, sub_sub_sub_comm, (hf x).2, (hf x').2, map_sub]
      ring
    rw [e]
    gcongr
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact le_mul_of_one_le_left (norm_nonneg _) hp1.le
    · rw [norm_neg]
      exact norm_normTrace_le p n _
  have hunif : UniformContinuous f := by
    refine (LipschitzWith.of_dist_le_mul
      (K := (p : NNReal) * p * p) fun x x' => ?_).uniformContinuous
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    exact (hlip x x').trans_eq (by ring)
  have hc := continuous_completedTrace p n
  have hfc : Continuous (Completion.map f) := Completion.continuous_map
  have key : ∀ y : CompletedTower p, completedTrace p n (Completion.map f y) = 0 ∧
      γ • Completion.map f y - Completion.map f y = y - completedTrace p n y := by
    refine fun y => ⟨?_, ?_⟩
    · refine Completion.induction_on y (isClosed_eq (hc.comp hfc) continuous_const) fun a => ?_
      rw [Completion.map_coe hunif, completedTrace_coe, (hf a).1, Completion.coe_zero]
    · refine Completion.induction_on y (isClosed_eq (((continuous_const_smul γ).comp hfc).sub hfc)
        (continuous_id.sub hc)) fun a => ?_
      rw [Completion.map_coe hunif, smul_coe, completedTrace_coe, ← Completion.coe_sub, (hf a).2,
        Completion.coe_sub]
  exact ⟨Completion.map f y, (key y).1, by rw [(key y).2, hy, sub_zero]⟩

end ComplementaryLemmas.TateSen
