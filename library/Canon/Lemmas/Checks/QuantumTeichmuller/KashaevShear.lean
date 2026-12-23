/-
Kashaev's shear is the exponential of the operator `2 π i p_i q_j`.
-/
import Canon.Analysis.InnerProductSpace.EssentiallySelfAdjoint
import Canon.Lemmas.QuantumTeichmuller.KashaevFlip

/-!
# The shear as an exponential

In quantum Teichmüller theory the first factor of the flip is written `exp (2 π i p_i q_j)`. The
product `p_i q_j` of a momentum and a position in different coordinates is essentially self-adjoint
on the Schwartz functions, and the shear is the value at `2 π` of the unitary group
`t ↦ exp (i t p_i q_j)` of its closure (`Checks.KashaevShear.exists_unitaryGroup`).
-/

open MeasureTheory Complex Schrodinger Filter
open scoped Real SchwartzMap LinearPMap InnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace Checks.KashaevShear

variable {I : Type*} [DecidableEq I] {i j : I}

/-- The linear map `x ↦ x + s x_j e_i`. -/
def shearMap (i j : I) (s : ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.id ℝ (I → ℝ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).smulRight (Pi.single i s)

/-- The value of the shear at a point. -/
theorem shearMap_apply (s : ℝ) (x : I → ℝ) : shearMap i j s x = x + x j • Pi.single i s := rfl

/-- The coordinate `x_j` is not moved. -/
theorem shearMap_apply_same (hij : i ≠ j) (s : ℝ) (x : I → ℝ) : shearMap i j s x j = x j := by
  simp [shearMap_apply, hij.symm]

/-- Shears add. -/
theorem shearMap_shearMap (hij : i ≠ j) (s t : ℝ) (x : I → ℝ) :
    shearMap i j s (shearMap i j t x) = shearMap i j (s + t) x := by
  rw [shearMap_apply s, shearMap_apply_same hij, shearMap_apply, shearMap_apply, add_assoc,
    ← smul_add, ← Pi.single_add, add_comm s t]

variable [Fintype I]

/-- Shears preserve Lebesgue measure. -/
theorem measurePreserving_shearMap (hij : i ≠ j) (s : ℝ) :
    MeasurePreserving (shearMap i j s) (volume : Measure (I → ℝ)) volume := by
  have h : (shearMap i j s : (I → ℝ) → (I → ℝ)) = Matrix.toLin' (Matrix.transvection i j s) := by
    funext x
    rw [shearMap_apply, Matrix.toLin'_apply, Matrix.transvection, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.single_mulVec]
    congr 1
    rw [← Pi.single_smul, smul_eq_mul, mul_comm]
    rfl
  refine ⟨(shearMap i j s).continuous.measurable, ?_⟩
  rw [h, Real.map_matrix_volume_pi_eq_smul_volume_pi
    (by rw [Matrix.det_transvection_of_ne i j hij]; exact one_ne_zero),
    Matrix.det_transvection_of_ne i j hij]
  simp

/-- The group `exp (i t p_i q_j)`, which takes `f` to `x ↦ f (x + t x_j e_i / 2π)`. -/
def shearGroup (hij : i ≠ j) (t : ℝ) : L2 I →L[ℂ] L2 I :=
  (Lp.compMeasurePreservingₗᵢ ℂ (shearMap i j (t / (2 * π)))
    (measurePreserving_shearMap hij _)).toContinuousLinearMap

/-- The group acts by composition, almost everywhere. -/
theorem coeFn_shearGroup (hij : i ≠ j) (t : ℝ) (f : L2 I) (g : (I → ℝ) → ℂ)
    (hfg : f =ᵐ[volume] g) :
    (shearGroup hij t f : (I → ℝ) → ℂ) =ᵐ[volume] fun x => g (shearMap i j (t / (2 * π)) x) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_shearMap hij (t / (2 * π))),
    (measurePreserving_shearMap hij (t / (2 * π))).quasiMeasurePreserving.ae_eq_comp hfg]
    with x h1 h2
  exact h1.trans h2

/-- The shears form a strongly continuous unitary group. -/
theorem unitaryGroup_shearGroup (hij : i ≠ j) : UnitaryGroup (shearGroup hij) where
  map_zero := by
    ext f : 1
    refine Lp.ext ?_
    filter_upwards [coeFn_shearGroup hij 0 f f .rfl] with x h1
    rw [h1]
    simp [shearMap_apply]
  map_add s t := by
    ext f : 1
    refine Lp.ext ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_shearGroup hij (s + t) f f .rfl,
      coeFn_shearGroup hij s (shearGroup hij t f) _ (coeFn_shearGroup hij t f f .rfl)] with x h1 h2
    rw [h1, h2, shearMap_shearMap hij, ← add_div, add_comm t s]
  norm_map t f := LinearIsometry.norm_map _ f
  continuous f := by
    have hg : Continuous fun t : ℝ => (shearMap i j (t / (2 * π)) : C(I → ℝ, I → ℝ)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        show Continuous fun p : ℝ × (I → ℝ) => p.2 + p.2 j • Pi.single i (p.1 / (2 * π))
        have h := (continuous_single (A := fun _ : I => ℝ) i).comp
          ((continuous_fst (X := ℝ) (Y := I → ℝ)).div_const (2 * π))
        exact continuous_snd.add (((continuous_apply j).comp continuous_snd).smul h))
    exact (continuous_const (y := f)).compMeasurePreservingLp hg
      (fun t => measurePreserving_shearMap hij _) ENNReal.ofNat_ne_top

/-- The operator `p_i q_j` on Schwartz functions: `f ↦ (2 π i)⁻¹ ∂/∂x_i (x_j f)`. -/
def momentumPositionSchwartz (i j : I) : 𝓢(I → ℝ, ℂ) →ₗ[ℂ] 𝓢(I → ℝ, ℂ) where
  toFun f := (2 * π * Complex.I)⁻¹ • LineDeriv.lineDerivOp (Pi.single i (1 : ℝ) : I → ℝ)
    (SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => (x j : ℂ)) f)
  map_add' f g := by
    simp only [map_add, LineDerivAdd.lineDerivOp_add, smul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply, map_smul, LineDerivSMul.lineDerivOp_smul, smul_comm c]

/-- The operator `p_i q_j` in `L²(ℝ^I)`, with the Schwartz functions as domain. -/
def momentumPosition (i j : I) : L2 I →ₗ.[ℂ] L2 I :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap.prod
    ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap ∘ₗ
      momentumPositionSchwartz i j)).range.toLinearPMap

/-- The value of `i p_i q_j` at a Schwartz function. -/
theorem I_mul_momentumPositionSchwartz (hij : i ≠ j) (f : 𝓢(I → ℝ, ℂ)) (x : I → ℝ) :
    Complex.I * momentumPositionSchwartz i j f x =
      fderiv ℝ f x (x j • Pi.single i (1 / (2 * π))) := by
  have hg : (fun x : I → ℝ => (x j : ℂ)).HasTemperateGrowth :=
    (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j)).hasTemperateGrowth
  have h1 : HasFDerivAt (fun x : I → ℝ => (x j : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j)) x :=
    (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j)).hasFDerivAt
  have h2 : (SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => (x j : ℂ)) f : (I → ℝ) → ℂ) =
      fun x => (x j : ℂ) * f x := funext fun x => by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  have h3 : (Pi.single i (1 / (2 * π)) : I → ℝ) = (1 / (2 * π)) • Pi.single i (1 : ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h4 : fderiv ℝ (fun x : I → ℝ => (x j : ℂ) * f x) x (Pi.single i (1 : ℝ)) =
      x j * fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
    have h5 : HasFDerivAt (fun x : I → ℝ => (x j : ℂ) * f x) _ x := h1.mul (f.hasFDerivAt x)
    rw [h5.fderiv]
    simp [hij.symm]
  simp only [momentumPositionSchwartz, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, h2, h3, h4, map_smul, smul_eq_mul, real_smul]
  push_cast
  field_simp

/-- Pairings with continuous functions of compact support are differentiable along an orbit. -/
theorem hasDerivAt_inner_orbit (hij : i ≠ j) (f g : 𝓢(I → ℝ, ℂ))
    (hg : ∀ x, g x = fderiv ℝ f x (x j • Pi.single i (1 / (2 * π)))) (h : L2 I)
    (k : (I → ℝ) → ℂ) (hk : h =ᵐ[volume] k) (hk₁ : HasCompactSupport k) (hk₂ : Continuous k)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪h, shearGroup hij s (f.toLp 2)⟫_ℂ)
      ⟪h, shearGroup hij t (g.toLp 2)⟫_ℂ t := by
  set F : 𝓢(I → ℝ, ℂ) → ℝ → (I → ℝ) → ℂ := fun f s x =>
    conj (k x) * f (shearMap i j (s / (2 * π)) x) with hF
  have e : ∀ (f : 𝓢(I → ℝ, ℂ)) (s : ℝ),
      ⟪h, shearGroup hij s (f.toLp 2)⟫_ℂ = ∫ x, F f s x := fun f s => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hk, coeFn_shearGroup hij s (f.toLp 2) f (f.coeFn_toLp 2 volume)] with x h1 h2
    rw [RCLike.inner_apply, h1, h2, mul_comm]
  simp only [e]
  have hcont : ∀ (f : 𝓢(I → ℝ, ℂ)) (s : ℝ), Continuous (F f s) := fun f s =>
    (continuous_conj.comp hk₂).mul (f.continuous.comp (shearMap i j _).continuous)
  have hint : Integrable fun x => ‖k x‖ * SchwartzMap.seminorm ℝ 0 0 g :=
    ((hk₂.integrable_of_hasCompactSupport hk₁).norm).mul_const _
  have horbit : ∀ (x : I → ℝ) (s : ℝ), HasDerivAt
      (fun s : ℝ => f (shearMap i j (s / (2 * π)) x)) (g (shearMap i j (s / (2 * π)) x)) s := by
    intro x s
    have hl : HasDerivAt (fun s : ℝ => shearMap i j (s / (2 * π)) x)
        (x j • Pi.single i (1 / (2 * π))) s := by
      have h1 : ∀ s : ℝ, shearMap i j (s / (2 * π)) x =
          x + s • x j • Pi.single i (1 / (2 * π)) := fun s => by
        rw [shearMap_apply, smul_comm s, ← Pi.single_smul i s, smul_eq_mul, mul_one_div]
      simp only [h1]
      simpa using ((hasDerivAt_id s).smul_const (x j • Pi.single i (1 / (2 * π)))).const_add x
    rw [hg, shearMap_apply_same hij]
    exact (f.hasFDerivAt _).comp_hasDerivAt s hl
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F g)
    (bound := fun x => ‖k x‖ * SchwartzMap.seminorm ℝ 0 0 g) univ_mem
    (.of_forall fun s => (hcont f s).aestronglyMeasurable)
    ((hcont f t).integrable_of_hasCompactSupport
      ((hk₁.comp_left (g := conj) (map_zero _)).mul_right))
    (hcont g t).aestronglyMeasurable (.of_forall fun x s _ => ?_) hint
    (.of_forall fun x s _ => (horbit x s).const_mul _)).2
  simp only [hF, norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℝ _) (norm_nonneg _)

/-- The derivative of the group of shears at a Schwartz function. -/
theorem hasDerivAt_shearGroup (hij : i ≠ j) (f g : 𝓢(I → ℝ, ℂ))
    (hg : ∀ x, g x = fderiv ℝ f x (x j • Pi.single i (1 / (2 * π)))) :
    HasDerivAt (fun t : ℝ => shearGroup hij t (f.toLp 2)) (g.toLp 2 : L2 I) 0 := by
  refine (unitaryGroup_shearGroup hij).hasDerivAt_of_inner
    (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure (I → ℝ))) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top) fun h ⟨k, hk, hk₁, hk₂⟩ s => ?_
  exact hasDerivAt_inner_orbit hij f g hg h k hk hk₁ hk₂.continuous s

/-- The closure of `p_i q_j` is the generator of the group of shears. -/
theorem closure_momentumPosition (hij : i ≠ j) :
    (momentumPosition i j).IsClosable ∧
      (momentumPosition i j).closure = UnitaryGroup.generator (shearGroup hij) := by
  have hU := unitaryGroup_shearGroup hij
  have hderiv : ∀ p ∈ ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap.prod
      ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap ∘ₗ
        momentumPositionSchwartz i j)).range,
      HasDerivAt (fun t : ℝ => shearGroup hij t p.1) (Complex.I • p.2) 0 := by
    rintro p ⟨f, rfl⟩
    have h := hasDerivAt_shearGroup hij f (Complex.I • momentumPositionSchwartz i j f) fun x => by
      rw [smul_apply, smul_eq_mul, I_mul_momentumPositionSchwartz hij]
    refine HasDerivAt.congr_deriv h ?_
    exact ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).map_smul Complex.I
      (momentumPositionSchwartz i j f)).symm
  have hgraph : (momentumPosition i j).graph = _ :=
    Submodule.toLinearPMap_graph_eq _ fun p hp hp0 => by
      have h := hderiv p hp
      simp only [hp0, map_zero] at h
      exact (smul_eq_zero.1 (h.unique (hasDerivAt_const _ _))).resolve_left Complex.I_ne_zero
  refine hU.closure_eq_generator_of_invariant
    (fun x => hderiv ((x : L2 I), momentumPosition i j x)
      (hgraph ▸ (momentumPosition i j).mem_graph x))
    (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure (I → ℝ))) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top)
    (fun h ⟨k, hk, hk₁, hk₂⟩ => ?_) fun t h ⟨k, hk, hk₁, hk₂⟩ => ?_
  · refine LinearPMap.mem_domain_of_mem_graph
      (y := (momentumPositionSchwartz i j (hk₁.toSchwartzMap hk₂)).toLp 2) ?_
    rw [hgraph]
    refine ⟨hk₁.toSchwartzMap hk₂, Prod.ext ?_ rfl⟩
    exact Lp.ext (((hk₁.toSchwartzMap hk₂).coeFn_toLp 2 volume).trans hk.symm)
  · refine ⟨_, coeFn_shearGroup hij t h k hk, ?_, hk₂.comp (shearMap i j _).contDiff⟩
    let e : (I → ℝ) ≃ₜ (I → ℝ) :=
      { toFun := shearMap i j (t / (2 * π))
        invFun := shearMap i j (-(t / (2 * π)))
        left_inv := fun x => by
          rw [shearMap_shearMap hij, neg_add_cancel, shearMap_apply]
          simp
        right_inv := fun x => by
          rw [shearMap_shearMap hij, add_neg_cancel, shearMap_apply]
          simp
        continuous_toFun := (shearMap i j _).continuous
        continuous_invFun := (shearMap i j _).continuous }
    exact hk₁.comp_homeomorph e

/-- **The shear is the exponential of `2 π i p_i q_j`.** The operator `p_i q_j`, `i ≠ j`, is
essentially self-adjoint on the Schwartz functions, and the shear is the value at `2 π` of the
unitary group `t ↦ exp (i t p_i q_j)` that its closure generates. -/
theorem exists_unitaryGroup (hij : i ≠ j) :
    (momentumPosition i j).IsEssentiallySelfAdjoint ∧
      ∃ U : ℝ → L2 I →L[ℂ] L2 I, UnitaryGroup U ∧
        UnitaryGroup.generator U = (momentumPosition i j).closure ∧
        U (2 * π) = Kashaev.shear hij := by
  obtain ⟨h1, h2⟩ := closure_momentumPosition hij
  refine ⟨⟨h1, h2 ▸ (unitaryGroup_shearGroup hij).isSelfAdjoint_generator'⟩,
    shearGroup hij, unitaryGroup_shearGroup hij, h2.symm, ?_⟩
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_shearGroup hij (2 * π) f f .rfl, Kashaev.coeFn_shear hij f] with x h3 h4
  rw [h3, h4, div_self (by positivity), shearMap_apply, Kashaev.shearMap_apply, ← Pi.single_smul,
    smul_eq_mul, mul_one]

end Checks.KashaevShear
