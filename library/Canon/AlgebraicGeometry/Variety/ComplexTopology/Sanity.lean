import Canon.AlgebraicGeometry.Variety.ComplexTopology
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

open scoped LinearAlgebra.Projectivization Manifold Topology

open Bundle

namespace Projectivization

section Helpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The chosen representative of `[v]` is a nonzero multiple of `v`. -/
theorem rep_eq_smul_of_eq_mk {x : ℙ K V} {v : V} (hv : v ≠ 0) (hx : x = mk K v hv) :
    ∃ a : K, a ≠ 0 ∧ x.rep = a • v := by
  subst hx
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff K _ v (mk K v hv).rep_nonzero hv).1 (mk_rep _)
  exact ⟨a, a.ne_zero, by rw [← ha]; rfl⟩

end Helpers

/-- `ℙ¹(ℂ)` is compact in the Euclidean topology (it is the image of the unit sphere of `ℂ²`). -/
theorem compactSpace_euclideanTopology_projectiveLine :
    @CompactSpace (ℙ ℂ (Fin 2 → ℂ)) (euclideanTopology ℂ (Fin 2 → ℂ)) := by
  let := euclideanTopology ℂ (Fin 2 → ℂ)
  have h0 : ∀ v ∈ Metric.sphere (0 : Fin 2 → ℂ) 1, v ≠ 0 := fun v hv h ↦ by
    simp [h] at hv
  let f : Metric.sphere (0 : Fin 2 → ℂ) 1 → ℙ ℂ (Fin 2 → ℂ) := fun v ↦ mk' ℂ ⟨v.1, h0 v.1 v.2⟩
  have hf : Continuous f := continuous_coinduced_rng.comp (continuous_subtype_val.subtype_mk _)
  have hr : Set.range f = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    induction x using Projectivization.ind with
    | h v hv =>
      refine ⟨⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      · exact (mk_eq_mk_iff' ℂ _ _ _ hv).2 ⟨_, rfl⟩
  exact ⟨hr ▸ isCompact_range hf⟩

/-- The disc `{[z₀ : z₁] | |z₁| < |z₀|}` is open in the Euclidean topology of `ℙ¹(ℂ)` (it is not
Zariski open). -/
theorem isOpen_euclideanTopology_disc :
    IsOpen[euclideanTopology ℂ (Fin 2 → ℂ)] {x : ℙ ℂ (Fin 2 → ℂ) | ‖x.rep 1‖ < ‖x.rep 0‖} := by
  change IsOpen ((mk' ℂ) ⁻¹' {x : ℙ ℂ (Fin 2 → ℂ) | ‖x.rep 1‖ < ‖x.rep 0‖})
  have : (mk' ℂ) ⁻¹' {x : ℙ ℂ (Fin 2 → ℂ) | ‖x.rep 1‖ < ‖x.rep 0‖} =
      {v : {v : Fin 2 → ℂ // v ≠ 0} | ‖v.1 1‖ < ‖v.1 0‖} := by
    ext v
    obtain ⟨a, ha, h⟩ := rep_eq_smul_of_eq_mk (x := mk' ℂ v) v.2 rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_lt_mul_iff_right₀ (norm_pos_iff.2 ha)
  rw [this]
  exact isOpen_lt ((continuous_apply 1).comp continuous_subtype_val).norm
    ((continuous_apply 0).comp continuous_subtype_val).norm

section QuasiProjective

variable {k : Type*} [Field k] {σ : Type*}

/-- The whole projective space is quasi-projective (`ℙᴺ ∖ ∅`, with `∅ = V(1)`). -/
theorem isQuasiProjective_univ : IsQuasiProjective (Set.univ : Set (ℙ k (σ → k))) := by
  refine ⟨∅, {1}, ?_, ?_⟩
  · rintro p (hp | hp)
    · exact hp.elim
    · exact ⟨0, (Set.mem_singleton_iff.1 hp) ▸ MvPolynomial.isHomogeneous_one σ k⟩
  · ext x
    simp

/-- The standard open `Uᵢ = ℙᴺ ∖ V(xᵢ)` is quasi-projective (and not closed). -/
theorem isQuasiProjective_affineOpen (i : σ) : IsQuasiProjective (affineOpen k i) := by
  refine ⟨∅, {MvPolynomial.X i}, ?_, ?_⟩
  · rintro p (hp | hp)
    · exact hp.elim
    · exact ⟨1, (Set.mem_singleton_iff.1 hp) ▸ MvPolynomial.isHomogeneous_X k i⟩
  · ext x
    simp [affineOpen]

/-- The coordinate hyperplane `V(xᵢ) = V(xᵢ) ∖ V(1)` is quasi-projective (a projective variety). -/
theorem isQuasiProjective_hyperplane (i : σ) :
    IsQuasiProjective {x : ℙ k (σ → k) | x.rep i = 0} := by
  refine ⟨{MvPolynomial.X i}, {1}, ?_, ?_⟩
  · rintro p (hp | hp)
    · exact ⟨1, (Set.mem_singleton_iff.1 hp) ▸ MvPolynomial.isHomogeneous_X k i⟩
    · exact ⟨0, (Set.mem_singleton_iff.1 hp) ▸ MvPolynomial.isHomogeneous_one σ k⟩
  · ext x
    simp

/-- A homogeneous polynomial of degree `n` scales by `c ^ n`. -/
private theorem eval_smul_of_isHomogeneous {p : MvPolynomial σ k} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : k) (v : σ → k) :
    MvPolynomial.eval (c • v) p = c ^ n * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hp.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

omit [Field k] in
/-- `(1, z) ≠ 0`. -/
private theorem one_z_ne_zero [Field k] (z : k) : (![1, z] : Fin 2 → k) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 0)

/-- On the affine line `z ↦ [1 : z]` of `ℙ¹(ℂ)`, the common zero locus of a set of
homogeneous polynomials is everything or finite. -/
private theorem line_zeroLocus (U : Set (MvPolynomial (Fin 2) ℂ))
    (hU : ∀ p ∈ U, ∃ n, p.IsHomogeneous n) :
    {z : ℂ | ∀ p ∈ U, MvPolynomial.eval (mk ℂ ![1, z] (one_z_ne_zero z)).rep p = 0} =
        Set.univ ∨
      {z : ℂ | ∀ p ∈ U, MvPolynomial.eval (mk ℂ ![1, z] (one_z_ne_zero z)).rep p = 0}.Finite := by
  let q : MvPolynomial (Fin 2) ℂ → Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, .X]
  have hq : ∀ p z, (q p).eval z = MvPolynomial.eval ![1, z] p := fun p z ↦ by
    simp only [q, MvPolynomial.polynomial_eval_eval₂]
    have h1 : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ :=
      RingHom.ext fun a ↦ by simp
    have h2 : (fun s ↦ Polynomial.eval z (![1, Polynomial.X] s)) = ![1, z] := by
      funext s; fin_cases s <;> simp
    rw [h1, h2]; rfl
  have hrep : ∀ p ∈ U, ∀ z : ℂ, MvPolynomial.eval (mk ℂ ![1, z] (one_z_ne_zero z)).rep p = 0 ↔
      (q p).eval z = 0 := fun p hp z ↦ by
    obtain ⟨n, hn⟩ := hU p hp
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ _ (one_z_ne_zero z)
    rw [← ha, Units.smul_def, eval_smul_of_isHomogeneous hn, hq,
      mul_eq_zero, or_iff_right (pow_ne_zero n a.ne_zero)]
  by_cases h : ∀ p ∈ U, q p = 0
  · left
    exact Set.eq_univ_of_forall fun z p hp ↦ (hrep p hp z).2 (by rw [h p hp, Polynomial.eval_zero])
  · right
    push Not at h
    obtain ⟨p, hp, hp0⟩ := h
    exact (Polynomial.finite_setOfPred_isRoot hp0).subset fun z hz ↦ (hrep p hp z).1 (hz p hp)

/-- The Euclidean disc `{[z₀ : z₁] | |z₁| < |z₀|}` of `ℙ¹(ℂ)` is not quasi-projective: on the
affine line `[1 : z]` a quasi-projective set is cofinite or finite, and the disc `|z| < 1` is
neither. -/
theorem not_isQuasiProjective_disc :
    ¬ IsQuasiProjective {x : ℙ ℂ (Fin 2 → ℂ) | ‖x.rep 1‖ < ‖x.rep 0‖} := by
  rintro ⟨S, T, hST, hX⟩
  let P : ℂ → ℙ ℂ (Fin 2 → ℂ) := fun z ↦ mk ℂ ![1, z] (one_z_ne_zero z)
  have hdisc : ∀ z, ‖(P z).rep 1‖ < ‖(P z).rep 0‖ ↔ ‖z‖ < 1 := fun z ↦ by
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ _ (one_z_ne_zero z)
    simp only [P, ← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul, norm_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_one]
    exact mul_lt_iff_lt_one_right (norm_pos_iff.2 a.ne_zero)
  have hmem : ∀ z : ℂ, ‖z‖ < 1 ↔ (∀ p ∈ S, MvPolynomial.eval (P z).rep p = 0) ∧
      ¬ ∀ p ∈ T, MvPolynomial.eval (P z).rep p = 0 := fun z ↦ by
    rw [← hdisc]
    exact Set.ext_iff.1 hX (P z)
  have hin : {z : ℂ | ‖z‖ < 1}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 2 : ℂ))⁻¹)
      (fun m n h ↦ ?_) fun n ↦ ?_
    · simpa using h
    · simp only [Set.mem_ofPred_eq, norm_inv]
      refine inv_lt_one_of_one_lt₀ ?_
      have : ((n + 2 : ℂ)) = ((n + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hout : {z : ℂ | ¬ ‖z‖ < 1}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℂ)))
      (fun m n h ↦ ?_) fun n ↦ ?_
    · simpa using h
    · simp only [Set.mem_ofPred_eq, not_lt]
      have : ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rcases line_zeroLocus S fun p hp ↦ hST p (Or.inl hp) with hA | hA
  · rcases line_zeroLocus T fun p hp ↦ hST p (Or.inr hp) with hB | hB
    · exact ((hmem 0).1 (by simp)).2 (Set.eq_univ_iff_forall.1 hB 0)
    · refine hout (hB.subset fun z hz ↦ ?_)
      by_contra h
      exact hz ((hmem z).2 ⟨Set.eq_univ_iff_forall.1 hA z, h⟩)
  · exact hin (hA.subset fun z hz ↦ ((hmem z).1 hz).1)

end QuasiProjective

section Hyperplane

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every fibre of `O(1)` is a line. -/
theorem finrank_hyperplaneBundle (x : ℙ K V) : Module.finrank K (hyperplaneBundle K V x) = 1 := by
  rw [Subspace.dual_finrank_eq, x.finrank_submodule]

/-- The section `x ↦ ℓ|ₓ` of `O(1)` given by a linear form `ℓ` vanishes at `x` exactly when `x`
lies on the hyperplane `ker ℓ`. -/
theorem domRestrict_eq_zero_iff (ℓ : Module.Dual K V) (x : ℙ K V) :
    (ℓ.domRestrict x.submodule : hyperplaneBundle K V x) = 0 ↔
      x.submodule ≤ LinearMap.ker ℓ := by
  constructor
  · intro h v hv
    simpa using LinearMap.congr_fun h ⟨v, hv⟩
  · intro h
    refine LinearMap.ext fun v ↦ ?_
    simpa using h v.2

end Hyperplane

section HyperplaneBundle

attribute [local instance] euclideanTopology

variable {K : Type*} [NontriviallyNormedField K] {σ : Type*} [Fintype σ]

/-- The locus `{x | m(x) ≠ 0}` of a continuous linear form `m` is open in the Euclidean topology;
for `m = xᵢ` it is `Uᵢ`. -/
theorem isOpen_setOf_rep_ne_zero {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (m : V →L[K] K) : IsOpen {x : ℙ K V | m x.rep ≠ 0} := by
  change IsOpen (mk' K ⁻¹' {x : ℙ K V | m x.rep ≠ 0})
  have : mk' K ⁻¹' {x : ℙ K V | m x.rep ≠ 0} = {v : {v : V // v ≠ 0} | m v.1 ≠ 0} := by
    ext v
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v.1 v.2
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mk'_eq_mk, ← ha, Units.smul_def, map_smul,
      smul_eq_mul, ne_eq, mul_eq_zero, a.ne_zero, false_or]
  rw [this]
  exact isOpen_ne_fun (m.continuous.comp continuous_subtype_val) continuous_const

/-- The ratio `ℓ(x) / m(x)` of two continuous linear forms, which does not depend on the
representative, is continuous in the Euclidean topology where `m(x) ≠ 0`. -/
theorem continuousOn_rep_div_rep {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (ℓ m : V →L[K] K) :
    ContinuousOn (fun x : ℙ K V ↦ ℓ x.rep / m x.rep) {x | m x.rep ≠ 0} := by
  rw [continuousOn_open_iff (isOpen_setOf_rep_ne_zero m)]
  intro t ht
  have hg : ContinuousOn (fun v : {v : V // v ≠ 0} ↦ ℓ v.1 / m v.1) {v | m v.1 ≠ 0} :=
    ((ℓ.continuous.comp continuous_subtype_val).continuousOn).div
      ((m.continuous.comp continuous_subtype_val).continuousOn) fun _ hv ↦ hv
  have hset : mk' K ⁻¹' ({x : ℙ K V | m x.rep ≠ 0} ∩ (fun x ↦ ℓ x.rep / m x.rep) ⁻¹' t) =
      {v : {v : V // v ≠ 0} | m v.1 ≠ 0} ∩ (fun v ↦ ℓ v.1 / m v.1) ⁻¹' t := by
    ext v
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v.1 v.2
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, mk'_eq_mk, ← ha,
      Units.smul_def, map_smul, smul_eq_mul, ne_eq, mul_eq_zero, a.ne_zero, false_or,
      mul_div_mul_left _ _ a.ne_zero]
  change IsOpen (mk' K ⁻¹' ({x : ℙ K V | m x.rep ≠ 0} ∩ (fun x ↦ ℓ x.rep / m x.rep) ⁻¹' t))
  rw [hset]
  exact (continuousOn_open_iff (isOpen_ne_fun (m.continuous.comp continuous_subtype_val)
    continuous_const)).1 hg t ht

/-- The section `x ↦ ℓ|ₓ` of the line bundle `O(1)` over `(ℙ K (σ → K), euclideanTopology)` given
by a linear form `ℓ` is continuous, and it vanishes exactly on the hyperplane `ker ℓ`. -/
theorem continuous_domRestrict_and_eq_zero_iff (ℓ : Module.Dual K (σ → K)) :
    Continuous (fun x : ℙ K (σ → K) ↦
      (⟨x, ℓ.domRestrict x.submodule⟩ : TotalSpace K (hyperplaneBundle K (σ → K)))) ∧
      ∀ x : ℙ K (σ → K), ℓ.domRestrict x.submodule = 0 ↔ x.submodule ≤ LinearMap.ker ℓ := by
  refine ⟨continuous_iff_continuousAt.2 fun x₀ ↦ ?_, domRestrict_eq_zero_iff ℓ⟩
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hi : x₀.rep (Classical.choose (Function.ne_iff.1 x₀.rep_nonzero)) ≠ 0 :=
    Classical.choose_spec (Function.ne_iff.1 x₀.rep_nonzero)
  let ℓc : (σ → K) →L[K] K := ⟨ℓ, ℓ.continuous_on_pi⟩
  let m : (σ → K) →L[K] K := ContinuousLinearMap.proj (R := K) (φ := fun _ : σ ↦ K)
    (Classical.choose (Function.ne_iff.1 x₀.rep_nonzero))
  exact (continuousOn_rep_div_rep ℓc m).continuousAt ((isOpen_setOf_rep_ne_zero m).mem_nhds hi)

end HyperplaneBundle

section ComplexManifold

attribute [local instance] euclideanTopology

/-- The chart of `ℙᴺ(ℂ)` on `U₀` inverts Miličić's affine chart `c(z) = [1 : z]`. -/
theorem affineOpenChart_symm_zero (N : ℕ) (z : Fin N → ℂ) :
    (affineOpenChart N 0).symm z = affineChart ℂ N z := by
  change mk ℂ _ _ = mk ℂ _ _
  congr 1
  exact Fin.insertNth_zero' 1 z

/-- The section `x ↦ ℓ|ₓ` of `O(1)` given by a linear form `ℓ` is holomorphic on the complex
manifold `ℙᴺ(ℂ)` (it vanishes exactly on `ker ℓ`, by `domRestrict_eq_zero_iff`). -/
theorem contMDiff_domRestrict (N : ℕ) (ℓ : Module.Dual ℂ (Fin (N + 1) → ℂ)) :
    ContMDiff 𝓘(ℂ, Fin N → ℂ) (𝓘(ℂ, Fin N → ℂ).prod 𝓘(ℂ, ℂ)) ⊤ fun x : ℙ ℂ (Fin (N + 1) → ℂ) ↦
      TotalSpace.mk' ℂ x (ℓ.domRestrict x.submodule : hyperplaneBundle ℂ (Fin (N + 1) → ℂ) x) := by
  intro x₀
  rw [contMDiffAt_section]
  set k := Classical.choose (Function.ne_iff.1 x₀.rep_nonzero)
  have hk : x₀.rep k ≠ 0 := Classical.choose_spec (Function.ne_iff.1 x₀.rep_nonzero)
  have hd : ContDiff ℂ ⊤ fun z : Fin N → ℂ ↦ ℓ (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) := by
    refine (LinearMap.toContinuousLinearMap ℓ).contDiff.comp (contDiff_pi.2 fun a ↦ ?_)
    rcases Fin.eq_self_or_eq_succAbove k a with rfl | ⟨b, rfl⟩
    · simp only [Fin.insertNth_apply_same]
      exact contDiff_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact contDiff_apply ℂ ℂ b
  have hc : ContMDiffAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ⊤ (affineOpenChart N k) x₀ :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (show affineOpenChart N k ∈ atlas (Fin N → ℂ) (ℙ ℂ (Fin (N + 1) → ℂ)) from ⟨k, rfl⟩))
      ).contMDiffAt ((affineOpenChart N k).open_source.mem_nhds hk)
  refine (hd.contMDiff.contMDiffAt.comp x₀ hc).congr_of_eventuallyEq ?_
  filter_upwards [(affineOpenChart N k).open_source.mem_nhds hk] with x (hx : x.rep k ≠ 0)
  have hw : Fin.insertNth (α := fun _ ↦ ℂ) k 1 (fun j ↦ x.rep (k.succAbove j) / x.rep k) =
      (x.rep k)⁻¹ • x.rep := by
    refine Fin.insertNth_eq_iff.2 ⟨?_, funext fun j ↦ ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx]
    · simp only [Fin.removeNth, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  change ℓ x.rep / x.rep k = ℓ (Fin.insertNth (α := fun _ ↦ ℂ) k 1
    (fun j ↦ x.rep (k.succAbove j) / x.rep k))
  rw [hw, map_smul, smul_eq_mul, div_eq_inv_mul]

end ComplexManifold

section Cone

variable {k : Type*} [Field k]

/-- The affine chart lands in `U₀`: `[1 : z] ∈ U₀`. -/
theorem affineChart_mem_affineOpen (n : ℕ) (z : Fin n → k) :
    affineChart k n z ∈ affineOpen k 0 := by
  obtain ⟨a, ha, h⟩ := rep_eq_smul_of_eq_mk (x := affineChart k n z)
    (fun h ↦ by simpa using congrFun h 0) rfl
  simp [affineOpen, h, ha]

/-- `[0 : 1] ∉ U₀`. -/
theorem not_mem_affineOpen_zero_one :
    mk k ![0, 1] (fun h ↦ by simpa using congrFun h 1) ∉ affineOpen k 0 := by
  obtain ⟨a, -, h⟩ := rep_eq_smul_of_eq_mk (x := mk k ![(0 : k), 1] (fun h ↦ by
    simpa using congrFun h 1)) (fun h ↦ by simpa using congrFun h 1) rfl
  simp [affineOpen, h]

/-- `π ∘ φ = c ∘ pr₂`: `[t : t z] = [1 : z]`. -/
theorem mk'_puncturedConeChart (n : ℕ) (t : kˣ) (z : Fin n → k) :
    mk' k (puncturedConeChart k n (t, z)) = affineChart k n z := by
  rw [mk'_eq_mk]
  refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨(t : k), ?_⟩
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [puncturedConeChart]

variable {σ : Type*}

/-- `π ∘ α = pr₂`: the trivialisation lies over the identity of `Uᵢ`. -/
theorem mk'_puncturedConeTrivialization (i : σ) (t : kˣ) (x : {x : ℙ k (σ → k) // x.rep i ≠ 0}) :
    mk' k (puncturedConeTrivialization k i (t, x)) = x.1 := by
  rw [mk'_eq_mk]
  conv_rhs => rw [← mk_rep x.1]
  exact (mk_eq_mk_iff' k _ _ _ _).2 ⟨(t : k) * (x.1.rep i)⁻¹, mul_smul _ _ _⟩

/-- The `i`-th coordinate of `α(t, x)` is `t`. -/
theorem puncturedConeTrivialization_apply_self (i : σ) (t : kˣ)
    (x : {x : ℙ k (σ → k) // x.rep i ≠ 0}) :
    (puncturedConeTrivialization k i (t, x)).1 i = t := by
  simp [puncturedConeTrivialization, inv_mul_cancel₀ x.2]

/-- Miličić's formula `α(t, [1 : z]) = (t, t z) = φ(t, z)`. -/
theorem puncturedConeTrivialization_affineChart (n : ℕ) (t : kˣ) (z : Fin n → k) :
    puncturedConeTrivialization k 0 (t, ⟨affineChart k n z, affineChart_mem_affineOpen n z⟩) =
      puncturedConeChart k n (t, z) := by
  obtain ⟨a, ha, h⟩ := rep_eq_smul_of_eq_mk (x := affineChart k n z)
    (fun h ↦ by simpa using congrFun h 0) rfl
  apply Subtype.ext
  funext j
  simp only [puncturedConeTrivialization, puncturedConeChart, h]
  refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [ha]

end Cone

end Projectivization

namespace AlgebraicGeometry

open CategoryTheory Limits

/-- Affine space `𝔸ᴺ = Spec k[x₀, …, x_N]_(x₀)` is quasi-projective, through its open immersion
into `ℙᴺ_k` as the chart `x₀ ≠ 0`. -/
theorem isQuasiProjective_awayι (k : Type*) [Field k] (N : ℕ) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := k)
    IsQuasiProjective (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
      (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X k 0) one_pos ≫
        Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k _))) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  have hsurj : Function.Surjective (algebraMap k (𝒜 0)) := by
    rintro ⟨p, hp⟩
    refine ⟨MvPolynomial.coeff 0 p, Subtype.ext ?_⟩
    by_cases h0 : p = 0
    · subst h0
      simp
    · have := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := p)).1
        ((MvPolynomial.mem_homogeneousSubmodule 0 p).1 hp |>.totalDegree h0)
      exact this.symm
  have : IsScalarTower k (𝒜 0) (MvPolynomial (Fin (N + 1)) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := 𝒜 0) fun _ ↦ rfl
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (N + 1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (𝒜 0) _
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.FiniteType.of_surjective _ hsurj
  have : IsOpenImmersion
      (Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X k 0) one_pos) :=
    Proj.instIsOpenImmersionAwayι _ _ _ _
  have h1 : IsSeparated (Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X k 0)
      one_pos ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) :=
    inferInstance
  have h2 : LocallyOfFiniteType (Proj.awayι 𝒜 (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X k 0) one_pos ≫ Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) :=
    inferInstance
  have h3 : QuasiCompact (Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X k 0)
      one_pos ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
    have : QuasiCompact (Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X k 0)
        one_pos) := inferInstance
    have : QuasiCompact (Proj.toSpecZero 𝒜) := inferInstance
    have : QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := inferInstance
    infer_instance
  exact ⟨{ }, N, _, inferInstance, rfl⟩

/-- The infinite disjoint union `∐_ℕ Spec k` is not quasi-projective: it is not quasi-compact. -/
theorem not_isQuasiProjective_sigma (k : Type) [Field k] :
    ¬ IsQuasiProjective (Sigma.desc fun _ : ℕ ↦ 𝟙 (Spec (.of k))) := by
  rintro ⟨hv, -⟩
  have := QuasiCompact.compactSpace_of_compactSpace (Sigma.desc fun _ : ℕ ↦ 𝟙 (Spec (.of k)))
  have hc : CompactSpace (Σ _ : ℕ, Spec (.of k)) := (sigmaMk _).symm.compactSpace
  obtain ⟨s, t, hs, -, hst⟩ :=
    IsCompact.sigma_exists_finite_sigma_eq (X := fun _ : ℕ ↦ Spec (.of k)) _ isCompact_univ
  obtain ⟨n, hn⟩ := hs.exists_notMem
  obtain ⟨p⟩ : Nonempty (Spec (.of k)) := inferInstance
  have : (⟨n, p⟩ : Σ _ : ℕ, Spec (.of k)) ∈ s.sigma t := hst ▸ Set.mem_univ _
  exact hn this.1

end AlgebraicGeometry

section Symplectic

/-- The standard symplectic form `ω((a, b), (c, d)) = a d − b c` on `T*ℂ = ℂ × ℂ`. -/
noncomputable def stdSymplecticForm : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  .alternatizeUncurryFin ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℂ (ℂ × ℂ) ℂ 0 (ContinuousLinearMap.snd ℂ ℂ ℂ)))

theorem stdSymplecticForm_apply (u v : ℂ × ℂ) :
    stdSymplecticForm ![u, v] = u.1 * v.2 - u.2 * v.1 := by
  simp [stdSymplecticForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, Fin.removeNth]
  ring

/-- The cotangent bundle `T*ℂ = ℂ × ℂ` with `dq ∧ dp` is holomorphic symplectic. -/
theorem nonempty_holomorphicSymplecticForm_cotangent :
    Nonempty (HolomorphicSymplecticForm (ℂ × ℂ) (ℂ × ℂ)) := by
  refine ⟨{ form := fun _ ↦ stdSymplecticForm,
             nondegenerate := fun _ v h ↦ ?_,
             holomorphic_closed := fun x₀ ↦ ?_ }⟩
  · have h1 := h (0, 1)
    have h2 := h (1, 0)
    simp only [stdSymplecticForm_apply, mul_zero, mul_one, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  · have hD : ∀ y : ℂ × ℂ, fderiv ℂ (chartAt (ℂ × ℂ) ((chartAt (ℂ × ℂ) x₀).symm y) ∘
        (chartAt (ℂ × ℂ) x₀).symm) y = ContinuousLinearMap.id ℂ (ℂ × ℂ) := fun y ↦ fderiv_id
    dsimp only
    simp only [hD]
    exact ⟨differentiableOn_const _, fun y _ ↦ by
      rw [extDerivWithin, fderivWithin_const_apply,
        ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]⟩

/-- A complex curve (`M = ℂ`) carries no holomorphic symplectic form: alternating forms on a line
vanish. -/
theorem isEmpty_holomorphicSymplecticForm_line : IsEmpty (HolomorphicSymplecticForm ℂ ℂ) := by
  refine ⟨fun S ↦ one_ne_zero (S.nondegenerate 0 1 fun w ↦ ?_)⟩
  have hw : ![(1 : ℂ), w] = Function.update ![1, 1] 1 (w • (![1, 1] : Fin 2 → ℂ) 1) := by
    funext i; fin_cases i <;> simp
  rw [hw, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self,
    (S.form 0).map_eq_zero_of_eq ![1, 1] (i := 0) (j := 1) rfl (by decide), smul_zero]

/-- The coordinate 2-form `dzᵢ ∧ dzⱼ` on `ℂⁿ`. -/
noncomputable def dzWedge {n : ℕ} (i j : Fin n) : (Fin n → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  .alternatizeUncurryFin ((ContinuousLinearMap.proj i).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ 0 (ContinuousLinearMap.proj j)))

theorem dzWedge_apply {n : ℕ} (i j : Fin n) (v w : Fin n → ℂ) :
    dzWedge i j ![v, w] = v i * w j - w i * v j := by
  simp [dzWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.removeNth,
    Fin.sum_univ_two]
  ring

/-- The 2-form `ω = dz₀ ∧ dz₁ + exp(z₀) dz₂ ∧ dz₃` on `ℂ⁴`: holomorphic and nondegenerate, but
`dω = exp(z₀) dz₀ ∧ dz₂ ∧ dz₃ ≠ 0`. -/
noncomputable def expSymplecticForm (z : Fin 4 → ℂ) : (Fin 4 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  dzWedge 0 1 + Complex.exp (z 0) • dzWedge 2 3

theorem expSymplecticForm_apply (z v w : Fin 4 → ℂ) :
    expSymplecticForm z ![v, w] =
      v 0 * w 1 - w 0 * v 1 + Complex.exp (z 0) * (v 2 * w 3 - w 2 * v 3) := by
  simp [expSymplecticForm, dzWedge_apply]

/-- The closedness law rejects a form that passes every other law: `ω = dz₀ ∧ dz₁ + exp(z₀)
dz₂ ∧ dz₃` on `ℂ⁴` is nondegenerate at every point, but it is the form of no holomorphic
symplectic structure on `ℂ⁴`, since `dω ≠ 0`. -/
theorem nondegenerate_and_not_closed_expSymplecticForm :
    (∀ z v, (∀ w, expSymplecticForm z ![v, w] = 0) → v = 0) ∧
      ∀ S : HolomorphicSymplecticForm (Fin 4 → ℂ) (Fin 4 → ℂ), S.form ≠ expSymplecticForm := by
  refine ⟨fun z v h ↦ ?_, fun S hS ↦ ?_⟩
  · have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    have h2 := h (Pi.single 2 1)
    have h3 := h (Pi.single 3 1)
    simp [expSymplecticForm_apply, Complex.exp_ne_zero] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [*]
  have h := (S.holomorphic_closed 0).2 0 (Set.mem_univ _)
  have hD : ∀ y : Fin 4 → ℂ, fderiv ℂ (chartAt (Fin 4 → ℂ)
      ((chartAt (Fin 4 → ℂ) (0 : Fin 4 → ℂ)).symm y) ∘ (chartAt (Fin 4 → ℂ) (0 : Fin 4 → ℂ)).symm)
        y = ContinuousLinearMap.id ℂ (Fin 4 → ℂ) :=
    fun y ↦ fderiv_id
  simp only [hD, hS] at h
  have hω : (fun y ↦ ContinuousAlternatingMap.compContinuousLinearMap
      (expSymplecticForm ((chartAt (Fin 4 → ℂ) (0 : Fin 4 → ℂ)).symm y))
      (ContinuousLinearMap.id ℂ (Fin 4 → ℂ))) = expSymplecticForm :=
    funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ rfl
  rw [hω, chartAt_self_eq, OpenPartialHomeomorph.refl_target, extDerivWithin_univ] at h
  have hd : Differentiable ℂ expSymplecticForm :=
    (differentiable_const _).add
      ((Complex.differentiable_exp.comp (differentiable_apply 0)).smul_const _)
  have h1 := congrArg (fun f ↦ f ![Pi.single 0 1, Pi.single 2 1, Pi.single 3 1]) h
  simp only [extDeriv_apply (hd 0)] at h1
  have r1 : Fin.removeNth 1 ![(Pi.single 0 1 : Fin 4 → ℂ), Pi.single 2 1, Pi.single 3 1] =
      ![Pi.single 0 1, Pi.single 3 1] := by
    funext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![(Pi.single 0 1 : Fin 4 → ℂ), Pi.single 2 1, Pi.single 3 1] =
      ![Pi.single 0 1, Pi.single 2 1] := by
    funext i; fin_cases i <;> rfl
  have hexp : HasFDerivAt (fun x : Fin 4 → ℂ ↦ Complex.exp (x 0))
      (Complex.exp ((0 : Fin 4 → ℂ) 0) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 0) 0 :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt 0
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 0).hasFDerivAt
  simp [Fin.sum_univ_three, r1, r2, expSymplecticForm_apply, hexp.fderiv] at h1

end Symplectic
