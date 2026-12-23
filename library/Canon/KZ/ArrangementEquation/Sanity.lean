import Canon.KZ.ArrangementEquation
import Canon.KZ.ConnectionEquation
import Canon.KZ.ReducedSolutionOn.Sanity
import Canon.Lemmas.KZ.ArrangementEquation
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for the Knizhnik–Zamolodchikov equation of an arrangement of hyperplanes

* The data: each function `Lⱼ` cuts out an affine hyperplane, a constant function is refused;
  each `cⱼ` is homogeneous of degree `1`.
* The domain: a solution lives on an open subset of the complement `X` of the hyperplanes; the
  complement itself is such a set; solutions restrict to smaller open sets and glue on unions;
  only the values on the open set matter.
* The equation, degree by degree: the term of degree `0` of a solution has the differential
  zero, and the term of degree `d + 1` the differential `∑ⱼ (dLⱼ / Lⱼ) cⱼ I_d`, with `cⱼ` on the
  left; along a line with direction `v` this is `∑ⱼ (dLⱼ(v) / Lⱼ) cⱼ I_d`.
* The solutions: sums and scalar multiples of solutions, and a solution times a constant series
  on the right, are solutions; a constant series times a solution need not be one.
* Examples: for one hyperplane the function `L ^ c = exp (log L · c)` is a solution where `L`
  avoids the negative real axis, for instance `(z₀ - z₁) ^ A` on `ℂ²`; the constant function `1`
  is not a solution. For the two points `0` and `1` of `ℂ¹` and the two variables of the series
  in two noncommuting variables, the equation is the reduced Knizhnik–Zamolodchikov equation
  `dG/dz = (A / z + B / (z - 1)) G` of `KZ.IsReducedSolutionOn`.
* The equation is of connection type: in the coordinate `w` with `z = e ^ w`, where `dz / z` is
  the closed form `dw`, a solution for the point `0` of `ℂ¹` is a solution of the equation
  `dF = (c dw) F` of `GradedCompletion.IsConnectionSolution`.
-/

namespace KZ

namespace ArrangementSolutionOnSanity

open KZAssociator

section General

variable {n p : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
  {L : Fin p → (Fin n → ℂ) →ᵃ[ℂ] ℂ} {c : Fin p → GradedCompletion 𝒜} {U V : Set (Fin n → ℂ)}
  {I J : (Fin n → ℂ) → GradedCompletion 𝒜}

/-- **Each zero set is an affine hyperplane**: the function `Lⱼ` has a zero, and the kernel of
its linear part, the direction of the zero set, has dimension `n - 1`. -/
theorem exists_eq_zero_and_finrank_ker (h : IsArrangementSolutionOn 𝒜 L c U I) (j : Fin p) :
    (∃ z, L j z = 0) ∧ Module.finrank ℂ (LinearMap.ker (L j).linear) + 1 = n := by
  have hne := h.1 j
  obtain ⟨v, hv⟩ : ∃ v, (L j).linear v ≠ 0 := by
    by_contra hcon
    exact hne (LinearMap.ext fun v => not_not.1 fun hv => hcon ⟨v, hv⟩)
  constructor
  · refine ⟨(-(L j 0 / (L j).linear v)) • v, ?_⟩
    have hd := congrFun (AffineMap.decomp (L j)) ((-(L j 0 / (L j).linear v)) • v)
    rw [hd, Pi.add_apply, map_smul, smul_eq_mul]
    field_simp
    ring
  · have hr : LinearMap.range (L j).linear = ⊤ := by
      refine LinearMap.range_eq_top.2 fun t => ⟨(t / (L j).linear v) • v, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    have hk := LinearMap.finrank_range_add_finrank_ker (L j).linear
    rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hk
    omega

/-- The open set of a solution lies in the complement `X` of the hyperplanes. -/
theorem subset_complement (h : IsArrangementSolutionOn 𝒜 L c U I) :
    U ⊆ {z | ∀ j, L j z ≠ 0} :=
  fun z hz => h.2.2.2.1 z hz

/-- **The source's domain.** The complement `X` of the hyperplanes is an open set on which the
equation is considered: the function zero is a solution on all of `X`. -/
theorem isArrangementSolutionOn_zero_complement (hL : ∀ j, (L j).linear ≠ 0)
    (hc : ∀ j, ∀ d ≠ 1, GradedCompletion.component 𝒜 d (c j) = 0) :
    IsArrangementSolutionOn 𝒜 L c {z | ∀ j, L j z ≠ 0} fun _ => 0 := by
  refine ⟨hL, hc, ?_, fun z hz => hz, fun z _ d φ => ?_⟩
  · have h1 : {z : Fin n → ℂ | ∀ j, L j z ≠ 0} = ⋂ j, (fun z => L j z) ⁻¹' {0}ᶜ := by
      ext z
      simp
    rw [h1]
    exact isOpen_iInter_of_finite fun j => isOpen_compl_singleton.preimage
      (continuous_iff_continuousAt.2 fun z => (hasFDerivAt_affineMap (L j) z).continuousAt)
  · simp only [mul_zero, map_zero, zero_div]
    exact (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) z).congr_fderiv
      (Finset.sum_eq_zero fun j _ =>
        zero_smul ℂ (LinearMap.toContinuousLinearMap (L j).linear)).symm

/-- A solution on `U` is a solution on every open subset of `U`. -/
theorem mono (h : IsArrangementSolutionOn 𝒜 L c U I) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsArrangementSolutionOn 𝒜 L c V I :=
  ⟨h.1, h.2.1, hV, fun z hz => h.2.2.2.1 z (hVU hz), fun z hz => h.2.2.2.2 z (hVU hz)⟩

/-- Solutions glue: a function that is a solution on each set of a family is a solution on the
union of the family. -/
theorem iUnion {ι : Type*} [Nonempty ι] {W : ι → Set (Fin n → ℂ)}
    (h : ∀ i, IsArrangementSolutionOn 𝒜 L c (W i) I) :
    IsArrangementSolutionOn 𝒜 L c (⋃ i, W i) I := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(h i₀).1, (h i₀).2.1, isOpen_iUnion fun i => (h i).2.2.1, fun z hz => ?_,
    fun z hz => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    exact (h i).2.2.2.1 z hi
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    exact (h i).2.2.2.2 z hi

/-- **Only the values on the open set matter**: a function that agrees on `U` with a solution
on `U` is a solution on `U`. -/
theorem congr (h : IsArrangementSolutionOn 𝒜 L c U I) (hJ : ∀ z ∈ U, J z = I z) :
    IsArrangementSolutionOn 𝒜 L c U J := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun z hz d φ => ?_⟩
  have he : (fun y => φ (GradedCompletion.component 𝒜 d (J y))) =ᶠ[nhds z]
      fun y => φ (GradedCompletion.component 𝒜 d (I y)) := by
    filter_upwards [h.2.2.1.mem_nhds hz] with y hy
    rw [hJ y hy]
  rw [hJ z hz]
  exact (h.2.2.2.2 z hz d φ).congr_of_eventuallyEq he

/-- The term of degree `0` of a solution has the differential zero. -/
theorem hasFDerivAt_component_zero (h : IsArrangementSolutionOn 𝒜 L c U I) {z : Fin n → ℂ}
    (hz : z ∈ U) (φ : Module.Dual ℂ A) :
    HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 0 (I y)))
      (0 : (Fin n → ℂ) →L[ℂ] ℂ) z := by
  have h1 := h.2.2.2.2 z hz 0 φ
  have e : ∀ j, GradedCompletion.component 𝒜 0 (c j * I z) = 0 := fun j => by
    rw [eq_ofHomogeneous_one (h.2.1 j), component_zero_ofHomogeneous_one_mul]
  simp only [e, map_zero, zero_div] at h1
  exact h1.congr_fderiv (Finset.sum_eq_zero fun j _ =>
    zero_smul ℂ (LinearMap.toContinuousLinearMap (L j).linear))

/-- **The equation, degree by degree.** The term `I_{d+1}` of degree `d + 1` of a solution has
the differential `∑ⱼ (dLⱼ / Lⱼ) cⱼ I_d`, where the element `cⱼ`, which is its term of degree
`1`, multiplies the term of degree `d` of the solution on the left in the algebra `A`. -/
theorem hasFDerivAt_component_succ (h : IsArrangementSolutionOn 𝒜 L c U I) {z : Fin n → ℂ}
    (hz : z ∈ U) (d : ℕ) (φ : Module.Dual ℂ A) :
    HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 (d + 1) (I y)))
      (∑ j, (φ (GradedCompletion.component 𝒜 1 (c j) * GradedCompletion.component 𝒜 d (I z)) /
        L j z) • LinearMap.toContinuousLinearMap (L j).linear) z := by
  have h1 := h.2.2.2.2 z hz (d + 1) φ
  have e : ∀ j, GradedCompletion.component 𝒜 (d + 1) (c j * I z) =
      GradedCompletion.component 𝒜 1 (c j) * GradedCompletion.component 𝒜 d (I z) := fun j => by
    conv_lhs => rw [eq_ofHomogeneous_one (h.2.1 j)]
    rw [component_ofHomogeneous_one_mul]
  simp only [e] at h1
  exact h1

/-- **The form `d log Lⱼ = dLⱼ / Lⱼ`.** Along the line through `z` with direction `v` the term
of degree `d + 1` of a solution has the derivative `∑ⱼ (dLⱼ(v) / Lⱼ(z)) cⱼ I_d(z)`, where
`dLⱼ(v)` is the value at `v` of the linear part of `Lⱼ`. -/
theorem hasDerivAt_component_succ_line (h : IsArrangementSolutionOn 𝒜 L c U I)
    {z : Fin n → ℂ} (hz : z ∈ U) (v : Fin n → ℂ) (d : ℕ) (φ : Module.Dual ℂ A) :
    HasDerivAt (fun t : ℂ => φ (GradedCompletion.component 𝒜 (d + 1) (I (z + t • v))))
      (∑ j, (L j).linear v / L j z *
        φ (GradedCompletion.component 𝒜 1 (c j) * GradedCompletion.component 𝒜 d (I z))) 0 := by
  have h1 := hasFDerivAt_component_succ h hz d φ
  have hl : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
  have hz0 : z = z + (0 : ℂ) • v := by rw [zero_smul, add_zero]
  rw [hz0] at h1
  have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℂ) h1 hl
  rw [← hz0] at h2
  refine h2.congr_deriv ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  ring

/-- The sum of two solutions is a solution. -/
theorem add (h : IsArrangementSolutionOn 𝒜 L c U I) (h' : IsArrangementSolutionOn 𝒜 L c U J) :
    IsArrangementSolutionOn 𝒜 L c U fun z => I z + J z := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun z hz d φ => ?_⟩
  have h1 := (h.2.2.2.2 z hz d φ).fun_add (h'.2.2.2.2 z hz d φ)
  simp only [← Finset.sum_add_distrib, ← add_smul, ← add_div, ← map_add, ← mul_add] at h1
  exact h1

/-- A scalar multiple of a solution is a solution. -/
theorem smul (h : IsArrangementSolutionOn 𝒜 L c U I) (a : ℂ) :
    IsArrangementSolutionOn 𝒜 L c U fun z => a • I z := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun z hz d φ => ?_⟩
  have h1 := (h.2.2.2.2 z hz d φ).fun_const_smul a
  simp only [mul_smul_comm, map_smul]
  refine h1.congr_fderiv ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_eq_mul, mul_div_assoc]

/-- **The unknown is multiplied on the left**, so that a solution times a constant series on
the right is a solution. -/
theorem mul_const (h : IsArrangementSolutionOn 𝒜 L c U I) (C : GradedCompletion 𝒜) :
    IsArrangementSolutionOn 𝒜 L c U fun z => I z * C := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun z hz d φ => ?_⟩
  have h1 : ∀ (d : ℕ) (φ : Module.Dual ℂ A),
      HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 d (I y)))
        (∑ j, φ (GradedCompletion.component 𝒜 d (c j * I z)) •
          (L j z)⁻¹ • LinearMap.toContinuousLinearMap (L j).linear) z := fun d φ => by
    have h2 := h.2.2.2.2 z hz d φ
    simp only [div_eq_mul_inv, mul_smul] at h2
    exact h2
  have h3 := hasFDerivAt_component_mul_const h1 C d φ
  simp only [div_eq_mul_inv, mul_smul, ← mul_assoc]
  exact h3

/-- **One hyperplane.** For a single affine-linear function `L`, not constant, and an element
`a` homogeneous of degree `1`, the function `L ^ a = exp (log L · a)` is a solution of the
equation `dI = (a dL / L) I` on the open set where `L` takes its values off the negative real
axis and zero, on which the principal branch of the logarithm of `L` is holomorphic. -/
theorem isArrangementSolutionOn_exp_log {L₀ : (Fin n → ℂ) →ᵃ[ℂ] ℂ} (hL : L₀.linear ≠ 0)
    {a : GradedCompletion 𝒜} (ha : ∀ d ≠ 1, GradedCompletion.component 𝒜 d a = 0) :
    IsArrangementSolutionOn 𝒜 (fun _ : Fin 1 => L₀) (fun _ => a)
      {z | L₀ z ∈ Complex.slitPlane} fun z => GradedCompletion.exp (Complex.log (L₀ z) • a) := by
  refine ⟨fun _ => hL, fun _ => ha, ?_, fun z hz _ => Complex.slitPlane_ne_zero hz,
    fun z hz d φ => ?_⟩
  · exact Complex.isOpen_slitPlane.preimage
      (continuous_iff_continuousAt.2 fun z => (hasFDerivAt_affineMap L₀ z).continuousAt)
  · have h1 := hasFDerivAt_component_exp_log L₀
      ⟨GradedCompletion.component 𝒜 1 a, GradedCompletion.component_mem 1 a⟩ hz d φ
    rw [← eq_ofHomogeneous_one ha] at h1
    rw [Fin.sum_univ_one]
    exact h1

/-- **A solution that is not zero exists** for every hyperplane: one whose term of degree `0`
is `1` and whose term of degree `1` is `log L · a`. -/
theorem exists_isArrangementSolutionOn {L₀ : (Fin n → ℂ) →ᵃ[ℂ] ℂ} (hL : L₀.linear ≠ 0)
    {a : GradedCompletion 𝒜} (ha : ∀ d ≠ 1, GradedCompletion.component 𝒜 d a = 0) :
    ∃ I : (Fin n → ℂ) → GradedCompletion 𝒜,
      IsArrangementSolutionOn 𝒜 (fun _ : Fin 1 => L₀) (fun _ => a)
        {z | L₀ z ∈ Complex.slitPlane} I ∧
      ∀ z, GradedCompletion.component 𝒜 0 (I z) = 1 ∧
        GradedCompletion.component 𝒜 1 (I z) =
          Complex.log (L₀ z) • GradedCompletion.component 𝒜 1 a :=
  ⟨_, isArrangementSolutionOn_exp_log hL ha, fun _ =>
    ⟨component_zero_exp_smul ha _, component_one_exp_smul ha _⟩⟩

/-- The constant function `1` is not a solution of the equation of one hyperplane with an
element `a` that is not zero: the differential of the term of degree `1` would be
`a dL / L`, not zero. -/
theorem not_isArrangementSolutionOn_one {L₀ : (Fin n → ℂ) →ᵃ[ℂ] ℂ} {a : GradedCompletion 𝒜}
    (ha : a ≠ 0) {z : Fin n → ℂ} (hz : z ∈ U) :
    ¬ IsArrangementSolutionOn 𝒜 (fun _ : Fin 1 => L₀) (fun _ => a) U fun _ => 1 := by
  intro h
  apply ha
  obtain ⟨v, hv⟩ : ∃ v, L₀.linear v ≠ 0 := by
    by_contra hcon
    exact h.1 0 (LinearMap.ext fun v => not_not.1 fun hv => hcon ⟨v, hv⟩)
  have h1 : GradedCompletion.component 𝒜 1 a = 0 := by
    refine eq_of_forall_dual_eq fun φ => ?_
    have h2 := (hasFDerivAt_component_succ h hz 0 φ).unique (hasFDerivAt_const _ z)
    rw [Fin.sum_univ_one, GradedCompletion.component_zero_one, mul_one] at h2
    have h3 := congrArg (fun T : (Fin n → ℂ) →L[ℂ] ℂ => T v) h2
    simp only [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
      smul_eq_mul, zero_apply] at h3
    rw [map_zero]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rcases div_eq_zero_iff.1 h4 with h5 | h5
      · exact h5
      · exact absurd h5 (h.2.2.2.1 z hz 0)
    · exact absurd h4 hv
  refine GradedCompletion.ext fun d => ?_
  rw [map_zero]
  by_cases hd : d = 1
  · rw [hd, h1]
  · exact h.2.1 0 d hd

/-- With no hyperplane the equation is `dI = 0`: every constant function is a solution on
every open set. -/
theorem isArrangementSolutionOn_const_of_fin_zero {L : Fin 0 → (Fin n → ℂ) →ᵃ[ℂ] ℂ}
    {c : Fin 0 → GradedCompletion 𝒜} (hU : IsOpen U) (a : GradedCompletion 𝒜) :
    IsArrangementSolutionOn 𝒜 L c U fun _ => a :=
  ⟨fun j => j.elim0, fun j => j.elim0, hU, fun _ _ j => j.elim0, fun z _ d φ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact hasFDerivAt_const _ z⟩

end General

section Free

/-- The function zero is not a solution for the constant function `1` in the place of `L`: its
zero set is empty, not a hyperplane. -/
theorem not_isArrangementSolutionOn_const :
    ¬ IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => AffineMap.const ℂ (Fin 1 → ℂ) (1 : ℂ)) (fun _ => gen 0) Set.univ
      fun _ => 0 :=
  fun h => h.1 0 (AffineMap.const_linear ℂ (Fin 1 → ℂ) (1 : ℂ))

/-- The function zero is not a solution on all of `ℂ¹` of the equation of the coordinate
function: the open set has to avoid the hyperplane, here the point `0`. -/
theorem not_isArrangementSolutionOn_univ :
    ¬ IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap) (fun _ => gen 0)
      Set.univ fun _ => 0 :=
  fun h => h.2.2.2.1 0 (Set.mem_univ _) 0 rfl

/-- The function zero is not a solution on a one-point set, which is not open. -/
theorem not_isArrangementSolutionOn_singleton :
    ¬ IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap) (fun _ => gen 0)
      {fun _ => 1} fun _ => 0 := by
  intro h
  have := Module.punctured_nhds_neBot ℂ (Fin 1 → ℂ) (fun _ => (1 : ℂ))
  exact not_isOpen_singleton _ h.2.2.1

/-- The function zero is not a solution when the series `1`, which is homogeneous of degree
`0` and not `1`, is taken for the element `c`. -/
theorem not_isArrangementSolutionOn_of_degree_zero :
    ¬ IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap) (fun _ => 1)
      {z | z 0 ≠ 0} fun _ => 0 := by
  intro h
  have h1 := h.2.1 0 0 (by norm_num)
  rw [GradedCompletion.component_zero_one] at h1
  exact one_ne_zero h1

/-- **The function `z ^ A`.** For the coordinate of `ℂ¹` and the variable `A` of the series in
two noncommuting variables, the function `z ^ A = exp (log z · A)` is a solution of the equation
`dI = (A dz / z) I` on the plane cut along the negative real axis. -/
theorem isArrangementSolutionOn_exp_log_coordinate :
    IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap) (fun _ => gen 0)
      {z | z 0 ∈ Complex.slitPlane} fun z => GradedCompletion.exp (Complex.log (z 0) • gen 0) :=
  isArrangementSolutionOn_exp_log
    (L₀ := (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap)
    (fun h => one_ne_zero (α := ℂ) (congrArg (fun f => f fun _ => (1 : ℂ)) h))
    fun d hd => by rw [gen, GradedCompletion.component_ofHomogeneous, if_neg hd]

/-- **The functions `Lⱼ` need not be homogeneous.** For the point `1` of `ℂ¹`, cut out by the
function `z - 1`, and the variable `B`, the function `(z - 1) ^ B` is a solution of the equation
`dI = (B dz / (z - 1)) I` where `z - 1` is off the negative real axis. -/
theorem isArrangementSolutionOn_exp_log_shifted :
    IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap -
        AffineMap.const ℂ (Fin 1 → ℂ) 1)
      (fun _ => gen 1) {z | z 0 - 1 ∈ Complex.slitPlane}
      fun z => GradedCompletion.exp (Complex.log (z 0 - 1) • gen 1) :=
  isArrangementSolutionOn_exp_log
    (L₀ := (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap -
      AffineMap.const ℂ (Fin 1 → ℂ) 1)
    (fun h => one_ne_zero (α := ℂ) (by
      have h1 := congrArg (fun f => f fun _ => (1 : ℂ)) h
      simp at h1))
    fun d hd => by rw [gen, GradedCompletion.component_ofHomogeneous, if_neg hd]

/-- **A hyperplane of `ℂ²`.** For the diagonal `z₀ = z₁` of `ℂ²`, cut out by the function
`z₀ - z₁`, the function `(z₀ - z₁) ^ A` is a solution of the equation
`dI = (A (dz₀ - dz₁) / (z₀ - z₁)) I` where `z₀ - z₁` is off the negative real axis. -/
theorem isArrangementSolutionOn_exp_log_diagonal :
    IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun _ : Fin 1 => (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).toAffineMap -
        (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).toAffineMap)
      (fun _ => gen 0) {z | z 0 - z 1 ∈ Complex.slitPlane}
      fun z => GradedCompletion.exp (Complex.log (z 0 - z 1) • gen 0) :=
  isArrangementSolutionOn_exp_log
    (L₀ := (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).toAffineMap -
      (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).toAffineMap)
    (fun h => one_ne_zero (α := ℂ) (by
      have h1 := congrArg (fun f => f ![(1 : ℂ), 0]) h
      simp at h1))
    fun d hd => by rw [gen, GradedCompletion.component_ofHomogeneous, if_neg hd]

/-- **The reduced Knizhnik–Zamolodchikov equation is the case of two points of the line.** For
the two points `0` and `1` of `ℂ¹`, cut out by the coordinate `z` and by `z - 1`, and the two
variables `A` and `B` of the series in two noncommuting variables, the solutions of the equation
`dI = (A dz / z + B dz / (z - 1)) I` are the solutions of the reduced equation
`dG/dz = (A / z + B / (z - 1)) G` of `KZ.IsReducedSolutionOn`, read as functions on `ℂ¹`: the
differential after every linear functional is the derivative of every word coefficient. -/
theorem isReducedSolutionOn_iff {W : Set ℂ}
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} :
    IsReducedSolutionOn W G ↔
      IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
        ![(LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap,
          (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap - AffineMap.const ℂ (Fin 1 → ℂ) 1]
        gen ((fun z : Fin 1 → ℂ => z 0) ⁻¹' W) fun z => G (z 0) := by
  have hT : ∀ y : Fin 1 → ℂ, LinearMap.toContinuousLinearMap
      (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ) y = y 0 := fun y => rfl
  have key : ∀ (z : Fin 1 → ℂ) (d : ℕ) (φ : Module.Dual ℂ (FreeAlgebra ℂ (Fin 2))),
      (∑ j : Fin 2, (φ (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
          (gen j * G (z 0))) /
        (![(LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap,
          (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap -
            AffineMap.const ℂ (Fin 1 → ℂ) 1] j) z) •
        LinearMap.toContinuousLinearMap
          (![(LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap,
            (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap -
              AffineMap.const ℂ (Fin 1 → ℂ) 1] j).linear) =
      φ (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
          (((z 0)⁻¹ • gen 0 + (z 0 - 1)⁻¹ • gen 1) * G (z 0))) •
        LinearMap.toContinuousLinearMap (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ) := by
    intro z d φ
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_mul, smul_mul_assoc, map_add,
      map_smul, smul_eq_mul]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.toAffineMap_linear, AffineMap.sub_linear, AffineMap.const_linear, sub_zero,
      LinearMap.coe_toAffineMap, LinearMap.proj_apply, AffineMap.coe_sub, Pi.sub_apply,
      AffineMap.coe_const, Function.const_apply, smul_eq_mul]
    ring
  constructor
  · rintro ⟨hW, h0, h1, hG⟩
    refine ⟨fun j => ?_, fun j d hd => ?_, hW.preimage (continuous_apply 0), fun z hz j => ?_,
      fun z hz d φ => ?_⟩
    · have hv : ∀ f : (Fin 1 → ℂ) →ₗ[ℂ] ℂ, f (fun _ => 1) = 1 → f ≠ 0 := fun f hf hf0 => by
        rw [hf0, LinearMap.zero_apply] at hf
        exact zero_ne_one hf
      fin_cases j
      · exact hv _ rfl
      · refine hv _ ?_
        simp
    · rw [gen, GradedCompletion.component_ofHomogeneous, if_neg hd]
    · fin_cases j
      · exact fun hz0 => h0 (hz0 ▸ hz)
      · intro hz1
        have hz1' : z 0 - 1 = 0 := hz1
        exact h1 (sub_eq_zero.1 hz1' ▸ hz)
    · rw [key]
      exact (hasFDerivAt_iff_hasDerivAt_wordCoeff hT).2 (hG (z 0) hz) d φ
  · rintro ⟨-, -, hW, hne, hG⟩
    refine ⟨hW.preimage (continuous_pi fun _ => continuous_id), fun h0 => ?_, fun h1 => ?_,
      fun t ht w => ?_⟩
    · exact hne (fun _ => 0) h0 0 rfl
    · refine hne (fun _ => 1) h1 1 ?_
      simp
    · have ht' : (fun _ : Fin 1 => t) ∈ (fun z : Fin 1 → ℂ => z 0) ⁻¹' W := ht
      exact (hasFDerivAt_iff_hasDerivAt_wordCoeff hT (z := fun _ => t)).1
        (fun d φ => (hG _ ht' d φ).congr_fderiv (key (fun _ => t) d φ)) w

/-- **A solution for two hyperplanes exists**: for the two points `0` and `1` of `ℂ¹` and the
two variables `A` and `B`, the equation has on the domain `|z| < 1`, `|z - 1| < 1` a solution
with constant term `1`. -/
theorem exists_isArrangementSolutionOn_two_points :
    ∃ G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
      IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
        ![(LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap,
          (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap - AffineMap.const ℂ (Fin 1 → ℂ) 1]
        gen ((fun z : Fin 1 → ℂ => z 0) ⁻¹' lens) (fun z => G (z 0)) ∧
      ∀ t ∈ lens, wordCoeff 1 (G t) = 1 := by
  obtain ⟨G, hG, h1⟩ := ReducedSolutionOnSanity.exists_isReducedSolutionOn_lens
  exact ⟨G, isReducedSolutionOn_iff.1 hG, h1⟩

/-- **The product is `ω · I`, in this order**: a constant series times a solution, on the left,
need not be a solution. -/
theorem not_forall_const_mul :
    ¬ ∀ (I : (Fin 1 → ℂ) → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))
      (C : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))),
      IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
        ![(LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap,
          (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap - AffineMap.const ℂ (Fin 1 → ℂ) 1]
        gen ((fun z : Fin 1 → ℂ => z 0) ⁻¹' lens) I →
      IsArrangementSolutionOn (FreeAlgebra.gradedPart ℂ (Fin 2))
        ![(LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap,
          (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap - AffineMap.const ℂ (Fin 1 → ℂ) 1]
        gen ((fun z : Fin 1 → ℂ => z 0) ⁻¹' lens) fun z => C * I z := by
  intro H
  refine ReducedSolutionOnSanity.not_forall_const_mul fun G C hG => ?_
  rw [isReducedSolutionOn_iff] at hG ⊢
  exact H _ C hG

end Free

section Connection

open scoped Manifold ContDiff

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]

/-- **The equation is of connection type.** In the coordinate `w` with `z = e ^ w` the form
`dz / z` is the closed form `dw`. So for the point `0` of `ℂ¹` and an element `c` of degree `1`,
a solution `I` of the equation `dI = (c dz / z) I` on the complement of the point gives the
solution `w ↦ I (e ^ w)`, on the whole plane, of the equation of connection type
`dF = (c dw) F` of `GradedCompletion.IsConnectionSolution`. -/
theorem isConnectionSolution_comp_exp (c : 𝒜 1) {I : (Fin 1 → ℂ) → GradedCompletion 𝒜}
    (h : IsArrangementSolutionOn 𝒜
      (fun _ : Fin 1 => (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ).toAffineMap)
      (fun _ => GradedCompletion.ofHomogeneous 𝒜 1 c) {z | z 0 ≠ 0} I) :
    ∃ hθ : GradedCompletion.IsClosedOneForm 𝓘(ℝ, ℂ)
        fun _ : ℂ => (ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ),
      GradedCompletion.IsConnectionSolution 𝓘(ℝ, ℂ) 𝒜 (fun _ : Fin 1 => ⟨_, hθ⟩) (fun _ => c)
        fun w : ℂ => I fun _ => Complex.exp w := by
  refine ⟨fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x, id, contMDiff_id.contMDiffOn,
    fun y _ => mfderiv_id⟩, fun φ d => ?_⟩
  have key : ∀ w : ℂ, HasFDerivAt
      (fun w : ℂ => φ (GradedCompletion.component 𝒜 d (I fun _ => Complex.exp w)))
      (φ (GradedCompletion.component 𝒜 d (GradedCompletion.ofHomogeneous 𝒜 1 c *
        I fun _ => Complex.exp w)) • (ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)) w := by
    intro w
    have hz : (fun _ : Fin 1 => Complex.exp w) ∈ {z : Fin 1 → ℂ | z 0 ≠ 0} :=
      Complex.exp_ne_zero w
    have h1 := h.2.2.2.2 _ hz d φ
    have h2 : HasDerivAt (fun w : ℂ => (fun _ : Fin 1 => Complex.exp w))
        (fun _ : Fin 1 => Complex.exp w) w :=
      hasDerivAt_pi.2 fun _ => Complex.hasDerivAt_exp w
    have h3 : HasDerivAt
        (fun w : ℂ => φ (GradedCompletion.component 𝒜 d (I fun _ => Complex.exp w)))
        (φ (GradedCompletion.component 𝒜 d (GradedCompletion.ofHomogeneous 𝒜 1 c *
          I fun _ => Complex.exp w))) w := by
      refine (h1.comp_hasDerivAt w h2).congr_deriv ?_
      simp [Complex.exp_ne_zero]
    refine (h3.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [mul_comm]
  refine ⟨fun w => (key w).differentiableAt.mdifferentiableAt, fun w => ?_⟩
  rw [(hasMFDerivAt_iff_hasFDerivAt.2 (key w)).mfderiv, Fin.sum_univ_one]
  rfl

end Connection

end ArrangementSolutionOnSanity

end KZ
