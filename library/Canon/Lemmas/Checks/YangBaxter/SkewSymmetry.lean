/-
Nondegenerate solutions of the classical Yang–Baxter equation with spectral parameter.
-/
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lemmas.Lie.BlockForm
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor

/-!
# Nondegenerate solutions of the classical Yang–Baxter equation

Abedin writes the equation in the two arguments `x`, `y` and their sum, for a meromorphic map on a
connected open set, and calls a solution nondegenerate when one of its values is.

## Main results

* `Checks.SpectralYangBaxter.isDifferenceYangBaxterSolution_iff`: the equation in two arguments.
* `Checks.SpectralYangBaxter.isNondegenerateOn_iff_det`: nondegeneracy by the determinant of the
  coordinates.
* `Checks.SpectralYangBaxter.isNondegenerateOn_iff`: on a connected open set one nondegenerate value
  makes all values nondegenerate, except those at a discrete set of points.
* `Checks.SpectralYangBaxter.isNondegenerateOn_comm_iff`: either leg may be contracted.
* `Checks.SpectralYangBaxter.eq_neg_comm`: nondegenerate solutions are skew-symmetric,
  `r z = -τ (r (-z))`.
* `Checks.SpectralYangBaxter.exists_residue`: near the origin they look like Yang's solution, a
  multiple of the Casimir tensor over `z`.
-/

noncomputable section

open TensorProduct Module Filter Topology Set LieAlgebra

namespace Checks.SpectralYangBaxter

section Equation

open UniversalEnvelopingAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The equation of the page: for `x`, `y` and `x + y` in the set,
`[r₁₂ x, r₁₃ (x + y)] + [r₁₂ x, r₂₃ y] + [r₁₃ (x + y), r₂₃ y] = 0` where all three are regular. -/
theorem isDifferenceYangBaxterSolution_iff (r : ℂ → g ⊗[ℂ] g) (U : Set ℂ) :
    IsDifferenceYangBaxterSolution r U ↔ IsMeromorphicMapOn r U ∧ ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U →
      IsRegularAt r x → IsRegularAt r y → IsRegularAt r (x + y) →
      ⁅legPair ℂ g 3 0 1 (r x), legPair ℂ g 3 0 2 (r (x + y))⁆ +
        ⁅legPair ℂ g 3 0 1 (r x), legPair ℂ g 3 1 2 (r y)⁆ +
        ⁅legPair ℂ g 3 0 2 (r (x + y)), legPair ℂ g 3 1 2 (r y)⁆ = 0 := by
  simp only [Ring.lie_def]
  refine and_congr_right fun _ => ⟨fun h x hx y hy hxy h₁ h₂ h₁₂ => ?_,
    fun h u₁ u₂ u₃ h12 h13 h23 r12 r13 r23 => ?_⟩
  · simpa using h (x + y) y 0 (by simpa using hx) (by simpa using hxy) (by simpa using hy)
      (by simpa using h₁) (by simpa using h₁₂) (by simpa using h₂)
  · have e : u₁ - u₂ + (u₂ - u₃) = u₁ - u₃ := by ring
    have := h _ h12 _ h23 (e ▸ h13) r12 r23 (e ▸ r13)
    rwa [e] at this

end Equation

section Nondegenerate

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

variable (g) in
/-- The coordinates of a tensor form a matrix, which is invertible when the tensor is nondegenerate
and is transposed when the two legs are exchanged. -/
theorem exists_matrix :
    ∃ L : Fin (finrank ℂ g) → Fin (finrank ℂ g) → Dual ℂ (g ⊗[ℂ] g), ∀ t : g ⊗[ℂ] g,
      ((Matrix.of fun i j => L i j t).det ≠ 0 ↔ Function.Bijective
        (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g t))) ∧
      ∀ i j, L i j (TensorProduct.comm ℂ g g t) = L j i t := by
  set b := Module.finBasis ℂ g
  let L (i j) : Dual ℂ (g ⊗[ℂ] g) := LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (b.coord j) (b.coord i)
  refine ⟨L, fun t => ⟨?_, fun i j => ?_⟩⟩
  · have h : (Matrix.of fun i j => L i j t) = LinearMap.toMatrix b.dualBasis b
        (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g t)) := by
      ext i j
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [L, LinearMap.toMatrix_apply]
      | add x y hx hy => simp_all
    rw [h]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (LinearEquiv.ofIsUnitDet (isUnit_iff_ne_zero.2 h)).bijective
    · exact (LinearEquiv.isUnit_det (LinearEquiv.ofBijective _ h) b.dualBasis b).ne_zero
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [L, mul_comm]
    | add x y hx hy => simp_all

omit [FiniteDimensional ℂ g] in
/-- A map is nondegenerate exactly when the determinant of the matrix of its coordinates, in a basis
of the Lie algebra, is different from zero at some point where the map is regular. -/
theorem isNondegenerateOn_iff_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ g)
    (r : ℂ → g ⊗[ℂ] g) (U : Set ℂ) : IsNondegenerateOn r U ↔ ∃ u ∈ U, IsRegularAt r u ∧
      (Matrix.of fun i j => (b.tensorProduct b).repr (r u) (i, j)).det ≠ 0 := by
  refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
  have h : (Matrix.of fun i j => (b.tensorProduct b).repr (r u) (i, j)).transpose =
      LinearMap.toMatrix b.dualBasis b
        (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g (r u))) := by
    ext i j
    induction r u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [LinearMap.toMatrix_apply, mul_comm]
    | add x y hx hy => simp_all
  rw [← Matrix.det_transpose, h]
  exact ⟨fun h => (LinearEquiv.isUnit_det (.ofBijective _ h) b.dualBasis b).ne_zero,
    fun h => (LinearEquiv.ofIsUnitDet (isUnit_iff_ne_zero.2 h)).bijective⟩

/-- It does not matter which of the two legs of the tensor is contracted. -/
theorem isNondegenerateOn_comm_iff (r : ℂ → g ⊗[ℂ] g) (U : Set ℂ) :
    IsNondegenerateOn (fun z => TensorProduct.comm ℂ g g (r z)) U ↔ IsNondegenerateOn r U := by
  obtain ⟨L, hL⟩ := exists_matrix g
  have hdet (t : g ⊗[ℂ] g) : (Matrix.of fun i j => L i j (TensorProduct.comm ℂ g g t)).det =
      (Matrix.of fun i j => L i j t).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    exact (hL t).2 j i
  refine exists_congr fun u => and_congr_right fun _ => and_congr ⟨fun h φ => ?_, fun h φ => ?_⟩ ?_
  · simpa using h (φ ∘ₗ (TensorProduct.comm ℂ g g).toLinearMap)
  · exact h (φ ∘ₗ (TensorProduct.comm ℂ g g).toLinearMap)
  · rw [← (hL _).1, ← (hL _).1, hdet]

/-- On a connected open set a meromorphic map with one nondegenerate value has nondegenerate values
at all points of the set but discretely many. -/
theorem isNondegenerateOn_iff {r : ℂ → g ⊗[ℂ] g} {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hr : IsMeromorphicMapOn r U) : IsNondegenerateOn r U ↔ ∀ᶠ u in codiscreteWithin U,
      Function.Bijective (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g (r u))) := by
  obtain ⟨L, hL⟩ := exists_matrix g
  simp only [IsNondegenerateOn, ← (hL _).1]
  have hd : MeromorphicOn (fun u => (Matrix.of fun i j => L i j (r u)).det) U := fun u hu => by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact MeromorphicAt.fun_sum fun σ _ =>
      (MeromorphicAt.const _ u).mul (MeromorphicAt.fun_prod fun i _ => hr _ u hu)
  constructor
  · rintro ⟨u, hu, hreg, h⟩
    refine hd.eventually_codiscreteWithin_apply_ne_zero fun x hx =>
      hd.meromorphicOrderAt_ne_top_of_isPreconnected hUc.isPreconnected hu hx ?_
    have ha : AnalyticAt ℂ (fun u => (Matrix.of fun i j => L i j (r u)).det) u := by
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact Finset.analyticAt_fun_sum _ fun σ _ =>
        analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hreg _)
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hd u hu)]
    exact (ha.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds
  · intro h
    obtain ⟨x, hx⟩ := hUc.nonempty
    have hreg : ∀ᶠ u in codiscreteWithin U, IsRegularAt r u := by
      have hb (i) := MeromorphicOn.eventually_codiscreteWithin_analyticAt
        (fun u => (Module.finBasis ℂ (g ⊗[ℂ] g)).coord i (r u)) fun u hu => hr _ u hu
      filter_upwards [Filter.eventually_all.2 hb] with u hu φ
      have e : (fun z => φ (r z)) = fun z => ∑ i, (Module.finBasis ℂ (g ⊗[ℂ] g)).coord i (r z) *
          φ (Module.finBasis ℂ (g ⊗[ℂ] g) i) := funext fun z =>
        (congrArg φ ((Module.finBasis ℂ (g ⊗[ℂ] g)).sum_repr (r z)).symm).trans
          (by simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply])
      rw [e]
      exact Finset.analyticAt_fun_sum _ fun i _ => (hu i).mul analyticAt_const
    have hx' := (mem_codiscreteWithin.1 (hreg.and h)) x hx
    rw [disjoint_principal_right] at hx'
    have hne : ∀ᶠ y in 𝓝[≠] x, y ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hx)
    obtain ⟨y, hy, hyU⟩ := (hne.and hx').exists
    have := not_not.1 fun hn => hyU ⟨hy, hn⟩
    exact ⟨y, hy, this⟩

end Nondegenerate

section Simple

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {r : ℂ → g ⊗[ℂ] g} {U : Set ℂ}

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- **Nondegenerate solutions are skew-symmetric**: `r z = -τ (r (-z))`. -/
theorem eq_neg_comm (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hr : IsDifferenceYangBaxterSolution r U) (hnd : IsNondegenerateOn r U) {z : ℂ} (hz : z ∈ U)
    (hz' : -z ∈ U) (hreg : IsRegularAt r z) (hreg' : IsRegularAt r (-z)) :
    r z = -TensorProduct.comm ℂ g g (r (-z)) := by
  have h := (isSolutionOn_contractCLM hU hUc h0 hr hnd).killingAdjoint_neg hz hz'
    (analyticAt_contractCLM_iff.2 hreg) (analyticAt_contractCLM_iff.2 hreg')
  refine (contractCLM g).injective (ContinuousLinearMap.ext fun η => ?_)
  have h' := congrArg (fun T : g →L[ℂ] g => T η) h
  simp only [killingAdjoint_contractCLM, _root_.neg_apply] at h'
  rw [map_neg, _root_.neg_apply, contractCLM_apply (TensorProduct.comm ℂ g g _), h', neg_neg]

/-- **The pole at the origin**: near `0` a nondegenerate solution is `z⁻¹` times a regular map whose
value at `0` is a nonzero multiple of the Casimir tensor of the Killing form. -/
theorem exists_residue (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hr : IsDifferenceYangBaxterSolution r U) (hnd : IsNondegenerateOn r U) :
    ∃ (c : ℂ) (f : ℂ → g ⊗[ℂ] g), c ≠ 0 ∧ IsRegularAt f 0 ∧
      f 0 = c • casimirTensor (killingForm ℂ g) ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), r z = z⁻¹ • f z := by
  obtain ⟨c, F, hc, hF, hF0, h⟩ := (isSolutionOn_contractCLM hU hUc h0 hr hnd).exists_residue
  refine ⟨c, fun z => (contractCLM g).symm (F z), hc,
    analyticAt_contractCLM_iff.1 (by simpa using hF), ?_, h.mono fun z hz => ?_⟩
  · rw [LinearEquiv.symm_apply_eq, hF0, map_smul]
    congr 1
    refine ContinuousLinearMap.ext fun η => ?_
    have hκ : Function.Bijective (killingForm ℂ g) := by
      have hi : Function.Injective (killingForm ℂ g) := fun x y e =>
        killingForm_ext fun z => LinearMap.congr_fun e z
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq).symm).1 hi⟩
    have key (t : g ⊗[ℂ] g) : contractCLM g (TensorProduct.comm ℂ g g t) η =
        TensorProduct.lid ℂ g (LinearMap.rTensor g ((killingForm ℂ g).flip η) t) := by
      rw [contractCLM_apply]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [LieModule.traceForm_comm ℂ g g η x]
      | add x y hx hy => simp_all
    rw [← comm_casimirTensor_of_isSymm _ ⟨fun x y => LieModule.traceForm_comm ℂ g g x y⟩, key,
      lid_rTensor_flip_casimirTensor _ hκ]
    rfl
  · rw [← map_smul, ← hz, LinearEquiv.symm_apply_apply]

end Simple

end Checks.SpectralYangBaxter

end
