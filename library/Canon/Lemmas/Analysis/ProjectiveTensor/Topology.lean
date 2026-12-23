/-
The projective tensor topology: continuity of the tensor product, the universal property for
continuous bilinear maps, and the Hausdorff property.
-/
import Canon.Lemmas.Analysis.ProjectiveTensor.Seminorm
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The projective tensor topology

* `ProjectiveTensorProduct.continuous_tmul`: the map `(x, y) ↦ x ⊗ y` is continuous.
* `ProjectiveTensorProduct.map f g`: the tensor product `f ⊗ g` of two continuous linear maps, a
  continuous linear map of projective tensor products.
* `ProjectiveTensorProduct.continuous_lift_iff`: a linear map out of the projective tensor
  product of two locally convex spaces into a locally convex space is continuous exactly when
  the bilinear map `(x, y) ↦ T (x ⊗ y)` is.
* `ProjectiveTensorProduct.t2Space`: the projective tensor product of two Hausdorff locally
  convex spaces over the real or the complex numbers is Hausdorff.
-/

namespace CompletedProjectiveTensorProduct

open scoped TensorProduct

variable {𝕜 E F G : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F]
  [Module 𝕜 F] [AddCommGroup G] [Module 𝕜 G]

/-- The value of the linear map of a bilinear map `B` at `∑ xᵢ ⊗ yᵢ` is `∑ B xᵢ yᵢ`. -/
theorem lift_tensorSum (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (l : List (E × F)) :
    TensorProduct.lift B (tensorSum l) = (l.map fun z => B z.1 z.2).sum := by
  simp [tensorSum, map_list_sum, List.map_map, Function.comp_def]

end CompletedProjectiveTensorProduct

namespace ProjectiveTensorProduct

open scoped TensorProduct Topology

open CompletedProjectiveTensorProduct

section Continuity

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Induction on the elements of the projective tensor product: a property that holds for `0`
and for the pure tensors and is preserved by sums holds for all elements. -/
theorem induction_on {motive : ProjectiveTensorProduct 𝕜 E F → Prop}
    (u : ProjectiveTensorProduct 𝕜 E F) (zero : motive 0) (tmul : ∀ x y, motive (tmul x y))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive u :=
  TensorProduct.induction_on u zero tmul add

/-- The pure tensors are additive in the first variable. -/
theorem add_tmul (x x' : E) (y : F) :
    (tmul (x + x') y : ProjectiveTensorProduct 𝕜 E F) = tmul x y + tmul x' y :=
  TensorProduct.add_tmul x x' y

/-- The pure tensors are additive in the second variable. -/
theorem tmul_add (x : E) (y y' : F) :
    (tmul x (y + y') : ProjectiveTensorProduct 𝕜 E F) = tmul x y + tmul x y' :=
  TensorProduct.tmul_add x y y'

/-- The pure tensors are homogeneous in the first variable. -/
theorem smul_tmul (c : 𝕜) (x : E) (y : F) :
    (tmul (c • x) y : ProjectiveTensorProduct 𝕜 E F) = c • tmul x y :=
  (TensorProduct.smul_tmul' c x y).symm

/-- The pure tensors are homogeneous in the second variable. -/
theorem tmul_smul (c : 𝕜) (x : E) (y : F) :
    (tmul x (c • y) : ProjectiveTensorProduct 𝕜 E F) = c • tmul x y :=
  TensorProduct.tmul_smul c x y

/-- The seminorm `p ⊗ q` of two continuous seminorms is continuous on the projective tensor
product. -/
theorem continuous_tensorSeminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p)
    (hq : Continuous q) :
    Continuous fun u : ProjectiveTensorProduct 𝕜 E F => tensorSeminorm p q u :=
  (withSeminorms 𝕜 E F).continuous_seminorm (⟨p, hp⟩, ⟨q, hq⟩)

/-- The tensor product `(x, y) ↦ x ⊗ y` is a continuous map from `E × F` to the projective
tensor product. -/
theorem continuous_tmul [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    Continuous fun z : E × F => (tmul z.1 z.2 : ProjectiveTensorProduct 𝕜 E F) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  refine ((withSeminorms 𝕜 E F).tendsto_nhds _ _).mpr fun i ε hε => ?_
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := i
  have hg : Continuous fun z : E × F => p (z.1 - z₀.1) * q z.2 + p z₀.1 * q (z.2 - z₀.2) := by
    fun_prop
  have h0 : (fun z : E × F => p (z.1 - z₀.1) * q z.2 + p z₀.1 * q (z.2 - z₀.2)) z₀ < ε := by
    simpa using hε
  filter_upwards [hg.continuousAt.eventually_lt continuousAt_const h0] with z hz
  refine lt_of_le_of_lt ?_ hz
  have hsplit : (tmul z.1 z.2 - tmul z₀.1 z₀.2 : ProjectiveTensorProduct 𝕜 E F) =
      ((z.1 - z₀.1) ⊗ₜ[𝕜] z.2 + z₀.1 ⊗ₜ[𝕜] (z.2 - z₀.2) : E ⊗[𝕜] F) := by
    simp only [tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  change tensorSeminorm p q _ ≤ _
  rw [hsplit]
  exact (map_add_le_add _ _ _).trans
    (add_le_add (tensorSeminorm_tmul_le p q _ _) (tensorSeminorm_tmul_le p q _ _))

variable {E' F' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
  [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F']

/-- The tensor product `f ⊗ g` of two continuous linear maps, a continuous linear map between
the projective tensor products. -/
noncomputable def map (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    ProjectiveTensorProduct 𝕜 E F →L[𝕜] ProjectiveTensorProduct 𝕜 E' F' where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  cont := by
    let T : ProjectiveTensorProduct 𝕜 E F →ₗ[𝕜] ProjectiveTensorProduct 𝕜 E' F' :=
      TensorProduct.map f.toLinearMap g.toLinearMap
    refine (withSeminorms 𝕜 E' F').continuous_of_continuous_comp T fun i => ?_
    have h : (seminormFamily 𝕜 E' F' i).comp T ≤ seminormFamily 𝕜 E F
        (⟨i.1.1.comp f.toLinearMap, i.1.2.comp f.continuous⟩,
          ⟨i.2.1.comp g.toLinearMap, i.2.2.comp g.continuous⟩) :=
      fun u => tensorSeminorm_map_le i.1.1 i.2.1 f.toLinearMap g.toLinearMap u
    exact Seminorm.continuous_of_le ((withSeminorms 𝕜 E F).continuous_seminorm _) h

end Continuity

section RCLike

variable {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup G] [Module 𝕜 G]
  [TopologicalSpace G]

/-- A real number below all the products `a * b`, for `a > s` and `b > t`, is at most
`s * t`. -/
theorem le_mul_of_forall_lt {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : ∀ a b, s < a → t < b → c < a * b) : c ≤ s * t := by
  by_contra hc
  rw [not_le] at hc
  have hpos : 0 < (c - s * t) / (s + t + 1) := div_pos (by linarith) (by linarith)
  have hη : 0 < min 1 ((c - s * t) / (s + t + 1)) := lt_min one_pos hpos
  have h1 : min 1 ((c - s * t) / (s + t + 1)) ≤ 1 := min_le_left _ _
  have h2 : min 1 ((c - s * t) / (s + t + 1)) * (s + t + 1) ≤ c - s * t := by
    have := min_le_right 1 ((c - s * t) / (s + t + 1))
    calc min 1 ((c - s * t) / (s + t + 1)) * (s + t + 1)
        ≤ (c - s * t) / (s + t + 1) * (s + t + 1) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = c - s * t := div_mul_cancel₀ _ (by linarith)
  have h3 := h (s + min 1 ((c - s * t) / (s + t + 1))) (t + min 1 ((c - s * t) / (s + t + 1)))
    (by linarith) (by linarith)
  nlinarith

/-- A bilinear map that is continuous at the origin, from two locally convex spaces, is bounded
by a product of two continuous seminorms in each continuous seminorm of the target. -/
theorem exists_seminorm_bound [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : ContinuousAt (fun z : E × F => B z.1 z.2) 0)
    {r : Seminorm 𝕜 G} (hr : Continuous r) :
    ∃ p : Seminorm 𝕜 E, ∃ q : Seminorm 𝕜 F, Continuous p ∧ Continuous q ∧
      ∀ x y, r (B x y) ≤ p x * q y := by
  have hE := PolynormableSpace.withSeminorms 𝕜 E
  have hF := PolynormableSpace.withSeminorms 𝕜 F
  have hlt : {z : E × F | r (B z.1 z.2) < 1} ∈ 𝓝 (0 : E × F) := by
    have h0 : r (B (0 : E × F).1 (0 : E × F).2) < 1 := by simp
    exact (hr.continuousAt.comp hB).eventually_lt continuousAt_const h0
  rw [Prod.zero_eq_mk, mem_nhds_prod_iff] at hlt
  obtain ⟨U, hU, V, hV, hUV⟩ := hlt
  obtain ⟨⟨s, ε⟩, hε, hsU⟩ := hE.hasBasis_zero_ball.mem_iff.mp hU
  obtain ⟨⟨t, δ⟩, hδ, htV⟩ := hF.hasBasis_zero_ball.mem_iff.mp hV
  simp only at hε hδ hsU htV
  set P : Seminorm 𝕜 E :=
    s.sup fun p : {p : Seminorm 𝕜 E // Continuous p} => (p.1 : Seminorm 𝕜 E) with hP
  set Q : Seminorm 𝕜 F :=
    t.sup fun q : {q : Seminorm 𝕜 F // Continuous q} => (q.1 : Seminorm 𝕜 F) with hQ
  have hps : Continuous P := hE.finset_sups.continuous_seminorm s
  have hqt : Continuous Q := hF.finset_sups.continuous_seminorm t
  have key : ∀ x y, r (B x y) ≤ (ε⁻¹ * P x) * (δ⁻¹ * Q y) := by
    intro x y
    refine le_mul_of_forall_lt (mul_nonneg (inv_nonneg.mpr hε.le) (apply_nonneg P x))
      (mul_nonneg (inv_nonneg.mpr hδ.le) (apply_nonneg Q y)) fun a b ha hb => ?_
    have ha0 : 0 < a := lt_of_le_of_lt
      (mul_nonneg (inv_nonneg.mpr hε.le) (apply_nonneg P x)) ha
    have hb0 : 0 < b := lt_of_le_of_lt
      (mul_nonneg (inv_nonneg.mpr hδ.le) (apply_nonneg Q y)) hb
    have hx : ((a⁻¹ : ℝ) : 𝕜) • x ∈ U := by
      refine hsU ?_
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr ha0)]
      rw [inv_mul_lt_iff₀ ha0]
      rwa [inv_mul_lt_iff₀ hε, mul_comm] at ha
    have hy : ((b⁻¹ : ℝ) : 𝕜) • y ∈ V := by
      refine htV ?_
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hb0)]
      rw [inv_mul_lt_iff₀ hb0]
      rwa [inv_mul_lt_iff₀ hδ, mul_comm] at hb
    have h1 : r (B (((a⁻¹ : ℝ) : 𝕜) • x) (((b⁻¹ : ℝ) : 𝕜) • y)) < 1 :=
      hUV (Set.mk_mem_prod hx hy)
    simp only [map_smul, LinearMap.smul_apply, map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr ha0), abs_of_pos (inv_pos.mpr hb0)] at h1
    rw [← mul_assoc, ← mul_inv, inv_mul_lt_iff₀ (mul_pos hb0 ha0), mul_one] at h1
    rw [mul_comm]
    exact h1
  refine ⟨Real.toNNReal ε⁻¹ • P, Real.toNNReal δ⁻¹ • Q, ?_, ?_, fun x y => ?_⟩
  · exact continuous_const.mul hps
  · exact continuous_const.mul hqt
  · simpa [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr hε.le),
      Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)] using key x y

/-- The universal property of the projective tensor topology: the linear map `E ⊗ F → G` of a
bilinear map `B` from two locally convex spaces to a locally convex space is continuous on the
projective tensor product exactly when `B` is a continuous map on `E × F`. -/
theorem continuous_lift_iff [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    [PolynormableSpace 𝕜 G] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    (Continuous fun u : ProjectiveTensorProduct 𝕜 E F => TensorProduct.lift B u) ↔
      Continuous fun z : E × F => B z.1 z.2 := by
  have hE : IsTopologicalAddGroup E := (PolynormableSpace.withSeminorms 𝕜 E).topologicalAddGroup
  have hF : IsTopologicalAddGroup F := (PolynormableSpace.withSeminorms 𝕜 F).topologicalAddGroup
  constructor
  · intro h
    have h' := h.comp (continuous_tmul (𝕜 := 𝕜) (E := E) (F := F))
    exact h'.congr fun z => TensorProduct.lift.tmul z.1 z.2
  · intro h
    let T : ProjectiveTensorProduct 𝕜 E F →ₗ[𝕜] G := TensorProduct.lift B
    refine (PolynormableSpace.withSeminorms 𝕜 G).continuous_of_continuous_comp T fun r => ?_
    obtain ⟨p, q, hp, hq, hpq⟩ := exists_seminorm_bound B h.continuousAt r.2
    have hle : r.1.comp T ≤ seminormFamily 𝕜 E F (⟨p, hp⟩, ⟨q, hq⟩) :=
      comp_lift_le_tensorSeminorm B hpq
    exact Seminorm.continuous_of_le ((withSeminorms 𝕜 E F).continuous_seminorm _) hle

end RCLike

section Hausdorff

/-- A nonzero element of a tensor product of two vector spaces is detected by the tensor
product of two linear functionals. -/
theorem exists_dual_lift_ne_zero {𝕜 E F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] {u : E ⊗[𝕜] F} (hu : u ≠ 0) :
    ∃ φ : Module.Dual 𝕜 E, ∃ ψ : Module.Dual 𝕜 F,
      TensorProduct.lift (φ.smulRight ψ : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) u ≠ 0 := by
  let b := Module.Basis.ofVectorSpace 𝕜 E
  let c := Module.Basis.ofVectorSpace 𝕜 F
  have h : (b.tensorProduct c).repr u ≠ 0 := by simpa using hu
  obtain ⟨⟨i, j⟩, hij⟩ := Finsupp.ne_iff.mp h
  refine ⟨b.coord i, c.coord j, ?_⟩
  have key : TensorProduct.lift ((b.coord i).smulRight (c.coord j) : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) =
      (Finsupp.lapply (i, j)) ∘ₗ (b.tensorProduct c).repr.toLinearMap :=
    TensorProduct.ext' fun x y => by simp [mul_comm]
  rw [key]
  simpa using hij

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- A linear functional on a Hausdorff locally convex space agrees, on the span of a finite
set, with a continuous linear functional. -/
theorem exists_strongDual_eq_on_span [PolynormableSpace 𝕜 E] [T2Space E] (φ : Module.Dual 𝕜 E)
    (s : Finset E) : ∃ φ' : StrongDual 𝕜 E, ∀ x ∈ Submodule.span 𝕜 (s : Set E), φ' x = φ x := by
  have : IsTopologicalAddGroup E := (PolynormableSpace.withSeminorms 𝕜 E).topologicalAddGroup
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let φ₀ : StrongDual 𝕜 (Submodule.span 𝕜 (s : Set E)) :=
    ⟨φ.domRestrict _, LinearMap.continuous_of_finiteDimensional _⟩
  obtain ⟨φ', hφ'⟩ := StrongDual.exists_extension (Submodule.span 𝕜 (s : Set E)) φ₀
  exact ⟨φ', fun x hx => hφ' ⟨x, hx⟩⟩

/-- The seminorms `p ⊗ q`, for `p` and `q` continuous, separate the points of the tensor
product of two Hausdorff locally convex spaces. -/
theorem exists_tensorSeminorm_ne_zero [PolynormableSpace 𝕜 E] [T2Space E]
    [PolynormableSpace 𝕜 F] [T2Space F] {u : E ⊗[𝕜] F} (hu : u ≠ 0) :
    ∃ p : Seminorm 𝕜 E, ∃ q : Seminorm 𝕜 F, Continuous p ∧ Continuous q ∧
      tensorSeminorm p q u ≠ 0 := by
  classical
  obtain ⟨l, rfl⟩ := CompletedProjectiveTensorProduct.exists_tensorSum_eq u
  obtain ⟨φ, ψ, hφψ⟩ := exists_dual_lift_ne_zero hu
  obtain ⟨φ', hφ'⟩ := exists_strongDual_eq_on_span φ (l.map Prod.fst).toFinset
  obtain ⟨ψ', hψ'⟩ := exists_strongDual_eq_on_span ψ (l.map Prod.snd).toFinset
  have hne : TensorProduct.lift
      (φ'.toLinearMap.smulRight ψ'.toLinearMap : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
      (CompletedProjectiveTensorProduct.tensorSum l) ≠ 0 := by
    rw [CompletedProjectiveTensorProduct.lift_tensorSum] at hφψ ⊢
    convert hφψ using 2
    refine List.map_congr_left fun z hz => ?_
    have h1 : φ' z.1 = φ z.1 := hφ' _ (Submodule.subset_span (by
      simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
      exact ⟨z, hz, rfl⟩))
    have h2 : ψ' z.2 = ψ z.2 := hψ' _ (Submodule.subset_span (by
      simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
      exact ⟨z, hz, rfl⟩))
    simp [h1, h2]
  refine ⟨(normSeminorm 𝕜 𝕜).comp φ'.toLinearMap, (normSeminorm 𝕜 𝕜).comp ψ'.toLinearMap,
    continuous_norm.comp φ'.continuous, continuous_norm.comp ψ'.continuous, ?_⟩
  have hle := comp_lift_le_tensorSeminorm (r := normSeminorm 𝕜 𝕜)
    (p := (normSeminorm 𝕜 𝕜).comp φ'.toLinearMap) (q := (normSeminorm 𝕜 𝕜).comp ψ'.toLinearMap)
    (φ'.toLinearMap.smulRight ψ'.toLinearMap : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (fun x y => by simp) (CompletedProjectiveTensorProduct.tensorSum l)
  have hpos : 0 < ‖TensorProduct.lift
      (φ'.toLinearMap.smulRight ψ'.toLinearMap : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
      (CompletedProjectiveTensorProduct.tensorSum l)‖ := norm_pos_iff.mpr hne
  exact (lt_of_lt_of_le hpos hle).ne'

/-- The projective tensor product of two Hausdorff locally convex spaces over the real or the
complex numbers is Hausdorff. -/
theorem t2Space [PolynormableSpace 𝕜 E] [T2Space E] [PolynormableSpace 𝕜 F] [T2Space F] :
    T2Space (ProjectiveTensorProduct 𝕜 E F) := by
  have : T1Space (ProjectiveTensorProduct 𝕜 E F) :=
    (withSeminorms 𝕜 E F).T1_of_separating fun u hu => by
      obtain ⟨p, q, hp, hq, h⟩ := exists_tensorSeminorm_ne_zero (𝕜 := 𝕜) (E := E) (F := F) hu
      exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), h⟩
  infer_instance

end Hausdorff

end ProjectiveTensorProduct
