import Canon.NumberTheory.Automorphic.ArthurClassification.SmoothFunction
import Mathlib.RingTheory.PiTensorProduct

/-!
# The projective topology on tensor products

A linear map from a tensor product of topological vector spaces to a locally convex space is
continuous if and only if the multilinear map that it comes from is. A tensor product of discrete
spaces is discrete, a tensor product of topological vector spaces over `ℂ` is one, and a tensor
product of copies of `ℂ` is `ℂ`.
-/

open scoped Topology

noncomputable section

namespace ComplementaryLemmas.TensorSpace

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, TopologicalSpace (W i)]

/-- The map `(wᵢ) ↦ ⊗ wᵢ`. -/
def tprod : MultilinearMap ℂ W (TensorSpace W) := PiTensorProduct.tprod ℂ

/-- `(wᵢ) ↦ ⊗ wᵢ` is continuous. -/
theorem continuous_tprod : Continuous (tprod (W := W)) :=
  continuous_sInf_rng.2 fun _ ht => ht.2.2.2

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℂ E] [LocallyConvexSpace ℝ E]

/-- The universal property of the projective topology. -/
theorem continuous_iff {f : TensorSpace W →ₗ[ℂ] E} :
    Continuous f ↔ Continuous fun w => f (tprod w) := by
  refine ⟨fun h => h.comp continuous_tprod, fun h => ?_⟩
  let t : TopologicalSpace (TensorSpace W) := .induced f inferInstance
  have hc : @ContinuousConstSMul ℂ (TensorSpace W) t _ :=
    @ContinuousConstSMul.mk ℂ (TensorSpace W) t _ fun c => continuous_induced_rng.2 <| by
      have : f ∘ (fun x => c • x) = fun x => c • f x := funext fun x => map_smul f c x
      rw [this]
      exact (continuous_const_smul c).comp continuous_induced_dom
  exact continuous_sInf_dom (t := t) ⟨topologicalAddGroup_induced f, hc,
    LocallyConvexSpace.induced (f.restrictScalars ℝ), continuous_induced_rng.2 h⟩
      continuous_induced_dom

/-- A discrete real vector space is locally convex. -/
theorem locallyConvexSpace_of_discrete (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [DiscreteTopology E] : LocallyConvexSpace ℝ E := by
  refine ⟨fun x => ⟨fun s => ⟨fun hs => ⟨{x}, ⟨by simp, convex_singleton x⟩, ?_⟩, ?_⟩⟩⟩
  · exact Set.singleton_subset_iff.2 (mem_of_mem_nhds hs)
  · rintro ⟨u, ⟨hu, -⟩, hus⟩
    exact Filter.mem_of_superset hu hus

/-- A tensor product of finitely many discrete spaces is discrete. -/
theorem discreteTopology [Finite ι] [∀ i, DiscreteTopology (W i)] :
    DiscreteTopology (TensorSpace W) := by
  refine ⟨bot_unique (sInf_le ?_)⟩
  let t : TopologicalSpace (TensorSpace W) := ⊥
  have : @DiscreteTopology (TensorSpace W) t := @DiscreteTopology.mk _ t rfl
  exact ⟨@IsTopologicalAddGroup.mk _ t _ (@ContinuousAdd.mk _ t _ continuous_of_discreteTopology)
    (@ContinuousNeg.mk _ t _ continuous_of_discreteTopology),
    @ContinuousConstSMul.mk _ _ t _ fun _ => continuous_of_discreteTopology,
    locallyConvexSpace_of_discrete (TensorSpace W), continuous_of_discreteTopology⟩

/-- The linear isomorphism of a tensor product of copies of `ℂ` with `ℂ`. -/
def lineEquiv (ι : Type*) [Fintype ι] : TensorSpace (fun _ : ι => ℂ) ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.constantBaseRingEquiv ι ℂ).toLinearEquiv

/-- The isomorphism sends `⊗ zᵢ` to `∏ zᵢ`. -/
theorem lineEquiv_tprod {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    lineEquiv ι (tprod z) = ∏ i, z i := PiTensorProduct.constantBaseRingEquiv_tprod z

/-- The isomorphism of a tensor product of copies of `ℂ` with `ℂ` is continuous. -/
theorem continuous_lineEquiv (ι : Type*) [Fintype ι] : Continuous (lineEquiv ι) :=
  (continuous_iff (f := (lineEquiv ι).toLinearMap)).2 <| by
    simp only [LinearEquiv.coe_coe, lineEquiv_tprod]
    fun_prop

/-- The inverse isomorphism is continuous, too, if there is at least one factor. -/
theorem continuous_lineEquiv_symm (ι : Type*) [Fintype ι] [Nonempty ι] :
    Continuous (lineEquiv ι).symm := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : ⇑(lineEquiv ι).symm =
      fun z => tprod (W := fun _ : ι => ℂ) (Function.update 1 i z) := funext fun z => by
    rw [LinearEquiv.symm_apply_eq, lineEquiv_tprod, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  rw [h]
  exact continuous_tprod.comp (continuous_const.update i continuous_id)

/-- In a locally convex space over `ℂ` scalar multiplication is jointly continuous as soon as it is
separately continuous. -/
theorem continuousSMul_of_separately {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] [LocallyConvexSpace ℝ E]
    (h : ∀ x : E, Continuous fun z : ℂ => z • x) : ContinuousSMul ℂ E := by
  refine ContinuousSMul.of_nhds_zero (fun U hU => ?_) (fun x => ?_) (fun z => ?_)
  · obtain ⟨S, ⟨hS, hSc⟩, hSU⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.1 hU
    have h0 : (0 : E) ∈ S := mem_of_mem_nhds hS
    have key : ∀ (a : ℝ) (x : E), |a| ≤ 1 → x ∈ S → -x ∈ S → a • x ∈ S := by
      intro a x ha hx hx'
      rcases le_total 0 a with h | h
      · exact hSc.smul_mem_of_zero_mem h0 hx ⟨h, (le_abs_self a).trans ha⟩
      · rw [← neg_smul_neg]
        exact hSc.smul_mem_of_zero_mem h0 hx' ⟨neg_nonneg.2 h, (neg_le_abs a).trans ha⟩
    have hI : ∀ c : ℂ, ∀ᶠ x : E in 𝓝 0, c • x ∈ S := fun c => by
      have := (continuous_const_smul (T := E) c).tendsto 0
      rw [smul_zero] at this
      exact this hS
    have hz : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ 1 / 2 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      simpa using hz
    refine Filter.mem_map.2 ?_
    filter_upwards [hz.prod_mk (((hI 1).and (hI (-1))).and ((hI Complex.I).and (hI (-Complex.I))))]
      with ⟨z, x⟩ ⟨hz, ⟨h1, h2⟩, h3, h4⟩
    refine hSU ?_
    rw [one_smul] at h1
    rw [neg_smul, one_smul] at h2
    rw [neg_smul] at h4
    have hre : |2 * z.re| ≤ 1 := by
      rw [abs_mul, abs_two]
      linarith [Complex.abs_re_le_norm z]
    have him : |2 * z.im| ≤ 1 := by
      rw [abs_mul, abs_two]
      linarith [Complex.abs_im_le_norm z]
    have hm := hSc (key _ _ hre h1 h2) (key _ _ him h3 h4) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have e : z • x = (1 / 2 : ℝ) • (2 * z.re) • x + (1 / 2 : ℝ) • (2 * z.im) • Complex.I • x := by
      rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc]
      norm_num
      conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
      rfl
    change z • x ∈ S
    rw [e]
    exact hm
  · have := (h x).tendsto 0
    rwa [zero_smul] at this
  · have := (continuous_const_smul (T := E) z).tendsto 0
    rwa [smul_zero] at this

omit [∀ i, TopologicalSpace (W i)] in
/-- Elements of a tensor product are sums of elements `r ⊗ wᵢ`. -/
theorem induction_on {p : TensorSpace W → Prop} (x : TensorSpace W)
    (h : ∀ (r : ℂ) (w : ∀ i, W i), p (r • tprod w))
    (hadd : ∀ x y, p x → p y → p (x + y)) : p x := PiTensorProduct.induction_on x h hadd

/-- The projective tensor product of a non-empty family of topological vector spaces over `ℂ` is a
topological vector space. -/
theorem continuousSMul [Nonempty ι] [∀ i, ContinuousSMul ℂ (W i)] :
    ContinuousSMul ℂ (TensorSpace W) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine continuousSMul_of_separately fun x => induction_on (p := fun x => Continuous fun z : ℂ =>
    z • x) x (fun r w => ?_) fun x y hx hy => ?_
  · have e : (fun z : ℂ => z • r • tprod w) =
        fun z => tprod (Function.update w i ((z * r) • w i)) := funext fun z => by
      rw [MultilinearMap.map_update_smul, Function.update_eq_self, mul_smul]
    rw [e]
    exact continuous_tprod.comp
      (continuous_const.update i ((continuous_id.mul continuous_const).smul continuous_const))
  · exact (hx.add hy).congr fun z => (smul_add z x y).symm

end ComplementaryLemmas.TensorSpace
