/-
Parts of order zero that are small far out are limits of operators of finite rank.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.TestSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compactness in test spaces

In a Rellich space the fields are, over the sets outside which functions are small, nearly given by
finitely many numbers.  So operators that only see the values of a field there are limits of
operators of finite rank.  This holds if the fields are equicontinuous and there are enough test
functions.

## Main definitions

* `FarFloer.Taubes.TestSpace.IsRellich`: compactness.

## Main results

* `FarFloer.Taubes.TestSpace.IsRellich.mem_approximable`: parts of order zero.
* `FarFloer.Taubes.TestSpace.isRellich_of_equicontinuous`: a criterion.
-/

open Set Filter Topology
open scoped ContDiff Manifold
open FurtherProofs.PropertyP (approximable finiteRank)

noncomputable section

namespace FarFloer.Taubes.TestSpace

variable {X Y : Type*} {𝒳 : TestSpace X}

/-- Over the sets `K` with complement in the filter `𝓮` of the ends a field is nearly given by
finitely many numbers. -/
def IsRellich (𝒳 : TestSpace X) (𝓮 : Filter X) : Prop :=
  ∀ K, Kᶜ ∈ 𝓮 → ∀ ε > 0, ∃ R ∈ finiteRank 𝒳.fields 𝒳.fields, ∀ (w : 𝒳.fields) (x : X),
    ‖(R w).1.1 x‖ ≤ ‖w‖ ∧ (x ∈ K → ‖(w - R w).1.1 x‖ ≤ ε * ‖w‖)

/-- **Compactness**: operators of order zero with coefficients that are small at the ends are limits
of operators of finite rank. -/
theorem IsRellich.mem_approximable {𝓮 : Filter X} (h : 𝒳.IsRellich 𝓮) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T : 𝒳.fields →L[ℝ] G} {κ : Y → X}
    {c : Y → ℂ →L[ℝ] ℂ} {C : ℝ} (hC : ∀ y, ‖c y‖ ≤ C)
    (hT : ∀ (w : 𝒳.fields) (a : ℝ), 0 ≤ a → (∀ y, ‖c y (w.1.1 (κ y))‖ ≤ a) → ‖T w‖ ≤ a)
    (hc : ∀ ε > 0, ∀ᶠ x in 𝓮, ∀ y, κ y = x → ‖c y‖ ≤ ε) : T ∈ approximable 𝒳.fields G := by
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
  have hC1 : 0 < max C 0 + 1 := by positivity
  obtain ⟨R, hR, h1⟩ := h {x | ∀ y, κ y = x → ‖c y‖ ≤ ε / 4}ᶜ
    (by rw [compl_compl]; exact hc _ (by positivity)) (ε / (2 * (max C 0 + 1))) (by positivity)
  refine ⟨T ∘L R, hU ?_, FurtherProofs.PropertyP.comp_mem_finiteRank T hR⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun w => ?_)
    (half_lt_self hε)
  rw [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub]
  refine hT _ _ (by positivity) fun y => ?_
  by_cases hy : ‖c y‖ ≤ ε / 4
  · have h2 : ‖(w - R w).1.1 (κ y)‖ ≤ 2 * ‖w‖ := by
      refine (norm_sub_le (w.1.1 (κ y)) ((R w).1.1 (κ y))).trans ?_
      rw [two_mul]
      exact add_le_add (norm_fst_apply_le w _) (h1 w _).1
    refine ((c y).le_of_opNorm_le hy _).trans ?_
    nlinarith [norm_nonneg w]
  · refine ((c y).le_of_opNorm_le ((hC y).trans ((le_max_left C 0).trans (le_add_of_nonneg_right
      zero_le_one))) _).trans ((mul_le_mul_of_nonneg_left
        ((h1 w (κ y)).2 fun h3 => hy (h3 y rfl)) hC1.le).trans_eq ?_)
    field_simp

variable (𝒳) in
/-- The value of a field at a point. -/
def eval (x : X) : 𝒳.fields →L[ℝ] ℂ :=
  LinearMap.mkContinuous ⟨⟨fun w => w.1.1 x, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun w => by
    rw [one_mul]
    exact norm_fst_apply_le w x

@[simp]
theorem eval_apply (x : X) (w : 𝒳.fields) : 𝒳.eval x w = w.1.1 x := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable (I) in
/-- **Equicontinuous fields** over a manifold form a Rellich space. -/
theorem isRellich_of_equicontinuous {𝓮 : Filter X} {π : X → M} {V : Set M} (hV : IsOpen V)
    (hπ : ∀ ρ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ V →
      ∀ c : ℂ, (fun x => ρ (π x) * c) ∈ 𝒳.tests)
    (hc : ∀ m ∈ V, ∀ ε > 0, ∃ x, ∀ᶠ m' in 𝓝 m, ∀ y, π y = m' →
      ∀ w : 𝒳.fields, ‖w.1.1 y - w.1.1 x‖ ≤ ε * ‖w‖)
    (hK : ∀ K, Kᶜ ∈ 𝓮 → ∃ C, IsCompact C ∧ C ⊆ V ∧ ∀ x ∈ K, π x ∈ C) : 𝒳.IsRellich 𝓮 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  intro K hK' ε hε
  obtain ⟨C, hC, hCV, hKC⟩ := hK K hK'
  have h1 : ∀ m : C, ∃ (x : X) (U : Set M), IsOpen U ∧ (m : M) ∈ U ∧ IsCompact (closure U) ∧
      closure U ⊆ V ∧ ∀ y, π y ∈ U → ∀ w : 𝒳.fields, ‖w.1.1 y - w.1.1 x‖ ≤ ε * ‖w‖ := fun m => by
    obtain ⟨x, hx⟩ := hc m (hCV m.2) ε hε
    obtain ⟨K', hK', hmK, hKV⟩ := exists_compact_subset hV (hCV m.2)
    obtain ⟨U, hU, hUo, hmU⟩ := mem_nhds_iff.1 (inter_mem hx (isOpen_interior.mem_nhds hmK))
    have h2 : closure U ⊆ K' := closure_minimal (hU.trans (inter_subset_right.trans
      interior_subset)) hK'.isClosed
    exact ⟨x, U, hUo, hmU, hK'.of_isClosed_subset isClosed_closure h2, h2.trans hKV,
      fun y hy => (hU hy).1 y rfl⟩
  choose x U hUo hmU hUc hUV hosc using h1
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover U hUo fun m hm => mem_iUnion.2 ⟨⟨m, hm⟩, hmU ⟨m, hm⟩⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hC.isClosed
    (fun m : t => U m) (fun m => hUo m) fun m hm => by
      obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 (ht hm)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h2⟩
  have hρ : ∀ (k : t) (c : ℂ), (fun x => f k (π x) * c) ∈ 𝒳.tests := fun k =>
    hπ (f k) (f k).contMDiff ((hUc k).of_isClosed_subset (isClosed_tsupport _)
      ((hf k).trans subset_closure)) ((hf k).trans (subset_closure.trans (hUV k)))
  let T : t → ℂ →ₗ[ℝ] 𝒳.fields := fun k =>
    { toFun := fun c => ⟨_, graph_mem ⟨_, hρ k c⟩⟩
      map_add' := fun c d => Subtype.ext (by
        refine Eq.trans (congrArg 𝒳.graph (Subtype.ext (funext fun x => ?_))) (map_add 𝒳.graph _ _)
        exact mul_add _ _ _)
      map_smul' := fun r c => Subtype.ext (by
        refine Eq.trans (congrArg 𝒳.graph (Subtype.ext (funext fun x => ?_)))
          (map_smul 𝒳.graph r _)
        exact mul_left_comm _ _ _) }
  let R : 𝒳.fields →L[ℝ] 𝒳.fields := ∑ k, LinearMap.toContinuousLinearMap (T k) ∘L 𝒳.eval (x k)
  have hR : ∀ (w : 𝒳.fields) y, (R w).1.1 y = ∑ k, f k (π y) * w.1.1 (x k) := fun w y => by
    rw [show (R w).1.1 y = 𝒳.eval y (R w) from rfl]
    simp only [R, FunLike.coe_sum, Finset.sum_apply, map_sum]
    rfl
  have hsum : ∀ m, ∑ k, f k m ≤ 1 := fun m => by
    have h2 := f.sum_le_one m
    rwa [finsum_eq_sum_of_fintype] at h2
  refine ⟨R, Submodule.sum_mem _ fun k _ => FurtherProofs.PropertyP.mem_finiteRank_comp
    (FurtherProofs.PropertyP.mem_finiteRank_of_finiteDimensional _ (.inl inferInstance)) _,
    fun w y => ⟨?_, fun hy => ?_⟩⟩
  · rw [hR]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      ((Finset.sum_mul _ _ _).symm.trans_le
        (mul_le_of_le_one_left (norm_nonneg w) (hsum (π y)))))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (f.nonneg k _)]
    exact mul_le_mul_of_nonneg_left (norm_fst_apply_le w _) (f.nonneg k _)
  · have h2 : ∑ k, f k (π y) = 1 := by
      have h3 := f.sum_eq_one (hKC y hy)
      rwa [finsum_eq_sum_of_fintype] at h3
    have h3 : (w - R w).1.1 y = ∑ k, (f k (π y) : ℂ) * (w.1.1 y - w.1.1 (x k)) := by
      refine (congrArg (w.1.1 y - ·) (hR w y)).trans ?_
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [← Complex.ofReal_sum, h2, Complex.ofReal_one, one_mul]
    rw [h3]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
      ((Finset.sum_mul _ _ _).symm.trans (by rw [h2, one_mul])))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (f.nonneg k _)]
    by_cases h4 : f k (π y) = 0
    · rw [h4, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hosc k y (hf k (subset_tsupport _ h4)) w) (f.nonneg k _)

end FarFloer.Taubes.TestSpace
