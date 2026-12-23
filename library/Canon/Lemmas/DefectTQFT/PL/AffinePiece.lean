/-
A piecewise linear map of a simplex is affine on a small simplex inside.
-/
import Canon.PL.Groupoid
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# An affine piece of a piecewise linear map

* `DefectTQFT.exists_open_subset_of_subset_biUnion_closed`: a non-empty open set covered by
  finitely many closed sets has a non-empty open subset inside one of them.
* `DefectTQFT.exists_affine_piece`: a continuous map of the standard simplex that is locally a
  selection of affine maps is affine, with constant set of non-zero coordinates, on some small
  non-degenerate simplex in the interior.
-/

open Set Topology Filter

noncomputable section

namespace DefectTQFT

/-- A non-empty open set covered by finitely many closed sets has a non-empty open subset inside
one of them. -/
theorem exists_open_subset_of_subset_biUnion_closed {X ι : Type*} [TopologicalSpace X]
    (A : Finset ι) (C : ι → Set X) (hC : ∀ a ∈ A, IsClosed (C a)) (V : Set X) (hV : IsOpen V)
    (hne : V.Nonempty) (hcov : V ⊆ ⋃ a ∈ A, C a) :
    ∃ a ∈ A, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧ U ⊆ C a := by
  classical
  induction A using Finset.induction_on generalizing V with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    simpa using hcov hx
  | @insert a A ha ih =>
    by_cases hsub : V ⊆ C a
    · exact ⟨a, Finset.mem_insert_self _ _, V, hV, hne, Subset.rfl, hsub⟩
    · obtain ⟨x, hx, hxa⟩ := Set.not_subset.1 hsub
      have hcl : IsClosed (C a) := hC a (Finset.mem_insert_self _ _)
      obtain ⟨b, hb, U, hU, hUne, hUV, hUb⟩ := ih
        (fun b hb => hC b (Finset.mem_insert_of_mem hb)) (V ∩ (C a)ᶜ) (hV.inter hcl.isOpen_compl)
        ⟨x, hx, hxa⟩ (fun y hy => by
          obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 (hcov hy.1)
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact absurd hyb hy.2
          · exact mem_iUnion₂.2 ⟨b, hb', hyb⟩)
      exact ⟨b, Finset.mem_insert_of_mem hb, U, hU, hUne, fun y hy => (hUV hy).1, hUb⟩

/-- An affine map takes weighted means to weighted means. -/
theorem affineMap_sum_smul {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (a : V →ᵃ[ℝ] W) {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∑ i, w i = 1)
    (x : ι → V) : a (∑ i, w i • x i) = ∑ i, w i • a (x i) := by
  have h : ∀ v, a v = a.linear v + a 0 := fun v => by rw [congrFun a.decomp v]; simp
  rw [h]
  simp only [map_sum, map_smul]
  simp only [h (x _), smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]

/-- A continuous map of the standard simplex that is locally a selection of affine maps is affine
on a small non-degenerate simplex in the interior, where the set of non-zero coordinates of its
values is constant. -/
theorem exists_affine_piece {ι : Type*} {k : ℕ} (hk : 0 < k) (F : stdSimplex ℝ (Fin k) → ι → ℝ)
    (T : Finset ι) (hT : ∀ x, ∀ v ∉ T, F x v = 0) (hF : Continuous F)
    (hPL : ∀ x, PL.IsAffineSelectionAt (Subtype.val : stdSimplex ℝ (Fin k) → Fin k → ℝ) F x) :
    ∃ (r : Fin k → stdSimplex ℝ (Fin k)) (u : Finset ι),
      (Matrix.of fun i j => (r i).1 j).det ≠ 0 ∧
      ∀ w ∈ stdSimplex ℝ (Fin k), ∃ x : stdSimplex ℝ (Fin k), (∀ i, 0 < x.1 i) ∧
        x.1 = ∑ i, w i • (r i).1 ∧ F x = ∑ i, w i • F (r i) ∧
        ∀ v, F x v ≠ 0 ↔ v ∈ u := by
  classical
  let U₀ : Set (stdSimplex ℝ (Fin k)) := {x | ∀ i, 0 < x.1 i}
  have hU₀ : IsOpen U₀ := by
    have : U₀ = ⋂ i, {x | 0 < x.1 i} := by ext x; simp [U₀]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let b : stdSimplex ℝ (Fin k) :=
    ⟨fun _ => (k : ℝ)⁻¹, fun _ => (inv_pos.2 hk').le, by simp [hk'.ne']⟩
  obtain ⟨nb, hnb, A, hA⟩ := hPL b
  obtain ⟨V, hVnb, hV, hbV⟩ := mem_nhds_iff.1 hnb
  have hcont : ∀ a : (Fin k → ℝ) →ᵃ[ℝ] (ι → ℝ),
      Continuous fun x : stdSimplex ℝ (Fin k) => a x.1 := fun a =>
    continuous_pi fun v => ((AffineMap.continuous_linear_iff.1
      ((LinearMap.proj v).comp a.linear).continuous_of_finiteDimensional :
      Continuous ((LinearMap.proj v).toAffineMap.comp a))).comp continuous_subtype_val
  obtain ⟨a, -, U, hU, hUne, hUV, hUa⟩ := exists_open_subset_of_subset_biUnion_closed A
    (fun a => {x | F x = a x.1}) (fun a _ => isClosed_eq hF (hcont a)) (V ∩ U₀) (hV.inter hU₀)
    ⟨b, hbV, fun i => by simp [b, hk]⟩ fun x hx => by
      obtain ⟨a, ha, hxa⟩ := hA x (hVnb hx.1)
      exact mem_iUnion₂.2 ⟨a, ha, hxa⟩
  let S : stdSimplex ℝ (Fin k) → Finset ι := fun x => T.filter fun v => F x v ≠ 0
  have hS : ∀ x v, v ∈ S x ↔ F x v ≠ 0 := fun x v => by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
    by_contra hv
    exact h (hT x v hv)
  obtain ⟨c, ⟨y, hyU, rfl⟩, hmax⟩ :=
    Set.Finite.exists_maximalFor Finset.card (S '' U)
      (T.powerset.finite_toSet.subset (Set.image_subset_iff.2 fun x _ =>
        Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))))
      (hUne.image S)
  have hW : IsOpen (U ∩ ⋂ v ∈ (S y : Set ι), {x | F x v ≠ 0}) :=
    hU.inter ((Finset.finite_toSet _).isOpen_biInter fun v _ =>
      isOpen_ne_fun ((continuous_apply v).comp hF) continuous_const)
  have hyW : y ∈ U ∩ ⋂ v ∈ (S y : Set ι), {x | F x v ≠ 0} :=
    ⟨hyU, mem_iInter₂.2 fun v hv => (hS y v).1 hv⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hyW)
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  let pt : ∀ w ∈ stdSimplex ℝ (Fin k), stdSimplex ℝ (Fin k) := fun w hw =>
    ⟨(1 - δ) • y.1 + δ • w, (convex_stdSimplex ℝ _) y.2 hw (by linarith) hδ0.le (by ring)⟩
  have hmem : ∀ w (hw : w ∈ stdSimplex ℝ (Fin k)),
      pt w hw ∈ U ∩ ⋂ v ∈ (S y : Set ι), {x | F x v ≠ 0} := fun w hw => by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hdiff : (pt w hw).1 - y.1 = δ • (w - y.1) := by
      simp only [pt]; module
    have h1 : ‖w - y.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      have h2 := mem_Icc_of_mem_stdSimplex hw i
      have h3 := mem_Icc_of_mem_stdSimplex y.2 i
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.sub_apply]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
    nlinarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  refine ⟨fun i => pt (Pi.single i 1) (single_mem_stdSimplex ℝ i), S y, ?_, fun w hw => ?_⟩
  · intro h0
    obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hj : ∀ j, (1 - δ) * y.1 j * (∑ i, c i) + δ * c j = 0 := fun j => by
      have := congrFun hc0 j
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply, pt, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true] at this
      linarith
    have hs : ∑ i, c i = 0 := by
      have := Finset.sum_congr rfl (fun j _ => hj j) (s₁ := (Finset.univ : Finset (Fin k)))
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, y.2.2, mul_one,
        Finset.sum_const_zero] at this
      linarith
    refine hc (funext fun j => ?_)
    have := hj j
    rw [hs] at this
    simpa [hδ0.ne'] using this
  · refine ⟨pt w hw, fun i => ?_, ?_, ?_, fun v => ?_⟩
    · exact (hUV (hmem w hw).1).2 i
    · simp only [pt, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw.2, one_smul]
      congr 1
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    · have hFa : ∀ x ∈ U, F x = a x.1 := fun x hx => hUa hx
      rw [hFa _ (hmem w hw).1]
      simp only [hFa _ (hmem _ (single_mem_stdSimplex ℝ _)).1]
      rw [← affineMap_sum_smul a w hw.2]
      congr 1
      simp only [pt, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw.2, one_smul]
      congr 1
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    · refine ⟨fun hv => ?_, fun hv => mem_iInter₂.1 (hmem w hw).2 v hv⟩
      by_contra hvu
      have hsub : S y ⊂ S (pt w hw) := Finset.ssubset_iff_subset_ne.2
        ⟨fun v' hv' => (hS _ v').2 (mem_iInter₂.1 (hmem w hw).2 v' hv'),
          fun he => hvu (he ▸ (hS _ v).2 hv)⟩
      have h1 := Finset.card_lt_card hsub
      have h2 := hmax (mem_image_of_mem S (hmem w hw).1) h1.le
      omega

end DefectTQFT

end
