import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polyhedral cones in a hyperplane of a real coordinate space

A polyhedral cone in the hyperplane `c ⬝ᵥ x = 0` of `ι → ℝ`, cut out by finitely many
inequalities `0 ≤ a ⬝ᵥ x`, spans the hyperplane as soon as it contains a point at which all
the inequalities are strict. In particular its span has codimension one.

## Main statements

* `Cluster.finrank_ker_dotProduct`: the hyperplane of a non-zero covector has codimension one.
* `Cluster.span_polyhedralCone`: a polyhedral cone with a strict point spans its hyperplane.
* `Cluster.finrank_span_polyhedralCone`: its span has codimension one.
* `Cluster.intrinsicFrontier_polyhedralCone`: its relative boundary is the set of its points at
  which one of the inequalities is an equality.
-/

namespace Cluster

open Matrix

/-- A point of a closed set `s` that contains the origin lies on the relative boundary of `s`
exactly when every neighbourhood of it meets the linear span of `s` outside `s`. -/
theorem mem_intrinsicFrontier_iff_of_zero_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (h0 : (0 : E) ∈ s) (hs : IsClosed s) {x : E} :
    x ∈ intrinsicFrontier ℝ s ↔
      x ∈ s ∧ ∀ U ∈ nhds x, ∃ y ∈ Submodule.span ℝ s, y ∈ U ∧ y ∉ s := by
  have hspan : ∀ y : E, y ∈ affineSpan ℝ s ↔ y ∈ Submodule.span ℝ s := by
    intro y
    have h := affineSpan_insert_zero (k := ℝ) s
    rw [Set.insert_eq_of_mem h0] at h
    exact Set.ext_iff.mp h y
  have hclosed : IsClosed ((↑) ⁻¹' s : Set (affineSpan ℝ s)) := hs.preimage continuous_subtype_val
  rw [mem_intrinsicFrontier]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hclosed.frontier_eq] at hy
    refine ⟨hy.1, fun U hU => ?_⟩
    by_contra hcon
    push Not at hcon
    apply hy.2
    rw [mem_interior_iff_mem_nhds]
    have hU' : (↑) ⁻¹' U ∈ nhds y := continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    filter_upwards [hU'] with z hz
    exact hcon z ((hspan z).mp z.2) hz
  · rintro ⟨hx, h⟩
    have hxs : x ∈ affineSpan ℝ s := subset_affineSpan ℝ s hx
    refine ⟨⟨x, hxs⟩, ?_, rfl⟩
    rw [hclosed.frontier_eq]
    refine ⟨hx, fun hint => ?_⟩
    rw [mem_interior_iff_mem_nhds, nhds_subtype_eq_comap, Filter.mem_comap] at hint
    obtain ⟨U, hU, hUs⟩ := hint
    obtain ⟨y, hy, hyU, hys⟩ := h U hU
    exact hys (hUs (a := ⟨y, (hspan y).mpr hy⟩) hyU)

variable {ι : Type*} [Fintype ι]

/-- The kernel of the functional `x ↦ c ⬝ᵥ x` is the hyperplane `c ⬝ᵥ x = 0`. -/
theorem coe_ker_dotProductBilin (c : ι → ℝ) :
    ((LinearMap.ker (dotProductBilin ℝ ℝ c) : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ)) =
      {x | c ⬝ᵥ x = 0} :=
  rfl

/-- The hyperplane of a non-zero covector has codimension one. -/
theorem finrank_ker_dotProduct {c : ι → ℝ} (hc : c ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (dotProductBilin ℝ ℝ c)) + 1 = Fintype.card ι := by
  have hsurj : LinearMap.range (dotProductBilin ℝ ℝ c) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    have hcc : c ⬝ᵥ c ≠ 0 := by
      intro h
      exact hc (dotProduct_self_eq_zero.mp h)
    refine ⟨(r / (c ⬝ᵥ c)) • c, ?_⟩
    rw [dotProductBilin_apply_apply, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc]
  have h := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℝ ℝ c)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- Finitely many strict inequalities at a point survive a small move in any direction. -/
theorem exists_pos_forall_dotProduct_nonneg (A : Finset (ι → ℝ)) (p y : ι → ℝ)
    (hp : ∀ a ∈ A, 0 < a ⬝ᵥ p) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ (p + ε • y) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert b A _ ih =>
    obtain ⟨ε, hε, h⟩ := ih fun a ha => hp a (Finset.mem_insert_of_mem ha)
    have hb : 0 < b ⬝ᵥ p := hp b (Finset.mem_insert_self b A)
    refine ⟨min ε (b ⬝ᵥ p / (1 + |b ⬝ᵥ y|)), lt_min hε (div_pos hb (by positivity)), ?_⟩
    have key : ∀ (a : ι → ℝ) (δ ε' : ℝ), 0 < δ → δ ≤ ε' → 0 < a ⬝ᵥ p →
        0 ≤ a ⬝ᵥ (p + ε' • y) → 0 ≤ a ⬝ᵥ (p + δ • y) := by
      intro a δ ε' hδ hδε hap h0
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h0 ⊢
      by_cases hy : 0 ≤ a ⬝ᵥ y
      · positivity
      · have hy' := not_le.mp hy
        nlinarith
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 : min ε (a ⬝ᵥ p / (1 + |a ⬝ᵥ y|)) ≤ a ⬝ᵥ p / (1 + |a ⬝ᵥ y|) := min_le_right _ _
      have h2 : 0 < min ε (a ⬝ᵥ p / (1 + |a ⬝ᵥ y|)) := lt_min hε (div_pos hb (by positivity))
      have h3 : a ⬝ᵥ p / (1 + |a ⬝ᵥ y|) * (1 + |a ⬝ᵥ y|) = a ⬝ᵥ p :=
        div_mul_cancel₀ _ (by positivity)
      have h4 : -|a ⬝ᵥ y| ≤ a ⬝ᵥ y := neg_abs_le _
      have h5 : 0 ≤ |a ⬝ᵥ y| := abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h1 h5]
    · exact key a _ ε (lt_min hε (div_pos hb (by positivity))) (min_le_left _ _)
        (hp a (Finset.mem_insert_of_mem ha)) (h a ha)

/-- A polyhedral cone in the hyperplane of `c` that contains a point at which all its
inequalities are strict spans the hyperplane. -/
theorem span_polyhedralCone (c : ι → ℝ) (A : Finset (ι → ℝ)) {p : ι → ℝ} (hpc : c ⬝ᵥ p = 0)
    (hp : ∀ a ∈ A, 0 < a ⬝ᵥ p) :
    Submodule.span ℝ {x : ι → ℝ | c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x} =
      LinearMap.ker (dotProductBilin ℝ ℝ c) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact hx.1
  · intro y hy
    have hy' : c ⬝ᵥ y = 0 := hy
    obtain ⟨ε, hε, h⟩ := exists_pos_forall_dotProduct_nonneg A p y hp
    have hp' : p ∈ Submodule.span ℝ {x : ι → ℝ | c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x} :=
      Submodule.subset_span ⟨hpc, fun a ha => (hp a ha).le⟩
    have hq : p + ε • y ∈ Submodule.span ℝ {x : ι → ℝ | c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x} := by
      refine Submodule.subset_span ⟨?_, h⟩
      rw [dotProduct_add, dotProduct_smul, hpc, hy', smul_zero, add_zero]
    have hεy := Submodule.sub_mem _ hq hp'
    rw [add_sub_cancel_left] at hεy
    have := Submodule.smul_mem _ ε⁻¹ hεy
    rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at this

/-- The span of a polyhedral cone in the hyperplane of a non-zero covector `c` that contains
a point at which all its inequalities are strict has codimension one. -/
theorem finrank_span_polyhedralCone {c : ι → ℝ} (hc : c ≠ 0) (A : Finset (ι → ℝ)) {p : ι → ℝ}
    (hpc : c ⬝ᵥ p = 0) (hp : ∀ a ∈ A, 0 < a ⬝ᵥ p) :
    Module.finrank ℝ (Submodule.span ℝ {x : ι → ℝ | c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x}) + 1 =
      Fintype.card ι := by
  rw [span_polyhedralCone c A hpc hp]
  exact finrank_ker_dotProduct hc

/-- The relative boundary of a polyhedral cone in the hyperplane of `c` that contains a point
at which all its inequalities are strict: the points of the cone at which one of the
inequalities is an equality. -/
theorem intrinsicFrontier_polyhedralCone (c : ι → ℝ) (A : Finset (ι → ℝ)) {p : ι → ℝ}
    (hpc : c ⬝ᵥ p = 0) (hp : ∀ a ∈ A, 0 < a ⬝ᵥ p) :
    intrinsicFrontier ℝ {x : ι → ℝ | c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x} =
      {x | (c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x) ∧ ∃ a ∈ A, a ⬝ᵥ x = 0} := by
  have hcont : ∀ a : ι → ℝ, Continuous fun x : ι → ℝ => a ⬝ᵥ x := by
    intro a
    unfold dotProduct
    fun_prop
  have h0 : (0 : ι → ℝ) ∈ {x : ι → ℝ | c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x} := by
    simp
  have hclosed : IsClosed {x : ι → ℝ | c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x} := by
    have : {x : ι → ℝ | c ⬝ᵥ x = 0 ∧ ∀ a ∈ A, 0 ≤ a ⬝ᵥ x} =
        {x | c ⬝ᵥ x = 0} ∩ ⋂ a ∈ A, {x | 0 ≤ a ⬝ᵥ x} := by
      ext x
      simp
    rw [this]
    exact (isClosed_eq (hcont c) continuous_const).inter
      (isClosed_biInter fun a _ => isClosed_le continuous_const (hcont a))
  ext x
  rw [mem_intrinsicFrontier_iff_of_zero_mem h0 hclosed, span_polyhedralCone c A hpc hp]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    by_contra hcon
    push Not at hcon
    have hpos : ∀ a ∈ A, 0 < a ⬝ᵥ x := fun a ha => lt_of_le_of_ne (hx.2 a ha) (Ne.symm (hcon a ha))
    have hU : (⋂ a ∈ A, {y : ι → ℝ | 0 < a ⬝ᵥ y}) ∈ nhds x := by
      rw [Filter.biInter_finset_mem]
      intro a ha
      exact (isOpen_lt continuous_const (hcont a)).mem_nhds (hpos a ha)
    obtain ⟨y, hy, hyU, hys⟩ := h _ hU
    apply hys
    refine ⟨hy, fun a ha => ?_⟩
    have := Set.mem_iInter₂.mp hyU a ha
    exact le_of_lt this
  · rintro ⟨hx, a, ha, hax⟩
    refine ⟨hx, fun U hU => ?_⟩
    have hlim : Filter.Tendsto (fun ε : ℝ => x - ε • p) (nhds 0) (nhds x) := by
      have : Continuous fun ε : ℝ => x - ε • p := by fun_prop
      simpa using this.tendsto 0
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), x - ε • p ∈ U :=
      (hlim.mono_left nhdsWithin_le_nhds) hU
    obtain ⟨ε, hεU, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨x - ε • p, ?_, hεU, ?_⟩
    · change c ⬝ᵥ (x - ε • p) = 0
      rw [dotProduct_sub, dotProduct_smul, hx.1, hpc]
      simp
    · rintro ⟨-, h2⟩
      have := h2 a ha
      rw [dotProduct_sub, dotProduct_smul, hax, smul_eq_mul] at this
      have h3 : 0 < ε * (a ⬝ᵥ p) := mul_pos hε (hp a ha)
      linarith

end Cluster
