import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTrivialityRealInfinity

namespace LemmaFiveFourSanity

open Bundle Topology
open scoped BO.universalBundle OrientedGrassmannian.Tautological

/-- The line `ℝeᵢ` spanned by a standard basis vector of `ℝ^∞` has dimension `1`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Quick, Math 231b, Lecture 11, §11.2.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem rank_line (i : ℕ) :
    Module.rank ℝ (ℝ ∙ RealInfinity.unitVector i) = ((1 : ℕ) : Cardinal) := by
  rw [← Module.finrank_eq_rank, finrank_span_singleton (Finsupp.single_ne_zero.2 one_ne_zero)]

/-- The line `ℝe₀` of `ℝ^∞`. -/
local notation "L₀" => (Subtype.mk (ℝ ∙ RealInfinity.unitVector 0) (rank_line 0) : BO 1)

/-- The line `ℝe₁` of `ℝ^∞`. -/
local notation "L₁" => (Subtype.mk (ℝ ∙ RealInfinity.unitVector 1) (rank_line 1) : BO 1)

/-- Check (a): `γⁿ` over `G_n(ℝ^∞)` is a fibre bundle with model fibre `ℝⁿ`, unconditionally.

Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Moore, Lecture Notes on Seiberg-Witten Invariants; Benedetti, Lectures on Differential
Topology, arXiv:1907.10297.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
example (n : ℕ) : Nonempty (FiberBundle (EuclideanSpace ℝ (Fin n))
    (Grassmannian.Tautological ℝ RealInfinity n)) := ⟨inferInstance⟩

/-- Check (a), oriented: `γ̃ⁿ` over `G̃_n(ℝ^∞)` is a fibre bundle, by the pullback.

Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Moore, Lecture Notes on Seiberg-Witten Invariants; Benedetti, Lectures on Differential
Topology, arXiv:1907.10297.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
example (n : ℕ) : Nonempty (FiberBundle (EuclideanSpace ℝ (Fin n))
    (OrientedGrassmannian.Tautological RealInfinity n)) := ⟨inferInstance⟩

/-- `γⁿ` over `G_n(ℝ^∞)` is a real vector bundle.

Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Moore, Lecture Notes on Seiberg-Witten Invariants; Benedetti, Lectures on Differential
Topology, arXiv:1907.10297.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
example (n : ℕ) : Nonempty (VectorBundle ℝ (EuclideanSpace ℝ (Fin n))
    (Grassmannian.Tautological ℝ RealInfinity n)) := ⟨inferInstance⟩

/-- `e₁` is orthogonal to the line `ℝe₀`: it lies in the kernel of the projection onto `ℝe₀`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Quick, Math 231b, Lecture 11, §11.2.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem orthProj_unitVector_one :
    RealInfinity.orthProj (ℝ ∙ RealInfinity.unitVector 0) (RealInfinity.unitVector 1) = 0 := by
  have h := (BO.mem_ker_orthProj_iff L₀ (RealInfinity.unitVector 1)).2 fun w hw ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, smul_eq_mul, RealInfinity.form_apply]
    simp only [RealInfinity.unitVector, mul_eq_zero]
    rw [Finsupp.sum_single_index (by rw [zero_mul]), one_mul]
    exact Or.inr (Finsupp.single_eq_of_ne (by norm_num))
  exact h

/-- The projection of `e₀ + e₁` onto the line `ℝe₀` is `e₀`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Quick, Math 231b, Lecture 11, §11.2.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem orthProj_unitVector_add :
    (RealInfinity.orthProj (ℝ ∙ RealInfinity.unitVector 0)
      (RealInfinity.unitVector 0 + RealInfinity.unitVector 1) : RealInfinity) =
      RealInfinity.unitVector 0 := by
  rw [map_add, orthProj_unitVector_one, add_zero]
  exact RealInfinity.orthProj_of_mem _ (Submodule.mem_span_singleton_self _)

/-- The line `ℝe₁` is not in the base set of the chart at `ℝe₀`: it is orthogonal to `ℝe₀`
(under a different reading of the base set it would belong to it).

Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem line_one_not_mem_chartBase : L₁ ∉ BO.chartBase L₀ := by
  intro h
  have hm : RealInfinity.unitVector 1 ∈ (L₁).1 ⊓ LinearMap.ker
      (RealInfinity.orthProj (L₀).1 : RealInfinity →ₗ[ℝ] (L₀).1) :=
    Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self _, orthProj_unitVector_one⟩
  rw [show (L₁).1 ⊓ _ = ⊥ from h, Submodule.mem_bot] at hm
  exact (Finsupp.single_ne_zero.2 one_ne_zero) hm

/-- The line `ℝe₀` lies in the base set of its own chart; the base set is open.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem line_zero_chartBase : L₀ ∈ BO.chartBase L₀ ∧ IsOpen (BO.chartBase L₀) :=
  ⟨BO.mem_chartBase_self _, BO.isOpen_chartBase _⟩

/-- The frame `(e₁)` lies over `ℝe₁`, outside the base set at `ℝe₀`: its frame matrix is
singular (its projection onto `ℝe₀` is `0`).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem frameMatrix_unitVector_one_det :
    (BO.frameMatrix L₀ ![RealInfinity.unitVector 1]).det = 0 := by
  rw [Matrix.det_fin_one]
  simp [BO.frameMatrix, orthProj_unitVector_one]

/-- The identification of `ℝe₀` with `ℝ¹` sends `e₀` to a nonzero vector.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem chartEquiv_unitVector_ne_zero :
    BO.chartEquiv L₀ ⟨RealInfinity.unitVector 0, Submodule.mem_span_singleton_self _⟩ ≠ 0 := by
  rw [Ne, ContinuousLinearEquiv.map_eq_zero_iff]
  intro h
  exact (Finsupp.single_ne_zero.2 one_ne_zero) (congrArg Subtype.val h)

/-- `e₀ + e₁ ≠ 0` in `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem unitVector_add_ne_zero :
    RealInfinity.unitVector 0 + RealInfinity.unitVector 1 ≠ 0 := by
  intro h
  have h1 : RealInfinity.unitVector 1 = -RealInfinity.unitVector 0 :=
    eq_neg_of_add_eq_zero_right h
  have h2 := congrArg Subtype.val orthProj_unitVector_one
  rw [h1, map_neg, Submodule.coe_neg,
    RealInfinity.orthProj_of_mem _ (Submodule.mem_span_singleton_self _),
    ZeroMemClass.coe_zero, neg_eq_zero] at h2
  exact Finsupp.single_ne_zero.2 one_ne_zero h2

/-- The line `ℝ(e₀ + e₁)` has dimension `1`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem rank_line_diag :
    Module.rank ℝ (ℝ ∙ (RealInfinity.unitVector 0 + RealInfinity.unitVector 1)) =
      ((1 : ℕ) : Cardinal) := by
  rw [← Module.finrank_eq_rank, finrank_span_singleton unitVector_add_ne_zero]

/-- The line `ℝ(e₀ + e₁)` of `ℝ^∞`. -/
local notation "L₀₁" => (Subtype.mk (ℝ ∙ (RealInfinity.unitVector 0 + RealInfinity.unitVector 1))
  rank_line_diag : BO 1)

/-- The tilted line `ℝ(e₀ + e₁)` lies in the base set of the chart at `ℝe₀`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem diag_mem_chartBase : L₀₁ ∈ BO.chartBase L₀ := by
  refine eq_bot_iff.2 fun y hy ↦ ?_
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy1
  rw [LinearMap.mem_ker] at hy2
  have h2 : (RealInfinity.orthProj (ℝ ∙ RealInfinity.unitVector 0)
      (a • (RealInfinity.unitVector 0 + RealInfinity.unitVector 1)) : RealInfinity) = 0 :=
    congrArg Subtype.val hy2
  rw [map_smul, Submodule.coe_smul, orthProj_unitVector_add, smul_eq_zero] at h2
  rw [Submodule.mem_bot]
  rcases h2 with ha | he
  · rw [ha, zero_smul]
  · exact absurd he (Finsupp.single_ne_zero.2 one_ne_zero)

/-- In the print's words: the tilted line `ℝ(e₀ + e₁)` projects onto `ℝe₀`, and the orthogonal
line `ℝe₁` does not.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Quick, Math 231b, Lecture 11, §11.2.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem diag_projects_onto :
    (Function.Surjective fun y : (L₀₁).1 ↦ RealInfinity.orthProj (L₀).1 (y : RealInfinity)) ∧
      ¬ Function.Surjective fun y : (L₁).1 ↦ RealInfinity.orthProj (L₀).1 (y : RealInfinity) :=
  ⟨(BO.mem_chartBase_iff_surjective L₀ L₀₁).1 diag_mem_chartBase,
    fun h ↦ line_one_not_mem_chartBase ((BO.mem_chartBase_iff_surjective L₀ L₁).2 h)⟩

/-- The inverse chart at `ℝe₀`, over the tilted line `ℝ(e₀ + e₁)`, sends the coordinates of `e₀`
to `e₀ + e₁`: the vector of the line that projects to `e₀` (not `e₀` itself).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem chartInvFun_diag :
    ((BO.chartInvFun L₀ (L₀₁, BO.chartEquiv L₀
      ⟨RealInfinity.unitVector 0, Submodule.mem_span_singleton_self _⟩)).2 : RealInfinity) =
      RealInfinity.unitVector 0 + RealInfinity.unitVector 1 :=
  BO.chartInvFun_eq_of_mem L₀ _ diag_mem_chartBase _ (Submodule.mem_span_singleton_self _) (by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Subtype.ext orthProj_unitVector_add)

/-- The chart at `ℝe₀` sends the point `e₀ + e₁` of the fibre over `ℝ(e₀ + e₁)` to the
coordinates of `e₀`: the fibre coordinate is the orthogonal projection.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.4; §1.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem chart_diag :
    (BO.chart L₀ (TotalSpace.mk L₀₁ ⟨_, Submodule.mem_span_singleton_self _⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1))).2 =
      BO.chartEquiv L₀ ⟨RealInfinity.unitVector 0, Submodule.mem_span_singleton_self _⟩ :=
  congrArg (BO.chartEquiv L₀) (Subtype.ext orthProj_unitVector_add)

/-- The coordinate change between the charts of the vector bundle `γ¹` at `ℝe₀` and at
`ℝ(e₀ + e₁)` is continuous on the overlap of their base sets.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Moore, Lecture Notes on Seiberg-Witten Invariants; Benedetti, Lectures on Differential
Topology, arXiv:1907.10297.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem continuousOn_coordChange_diag :
    ContinuousOn (fun b ↦ (Trivialization.coordChangeL ℝ
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1) L₀)
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1) L₀₁) b :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1) L₀).baseSet ∩
        (trivializationAt (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1) L₀₁).baseSet) :=
  continuousOn_coordChange ℝ _ _

end LemmaFiveFourSanity
