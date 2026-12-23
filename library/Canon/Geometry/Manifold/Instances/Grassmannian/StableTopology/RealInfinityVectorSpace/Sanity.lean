import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.RealInfinityVectorSpace

noncomputable section

namespace RealInfinityVectorSpaceSanity

open Filter Topology RealInfinity

open scoped RealInfinity

/-- The basis vector `a • eᵢ` of `ℝ^∞` (the sequence with `a` at place `i`, zero elsewhere).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of direct limit Lie theory, arXiv:math/0403093, 1.8.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
def e (i : ℕ) (a : ℝ) : RealInfinity :=
  Finsupp.single i a

/-- The coordinates of `a • eᵢ`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of direct limit Lie theory, arXiv:math/0403093, 1.8.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem e_apply (i : ℕ) (a : ℝ) (j : ℕ) : e i a j = if i = j then a else 0 :=
  Finsupp.single_apply

/-- `a • eᵢ` lies in the stage `ℝⁱ⁺¹`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of direct limit Lie theory, arXiv:math/0403093, 1.8.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem e_mem_stage {i k : ℕ} (h : i < k) (a : ℝ) : e i a ∈ stage k := fun j hj ↦ by
  rw [e_apply, if_neg (by omega)]

example : ContinuousAdd RealInfinity := inferInstance
example : ContinuousSMul ℝ RealInfinity := inferInstance
example : IsTopologicalAddGroup RealInfinity := inferInstance
example : T2Space RealInfinity := inferInstance

/-- The quotient map `V₂(ℝ^∞) → G₂(ℝ^∞)` (a frame to its span) is open: the openness lemma for
real topological vector spaces applies to `ℝ^∞` since addition and scalar multiplication are
continuous.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpenMap_span_two :
    IsOpenMap (StiefelManifold.span (K := ℝ) (V := RealInfinity) (n := 2)) :=
  Grassmannian.isOpenMap_span

/-- Scalar multiplication is jointly continuous: `(1 / (n + 1)) • (e₀ + e₅) → 0`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of direct limit Lie theory, arXiv:math/0403093, 1.8.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem tendsto_smul_e :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • (e 0 1 + e 5 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := h.smul_const (e 0 1 + e 5 1)
  rwa [zero_smul] at this

/-- Addition is jointly continuous: the sum of two sequences tending to `e₀` and `e₁` tends to
`e₀ + e₁`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of direct limit Lie theory, arXiv:math/0403093, 1.8.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem tendsto_add_e :
    Tendsto (fun n : ℕ ↦ (e 0 1 + (1 / ((n : ℝ) + 1)) • e 7 1) + (e 1 1 - (1 / ((n : ℝ) + 1)) •
      e 3 1)) atTop (𝓝 (e 0 1 + e 1 1)) := by
  have h : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (h.smul_const (e 7 1)).const_add (e 0 1)
  have h2 := (h.smul_const (e 3 1)).const_sub (e 1 1)
  rw [zero_smul, add_zero] at h1
  rw [zero_smul, sub_zero] at h2
  exact h1.add h2

/-- `ℝ^∞` is Hausdorff: `e₀` and `e₁` have disjoint open neighbourhoods.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner, Fundamentals of direct limit Lie theory, arXiv:math/0403093, 1.8.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem separated_e₀_e₁ : ∃ U V : Set RealInfinity, IsOpen U ∧ IsOpen V ∧ e 0 1 ∈ U ∧
    e 1 1 ∈ V ∧ Disjoint U V := by
  refine t2_separation fun h ↦ ?_
  have := congrArg (fun x : RealInfinity ↦ x 0) h
  simp only [e_apply, if_neg (by omega : (1 : ℕ) ≠ 0)] at this
  exact one_ne_zero this

/-- `e₀` is not in the unit box about `0` (its first coordinate is `1`, not `< 1`).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem e_zero_not_mem_box : e 0 1 ∉ box 0 fun _ ↦ 1 := by
  intro h
  have := h 0
  rw [e_apply, if_pos rfl, zero_apply', sub_zero, abs_one] at this
  exact lt_irrefl _ this

/-- `½ e₃` is in the unit box about `0`, but not in the box with sides `1 / (i + 1)` (its
coordinate at place `3` is `1 / 2`, which is too large for the side `1 / 4` there).

Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem half_e_three_mem_box :
    e 3 (1 / 2) ∈ box 0 (fun _ ↦ 1) ∧ e 3 (1 / 2) ∉ box 0 fun i ↦ 1 / ((i : ℝ) + 1) := by
  refine ⟨fun i ↦ ?_, fun h ↦ ?_⟩
  · rw [e_apply, zero_apply', sub_zero]
    split_ifs <;> norm_num
  · have := h 3
    rw [e_apply, if_pos rfl, zero_apply', sub_zero] at this
    norm_num at this

/-- The box with shrinking sides `1 / (i + 1)` is a neighbourhood of `0` in `ℝ^∞` (it is not one in
the product topology of `ℝ^ℕ`): an application of the box basis at a concrete input.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Corollary 5.7 and Proposition 4.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem shrinkingBox_mem_nhds : box 0 (fun i ↦ 1 / ((i : ℝ) + 1)) ∈ 𝓝 (0 : RealInfinity) :=
  hasBasis_nhds_zero.mem_of_mem fun i ↦ by positivity

/-- The open unit ball `{z | ⟪z, z⟫ < 1}` of the standard form contains a box about `0`: the box
lemma applied at a concrete open set.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Corollary 5.7 and Proposition 4.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem exists_box_subset_unitBall :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ box 0 ε ⊆ {z : RealInfinity | form z z < 1} :=
  exists_box_subset (isOpen_lt continuous_form_self continuous_const) (by simp)

/-- `⟪2e₀ + 3e₁, 5e₀ + 7e₁⟫ = 2·5 + 3·7 = 31`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem form_value : form (e 0 2 + e 1 3) (e 0 5 + e 1 7) = 31 := by
  have hk : e 0 2 + e 1 3 ∈ stage 2 :=
    add_mem_stage (e_mem_stage (by omega) 2) (e_mem_stage (by omega) 3)
  rw [form_eq_sum_range hk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_apply', e_apply]
  norm_num

/-- The set `⟪x, y⟫ < 1` is open: an application of the joint
continuity of the form.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpen_form_lt_one :
    IsOpen {p : RealInfinity × RealInfinity | form p.1 p.2 < 1} :=
  isOpen_lt continuous_form continuous_const

/-- The line `X = ℝ (e₀ + e₁)` in `ℝ^∞`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
abbrev X : Submodule ℝ RealInfinity := ℝ ∙ (e 0 1 + e 1 1)

/-- The orthogonal projection of `e₀` onto the line through `e₀ + e₁` is `½ (e₀ + e₁)`, not the
coordinate truncation (which would be `0` or `e₀`).


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem orthProj_e_zero :
    (orthProj X (e 0 1) : RealInfinity) = (1 / 2 : ℝ) • (e 0 1 + e 1 1) := by
  refine orthProj_eq_of_forall X _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hk : (1 / 2 : ℝ) • (e 0 1 + e 1 1) ∈ stage 2 :=
    smul_mem_stage _ (add_mem_stage (e_mem_stage (by omega) 1) (e_mem_stage (by omega) 1))
  rw [form_eq_sum_range hk, form_eq_sum_range (e_mem_stage (by omega : 0 < 2) 1)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_apply', smul_apply', e_apply]
  norm_num
  ring

/-- The Gram map of the line through `e₀ + e₁` vanishes at `e₂` (orthogonal to the line) and not
at `e₀`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem gramMap_values : gramMap X (e 2 1) = 0 ∧ gramMap X (e 0 1) ≠ 0 := by
  constructor
  · funext j
    rw [gramMap_apply]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Module.finBasis ℝ X j).2
    rw [← hc, form_eq_sum_range (e_mem_stage (by omega : 2 < 3) 1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_apply', smul_apply', e_apply]
    norm_num
  · intro h
    have hp := gramMap_orthProj X (e 0 1)
    rw [h] at hp
    have hz : ((gramEquiv X) (orthProj X (e 0 1))) = 0 := hp
    have h0 : orthProj X (e 0 1) = 0 := (gramEquiv X).map_eq_zero_iff.1 hz
    have := orthProj_e_zero
    rw [h0] at this
    have h1 := congrArg (fun x : RealInfinity ↦ x 0) this
    simp only [Submodule.coe_zero, zero_apply', smul_apply', add_apply', e_apply] at h1
    norm_num at h1

/-- The Gram isomorphism of the line through `e₀ + e₁` does not vanish at `e₀ + e₁`.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem gramEquiv_ne_zero :
    gramEquiv X ⟨e 0 1 + e 1 1, Submodule.mem_span_singleton_self _⟩ ≠ 0 := by
  intro h
  have h0 := (gramEquiv X).map_eq_zero_iff.1 h
  have := congrArg (fun x : X ↦ (x : RealInfinity) 0) h0
  simp only [add_apply', e_apply, Submodule.coe_zero, zero_apply'] at this
  norm_num at this

/-- The orthogonal projection onto the line is continuous and fixes the line.


Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §1, p. 1-26, Example
(finite topology).
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem orthProj_line : Continuous (orthProj X) ∧
    (orthProj X (e 0 1 + e 1 1) : RealInfinity) = e 0 1 + e 1 1 :=
  ⟨(orthProj X).continuous, orthProj_of_mem X (Submodule.mem_span_singleton_self _)⟩

end RealInfinityVectorSpaceSanity
