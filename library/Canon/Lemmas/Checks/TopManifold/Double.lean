/-
A manifold as a submanifold of its double, after Friedl–Nagel–Orson–Powell, Proposition 2.6.
-/
import Canon.Lemmas.FoxMilnor.DoubleChart
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.TwoPieceChart
import Canon.TopManifold.Double

/-!
# A manifold is a submanifold of its double

Let `M` be a manifold with boundary and let `N` be two copies of `M` glued along the boundary.  A
chart of `M` in the half-space extends, by reflection, to a chart of `N` in `ℝⁿ` which carries the
first copy of `M` to the half-space.  So the first copy is a submanifold of `N` of full dimension,
with charts of type (γ) at the boundary points of `M`.  It is a proper submanifold only if `M` has
no boundary.

## Main results

* `Checks.TopManifold.isTopologicalManifold_double`: the double is a manifold.
* `Checks.TopManifold.isSubmanifold_range_double`: a manifold is a submanifold of its double.
* `Checks.TopManifold.isProperSubmanifold_range_double_iff`: it is a proper submanifold exactly if
  it has no boundary.
-/

open FoxMilnor Set Topology TopManifold

namespace Checks.TopManifold

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {j₁ j₂ : M → N}

/-- A point of the half-space is the fold of its reflection. -/
theorem absZero_flipZero_coe (u : EuclideanHalfSpace n) : absZero (flipZero u.1) = u :=
  (absZero_flipZero u.1).trans (absZero_coe u)

/-- A point of the lower half is the reflection of its fold. -/
theorem flipZero_absZero {v : EuclideanSpace ℝ (Fin n)} (h : v 0 ≤ 0) :
    flipZero (absZero v).1 = v := by
  change setZeroth (setZeroth v |v 0|) (-setZeroth v |v 0| 0) = v
  rw [setZeroth_setZeroth, setZeroth_apply_zero, abs_of_nonpos h, neg_neg, setZeroth_self]

/-- **The double of a chart.**  A chart of `M` in the closed half-space gives a chart of the double
in `ℝⁿ`, which carries the first copy of `M` to the half-space. -/
theorem exists_chart_double (h : IsGluedDouble n j₁ j₂)
    (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M} (hx : x ∈ Φ.source) :
    ∃ Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), j₁ x ∈ Ψ.source ∧
      Ψ (j₁ x) = (Φ x).1 ∧ Ψ '' (Ψ.source ∩ range j₁) = Ψ.target ∩ {y | 0 ≤ y 0} := by
  classical
  obtain ⟨h₁, h₂, hc, hj⟩ := h
  let P : Set (EuclideanSpace ℝ (Fin n)) := absZero ⁻¹' Φ.target
  have hP : IsOpen P := Φ.open_target.preimage continuous_absZero
  let φ : P → N := fun p =>
    if 0 ≤ p.1 0 then j₁ (Φ.symm (absZero p.1)) else j₂ (Φ.symm (absZero p.1))
  have hcoord : Continuous fun p : P => p.1 0 :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin n) => v 0).comp continuous_subtype_val
  let P₁ : Set P := {p | 0 ≤ p.1 0}
  let P₂ : Set P := {p | p.1 0 ≤ 0}
  have hP₁ : IsClosed P₁ := isClosed_le continuous_const hcoord
  have hP₂ : IsClosed P₂ := isClosed_le hcoord continuous_const
  have hcov : P₁ ∪ P₂ = univ := eq_univ_of_forall fun p => le_total 0 (p.1 0)
  -- a point of the target lies in the image of the boundary exactly when its height vanishes
  have hbd : ∀ p : P, Φ.symm (absZero p.1) ∈ boundary n M ↔ p.1 0 = 0 := by
    intro p
    rw [mem_boundary_iff_of_mem_source Φ (Φ.map_target p.2), Φ.right_inv p.2]
    rw [coe_absZero_apply_zero, abs_eq_zero]
  -- each half of the domain is the target of the chart
  let e₁ : P₁ ≃ₜ Φ.symm.source :=
    { toFun := fun p => ⟨absZero p.1.1, p.1.2⟩
      invFun := fun u => ⟨⟨u.1.1, by
        change absZero u.1.1 ∈ Φ.target
        have : absZero u.1.1 = u.1 := Subtype.ext (coe_absZero_of_nonneg u.1.2)
        rw [this]
        exact u.2⟩, u.1.2⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (coe_absZero_of_nonneg p.2))
      right_inv := fun u => Subtype.ext (Subtype.ext (coe_absZero_of_nonneg u.1.2))
      continuous_toFun := Continuous.subtype_mk
        (continuous_absZero.comp (continuous_subtype_val.comp continuous_subtype_val)) _
      continuous_invFun := by
        exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let e₂ : P₂ ≃ₜ Φ.symm.source :=
    { toFun := fun p => ⟨absZero p.1.1, p.1.2⟩
      invFun := fun u => ⟨⟨flipZero u.1.1, by
        change absZero _ ∈ Φ.target
        rw [absZero_flipZero_coe]
        exact u.2⟩, by
        change flipZero u.1.1 0 ≤ 0
        rw [flipZero_apply_zero]
        exact neg_nonpos.2 u.1.2⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (flipZero_absZero p.2))
      right_inv := fun u => Subtype.ext (absZero_flipZero_coe u.1)
      continuous_toFun := Continuous.subtype_mk
        (continuous_absZero.comp (continuous_subtype_val.comp continuous_subtype_val)) _
      continuous_invFun := by
        refine (Continuous.subtype_mk ?_ _).subtype_mk _
        exact continuous_flipZero.comp (continuous_subtype_val.comp continuous_subtype_val) }
  have hψ₁ : IsOpenEmbedding fun p : P₁ => Φ.symm (absZero p.1.1) :=
    Φ.symm.isOpenEmbedding_restrict.comp e₁.isOpenEmbedding
  have hψ₂ : IsOpenEmbedding fun p : P₂ => Φ.symm (absZero p.1.1) :=
    Φ.symm.isOpenEmbedding_restrict.comp e₂.isOpenEmbedding
  have hφ₂ : ∀ p : P, p.1 0 ≤ 0 → φ p = j₂ (Φ.symm (absZero p.1)) := by
    intro p hp
    by_cases h0 : 0 ≤ p.1 0
    · refine (if_pos h0).trans ?_
      exact (hj _ _).2 ⟨rfl, (hbd p).2 (le_antisymm hp h0)⟩
    · exact if_neg h0
  have hm₁ : ∀ p : P, φ p ∈ range j₁ → p ∈ P₁ := by
    rintro p ⟨z, hz⟩
    by_contra h0
    have h0' : p.1 0 ≤ 0 := le_of_not_ge h0
    rw [hφ₂ p h0'] at hz
    obtain ⟨rfl, hb⟩ := (hj _ _).1 hz
    exact h0 ((hbd p).1 hb).ge
  have hm₂ : ∀ p : P, φ p ∈ range j₂ → p ∈ P₂ := by
    rintro p ⟨z, hz⟩
    by_contra h0
    have h0' : 0 ≤ p.1 0 := le_of_not_ge h0
    have hφ : φ p = j₁ (Φ.symm (absZero p.1)) := if_pos h0'
    rw [hφ] at hz
    exact h0 ((hbd p).1 ((hj _ _).1 hz.symm).2).le
  have hφ : IsOpenEmbedding φ :=
    isOpenEmbedding_of_two_pieces h₁ h₂ hc hP₁ hP₂ hcov hψ₁ hψ₂ (fun p => if_pos p.2)
      (fun p => hφ₂ p.1 p.2) hm₁ hm₂
  -- the point, and the inclusion of the domain as a chart
  have hx0 : 0 ≤ (Φ x).1 0 := (Φ x).2
  have hfx : absZero (Φ x).1 = Φ x := Subtype.ext (coe_absZero_of_nonneg hx0)
  let p₀ : P := ⟨(Φ x).1, by
    change absZero (Φ x).1 ∈ Φ.target
    rw [hfx]
    exact Φ.map_source hx⟩
  have hp₀ : φ p₀ = j₁ x := by
    refine (if_pos hx0).trans ?_
    change j₁ (Φ.symm (absZero (Φ x).1)) = j₁ x
    rw [hfx, Φ.left_inv hx]
  have : Nonempty P := ⟨p₀⟩
  let ι := hP.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : P → _)
  have hι : ι '' (ι.source ∩ φ ⁻¹' range j₁) = ι.target ∩ {y | 0 ≤ y 0} := by
    ext y
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨ι.map_source (mem_univ p), hm₁ p hp⟩
    · rintro ⟨hy, hy0⟩
      have hyP : y ∈ P := by simpa [ι] using hy
      exact ⟨⟨y, hyP⟩, ⟨mem_univ _, _, (if_pos hy0).symm⟩, rfl⟩
  obtain ⟨Ψ, hs, hv, -, hΨ⟩ := exists_chart_of_isOpenEmbedding hφ ι (mem_univ p₀) hι
  rw [hp₀] at hs hv
  exact ⟨Ψ, hs, hv, hΨ⟩

/-- The double of a manifold with boundary is a manifold. -/
theorem isTopologicalManifold_double (hM : IsTopologicalManifold n M) (h : IsGluedDouble n j₁ j₂) :
    IsTopologicalManifold n N := by
  have hch := exists_chart_of_glued hM.exists_halfSpace_chart h.1 h.2.1 h.2.2.1 h.2.2.2
  have : T2Space M := hM.t2Space
  have : SecondCountableTopology M := hM.secondCountableTopology
  refine ⟨?_, GluedCopies.t2Space h.1 h.2.1 h.2.2.1 fun x y hxy => ((h.2.2.2 x y).1 hxy).1,
    fun p => Or.inl (hch p)⟩
  choose Ψ hΨ using hch
  have hL : IsLindelof (univ : Set N) := by
    rw [← h.2.2.1]
    exact (isLindelof_range h.1.continuous).union (isLindelof_range h.2.1.continuous)
  obtain ⟨t, htc, ht⟩ := hL.elim_countable_subcover (fun p => (Ψ p).source)
    (fun p => (Ψ p).open_source) fun p _ => mem_iUnion.2 ⟨p, hΨ p⟩
  have : Countable t := htc.to_subtype
  have : ∀ i : t, SecondCountableTopology (Ψ i).source :=
    fun i => (Ψ i).toHomeomorphSourceTarget.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : t => (Ψ i).source) (fun i => (Ψ i).open_source) (eq_univ_of_forall fun p => ?_)
  obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hp⟩

/-- At an interior point of `M` the first copy of `M` in its double has a chart of type (α). -/
theorem hasFlatChartAt_range_double (hM : IsTopologicalManifold n M) (h : IsGluedDouble n j₁ j₂)
    {x : M} (hx : x ∉ boundary n M) : HasFlatChartAt n n (range j₁) (j₁ x) := by
  obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart x
  obtain ⟨Ψ, hs, hv, hΨ⟩ := exists_chart_double h Φ hΦ
  have hpos : 0 < Ψ (j₁ x) 0 := by
    rw [hv]
    exact lt_of_le_of_ne (Φ x).2 fun h0 => hx ((mem_boundary_iff_of_mem_source Φ hΦ).2 h0.symm)
  refine ⟨Ψ.trans (OpenPartialHomeomorph.ofSet {y : EuclideanSpace ℝ (Fin n) | 0 < y 0}
    (isOpen_lt continuous_const (by fun_prop))), ⟨hs, hpos⟩,
    image_source_inter_eq_of_mem_iff _ _ _ fun p hp => ?_⟩
  have hp0 : 0 < Ψ p 0 := hp.2
  rw [coordPlane_self]
  exact ⟨fun _ => mem_univ _, fun _ =>
    (mem_iff_of_image_source_inter_eq Ψ hΨ hp.1).2 hp0.le⟩

/-- **A manifold is a submanifold of its double.** -/
theorem isSubmanifold_range_double (hM : IsTopologicalManifold n M) (h : IsGluedDouble n j₁ j₂) :
    IsSubmanifold n n (range j₁) := by
  refine ⟨isTopologicalManifold_double hM h, le_rfl, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ boundary n M
  · obtain ⟨Φ, hΦ, h0⟩ := hx
    obtain ⟨Ψ, hs, hv, hΨ⟩ := exists_chart_double h Φ hΦ
    refine Or.inr ⟨inferInstance, Or.inr ⟨Nat.pos_of_ne_zero (NeZero.ne n), Ψ, hs, ?_, ?_⟩⟩
    · rw [hv]
      exact h0
    · rw [hΨ, coordPlane_self]
      simp
  · exact Or.inl (hasFlatChartAt_range_double hM h hx)

/-- A manifold is a proper submanifold of its double exactly if it has no boundary. -/
theorem isProperSubmanifold_range_double_iff (hM : IsTopologicalManifold n M)
    (h : IsGluedDouble n j₁ j₂) : IsProperSubmanifold n n (range j₁) ↔ boundary n M = ∅ := by
  constructor
  · intro hp
    have ho : IsOpen (range j₁) := hp.isOpen_of_codim_zero
    have hb : j₂ ⁻¹' range j₁ = boundary n M := by
      ext x
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨rfl, hyb⟩ := (h.2.2.2 y x).1 hy
        exact hyb
      · exact fun hx => ⟨x, (h.2.2.2 x x).2 ⟨rfl, hx⟩⟩
    have hob : IsOpen (boundary n M) := hb ▸ ho.preimage h.2.1.continuous
    by_contra hne
    obtain ⟨y, hy, hy'⟩ := (dense_compl_boundary_of_forall_exists_chart
      hM.exists_halfSpace_chart).inter_open_nonempty _ hob (nonempty_iff_ne_empty.2 hne)
    exact hy' hy
  · intro hb
    refine ⟨le_rfl, h.1.isClosed_range, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Or.inl (hasFlatChartAt_range_double hM h (hb ▸ notMem_empty x))

end Checks.TopManifold
