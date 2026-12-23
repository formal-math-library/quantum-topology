/-
Tests for boundary arcs.
-/
import Canon.Geometry.Manifold.BoundaryArc
import Canon.Lemmas.Manifold.AnnulusBoundary

/-!
# Tests for `Manifold.IsBoundaryArc`

* A boundary arc is connected, lies in the boundary, avoids the punctures, and contains every
  connected subset of `∂S \ P` that meets it.
* The boundary arcs partition `∂S \ P`: every point of `∂S \ P` lies on exactly one of them.
* Agreement with Mathlib: the boundary arcs are the connected components of the subspace
  `∂S \ P`, seen in `S`.
* Example: the annulus `Circle × [0, 1]` with the puncture `1` on each of its two boundary
  circles has exactly two boundary arcs, the two punctured circles.
* Non-examples: a whole boundary circle of this punctured annulus, the empty set, and a point
  of a punctured circle are not boundary arcs; a manifold without boundary has no boundary arc.
-/

namespace Manifold

namespace BoundaryArcSanity

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {P : Set S} {a : Set S}

/-- A boundary arc lies in the boundary and avoids the punctures. -/
theorem subset_boundary_sdiff (h : IsBoundaryArc I P a) : a ⊆ I.boundary S \ P := by
  obtain ⟨x, -, rfl⟩ := h
  exact connectedComponentIn_subset _ _

/-- A boundary arc contains no puncture. -/
theorem disjoint_punctures (h : IsBoundaryArc I P a) : Disjoint a P :=
  Set.disjoint_left.mpr fun _ hy => (subset_boundary_sdiff h hy).2

/-- A boundary arc is connected. -/
theorem isConnected (h : IsBoundaryArc I P a) : IsConnected a := by
  obtain ⟨x, hx, rfl⟩ := h
  exact isConnected_connectedComponentIn_iff.mpr hx

/-- A boundary arc is maximal: it contains every connected subset of `∂S \ P` that meets it. -/
theorem subset_of_isPreconnected (h : IsBoundaryArc I P a) {b : Set S} (hb : IsPreconnected b)
    (hbS : b ⊆ I.boundary S \ P) (hab : (a ∩ b).Nonempty) : b ⊆ a := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hya, hyb⟩ := hab
  rw [connectedComponentIn_eq hya]
  exact hb.subset_connectedComponentIn hyb hbS

/-- Every point of `∂S \ P` lies on exactly one boundary arc. -/
theorem existsUnique_isBoundaryArc_mem {x : S} (hx : x ∈ I.boundary S \ P) :
    ∃! a : Set S, IsBoundaryArc I P a ∧ x ∈ a := by
  refine ⟨connectedComponentIn (I.boundary S \ P) x, ⟨⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩,
    ?_⟩
  rintro b ⟨⟨y, -, rfl⟩, hxb⟩
  exact connectedComponentIn_eq hxb

/-- Two boundary arcs that meet are equal. -/
theorem eq_of_inter_nonempty {b : Set S} (ha : IsBoundaryArc I P a) (hb : IsBoundaryArc I P b)
    (hab : (a ∩ b).Nonempty) : a = b := by
  obtain ⟨x, hxa, hxb⟩ := hab
  exact (existsUnique_isBoundaryArc_mem (subset_boundary_sdiff ha hxa)).unique ⟨ha, hxa⟩
    ⟨hb, hxb⟩

/-- The boundary arcs cover `∂S \ P`. -/
theorem sUnion_isBoundaryArc : ⋃₀ {a : Set S | IsBoundaryArc I P a} = I.boundary S \ P := by
  refine Set.Subset.antisymm (Set.sUnion_subset fun a ha => subset_boundary_sdiff ha) ?_
  intro x hx
  exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- Agreement with Mathlib: the boundary arcs are the connected components of the subspace
`∂S \ P`, seen as subsets of `S`. -/
theorem isBoundaryArc_iff_exists_connectedComponent :
    IsBoundaryArc I P a ↔
      ∃ y : ↥(I.boundary S \ P), a = Subtype.val '' connectedComponent y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, connectedComponentIn_eq_image hx⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, hx, (connectedComponentIn_eq_image hx).symm⟩

/-- The empty set is not a boundary arc. -/
theorem not_isBoundaryArc_empty : ¬ IsBoundaryArc I P (∅ : Set S) := fun h =>
  Set.not_nonempty_empty (isConnected h).nonempty

/-- A manifold without boundary has no boundary arc. -/
theorem not_isBoundaryArc_of_boundaryless [BoundarylessManifold I S] :
    ¬ IsBoundaryArc I P a := by
  rintro ⟨x, hx, -⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact hx.1

/-- Example: the annulus `Circle × [0, 1]` with the puncture `1` on each of its two boundary
circles has exactly two boundary arcs, the punctured circles at the levels `0` and `1`. -/
theorem isBoundaryArc_annulus_iff {a : Set (Circle × Set.Icc (0 : ℝ) 1)} :
    IsBoundaryArc ((𝓡 1).prod (𝓡∂ 1)) {((1 : Circle), ⊥), (1, ⊤)} a ↔
      a = ({1}ᶜ : Set Circle) ×ˢ {⊥} ∨ a = ({1}ᶜ : Set Circle) ×ˢ {⊤} := by
  constructor
  · rintro ⟨⟨z, e⟩, hx, rfl⟩
    have hx' := hx
    rw [AnnulusBoundary.boundary_sdiff_pair] at hx'
    rcases hx' with ⟨hz, he⟩ | ⟨hz, he⟩
    · obtain rfl : e = ⊥ := he
      exact Or.inl (AnnulusBoundary.connectedComponentIn_sdiff_pair hz (Or.inl rfl))
    · obtain rfl : e = ⊤ := he
      exact Or.inr (AnnulusBoundary.connectedComponentIn_sdiff_pair hz (Or.inr rfl))
  · have hne : (-1 : Circle) ≠ 1 := by
      intro h
      have h1 : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg _ h
      norm_num at h1
    have hmem (e : Set.Icc (0 : ℝ) 1) (he : e = ⊥ ∨ e = ⊤) :
        ((-1 : Circle), e) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1) \
          {((1 : Circle), ⊥), (1, ⊤)} := by
      rw [AnnulusBoundary.boundary_sdiff_pair]
      rcases he with rfl | rfl
      · exact Or.inl ⟨hne, rfl⟩
      · exact Or.inr ⟨hne, rfl⟩
    rintro (rfl | rfl)
    · exact ⟨(-1, ⊥), hmem ⊥ (Or.inl rfl),
        (AnnulusBoundary.connectedComponentIn_sdiff_pair hne (Or.inl rfl)).symm⟩
    · exact ⟨(-1, ⊤), hmem ⊤ (Or.inr rfl),
        (AnnulusBoundary.connectedComponentIn_sdiff_pair hne (Or.inr rfl)).symm⟩

/-- Non-example: a whole boundary circle of the punctured annulus is not a boundary arc: it
contains a puncture. -/
theorem not_isBoundaryArc_annulus_circle :
    ¬ IsBoundaryArc ((𝓡 1).prod (𝓡∂ 1)) {((1 : Circle), ⊥), (1, ⊤)}
      ((Set.univ : Set Circle) ×ˢ ({⊥} : Set (Set.Icc (0 : ℝ) 1))) := by
  intro h
  have h1 : ((1 : Circle), (⊥ : Set.Icc (0 : ℝ) 1)) ∈
      (Set.univ : Set Circle) ×ˢ ({⊥} : Set (Set.Icc (0 : ℝ) 1)) := ⟨trivial, rfl⟩
  exact Set.disjoint_left.mp (disjoint_punctures h) h1 (Or.inl rfl)

/-- Non-example: a single point of a punctured boundary circle of the annulus is not a
boundary arc: it is not a whole connected component. -/
theorem not_isBoundaryArc_annulus_singleton :
    ¬ IsBoundaryArc ((𝓡 1).prod (𝓡∂ 1)) {((1 : Circle), ⊥), (1, ⊤)}
      ({((-1 : Circle), (⊥ : Set.Icc (0 : ℝ) 1))} : Set (Circle × Set.Icc (0 : ℝ) 1)) := by
  intro h
  have hI : ((Circle.exp (Real.pi / 2) : Circle), (⊥ : Set.Icc (0 : ℝ) 1)) ∈
      ({((-1 : Circle), (⊥ : Set.Icc (0 : ℝ) 1))} : Set (Circle × Set.Icc (0 : ℝ) 1)) := by
    rcases isBoundaryArc_annulus_iff.mp h with h' | h'
    · rw [h']
      refine ⟨?_, rfl⟩
      intro h1
      have h2 := Circle.exp_eq_one.mp h1
      obtain ⟨n, hn⟩ := h2
      have hpi := Real.pi_pos
      have h3 : (1 : ℝ) = 4 * n := by
        have : Real.pi * 1 = Real.pi * (4 * n) := by linarith
        exact mul_left_cancel₀ hpi.ne' this
      have h4 : (1 : ℤ) = 4 * n := by exact_mod_cast h3
      omega
    · have h2 : ((-1 : Circle), (⊥ : Set.Icc (0 : ℝ) 1)) ∈
          ({1}ᶜ : Set Circle) ×ˢ ({⊤} : Set (Set.Icc (0 : ℝ) 1)) := by
        rw [← h']
        rfl
      exact absurd h2.2 AnnulusBoundary.bot_ne_top
  have h5 : Circle.exp (Real.pi / 2) = -1 := congrArg Prod.fst hI
  have h6 := congrArg (fun z : Circle => ((z : ℂ)).re) h5
  simp only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one] at h6
  rw [Complex.exp_ofReal_mul_I_re] at h6
  simp at h6

end BoundaryArcSanity

end Manifold
