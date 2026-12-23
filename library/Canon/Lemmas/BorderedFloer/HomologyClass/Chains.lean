/-
The homology classes of a bordered Heegaard diagram as classes of chains.
-/
import Canon.Lemmas.BorderedFloer.HomologyClass.Basic
import Canon.Lemmas.SingularHomology.TripleChainClass
import Canon.Lemmas.StatementNotions.CurveBound.SurfaceChain
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.SimplexClass

/-!
# Homology classes of a bordered Heegaard diagram, on chains

The homology classes from a generator `x` to a generator `y` are the classes of the chains of
`Σ̄ × [0, 1] × [-2, 2]` whose boundary is the sum of the strips over `x` less the sum of the strips
over `y`, up to a chain of the sides.

## Main result

* `BorderedFloer.AnalyticBorderedDiagram.mem_homologyClasses_iff`.
-/

open AlgebraicTopology Finsupp Metric Set SingularSubdivision

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A generator is a finite set. -/
theorem Generator.finite (x : H.Generator) : x.1.Finite := by
  refine (finite_iUnion fun j => (?_ : {a | a ∈ x.1 ∧ a ∈ range (H.beta j)}.Finite)).subset
    fun a ha => ?_
  · obtain ⟨b, -, hb⟩ := x.2.2.1 j
    exact (finite_singleton b).subset fun a ha => hb a ha
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 ha).2
    exact mem_iUnion.2 ⟨j, ha, hj⟩

/-- The finite set of the points of a generator, in `Σ̄`. -/
def Generator.points (x : H.Generator) : Finset H.CompactSurface :=
  (x.finite.preimage Subtype.val_injective.injOn).toFinset

/-- Membership in the points of a generator. -/
theorem Generator.mem_points {x : H.Generator} {a : H.CompactSurface} :
    a ∈ x.points ↔ (a : H.Surface) ∈ x.1 :=
  (x.finite.preimage Subtype.val_injective.injOn).mem_toFinset

/-- The sum of the strips over the points of a generator at the level `t`. -/
def strips (x : H.Generator) (t : Icc (-2 : ℝ) 2) : SChain H.ThickSurface 1 :=
  ∑ a ∈ x.points, single (H.strip a t) 1

/-- The ends of a strip over a crossing lie in the sides. -/
theorem strip_face_mem {a : H.CompactSurface} (ha : (a : H.Surface) ∈ H.alphaSet ∩ H.betaSet)
    (t : Icc (-2 : ℝ) 2) (i : Fin 2) (v : Splx 0) :
    H.strip a t (face 0 i v) ∈ H.sides ×ˢ univ := by
  have h : face 0 i v = stdSimplex.vertex (i.succAbove 0) := stdFace_zero_apply i v
  rw [h]
  refine ⟨?_, mem_univ _⟩
  fin_cases i
  · exact Or.inl ⟨ha.1, stdSimplexHomeomorphUnitInterval_one⟩
  · exact Or.inr (Or.inl ⟨ha.2, stdSimplexHomeomorphUnitInterval_zero⟩)

/-- **The homology classes from `x` to `y` on chains.** -/
theorem mem_homologyClasses_iff {x y : H.Generator}
    (B : relativeHomology ℤ univ (H.classBoundary x y) (subset_univ _) 2) :
    B ∈ H.homologyClasses x y ↔
      ∃ (c : SChain H.ThickSurface 2) (s : SChain H.ThickSurface 1),
        sbdry _ 1 c = strips x ⟨-2, by norm_num⟩ - strips y ⟨2, by norm_num⟩ + s ∧
        (∀ τ ∈ s.support, range τ ⊆ H.sides ×ˢ univ) ∧
        relativeClass (H.classBoundary x y) c = B := by
  have hW : H.sides ×ˢ univ ⊆ H.classBoundary x y := subset_union_left.trans subset_union_left
  obtain ⟨b₁, hb₁, hc₁, hs₁⟩ := exists_pairClass_eq_sum hW x.points
    (fun a => H.strip a ⟨-2, by norm_num⟩)
    (fun a ha => range_subset_iff.2 fun v => Or.inl (Or.inr ⟨Generator.mem_points.1 ha, rfl⟩))
    fun a ha => range_subset_of_mem_support_sbdry_single fun i => range_subset_iff.2
      (strip_face_mem ((x.2.1 (Generator.mem_points.1 ha)).imp_left And.left) _ i)
  obtain ⟨b₂, hb₂, hc₂, hs₂⟩ := exists_pairClass_eq_sum hW y.points
    (fun a => H.strip a ⟨2, by norm_num⟩)
    (fun a ha => range_subset_iff.2 fun v => Or.inr ⟨Generator.mem_points.1 ha, rfl⟩)
    fun a ha => range_subset_of_mem_support_sbdry_single fun i => range_subset_iff.2
      (strip_face_mem ((y.2.1 (Generator.mem_points.1 ha)).imp_left And.left) _ i)
  have hx : ∑ᶠ (a : H.CompactSurface) (_ : (a : H.Surface) ∈ x.1),
      relativeHomology.ofSimplex ℤ (H.classBoundary x y) (H.sides ×ˢ univ) hW 1
        (H.strip a ⟨-2, by norm_num⟩) = pairClass hW b₁ := by
    rw [hc₁]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  have hy : ∑ᶠ (a : H.CompactSurface) (_ : (a : H.Surface) ∈ y.1),
      relativeHomology.ofSimplex ℤ (H.classBoundary x y) (H.sides ×ˢ univ) hW 1
        (H.strip a ⟨2, by norm_num⟩) = pairClass hW b₂ := by
    rw [hc₂]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  have hs : ∀ τ ∈ (sbdry _ 0 (ofSubspaceChain 1 (b₁ - b₂))).support, range τ ⊆ H.sides ×ˢ univ := by
    rw [map_sub, map_sub]
    exact range_subset_of_mem_support_sub hs₁ hs₂
  have hb : ofSubspaceChain 1 (b₁ - b₂) =
      strips x ⟨-2, by norm_num⟩ - strips y ⟨2, by norm_num⟩ := by
    rw [map_sub, hb₁, hb₂]
    rfl
  have h0 : ∀ (b : (singularChainComplexB ℤ (H.classBoundary x y)).X 1)
      (c : SChain H.ThickSurface 2),
      ofSubspaceChain 1 b = sbdry _ 1 c →
        ∀ τ ∈ (sbdry _ 0 (ofSubspaceChain 1 b)).support, range τ ⊆ H.sides ×ˢ univ := by
    intro b c h
    rw [h, sbdry_sbdry]
    simp
  change _ = _ ↔ _
  rw [hx, hy, ← pairClass_sub hW b₁ b₂ hs₁ hs₂]
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := StatementNotions.exists_relativeClass_eq B
    obtain ⟨b, hbc⟩ := exists_ofSubspaceChain _ hc
    rw [fromAbsolute_boundary_relativeClass hW c b hbc,
      pairClass_eq_iff hW b _ (h0 b c hbc) hs] at h
    obtain ⟨w, s, hws, hw, hs'⟩ := h
    refine ⟨c - w, s, ?_, hs', ?_⟩
    · rw [map_sub, ← hbc, hws, hb]
      abel
    · have hwV : ∀ τ ∈ (sbdry _ 1 w).support, range τ ⊆ H.classBoundary x y := by
        have e : sbdry _ 1 w = sbdry _ 1 c - (ofSubspaceChain 1 (b₁ - b₂) + s) := by
          rw [← hbc, hws]
          abel
        rw [e]
        exact range_subset_of_mem_support_sub hc (range_subset_of_mem_support_add
          (fun τ => range_subset_of_mem_support_ofSubspaceChain _) fun τ hτ => (hs' τ hτ).trans hW)
      rw [relativeClass_sub _ _ hc hwV, (relativeClass_eq_zero_iff w hwV).2
        ⟨0, w, by rw [map_zero, zero_add], hw⟩, sub_zero]
  · rintro ⟨c, s, hcs, hs', rfl⟩
    have hc : ∀ τ ∈ (sbdry _ 1 c).support, range τ ⊆ H.classBoundary x y := by
      rw [hcs, ← hb]
      exact range_subset_of_mem_support_add
        (fun τ => range_subset_of_mem_support_ofSubspaceChain _) fun τ hτ => (hs' τ hτ).trans hW
    obtain ⟨b, hbc⟩ := exists_ofSubspaceChain _ hc
    rw [fromAbsolute_boundary_relativeClass hW c b hbc,
      pairClass_eq_iff hW b _ (h0 b c hbc) hs]
    exact ⟨0, s, by rw [hbc, hcs, hb, map_zero, add_zero], by simp, hs'⟩

/-- A chain whose boundary consists of the strips and a chain of the sides is a cycle modulo
`classBoundary`. -/
theorem range_subset_classBoundary {x y : H.Generator} {c : SChain H.ThickSurface 2}
    {s : SChain H.ThickSurface 1}
    (h : sbdry _ 1 c = strips x ⟨-2, by norm_num⟩ - strips y ⟨2, by norm_num⟩ + s)
    (hs : ∀ τ ∈ s.support, range τ ⊆ H.sides ×ˢ univ) :
    ∀ τ ∈ (sbdry _ 1 c).support, range τ ⊆ H.classBoundary x y := by
  let C : Submodule ℤ (SChain H.ThickSurface 1) := supported ℤ ℤ {τ | range τ ⊆ H.classBoundary x y}
  suffices h' : sbdry _ 1 c ∈ C from h'
  rw [h]
  refine C.add_mem (C.sub_mem (C.sum_mem fun a ha => single_mem_supported ℤ 1 ?_)
    (C.sum_mem fun a ha => single_mem_supported ℤ 1 ?_))
    fun τ hτ => (hs τ hτ).trans (subset_union_left.trans subset_union_left)
  · exact range_subset_iff.2 fun v => Or.inl (Or.inr ⟨Generator.mem_points.1 ha, rfl⟩)
  · exact range_subset_iff.2 fun v => Or.inr ⟨Generator.mem_points.1 ha, rfl⟩

end BorderedFloer.AnalyticBorderedDiagram
