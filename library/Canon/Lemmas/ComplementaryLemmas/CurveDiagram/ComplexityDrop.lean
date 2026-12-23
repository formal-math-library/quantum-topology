/-
Complexity strictly reduces under skein reductions of curve diagrams.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Removal
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Smoothing
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.SortedList
import Canon.Lemmas.CurveDiagram.Complexity

/-!
# The complexity drops

On a Hausdorff surface a skein reduction replaces a curve diagram by diagrams of smaller complexity.
So an elementary skein reduction of a linear combination lowers its complexity, and no chain of such
reductions is infinite (D. Thurston, *Positive basis for surface skein algebras*, Lemmas 3.6 and
3.7).
-/

open Set Topology CurveDiagram Kauffman

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- A marked point in the centre of the disc is not on the small loop. -/
theorem disjoint_circlePicture {Q : Set ℂ} (hQ : Q ⊆ {0}) : Disjoint Q circlePicture :=
  disjoint_left.2 fun z hz hz' ↦ by
    rw [show z = 0 from hQ hz, circlePicture, mem_ofPred_eq, norm_zero] at hz'
    norm_num at hz'

/-- The removal of a small loop, round at most one marked point, removes one reducible component. -/
theorem reducibleCount_of_removal {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.Replaces e Q circlePicture ∅ D') (hQ : Q ⊆ {0}) :
    D.reducibleCount = D'.reducibleCount + 1 := by
  have hQ' := disjoint_circlePicture hQ
  obtain ⟨e', he', hrim, hP⟩ := exists_disc_smallCircle h.1
  have hcard := card_components_of_removal h hQ' (R := fun X ↦ Disjoint X D.cross ∧
    ∃ e : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧ X = e '' {z | ‖(z : ℂ)‖ = 1} ∧
      (↑P ∩ range e).Subsingleton)
    ⟨disjoint_left.2 fun x ↦ notMem_cross_of_mem_smallCircle h.1 hQ', e', he', hrim.symm,
      ((subsingleton_singleton.anti hQ).preimage Subtype.val_injective).image e |>.anti hP⟩
  refine hcard.trans ?_
  simp_rw [reducibleCount, IsReducibleComponent, cross_eq_of_removal h hQ']

/-- The moves (U) and (P) lower the complexity. -/
theorem complexity_lt_of_removal {e : Metric.closedBall (0 : ℂ) 1 → S} {Q : Set ℂ}
    (h : D.Replaces e Q circlePicture ∅ D') (hQ : Q ⊆ {0}) : D'.complexity < D.complexity := by
  rw [complexity, complexity, cross_eq_of_removal h (disjoint_circlePicture hQ),
    reducibleCount_of_removal h hQ]
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Nat.lt_succ_self _⟩)

/-- Both resolutions of a crossing lower the complexity. -/
theorem complexity_lt_of_smoothing {e : Metric.closedBall (0 : ℂ) 1 → S} {w : ℂ}
    (hw : w = 1 + Complex.I ∨ w = 1 - Complex.I)
    (h : D.Replaces e ∅ crossPicture (smoothingPicture w) D') : D'.complexity < D.complexity := by
  obtain ⟨hx, hcross⟩ := cross_eq_of_smoothing hw h
  rw [complexity, complexity, hcross]
  exact Prod.Lex.toLex_lt_toLex.2
    (Or.inl (ncard_sdiff_singleton_lt_of_mem hx D.doublePoints_finite))

/-- **Complexity strictly reduces under skein reductions**, for a single diagram: the terms of a
skein reduction of a diagram have smaller complexity. -/
theorem complexity_lt_of_isSkeinReduction {z : AmbientClass I S P →₀ ℤ} (h : IsSkeinReduction D z)
    {x : AmbientClass I S P} (hx : x ∈ z.support) :
    (Quot.out x : CurveDiagram I S P).complexity < D.complexity := by
  classical
  have key : ∀ {D' : CurveDiagram I S P} {a : ℤ}, D'.complexity < D.complexity →
      x ∈ (Finsupp.single D'.ambientClass a).support →
        (Quot.out x : CurveDiagram I S P).complexity < D.complexity := by
    intro D' a hD' hx
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx), complexity_out_ambientClass]
    exact hD'
  obtain ⟨e, ⟨D₁, D₂, h₁, h₂, rfl⟩ | ⟨D', h, rfl⟩ | ⟨D', h, rfl⟩ | ⟨D', -, rfl⟩⟩ := h
  · rcases Finset.mem_union.1 (Finsupp.support_add hx) with hx | hx
    · exact key (complexity_lt_of_smoothing (Or.inl rfl) h₁) hx
    · exact key (complexity_lt_of_smoothing (Or.inr rfl) h₂) hx
  · exact key (complexity_lt_of_removal h (empty_subset _)) hx
  · exact key (complexity_lt_of_removal h Subset.rfl) hx
  · simp at hx

/-- An elementary skein reduction replaces one term by terms of smaller complexity. -/
theorem exists_replace_of_elementarySkeinReduction {z₁ z₂ : AmbientClass I S P →₀ ℤ}
    (h : ElementarySkeinReduction z₁ z₂) : ∃ (x : AmbientClass I S P) (a : ℤ)
      (z u : AmbientClass I S P →₀ ℤ), a ≠ 0 ∧ u x = 0 ∧
        (∀ y ∈ z.support, (Quot.out y : CurveDiagram I S P).complexity <
          (Quot.out x : CurveDiagram I S P).complexity) ∧
        z₁ = .single x a + u ∧ z₂ = a • z + u := by
  obtain ⟨D, z, u, a, ha, hz, hu, h₁, h₂⟩ := h
  refine ⟨D.ambientClass, a, z, u, ha, hu, fun y hy ↦ ?_, h₁, h₂⟩
  rw [complexity_out_ambientClass]
  exact complexity_lt_of_isSkeinReduction hz hy

/-- **Complexity strictly reduces under skein reductions**, for linear combinations. -/
theorem complexityList_lt_of_elementarySkeinReduction {z₁ z₂ : AmbientClass I S P →₀ ℤ}
    (h : ElementarySkeinReduction z₁ z₂) : complexityList z₂ < complexityList z₁ := by
  obtain ⟨x, a, z, u, ha, hu, hz, rfl, rfl⟩ := exists_replace_of_elementarySkeinReduction h
  exact SortedList.sort_lt_of_replace _ ha hu hz

/-- **Any sequence of skein reductions terminates.** -/
theorem wellFounded_elementarySkeinReduction :
    WellFounded fun z₂ z₁ : AmbientClass I S P →₀ ℤ ↦ ElementarySkeinReduction z₁ z₂ :=
  SortedList.wellFounded_of_replace
    (fun x : AmbientClass I S P ↦ (Quot.out x : CurveDiagram I S P).complexity)
    fun _ _ ↦ exists_replace_of_elementarySkeinReduction

end ComplementaryLemmas.CurveBranches
