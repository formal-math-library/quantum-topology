/-
Lower-dimensional sets do not cover the boundary of a simplex.
-/
import Canon.AlgebraicTopology.Manifold.Signature
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lower-dimensional sets

A set of points of a real vector space is lower-dimensional, with respect to dimension `r`, when
finitely many simplices with at most `r` vertices cover it.  The union of two such sets is one, and
a linear map to `ℝʳ` takes such a set to a set of measure zero
(`ComplementaryLemmas.volume_image_of_isLowerDimensional`).  Hence no such set contains the boundary `Σʳ`
of the `(r + 1)`-simplex, and the common value of the signatures of the fibres of a map to `Σʳ` is
unique (`ComplementaryLemmas.signature_eq_of_isCommonSignature`).
-/

open AlgebraicTopology Geometry MeasureTheory

namespace ComplementaryLemmas

section General

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {r : ℕ} {S S' : Set F}

/-- A part of a lower-dimensional set is lower-dimensional. -/
theorem isLowerDimensional_mono (h : IsLowerDimensional r S) (hS : S' ⊆ S) :
    IsLowerDimensional r S' := by
  obtain ⟨T, hT, hTS⟩ := h
  exact ⟨T, hT, hS.trans hTS⟩

/-- The union of two lower-dimensional sets is lower-dimensional. -/
theorem isLowerDimensional_union (h : IsLowerDimensional r S) (h' : IsLowerDimensional r S') :
    IsLowerDimensional r (S ∪ S') := by
  classical
  obtain ⟨T, hT, hTS⟩ := h
  obtain ⟨T', hT', hTS'⟩ := h'
  refine ⟨T ∪ T', fun t ht => ?_, ?_⟩
  · rcases Finset.mem_union.1 ht with ht | ht
    · exact hT t ht
    · exact hT' t ht
  · rw [Finset.set_biUnion_union]
    exact Set.union_subset_union hTS hTS'

/-- A linear map to `ℝʳ` takes a lower-dimensional set to a set of measure zero. -/
theorem volume_image_of_isLowerDimensional (h : IsLowerDimensional r S)
    (g : F →ₗ[ℝ] Fin r → ℝ) : volume (g '' S) = 0 := by
  classical
  obtain ⟨T, hT, hTS⟩ := h
  have hsub : g '' S ⊆ ⋃ t ∈ T, g '' convexHull ℝ (t : Set F) := by
    rw [← Set.image_iUnion₂]
    exact Set.image_mono hTS
  refine measure_mono_null hsub ((measure_biUnion_null_iff T.countable_toSet).2 fun t ht => ?_)
  rw [g.image_convexHull]
  refine measure_mono_null (convexHull_subset_affineSpan _)
    (Measure.addHaar_affineSubspace volume _ fun htop => ?_)
  have hne : t.Nonempty := by
    have hne := (AffineSubspace.nonempty_of_affineSpan_eq_top ℝ _ _ htop)
    exact Finset.coe_nonempty.1 (Set.image_nonempty.1 hne)
  have hdim := congrArg AffineSubspace.direction htop
  rw [direction_affineSpan, AffineSubspace.direction_top, ← Finset.coe_image] at hdim
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  have hle := finrank_vectorSpan_image_finset_le ℝ g t (n := m) hm
  rw [hdim, finrank_top, Module.finrank_fin_fun] at hle
  have := hT t ht
  omega

end General

section Sphere

variable {r : ℕ}

/-- The point of the hyperplane `x_k = 0` of `ℝʳ⁺²` with coordinate sum `1` whose coordinates are,
apart from `x_k` and the first of the others, the given ones. -/
def facetPoint (k : Fin (r + 2)) (p : Fin r → ℝ) : Fin (r + 2) → ℝ :=
  k.insertNth 0 (Fin.cons (1 - ∑ i, p i) p : Fin (r + 1) → ℝ)

/-- The coordinate of a point `facetPoint k p` at `k` is zero. -/
theorem facetPoint_same (k : Fin (r + 2)) (p : Fin r → ℝ) : facetPoint k p k = 0 :=
  Fin.insertNth_apply_same k _ _

/-- The coordinates of a point `facetPoint k p` sum to `1`. -/
theorem sum_facetPoint (k : Fin (r + 2)) (p : Fin r → ℝ) : ∑ j, facetPoint k p j = 1 := by
  rw [Fin.sum_univ_succAbove _ k, facetPoint_same, zero_add, Fin.sum_univ_succ]
  simp [facetPoint]

/-- A point with `x_k = 0` and coordinate sum `1` is `facetPoint k p` for the list `p` of its
coordinates, apart from `x_k` and the first of the others. -/
theorem facetPoint_eq (k : Fin (r + 2)) {q : Fin (r + 2) → ℝ} (hk : q k = 0)
    (hsum : ∑ j, q j = 1) : facetPoint k (fun i => q (k.succAbove i.succ)) = q := by
  rw [Fin.sum_univ_succAbove _ k, hk, zero_add, Fin.sum_univ_succ] at hsum
  refine Fin.insertNth_eq_iff.2 ⟨hk.symm, ?_⟩
  refine funext fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.cons_zero, ← hsum, add_sub_cancel_right]
    rfl
  · rw [Fin.cons_succ]
    rfl

/-- The facet of `Σʳ` opposite to a vertex `k` has a point off a given lower-dimensional set, with
positive coordinates, near every point with positive coordinates. -/
theorem exists_notMem_of_isLowerDimensional {S : Set (Fin (r + 2) → ℝ)}
    (hS : IsLowerDimensional r S) (k : Fin (r + 2)) {p : Fin (r + 2) → ℝ} (hk : p k = 0)
    (hp : ∀ j ≠ k, 0 < p j) (hsum : ∑ j, p j = 1) {U : Set (Fin (r + 2) → ℝ)} (hU : U ∈ nhds p) :
    ∃ q ∈ U, q ∉ S ∧ q k = 0 ∧ (∀ j ≠ k, 0 < q j) ∧ ∑ j, q j = 1 := by
  have hcont : Continuous (facetPoint k) := by
    unfold facetPoint
    fun_prop
  have hmem : {q : Fin (r + 2) → ℝ | q ∈ U ∧ ∀ j ≠ k, 0 < q j} ∈ nhds p := by
    refine Filter.inter_mem hU ?_
    have hfin : ∀ᶠ q : Fin (r + 2) → ℝ in nhds p, ∀ j, j ≠ k → 0 < q j :=
      Filter.eventually_all.2 fun j => by
        by_cases hj : j = k
        · exact Filter.Eventually.of_forall fun q h => absurd hj h
        · exact ((continuous_apply j).continuousAt.eventually (lt_mem_nhds (hp j hj))).mono
            fun q hq _ => hq
    exact hfin
  rw [← facetPoint_eq k hk hsum] at hmem
  by_contra! hcon
  have hnull : volume (facetPoint k ⁻¹' {q | q ∈ U ∧ ∀ j ≠ k, 0 < q j}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (volume_image_of_isLowerDimensional hS
      (LinearMap.funLeft ℝ ℝ fun i : Fin r => k.succAbove i.succ))
    refine ⟨facetPoint k x, ?_, funext fun i => ?_⟩
    · by_contra hxS
      exact hcon _ hx.1 hxS (facetPoint_same k x) hx.2 (sum_facetPoint k x)
    · simp [facetPoint]
  exact (Measure.measure_pos_of_mem_nhds volume (hcont.continuousAt hmem)).ne' hnull

/-- No lower-dimensional set contains the boundary `Σʳ` of the `(r + 1)`-simplex. -/
theorem not_isLowerDimensional_space_simplexSphereComplex (r : ℕ) :
    ¬ IsLowerDimensional r (simplexSphereComplex r).space := by
  intro h
  have hr : (0 : ℝ) < r + 1 := by positivity
  obtain ⟨q, -, hq, hk, hpos, hsum⟩ := exists_notMem_of_isLowerDimensional h 0
    (p := Fin.cons 0 fun _ => ((r : ℝ) + 1)⁻¹) rfl
    (fun j hj => by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact inv_pos.2 hr)
    (by
      rw [Fin.sum_univ_succ]
      simp [hr.ne'])
    Filter.univ_mem
  have hreal : Geometry.SimplicialComplex.IsBasisRealization (simplexSphereComplex r)
    (AbstractSimplicialComplex.simplexSphere r).toPreAbstractSimplicialComplex := rfl
  refine hq ((hreal.mem_space_iff q).2 ⟨{0}ᶜ,
    (AbstractSimplicialComplex.simplexSphere.facet r 0).mem, fun j => ?_, ?_, fun j hj => ?_⟩)
  · by_cases hj : j = 0
    · rw [hj, hk]
    · exact (hpos j hj).le
  · rw [← hsum, ← Finset.sum_add_sum_compl {0}]
    simp [hk]
  · simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hj
    rw [hj, hk]

end Sphere

section Unique

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {K : SimplicialComplex ℝ E} [LinearOrder K.vertices] {r i : ℕ}
  [LinearOrder (simplexSphereComplex r).vertices] {F : FibreSignature K r i} {c c' : ℤ}

/-- The common value of the signatures of almost all fibres is unique. -/
theorem isCommonSignature_unique (h : F.IsCommonSignature c) (h' : F.IsCommonSignature c') :
    c = c' := by
  by_contra hne
  refine not_isLowerDimensional_space_simplexSphereComplex r
    (isLowerDimensional_mono (isLowerDimensional_union h h') fun y hy => ?_)
  by_contra hcon
  obtain ⟨⟨L⟩, hL⟩ := not_not.1 fun hn => hcon (Or.inl ⟨hy, hn⟩)
  exact hcon (Or.inr ⟨hy, fun hn => hne ((hL L).symm.trans (hn.2 L))⟩)

/-- The signature of a map is the common value of the signatures of almost all its fibres, if there
is one. -/
theorem signature_eq_of_isCommonSignature (h : F.IsCommonSignature c) : F.signature = c := by
  have hex : ∃ c, F.IsCommonSignature c := ⟨c, h⟩
  rw [FibreSignature.signature, dif_pos hex]
  exact isCommonSignature_unique hex.choose_spec h

end Unique

end ComplementaryLemmas
