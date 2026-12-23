/-
Tests for locally constant maps on the disks in an interval.
-/
import Canon.FactorizationHomology.IntervalAlgebra.Sanity
import Canon.FactorizationHomology.IntervalLocallyConstant

/-!
# Tests for locally constant maps on intervals

* The `E₁`-algebras and both members of a pair of modules are locally constant, and an algebra
  on `J` is a locally constant symmetric monoidal map.
* In truth values "`U` is not empty" and "`-1 ∈ U`" on `[-1, 1]` are locally constant, and "`0 ∈ U`"
  on the line is not.  The constant value "true" is locally constant although it is not monoidal.
* In sets, the connected components and the labellings by a monoid are locally constant.
* On the line exactly the componentwise inclusions of intervals are inverted, and on `[-1, 1]`
  "`1 ∈ U`" is locally constant like "`-1 ∈ U`".
* A locally constant map need not invert the other inclusions: "`-1 ∈ U`" does not invert the
  inclusion of `(-1, 1)` in `[-1, 1)`, and the connected components do not invert the inclusion of
  two intervals in one.
* "`-1`, `0` and `1` lie in `U`" inverts all inclusions in a single interval of `[-1, 1]` and is not
  locally constant.
-/

namespace FactorizationHomology

namespace IntervalLocallyConstantSanity

open CategoryTheory SSet Simplicial Set InfinityCat IntervalOp IntervalOperadSanity IntervalSanity

universe u

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- An algebra on `J` is a locally constant symmetric monoidal map to a symmetric monoidal
∞-category. -/
theorem isAlgebra_iff {J : Set ℝ} (T : (IntervalOp.{u} J).1 ⟶ V) :
    IsAlgebra J q T ↔
      IsSymmetricMonoidal q ∧ IsSymMonFunctor (IntervalOp J).2 q T ∧ IsLocallyConstant J T :=
  Iff.rfl

/-- An `E₁`-algebra is locally constant. -/
theorem isLocallyConstant_of_isE1Algebra {B : (IntervalOp.{u} univ).1 ⟶ V}
    (hB : IsE1Algebra q B) : IsLocallyConstant univ B :=
  hB.2.2

/-- The algebra and the pair of a pair of modules are locally constant. -/
theorem isLocallyConstant_of_isModulePair {B : (IntervalOp.{u} univ).1 ⟶ V}
    {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V} (hT : IsModulePair q B T) :
    IsLocallyConstant univ B ∧ IsLocallyConstant (Icc (-1 : ℝ) 1) T :=
  ⟨hT.1.2.2, hT.2.1.2.2⟩

/-- The map of a property to truth values is locally constant exactly when the property is
inherited along the isotopy equivalences. -/
theorem isLocallyConstant_ofPred_iff {J : Set ℝ} (φ : Set ℝ → Prop)
    (hφ : ∀ ⦃U W : Set ℝ⦄, U ⊆ W → φ U → φ W) :
    IsLocallyConstant.{0} J (ofPred φ hφ) ↔
      ∀ U U', IsIsotopyEquivalence J U U' → φ U' → φ U :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    isInvertibleEdge_map_inclEdge_ofPred_iff hφ _ _ _

/-- "`U` is not empty" is locally constant on every set. -/
theorem isLocallyConstant_ofPred_nonempty (J : Set ℝ) :
    IsLocallyConstant.{0} J (ofPred (fun U : Set ℝ => U.Nonempty) fun _ _ h hU => hU.mono h) := by
  rw [isLocallyConstant_ofPred_iff]
  rintro U U' ⟨k, I, I', hI, -, rfl, rfl⟩ ⟨x, hx⟩
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  obtain ⟨y, hy⟩ := (hI i).1.2.1
  exact ⟨y, mem_iUnion.2 ⟨i, hy⟩⟩

/-- The constant value "true" is locally constant and is not symmetric monoidal: local
constancy asks nothing of disjoint unions. -/
theorem isLocallyConstant_ofPred_true :
    IsLocallyConstant.{0} univ (ofPred (fun _ : Set ℝ => True) fun _ _ _ h => h) ∧
      ¬ IsSymMonFunctor (IntervalOp.proj univ) PropFam.proj.{1}
        (ofPred (fun _ : Set ℝ => True) fun _ _ _ h => h) :=
  ⟨(isLocallyConstant_ofPred_iff _ _).2 fun _ _ _ h => h, not_isSymMonFunctor_ofPred_true⟩

/-- "`-1 ∈ U`" is locally constant on `[-1, 1]`, and it does not invert the inclusion of
`(-1, 1)` in `[-1, 1)`, which is no isotopy equivalence. -/
theorem isLocallyConstant_ofPred_left :
    ∃ (h : IsDiscLike (Icc (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1))
      (h' : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 1)),
      IsLocallyConstant.{0} (Icc (-1 : ℝ) 1)
          (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU) ∧
        ¬ IsInvertibleEdge ((inclEdge.{0} h h' Ioo_subset_Ico_self).map
          (ofPred (fun U : Set ℝ => (-1 : ℝ) ∈ U) fun _ _ h hU => h hU)) := by
  refine ⟨(isBasic_Icc_iff.2 (Or.inr (Or.inl
      ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩))).isDiscLike,
    (isBasic_Icc_iff.2 (Or.inl ⟨1, by norm_num, le_rfl, rfl⟩)).isDiscLike,
    isAlgebra_ofPred_left.2.2, fun h => ?_⟩
  exact lt_irrefl _
    ((isInvertibleEdge_map_inclEdge_ofPred_iff _ _ _ _).1 h ⟨le_rfl, by norm_num⟩).1

/-- The sets of connected components are locally constant on every set, and on the line they do
not invert the inclusion of `(0, 1) ∪ (2, 3)` in `(0, 3)`, which merges two components: local
constancy asks for a bijection on components. -/
theorem isLocallyConstant_components :
    (∀ J : Set ℝ, IsLocallyConstant.{0} J (components J)) ∧
      ∀ (hU : IsDiscLike univ (Ioo (0 : ℝ) 1 ∪ Ioo 2 3)) (hU' : IsDiscLike univ (Ioo (0 : ℝ) 3))
        (h : Ioo (0 : ℝ) 1 ∪ Ioo 2 3 ⊆ Ioo 0 3),
        ¬ IsInvertibleEdge ((inclEdge hU hU' h).map (components univ)) :=
  ⟨fun J => (isAlgebra_components J).2.2, isE1Algebra_components.2⟩

/-- The labellings of the components by a monoid that need not be commutative, the algebra of
first labels in sets with the cartesian product, are locally constant on every set. -/
theorem isLocallyConstant_firstLabel (S : Type) (J : Set ℝ) :
    IsLocallyConstant.{0} J (firstLabel S J) :=
  (isAlgebra_firstLabel S J).2.2

/-- "`0 ∈ U`" is not locally constant on the line: `(1, 2) ⊆ (-1, 2)` is an isotopy
equivalence. -/
theorem not_isLocallyConstant_ofPred_zero_mem :
    ¬ IsLocallyConstant.{0} univ
      (ofPred (fun U : Set ℝ => (0 : ℝ) ∈ U) fun _ _ h hU => h hU) := by
  intro h
  have h1 := (isLocallyConstant_ofPred_iff _ _).1 h (Ioo 1 2) (Ioo (-1) 2)
    (isIsotopyEquivalence_univ_of_isBasic (isBasic_univ_Ioo (by norm_num))
      (isBasic_univ_Ioo (by norm_num)) (Ioo_subset_Ioo_left (by norm_num)))
    ⟨by norm_num, by norm_num⟩
  exact absurd h1.1 (by norm_num)

/-- On the line local constancy inverts exactly the inclusions `⋃ i, I i ⊆ ⋃ i, I' i` of
disjoint unions of intervals with `I i ⊆ I' i` for every `i`: no end point interferes. In
particular every inclusion of one interval in another is inverted. -/
theorem isLocallyConstant_univ_iff (T : (IntervalOp.{u} univ).1 ⟶ V) :
    IsLocallyConstant univ T ↔
      ∀ (k : ℕ) (I I' : Fin k → Set ℝ) (hU : IsDiscLike univ (⋃ i, I i))
        (hU' : IsDiscLike univ (⋃ i, I' i)) (h : ⋃ i, I i ⊆ ⋃ i, I' i),
        (∀ i, IsBasic univ (I i) ∧ IsBasic univ (I' i) ∧ I i ⊆ I' i) →
        Pairwise (Function.onFun Disjoint I') →
        IsInvertibleEdge ((inclEdge hU hU' h).map T) := by
  constructor
  · intro hT k I I' hU hU' h hI hd
    refine hT _ _ ⟨k, I, I', fun i => ⟨(hI i).1, (hI i).2.1, (hI i).2.2, fun x _ hx => ?_⟩,
      hd, rfl, rfl⟩
    rcases hx with hx | hx
    · exact absurd (hx.2 (mem_univ (x - 1))) (by linarith)
    · exact absurd (hx.2 (mem_univ (x + 1))) (by linarith)
  · intro hT U U' h
    obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := id h
    exact hT k I I' _ _ _ (fun i => ⟨(hI i).1, (hI i).2.1, (hI i).2.2.1⟩) hd

/-- "`1 ∈ U`" is locally constant on `[-1, 1]`, and it does not invert the inclusion of
`(-1, 1)` in `(-1, 1]`: an inclusion that reaches a right end is no isotopy equivalence. -/
theorem isLocallyConstant_ofPred_right :
    ∃ (h : IsDiscLike (Icc (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1))
      (h' : IsDiscLike (Icc (-1 : ℝ) 1) (Ioc (-1 : ℝ) 1)),
      IsLocallyConstant.{0} (Icc (-1 : ℝ) 1)
          (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU) ∧
        ¬ IsInvertibleEdge ((inclEdge.{0} h h' Ioo_subset_Ioc_self).map
          (ofPred (fun U : Set ℝ => (1 : ℝ) ∈ U) fun _ _ h hU => h hU)) := by
  refine ⟨(isBasic_Icc_iff.2 (Or.inr (Or.inl
      ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩))).isDiscLike,
    (isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨-1, le_rfl, by norm_num, rfl⟩))).isDiscLike,
    isAlgebra_ofPred_right.2.2, fun h => ?_⟩
  exact lt_irrefl _
    ((isInvertibleEdge_map_inclEdge_ofPred_iff _ _ _ _).1 h ⟨by norm_num, le_rfl⟩).2

/-- "`-1`, `0` and `1` lie in `U`" is not locally constant on `[-1, 1]`, although it inverts every
inclusion in a single interval: local constancy is asked of disks with several components too. -/
theorem not_isLocallyConstant_ofPred_three :
    (∀ (U U' : Set ℝ) (h : IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U U'),
      IsBasic (Icc (-1 : ℝ) 1) U' →
        IsInvertibleEdge ((inclEdge.{0} h.isDiscLike_left h.isDiscLike_right h.subset).map
          (ofPred (fun U : Set ℝ => {-1, 0, 1} ⊆ U) fun _ _ h hU => hU.trans h))) ∧
      ¬ IsLocallyConstant.{0} (Icc (-1 : ℝ) 1)
        (ofPred (fun U : Set ℝ => {-1, 0, 1} ⊆ U) fun _ _ h hU => hU.trans h) := by
  refine ⟨fun U U' _ hb => (isInvertibleEdge_map_inclEdge_ofPred_iff _ _ _ _).2 fun hU => ?_,
    fun h => ?_⟩
  · have h1 : (-1 : ℝ) ∈ U' := hU (by simp)
    have h2 : (1 : ℝ) ∈ U' := hU (by simp)
    rcases isBasic_Icc_iff.1 hb with ⟨b, -, h, rfl⟩ | ⟨a, b, h, -, -, rfl⟩ | ⟨a, h, -, rfl⟩
    · exact absurd h2.2 h.not_gt
    · exact absurd h1.1 h.not_gt
    · exact absurd h1.1 h.not_gt
  · have hl (b : ℝ) (h0 : -1 < b) (h1 : b ≤ 1) : IsBasic (Icc (-1 : ℝ) 1) (Ico (-1) b) :=
      isBasic_Icc_iff.2 (Or.inl ⟨b, h0, h1, rfl⟩)
    have hr : IsBasic (Icc (-1 : ℝ) 1) (Ioc 2⁻¹ 1) :=
      isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨2⁻¹, by norm_num, by norm_num, rfl⟩))
    have key : IsIsotopyEquivalence (Icc (-1 : ℝ) 1) (Ico (-1) 0 ∪ Ioc 2⁻¹ 1)
        (Ico (-1) 4⁻¹ ∪ Ioc 2⁻¹ 1) := by
      refine ⟨2, ![Ico (-1) 0, Ioc 2⁻¹ 1], ![Ico (-1) 4⁻¹, Ioc 2⁻¹ 1], ?_, ?_, ?_, ?_⟩
      · refine Fin.forall_fin_two.2 ⟨⟨hl _ (by norm_num) (by norm_num), hl _ (by norm_num)
          (by norm_num), Ico_subset_Ico_right (by norm_num), fun x hx hx' => ?_⟩,
          hr, hr, subset_rfl, fun _ hx _ => hx⟩
        rcases hx' with hx' | hx'
        · rw [hx'.unique (isLeast_Icc (by norm_num))]
          exact ⟨le_rfl, by norm_num⟩
        · rw [hx'.unique (isGreatest_Icc (by norm_num))] at hx
          exact absurd hx.2 (by norm_num)
      · have hd : Disjoint (Ico (-1 : ℝ) 4⁻¹) (Ioc 2⁻¹ 1) :=
          Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hd
        · exact hd.symm
        · exact absurd rfl hij
      · ext; simp [Fin.exists_fin_two]
      · ext; simp [Fin.exists_fin_two]
    have h1 := (isInvertibleEdge_map_inclEdge_ofPred_iff _ _ _ _).1 (h _ _ key)
    have h2 : (0 : ℝ) ∈ Ico (-1 : ℝ) 0 ∪ Ioc 2⁻¹ 1 := h1 (by
      rintro x (rfl | rfl | rfl) <;> norm_num) (by simp)
    norm_num at h2

end IntervalLocallyConstantSanity

end FactorizationHomology
