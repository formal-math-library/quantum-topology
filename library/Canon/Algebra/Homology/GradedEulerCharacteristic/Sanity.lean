/-
Tests for the graded Euler characteristic of a cochain complex of graded vector spaces.
-/
import Canon.Algebra.Homology.GradedEulerCharacteristic
import Canon.Algebra.GradedEulerChar
import Canon.Lemmas.Homology.GeneratorComplex

/-!
# Tests for the graded Euler characteristic of a complex

* Gradings: the pieces of a grading span each term and pieces of different degrees meet in `0`;
  the family with every piece the whole term is no grading of the two-term complex; the
  examples below are complexes of graded vector spaces, the differential of the two-term
  complex `k → k` raising the degree by `b - a`; the complex `k² → k` that sends two generators
  of different degrees to the same generator is none, its differential having no degree; the
  cohomology of a complex of graded vector spaces is spanned by its pieces.  The
  general value tests below hold for every proof `h` that the pieces grade the complex, and
  the theorems `isGrading_…` are such proofs.
* Complexes with zero differential on bigraded generators: the graded Euler characteristic is
  the signed count of the generators (`gradedEulerChar_bigradedZeroComplex`), with the values
  `q + q⁻¹` for the two generators `v₊`, `v₋` of degrees `±1` in cohomological degree `0`,
  `-(q + q⁻¹)` in cohomological degree `1`, and `q^(1/2)` for a generator of degree `1/2`.
* The two-term complex `k → k` with differential `c`: for `c ≠ 0` the cohomology vanishes and so
  does the graded Euler characteristic, whatever the degrees of the two generators; for `c = 0`
  it is `q^a - q^b`, which vanishes for `a = b` although the cohomology does not.
* When only finitely many pieces of the cohomology are non-zero, the coefficients are those of
  the Laurent polynomial `Module.gradedEulerChar` of the pieces of the cohomology
  (`coeff_gradedEulerChar_gradedCohomology`).
* The Euler–Poincaré principle (`gradedEulerChar_eq_finsum_finrank`): for a bounded complex of
  finite-dimensional graded spaces with differentials of degree `0` the graded Euler
  characteristic is `∑_i (-1)^i qdim C^i`; the Khovanov complex `V ⊗ V {1} → V {2}` of a diagram
  of the unknot with one crossing has the value `q + q⁻¹` of the diagram without crossings.
* Finiteness in each degree only: the complex with one class in every bidegree `(i, i / D)` has
  the formal series `∑_n (-1)^n q^(n/D)`, where the Laurent polynomial of its cohomology is `0`;
  with all these classes in degree `0` the assumption of the source fails and the coefficient
  of `q^0` is `0` by convention.
-/

namespace CochainComplex

universe u

open Module

variable {k : Type u} [Field k]

/-! ### Gradings -/

section Gradings

/-- The pieces of a grading span each term of the complex. -/
theorem iSup_eq_top_of_isGrading (D : ℕ+) (C : CochainComplex (ModuleCat.{u} k) ℤ)
    {𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i)}
    (h : IsGrading D C 𝒜) (i : ℤ) : ⨆ j, 𝒜 i j = ⊤ :=
  (h.1 i).submodule_iSup_eq_top

/-- Pieces of different degrees of a term of a graded complex meet in `0`. -/
theorem disjoint_of_isGrading (D : ℕ+) (C : CochainComplex (ModuleCat.{u} k) ℤ)
    {𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i)}
    (h : IsGrading D C 𝒜) (i : ℤ) {j j' : AddSubgroup.zmultiples ((D : ℚ)⁻¹)} (hne : j ≠ j') :
    Disjoint (𝒜 i j) (𝒜 i j') :=
  (h.1 i).submodule_iSupIndep.pairwiseDisjoint hne

/-- The family with every piece the whole term is no grading of the two-term complex `k → k`:
its term of degree `0` is a line, and a line is not the direct sum of two copies of itself. -/
theorem not_isGrading_top (D : ℕ+) (c : k) :
    ¬ IsGrading D (twoTerm c) fun _ _ => ⊤ := by
  intro h
  have hne : gradeOfInt D 0 ≠ gradeOfInt D 1 := fun e =>
    absurd ((gradeOfInt_eq_iff D).1 e) (by decide)
  have hd := disjoint_of_isGrading D (twoTerm c) h 0 hne
  rw [disjoint_self] at hd
  have h1 : finrank k (⊤ : Submodule k ((twoTerm c).X 0)) = 1 :=
    finrank_top_twoTerm_X c (Or.inl rfl)
  rw [hd, finrank_bot] at h1
  exact absurd h1 (by decide)

/-- The two-term complex `k → k` with its generators in degrees `a` and `b` is a complex of
graded vector spaces, whatever `a`, `b` and the differential `c` are: for `c ≠ 0` the
differential is homogeneous of degree `b - a`. -/
theorem isGrading_twoTermGrading (D : ℕ+) (c : k) (a b : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    IsGrading D (twoTerm c) (twoTermGrading c a b) :=
  ⟨isInternal_twoTermGrading c a b, exists_map_twoTermGrading_le c a b⟩

/-- The complex on finitely many bigraded generators, with a differential that keeps the second
degree, is a complex of graded vector spaces. -/
theorem isGrading_bigradedGrading {S : Type} [Fintype S] (D : ℕ+) (bd : S → ℤ × ℤ)
    (A : Matrix S S k) (hA : ∀ s t, A s t ≠ 0 → (bd s).1 = (bd t).1 + 1) (hAA : A * A = 0)
    (hq : ∀ s t, A s t ≠ 0 → (bd s).2 = (bd t).2) :
    IsGrading D (bigradedComplex bd A hA hAA) (bigradedGrading bd D A hA hAA) :=
  ⟨isInternal_bigradedGrading bd D A hA hAA, exists_map_bigradedGrading_le bd D A hA hAA hq⟩

/-- The complex on finitely many bigraded generators with zero differential is a complex of
graded vector spaces. -/
theorem isGrading_bigradedZeroGrading {S : Type} [Fintype S] (D : ℕ+) (bd : S → ℤ × ℤ) :
    IsGrading D (bigradedZeroComplex (k := k) bd) (bigradedZeroGrading bd D) :=
  ⟨isInternal_bigradedZeroGrading bd D, exists_map_bigradedZeroGrading_le bd D⟩

/-- A differential that carries each piece into a single piece need not be homogeneous: the
complex `k² → k` that sends its two generators, of the degrees `0` and `1`, to the same
generator of degree `0` is no complex of graded vector spaces with these pieces, since the
differential lowers the degree by `0` on one piece and by `1` on the other. -/
theorem not_isGrading_skew (D : ℕ+) :
    ¬ IsGrading D (bigradedComplex (k := k) skewBidegree skewMatrix skewMatrix_degree
        skewMatrix_mul_self)
      (bigradedGrading skewBidegree D skewMatrix skewMatrix_degree skewMatrix_mul_self) := by
  intro h
  exact not_exists_map_bigradedGrading_le (k := k) skewBidegree D skewMatrix skewMatrix_degree
    skewMatrix_mul_self (s := 2) (t := 0) (t' := 1) (by simp [skewMatrix]) (by simp [skewMatrix])
    (by simp [skewBidegree]) (by simp [skewBidegree]) (h.2 0)

/-- The cohomology of a complex of graded vector spaces is spanned by its pieces: the
homogeneous components of a cycle are cycles, so every class is a sum of classes of homogeneous
cycles. -/
theorem iSup_gradedCohomology (D : ℕ+) (C : CochainComplex (ModuleCat.{u} k) ℤ)
    {𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i)}
    (h : IsGrading D C 𝒜) (i : ℤ) :
    ⨆ j, gradedCohomology C 𝒜 i j =
      (LinearMap.ker (C.d i (i + 1)).hom).map (LinearMap.range (C.d (i - 1) i).hom).mkQ := by
  obtain ⟨δ, hδ⟩ := h.2 i
  unfold gradedCohomology
  rw [← Submodule.map_iSup, ← ker_eq_iSup_ker_inf_of_homogeneous (C.d i (i + 1)).hom (𝒜 i)
    (𝒜 (i + 1)) (h.1 i).submodule_iSup_eq_top (h.1 (i + 1)).submodule_iSupIndep (· + δ)
    (add_left_injective δ) fun l x hx => hδ l (Submodule.mem_map_of_mem hx)]

end Gradings

/-! ### Zero differential: a signed count of generators -/

section ZeroDifferential

variable {S : Type} [Fintype S]

/-- With zero differential the cohomology is the complex: the piece of bidegree `(i, n / D)` has
as many dimensions as there are generators of bidegree `(i, n)`. -/
theorem finrank_gradedCohomology_bigradedZeroComplex (D : ℕ+) (bd : S → ℤ × ℤ) (i n : ℤ) :
    finrank k (gradedCohomology (bigradedZeroComplex (k := k) bd) (bigradedZeroGrading bd D) i
      (gradeOfInt D n)) = Nat.card {s : S // bd s = (i, n)} := by
  unfold gradedCohomology
  rw [ker_bigradedZeroComplex_d, top_inf_eq,
    finrank_map_mkQ_of_eq_bot (range_bigradedZeroComplex_d bd i)]
  exact finrank_bigradedGrading bd D 0 _ _ i n

/-- The graded Euler characteristic of a complex with zero differential on finitely many
bigraded generators, graded by the second degrees of the generators: the coefficient of
`q^(n/D)` is the number of generators of degree `n / D`, counted with the signs of their
cohomological degrees. -/
theorem gradedEulerChar_bigradedZeroComplex (D : ℕ+) (bd : S → ℤ × ℤ)
    (h : IsGrading D (bigradedZeroComplex (k := k) bd) (bigradedZeroGrading bd D)) (n : ℤ) :
    gradedEulerChar D (bigradedZeroComplex (k := k) bd) ⟨bigradedZeroGrading bd D, h⟩
        (gradeOfInt D n) =
      ∑ s : S, if (bd s).2 = n then ((bd s).1.negOnePow : ℤ) else 0 := by
  rw [← finsum_negOnePow_mul_card_bidegree]
  unfold gradedEulerChar
  refine finsum_congr fun i => ?_
  rw [finrank_gradedCohomology_bigradedZeroComplex]

/-- The bidegrees of the generators `v₊`, `v₋` of the Khovanov homology of the unknot: both in
cohomological degree `0`, of degrees `1` and `-1`. -/
def unknotBidegree : Bool → ℤ × ℤ :=
  fun b => (0, if b then 1 else -1)

/-- Example (Khovanov homology of the unknot): for the space `V` with basis `v₊`, `v₋` of degrees
`±1`, placed in cohomological degree `0`, the graded Euler characteristic is `q + q⁻¹`. -/
theorem gradedEulerChar_unknot (n : ℤ) :
    gradedEulerChar 1 (bigradedZeroComplex (k := k) unknotBidegree)
        ⟨bigradedZeroGrading unknotBidegree 1, isGrading_bigradedZeroGrading 1 unknotBidegree⟩
        (gradeOfInt 1 n) =
      if n = 1 ∨ n = -1 then 1 else 0 := by
  rw [gradedEulerChar_bigradedZeroComplex 1 unknotBidegree]
  simp only [unknotBidegree, Fintype.sum_bool, if_true, Int.negOnePow_zero, Units.val_one]
  by_cases h1 : n = 1
  · subst h1
    simp
  · by_cases h2 : n = -1
    · subst h2
      simp
    · simp [h1, h2, eq_comm]

/-- The same space in cohomological degree `1` has graded Euler characteristic `-(q + q⁻¹)`: a
class of odd cohomological degree counts with the sign `-1`. -/
theorem gradedEulerChar_unknot_shifted (n : ℤ) :
    gradedEulerChar 1 (bigradedZeroComplex (k := k) fun b : Bool => (1, if b then 1 else -1))
        ⟨bigradedZeroGrading (fun b : Bool => (1, if b then 1 else -1)) 1,
          isGrading_bigradedZeroGrading 1 _⟩ (gradeOfInt 1 n) =
      if n = 1 ∨ n = -1 then -1 else 0 := by
  rw [gradedEulerChar_bigradedZeroComplex 1 _]
  simp only [Fintype.sum_bool, if_true, Int.negOnePow_one, Units.val_neg, Units.val_one]
  by_cases h1 : n = 1
  · subst h1
    simp
  · by_cases h2 : n = -1
    · subst h2
      simp
    · simp [h1, h2, eq_comm]

/-- Gradings by half-integers (`D = 2`): one generator of degree `1/2` in cohomological degree
`0` gives the series `q^(1/2)`. -/
theorem gradedEulerChar_half (n : ℤ) :
    gradedEulerChar 2 (bigradedZeroComplex (k := k) fun _ : Unit => (0, 1))
        ⟨bigradedZeroGrading (fun _ : Unit => (0, 1)) 2, isGrading_bigradedZeroGrading 2 _⟩
        (gradeOfInt 2 n) =
      if n = 1 then 1 else 0 := by
  rw [gradedEulerChar_bigradedZeroComplex 2 _]
  simp [eq_comm]

/-- The degree `gradeOfInt 2 1` of the last example is the rational number `1/2`. -/
theorem gradeOfInt_two_one : ((gradeOfInt 2 1 : AddSubgroup.zmultiples (((2 : ℕ+) : ℚ)⁻¹)) : ℚ) =
    1 / 2 := by
  rw [gradeOfInt_coe]
  norm_num

end ZeroDifferential

/-! ### The two-term complex -/

section TwoTerm

/-- For `c ≠ 0` the two-term complex `k → k` with differential `c` is acyclic, so its graded
Euler characteristic vanishes, for generators of any degrees `a` and `b`: the differential
raises the degree by `b - a`, and `isGrading_twoTermGrading` is a proof of `h`. -/
theorem gradedEulerChar_twoTerm_of_ne_zero (D : ℕ+) (a b : AddSubgroup.zmultiples ((D : ℚ)⁻¹))
    {c : k} (hc : c ≠ 0) (h : IsGrading D (twoTerm c) (twoTermGrading c a b))
    (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    gradedEulerChar D (twoTerm c) ⟨twoTermGrading c a b, h⟩ j = 0 := by
  unfold gradedEulerChar
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  have h0 : finrank k (gradedCohomology (twoTerm c) (twoTermGrading c a b) i j) = 0 := by
    unfold gradedCohomology
    by_cases h0 : i = 0
    · rw [ker_twoTerm_d_of_ne_zero hc h0, bot_inf_eq]
      exact finrank_map_mkQ_bot _
    · by_cases h1 : i = 1
      · exact finrank_map_mkQ_of_eq_top (range_twoTerm_d_of_ne_zero hc h1) _
      · have := subsingleton_twoTerm_X c h0 h1
        exact finrank_map_mkQ_of_subsingleton _ _
  simp only [h0]
  simp

/-- With zero differential the cohomology of the two-term complex is the complex. -/
theorem finrank_gradedCohomology_twoTerm_zero (D : ℕ+)
    (a b : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) (i : ℤ) (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    finrank k (gradedCohomology (twoTerm (0 : k)) (twoTermGrading 0 a b) i j) =
      finrank k (twoTermGrading (0 : k) a b i j) := by
  unfold gradedCohomology
  rw [ker_twoTerm_zero_d, top_inf_eq]
  exact finrank_map_mkQ_of_eq_bot (range_twoTerm_zero_d i) _

/-- For `c = 0` the two-term complex has graded Euler characteristic `q^a - q^b`; the theorem
`isGrading_twoTermGrading` is a proof of `h`. -/
theorem gradedEulerChar_twoTerm_zero (D : ℕ+) (a b : AddSubgroup.zmultiples ((D : ℚ)⁻¹))
    (h : IsGrading D (twoTerm (0 : k)) (twoTermGrading 0 a b))
    (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    gradedEulerChar D (twoTerm (0 : k)) ⟨twoTermGrading 0 a b, h⟩ j =
      (if a = j then 1 else 0) - (if b = j then 1 else 0) := by
  unfold gradedEulerChar
  simp only [finrank_gradedCohomology_twoTerm_zero]
  rw [finsum_negOnePow_mul_eq_sub
    (fun i => (finrank k (twoTermGrading (0 : k) a b i j) : ℤ))]
  · congr 1
    · by_cases h : a = j
      · subst h
        rw [twoTermGrading_zero_self, finrank_top_twoTerm_X _ (Or.inl rfl)]
        simp
      · rw [twoTermGrading_zero_of_ne _ _ h, finrank_bot]
        simp [h]
    · by_cases h : b = j
      · subst h
        rw [twoTermGrading_one_self, finrank_top_twoTerm_X _ (Or.inr rfl)]
        simp
      · rw [twoTermGrading_one_of_ne _ _ h, finrank_bot]
        simp [h]
  · intro i h0 h1
    have := subsingleton_twoTerm_X (0 : k) h0 h1
    simp [finrank_zero_of_subsingleton]

/-- The graded Euler characteristic does not detect cohomology: for `c = 0` and two generators
of the same degree `a` it vanishes, although the cohomology in degree `0` has a class of
degree `a`. -/
theorem gradedEulerChar_twoTerm_zero_self (D : ℕ+) (a : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    (∀ j : AddSubgroup.zmultiples ((D : ℚ)⁻¹),
        gradedEulerChar D (twoTerm (0 : k))
          ⟨twoTermGrading 0 a a, isGrading_twoTermGrading D 0 a a⟩ j = 0) ∧
      finrank k (gradedCohomology (twoTerm (0 : k)) (twoTermGrading 0 a a) 0 a) = 1 := by
  refine ⟨fun j => by rw [gradedEulerChar_twoTerm_zero, sub_self], ?_⟩
  rw [finrank_gradedCohomology_twoTerm_zero, twoTermGrading_zero_self,
    finrank_top_twoTerm_X _ (Or.inl rfl)]

end TwoTerm

/-! ### Comparison with the Laurent polynomial of a finite family -/

section Laurent

/-- When only finitely many pieces `H^i(C)_j` of the cohomology are non-zero, the graded Euler
characteristic is the Laurent polynomial `∑_i (-1)^i qdim H^i(C)`: its coefficient of `q^j` is
the coefficient of the graded Euler characteristic `Module.gradedEulerChar` of the family of
the pieces of the cohomology. -/
theorem coeff_gradedEulerChar_gradedCohomology (D : ℕ+) (C : CochainComplex (ModuleCat.{u} k) ℤ)
    {𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i)}
    (h : IsGrading D C 𝒜)
    (hfin : (Function.support fun p : ℤ × AddSubgroup.zmultiples ((D : ℚ)⁻¹) =>
      finrank k (gradedCohomology C 𝒜 p.1 p.2)).Finite)
    (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    (Module.gradedEulerChar k fun i j => gradedCohomology C 𝒜 i j).coeff j =
      gradedEulerChar D C ⟨𝒜, h⟩ j := by
  classical
  set F : Finset (ℤ × AddSubgroup.zmultiples ((D : ℚ)⁻¹)) := hfin.toFinset with hFdef
  have hF : ∀ p : ℤ × AddSubgroup.zmultiples ((D : ℚ)⁻¹), p ∉ F →
      finrank k (gradedCohomology C 𝒜 p.1 p.2) = 0 := by
    intro p hp
    by_contra h
    exact hp (by simpa [hFdef] using h)
  unfold Module.gradedEulerChar gradedEulerChar
  rw [finsum_eq_sum_of_support_subset _ (s := F), AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, finsum_eq_sum_of_support_subset _ (s := F.image Prod.fst)]
  · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [← Finset.sum_filter]
    have himg : ∑ p ∈ F.filter (fun p => p.2 = j),
          ((p.1.negOnePow : ℤ) * (finrank k (gradedCohomology C 𝒜 p.1 p.2) : ℤ)) =
        ∑ i ∈ (F.filter (fun p => p.2 = j)).image Prod.fst,
          ((i.negOnePow : ℤ) * (finrank k (gradedCohomology C 𝒜 i j) : ℤ)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]
      · intro p hp p' hp' h
        exact Prod.ext h (((Finset.mem_filter.1 hp).2).trans ((Finset.mem_filter.1 hp').2).symm)
    rw [himg]
    refine Finset.sum_subset (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
    intro i _ hi
    have hij : (i, j) ∉ F := by
      intro h
      exact hi (Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩)
    rw [hF (i, j) hij]
    simp
  · intro i hi
    by_contra hne
    apply hi
    have hij : (i, j) ∉ F := by
      intro h
      exact hne (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, j), h, rfl⟩))
    simp [hF (i, j) hij]
  · intro p hp
    by_contra hne
    apply hp
    simp [hF p (by simpa using hne)]

end Laurent

/-! ### Shifts of the grading -/

section Shift

/-- The shift of a grading by `s` is a grading: its piece of degree `j` is the piece of degree
`j - s`. -/
theorem isGrading_shift (D : ℕ+) (C : CochainComplex (ModuleCat.{u} k) ℤ)
    {𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i)}
    (h : IsGrading D C 𝒜) (s : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    IsGrading D C fun i j => 𝒜 i (j - s) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hi := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 (h.1 i)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨hi.1.comp (sub_left_injective (b := s)),
      ((Equiv.subRight s).iSup_comp (g := 𝒜 i)).trans hi.2⟩
  · obtain ⟨δ, hδ⟩ := h.2 i
    refine ⟨δ, fun j => ?_⟩
    have hj := hδ (j - s)
    rwa [sub_add_eq_add_sub] at hj

/-- Shifting the grading by `s` multiplies the graded Euler characteristic by `q^s`: the
coefficient of `q^j` for the grading with pieces `𝒜 i (j - s)` is the coefficient of
`q^(j - s)` for the grading with pieces `𝒜 i j`. -/
theorem gradedEulerChar_shift (D : ℕ+) (C : CochainComplex (ModuleCat.{u} k) ℤ)
    {𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i)}
    (h : IsGrading D C 𝒜) (s : AddSubgroup.zmultiples ((D : ℚ)⁻¹))
    (hs : IsGrading D C fun i j => 𝒜 i (j - s)) (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    gradedEulerChar D C ⟨fun i j => 𝒜 i (j - s), hs⟩ j = gradedEulerChar D C ⟨𝒜, h⟩ (j - s) :=
  rfl

end Shift

/-! ### The Euler–Poincaré principle -/

section EulerPoincare

open CategoryTheory

/-- The graded Euler characteristic may be computed from the chain groups: for a bounded complex
`C` of finite-dimensional graded vector spaces whose differentials have degree `0`,
`χ_q(C) = ∑_i (-1)^i qdim C^i`, that is, the coefficient of `q^j` is the alternating sum of the
dimensions of the pieces of degree `j` of the `C^i`. -/
theorem gradedEulerChar_eq_finsum_finrank (D : ℕ+) (C : CochainComplex (ModuleCat.{u} k) ℤ)
    {𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i)}
    (h : IsGrading D C 𝒜) [∀ i, Module.Finite k (C.X i)]
    (hC : {i : ℤ | Nontrivial (C.X i)}.Finite)
    (hd : ∀ i j, ∀ x ∈ 𝒜 i j, (C.d i (i + 1)).hom x ∈ 𝒜 (i + 1) j)
    (j : AddSubgroup.zmultiples ((D : ℚ)⁻¹)) :
    gradedEulerChar D C ⟨𝒜, h⟩ j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank k (𝒜 i j) : ℤ) := by
  set z : ℤ → ℤ := fun i =>
    (finrank k (LinearMap.ker (C.d i (i + 1)).hom ⊓ 𝒜 i j : Submodule k (C.X i)) : ℤ) with hz
  set b : ℤ → ℤ := fun i => (finrank k ((𝒜 i j).map (C.d i (i + 1)).hom) : ℤ) with hb
  have hsub : ∀ i, i ∉ {i : ℤ | Nontrivial (C.X i)} → Subsingleton (C.X i) :=
    fun i hi => not_nontrivial_iff_subsingleton.1 hi
  have hzfin : (Function.support z).Finite := hC.subset fun i hi => by
    by_contra hn
    have := hsub i hn
    exact hi (by simp [hz, finrank_zero_of_subsingleton])
  have hbfin : (Function.support b).Finite := hC.subset fun i hi => by
    by_contra hn
    have := hsub i hn
    apply hi
    have h0 : (𝒜 i j).map (C.d i (i + 1)).hom = ⊥ := by
      rw [Subsingleton.elim (𝒜 i j) ⊥, Submodule.map_bot]
    simp [hb, h0]
  have h1 : ∀ i, (finrank k (𝒜 i j) : ℤ) = z i + b i := fun i => by
    have h := finrank_ker_inf_add_finrank_map (C.d i (i + 1)).hom (𝒜 i j)
    simp only [hz, hb]
    exact_mod_cast h.symm
  have h2 : ∀ i, (finrank k (gradedCohomology C 𝒜 i j) : ℤ) = z i - b (i - 1) := by
    intro i
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hm : m + 1 - 1 = m := by omega
    unfold gradedCohomology
    simp only [hz, hb]
    rw [hm]
    have hB := inf_range_eq_map_of_homogeneous (C.d m (m + 1)).hom (𝒜 m) (𝒜 (m + 1))
      (h.1 m).submodule_iSup_eq_top (h.1 (m + 1)).submodule_iSupIndep (hd m) j
    have h3 := finrank_inf_add_finrank_map_mkQ (LinearMap.range (C.d m (m + 1)).hom)
      (LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom ⊓ 𝒜 (m + 1) j)
    have h4 : LinearMap.range (C.d m (m + 1)).hom ⊓
        (LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom ⊓ 𝒜 (m + 1) j) =
          (𝒜 m j).map (C.d m (m + 1)).hom := by
      rw [inf_left_comm, inf_comm (LinearMap.range _), hB]
      refine inf_eq_right.2 ?_
      rintro _ ⟨x, -, rfl⟩
      have h5 : (C.d m (m + 1) ≫ C.d (m + 1) (m + 1 + 1)).hom x = 0 := by
        rw [C.d_comp_d]
        rfl
      exact LinearMap.mem_ker.2 h5
    rw [h4] at h3
    omega
  unfold gradedEulerChar
  simp only [h2, h1]
  exact finsum_negOnePow_mul_sub_shift z b hzfin hbfin

end EulerPoincare

/-! ### Complexes on bigraded generators with a differential of degree `0` -/

section Bigraded

variable {S : Type} [Fintype S]

/-- The Euler–Poincaré principle for a complex on finitely many bigraded generators whose
differential keeps the degree: the coefficient of `q^(n/D)` is the number of generators of
degree `n / D`, counted with the signs of their cohomological degrees. -/
theorem gradedEulerChar_bigradedComplex (D : ℕ+) (bd : S → ℤ × ℤ) (A : Matrix S S k)
    (hA : ∀ s t, A s t ≠ 0 → (bd s).1 = (bd t).1 + 1) (hAA : A * A = 0)
    (hq : ∀ s t, A s t ≠ 0 → (bd s).2 = (bd t).2)
    (h : IsGrading D (bigradedComplex bd A hA hAA) (bigradedGrading bd D A hA hAA)) (n : ℤ) :
    gradedEulerChar D (bigradedComplex bd A hA hAA) ⟨bigradedGrading bd D A hA hAA, h⟩
        (gradeOfInt D n) =
      ∑ s : S, if (bd s).2 = n then ((bd s).1.negOnePow : ℤ) else 0 := by
  have := finite_bigradedComplex_X bd A hA hAA
  rw [gradedEulerChar_eq_finsum_finrank D _ h
    (finite_setOf_nontrivial_bigradedComplex_X bd A hA hAA)
    (bigradedComplex_d_mem bd D A hA hAA hq),
    ← finsum_negOnePow_mul_card_bidegree]
  refine finsum_congr fun i => ?_
  rw [finrank_bigradedGrading]

/-- The bidegrees of the generators of the Khovanov complex of the diagram of the unknot with
one positive crossing: `v₊⊗v₊`, `v₊⊗v₋`, `v₋⊗v₊`, `v₋⊗v₋` of `V ⊗ V {1}` in cohomological
degree `0`, and `v₊`, `v₋` of `V {2}` in cohomological degree `1`. -/
def kinkBidegree : Fin 6 → ℤ × ℤ :=
  ![(0, 3), (0, 1), (0, 1), (0, -1), (1, 3), (1, 1)]

/-- The differential of the Khovanov complex of the diagram of the unknot with one positive
crossing: the multiplication `v₊⊗v₊ ↦ v₊`, `v₊⊗v₋ ↦ v₋`, `v₋⊗v₊ ↦ v₋`, `v₋⊗v₋ ↦ 0`. -/
def kinkMatrix : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0]]

theorem kinkMatrix_degree (s t : Fin 6) (h : (kinkMatrix (k := k)) s t ≠ 0) :
    (kinkBidegree s).1 = (kinkBidegree t).1 + 1 ∧ (kinkBidegree s).2 = (kinkBidegree t).2 := by
  fin_cases s <;> fin_cases t <;> simp [kinkMatrix, kinkBidegree] at h ⊢

theorem kinkMatrix_mul_self : (kinkMatrix (k := k)) * kinkMatrix = 0 := by
  ext s t
  fin_cases s <;> fin_cases t <;> simp [kinkMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The Khovanov complex of the diagram of the unknot with one crossing is a complex of graded
vector spaces: the multiplication keeps the degree. -/
theorem isGrading_kink :
    IsGrading 1 (bigradedComplex (k := k) kinkBidegree kinkMatrix
        (fun s t h => (kinkMatrix_degree s t h).1) kinkMatrix_mul_self)
      (bigradedGrading kinkBidegree 1 kinkMatrix
        (fun s t h => (kinkMatrix_degree s t h).1) kinkMatrix_mul_self) :=
  isGrading_bigradedGrading 1 kinkBidegree kinkMatrix _ _
    fun s t h => (kinkMatrix_degree s t h).2

/-- Example (Khovanov complex of a diagram of the unknot with one crossing): the complex
`V ⊗ V {1} → V {2}` with the multiplication as differential has graded Euler characteristic
`q (q + q⁻¹)² - q² (q + q⁻¹) = q + q⁻¹`, the value for the diagram without crossings. -/
theorem gradedEulerChar_kink (n : ℤ) :
    gradedEulerChar 1 (bigradedComplex (k := k) kinkBidegree kinkMatrix
          (fun s t h => (kinkMatrix_degree s t h).1) kinkMatrix_mul_self)
        ⟨bigradedGrading kinkBidegree 1 kinkMatrix
          (fun s t h => (kinkMatrix_degree s t h).1) kinkMatrix_mul_self, isGrading_kink⟩
        (gradeOfInt 1 n) =
      if n = 1 ∨ n = -1 then 1 else 0 := by
  rw [gradedEulerChar_bigradedComplex 1 kinkBidegree kinkMatrix _ _
    (fun s t h => (kinkMatrix_degree s t h).2)]
  simp only [Fin.sum_univ_succ, kinkBidegree]
  by_cases h3 : n = 3
  · subst h3
    simp
  · by_cases h1 : n = 1
    · subst h1
      simp
    · by_cases h2 : n = -1
      · subst h2
        simp
      · simp [h1, h2, h3, eq_comm]

end Bigraded

/-! ### A formal series that is no Laurent polynomial -/

section Tower

/-- The complex with one generator of degree `i / D` in every cohomological degree `i` and zero
differential is a complex of graded vector spaces. -/
theorem isGrading_towerGrading (D : ℕ+) :
    IsGrading D (towerComplex (k := k)) (towerGrading D) :=
  ⟨isInternal_towerGrading D, exists_map_towerGrading_le D⟩

/-- The same complex with all its generators in degree `0` is a complex of graded vector
spaces. -/
theorem isGrading_towerConstGrading (D : ℕ+) :
    IsGrading D (towerComplex (k := k)) (towerConstGrading D) :=
  ⟨isInternal_towerConstGrading D, exists_map_towerConstGrading_le D⟩

/-- The cohomology of the complex with one generator of degree `i / D` in every cohomological
degree `i` and zero differential: one class in each bidegree `(i, i / D)`. -/
theorem finrank_gradedCohomology_towerComplex (D : ℕ+) (i n : ℤ) :
    finrank k (gradedCohomology (towerComplex (k := k)) (towerGrading D) i (gradeOfInt D n)) =
      if i = n then 1 else 0 := by
  unfold gradedCohomology
  rw [ker_towerComplex_d, top_inf_eq, finrank_map_mkQ_of_eq_bot (range_towerComplex_d i)]
  exact finrank_towerGrading D i n

/-- Finiteness in each degree only: the complex with one generator of degree `i / D` in every
cohomological degree `i` and zero differential has graded Euler characteristic the formal
series `∑_n (-1)^n q^(n/D)`, with infinitely many non-zero coefficients; the theorem
`isGrading_towerGrading` is a proof of `h`. -/
theorem gradedEulerChar_towerComplex (D : ℕ+)
    (h : IsGrading D (towerComplex (k := k)) (towerGrading D)) (n : ℤ) :
    gradedEulerChar D (towerComplex (k := k)) ⟨towerGrading D, h⟩ (gradeOfInt D n) =
      (n.negOnePow : ℤ) := by
  unfold gradedEulerChar
  rw [finsum_eq_single _ n]
  · rw [finrank_gradedCohomology_towerComplex]
    simp
  · intro i hi
    rw [finrank_gradedCohomology_towerComplex, if_neg hi]
    simp

/-- For that complex the Laurent polynomial `Module.gradedEulerChar` of the pieces of the
cohomology is `0`, the value it takes when infinitely many pieces are non-zero: the formal
series is not given by it. -/
theorem gradedEulerChar_gradedCohomology_towerComplex (D : ℕ+) :
    (Module.gradedEulerChar k fun i j =>
      gradedCohomology (towerComplex (k := k)) (towerGrading D) i j) = 0 := by
  unfold Module.gradedEulerChar
  apply finsum_of_infinite_support
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℤ => (i, gradeOfInt D i))
    (fun i i' h => congrArg Prod.fst h) fun i => ?_
  simp only [Function.mem_support, ne_eq]
  rw [finrank_gradedCohomology_towerComplex, if_pos rfl]
  simp

/-- Outside the assumption of the source: if all the generators of that complex have degree
`0`, the pieces `H^i(C)_0` are lines for all `i`, their sum is not finite-dimensional, and the
coefficient of `q^0` is `0` by convention. -/
theorem gradedEulerChar_towerComplex_const (D : ℕ+) :
    gradedEulerChar D (towerComplex (k := k))
        ⟨towerConstGrading D, isGrading_towerConstGrading D⟩ 0 = 0 ∧
      ∀ i : ℤ, finrank k (gradedCohomology (towerComplex (k := k)) (towerConstGrading D) i 0) =
        1 := by
  have key : ∀ i : ℤ,
      finrank k (gradedCohomology (towerComplex (k := k)) (towerConstGrading D) i 0) = 1 := by
    intro i
    unfold gradedCohomology
    rw [ker_towerComplex_d, top_inf_eq, finrank_map_mkQ_of_eq_bot (range_towerComplex_d i)]
    exact finrank_towerConstGrading_zero D i
  refine ⟨?_, key⟩
  unfold gradedEulerChar
  apply finsum_of_infinite_support
  refine Set.infinite_of_forall_exists_gt fun a => ⟨a + 1, ?_, by omega⟩
  simp only [Function.mem_support, ne_eq, key]
  simp

end Tower

end CochainComplex
